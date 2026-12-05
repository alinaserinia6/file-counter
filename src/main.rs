use anyhow::{bail, Context, Result};
use clap::Parser;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::ffi::CString;
use std::fs;
use std::io;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::MetadataExt;
use std::os::unix::net::UnixDatagram;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

const BUFFER_SIZE: usize = 1024 * 1024;

const DT_UNKNOWN: u8 = 0;
const DT_DIR: u8 = 4;
const DT_REG: u8 = 8;

#[derive(Parser, Debug)]
#[command(version, about = "Recursive Linux directory file counter")]
struct Args {
    /// Root directory to monitor recursively
    #[arg(long)]
    directory: PathBuf,

    /// Prometheus Textfile Collector output
    #[arg(long)]
    prom_file: PathBuf,

    /// Metric publishing interval in milliseconds
    #[arg(long, default_value_t = 10_000)]
    interval_ms: u64,

    /// Full recursive reconciliation interval in seconds
    #[arg(long, default_value_t = 600)]
    reconcile_interval_sec: u64,
}


/// Tracks each regular file's modification time and keeps the oldest entry
/// readily available. Nanoseconds are retained to avoid timestamp ties.
#[derive(Default)]
struct FileIndex {
    by_path: HashMap<PathBuf, i128>,
    ordered: BTreeSet<(i128, PathBuf)>,
    excluded: HashSet<PathBuf>,
}

impl FileIndex {
    fn len(&self) -> i64 {
        self.by_path.len() as i64
    }

    fn clear(&mut self) {
        self.by_path.clear();
        self.ordered.clear();
    }

    fn exclude(&mut self, path: PathBuf) {
        self.remove(&path);
        self.excluded.insert(path);
    }

    fn insert(&mut self, path: PathBuf, mtime_ns: i128) {
        if self.excluded.contains(&path) {
            return;
        }
        if let Some(previous) = self.by_path.insert(path.clone(), mtime_ns) {
            self.ordered.remove(&(previous, path.clone()));
        }
        self.ordered.insert((mtime_ns, path));
    }

    fn remove(&mut self, path: &Path) {
        if let Some(previous) = self.by_path.remove(path) {
            self.ordered.remove(&(previous, path.to_path_buf()));
        }
    }

    fn oldest_mtime_ns(&self) -> Option<i128> {
        self.ordered.iter().next().map(|(mtime, _)| *mtime)
    }
}

fn stat_mtime_ns(stat: &libc::stat) -> i128 {
    (stat.st_mtime as i128) * 1_000_000_000 + stat.st_mtime_nsec as i128
}

fn refresh_file(path: &Path, files: &mut FileIndex) -> Result<()> {
    match fs::symlink_metadata(path) {
        Ok(metadata) if metadata.file_type().is_file() => {
            let mtime_ns = (metadata.mtime() as i128) * 1_000_000_000
                + metadata.mtime_nsec() as i128;
            files.insert(path.to_path_buf(), mtime_ns);
        }
        Ok(_) => files.remove(path),
        Err(error) if error.kind() == io::ErrorKind::NotFound => files.remove(path),
        Err(error) => {
            return Err(error)
                .with_context(|| format!("Cannot read metadata for {}", path.display()));
        }
    }
    Ok(())
}

struct Watcher {
    fd: i32,

    // Directory path -> watch descriptor
    path_to_wd: HashMap<PathBuf, i32>,

    // Watch descriptor -> directory path
    wd_to_path: HashMap<i32, PathBuf>,
}

impl Watcher {
    fn new() -> Result<Self> {
        let fd = unsafe {
            libc::inotify_init1(
                libc::IN_NONBLOCK | libc::IN_CLOEXEC,
            )
        };

        if fd < 0 {
            return Err(io::Error::last_os_error())
                .context("inotify_init1 failed");
        }

        Ok(Self {
            fd,
            path_to_wd: HashMap::new(),
            wd_to_path: HashMap::new(),
        })
    }

    fn add_watch(&mut self, path: &Path) -> Result<()> {
        if self.path_to_wd.contains_key(path) {
            return Ok(());
        }

        let path_c = CString::new(path.as_os_str().as_bytes())?;

        let mask = libc::IN_CREATE
            | libc::IN_DELETE
            | libc::IN_MOVED_FROM
            | libc::IN_MOVED_TO
            | libc::IN_DELETE_SELF
            | libc::IN_MOVE_SELF
            | libc::IN_CLOSE_WRITE
            | libc::IN_ATTRIB
            | libc::IN_ONLYDIR;

        let wd = unsafe {
            libc::inotify_add_watch(
                self.fd,
                path_c.as_ptr(),
                mask,
            )
        };

        if wd < 0 {
            return Err(io::Error::last_os_error())
                .with_context(|| {
                    format!("Cannot watch {}", path.display())
                });
        }

        self.path_to_wd.insert(path.to_path_buf(), wd);
        self.wd_to_path.insert(wd, path.to_path_buf());

        Ok(())
    }

    fn remove_subtree(&mut self, path: &Path) {
        let paths: Vec<PathBuf> = self
            .path_to_wd
            .keys()
            .filter(|p| p.starts_with(path))
            .cloned()
            .collect();

        for path in paths {
            if let Some(wd) = self.path_to_wd.remove(&path) {
                self.wd_to_path.remove(&wd);

                unsafe {
                    libc::inotify_rm_watch(self.fd, wd);
                }
            }
        }
    }

    fn remove_stale_watches(&mut self, valid: &HashSet<PathBuf>) {
        let stale: Vec<PathBuf> = self
            .path_to_wd
            .keys()
            .filter(|path| !valid.contains(*path))
            .cloned()
            .collect();

        for path in stale {
            if let Some(wd) = self.path_to_wd.remove(&path) {
                self.wd_to_path.remove(&wd);

                unsafe {
                    libc::inotify_rm_watch(self.fd, wd);
                }
            }
        }
    }
}

impl Drop for Watcher {
    fn drop(&mut self) {
        unsafe {
            libc::close(self.fd);
        }
    }
}

// --------------------------------------------------
// Directory scanning
// --------------------------------------------------

fn open_directory(path: &Path) -> Result<i32> {
    let path_c = CString::new(path.as_os_str().as_bytes())?;

    let fd = unsafe {
        libc::open(
            path_c.as_ptr(),
            libc::O_RDONLY
                | libc::O_DIRECTORY
                | libc::O_CLOEXEC
                | libc::O_NOFOLLOW,
        )
    };

    if fd < 0 {
        return Err(io::Error::last_os_error())
            .with_context(|| {
                format!("Cannot open directory {}", path.display())
            });
    }

    Ok(fd)
}

fn scan_tree(
    path: &Path,
    watcher: &mut Watcher,
    valid_watches: &mut HashSet<PathBuf>,
    files: &mut FileIndex,
) -> Result<()> {
    // Register the watch before enumerating the directory.
    watcher.add_watch(path)?;
    valid_watches.insert(path.to_path_buf());

    let fd = match open_directory(path) {
        Ok(fd) => fd,
        Err(e) if e.downcast_ref::<io::Error>()
            .is_some_and(|e| e.kind() == io::ErrorKind::NotFound) =>
        {
            return Ok(());
        }
        Err(e) => return Err(e),
    };

    let result = scan_directory_fd(fd, path, watcher, valid_watches, files);

    unsafe {
        libc::close(fd);
    }

    result
}

fn scan_directory_fd(
    fd: i32,
    directory: &Path,
    watcher: &mut Watcher,
    valid_watches: &mut HashSet<PathBuf>,
    files: &mut FileIndex,
) -> Result<()> {
    let mut buffer = vec![0u8; BUFFER_SIZE];

    loop {
        let nread = unsafe {
            libc::syscall(
                libc::SYS_getdents64,
                fd,
                buffer.as_mut_ptr(),
                buffer.len(),
            )
        };

        if nread < 0 {
            let error = io::Error::last_os_error();
            if error.kind() == io::ErrorKind::Interrupted {
                continue;
            }
            return Err(error).context("getdents64 failed");
        }

        if nread == 0 {
            break;
        }

        let nread = nread as usize;
        let mut offset = 0;

        while offset < nread {
            if offset + 19 > nread {
                bail!("Invalid directory entry");
            }

            let reclen = unsafe {
                std::ptr::read_unaligned(
                    buffer.as_ptr().add(offset + 16) as *const u16,
                ) as usize
            };

            if reclen < 20 || offset + reclen > nread {
                bail!("Invalid directory entry length");
            }

            let dtype = buffer[offset + 18];
            let name_start = offset + 19;
            let name_end = offset + reclen;
            let name_bytes = &buffer[name_start..name_end];

            let name_len = name_bytes
                .iter()
                .position(|&b| b == 0)
                .context("Invalid directory entry name")?;
            let name_bytes = &name_bytes[..name_len];

            if name_bytes == b"." || name_bytes == b".." {
                offset += reclen;
                continue;
            }

            let name = std::ffi::OsStr::from_bytes(name_bytes);
            let child_path = directory.join(name);

            match dtype {
                DT_REG | DT_UNKNOWN => {
                    let name_c = CString::new(name_bytes)?;
                    let mut stat: libc::stat = unsafe { std::mem::zeroed() };
                    let result = unsafe {
                        libc::fstatat(
                            fd,
                            name_c.as_ptr(),
                            &mut stat,
                            libc::AT_SYMLINK_NOFOLLOW,
                        )
                    };

                    if result == 0 {
                        match stat.st_mode & libc::S_IFMT {
                            libc::S_IFREG => {
                                files.insert(child_path, stat_mtime_ns(&stat));
                            }
                            libc::S_IFDIR if dtype == DT_UNKNOWN => {
                                scan_tree(
                                    &child_path,
                                    watcher,
                                    valid_watches,
                                    files,
                                )?;
                            }
                            _ => {}
                        }
                    } else {
                        let error = io::Error::last_os_error();
                        if error.kind() != io::ErrorKind::NotFound {
                            return Err(error).context("fstatat failed");
                        }
                    }
                }
                DT_DIR => {
                    scan_tree(
                        &child_path,
                        watcher,
                        valid_watches,
                        files,
                    )?;
                }
                _ => {}
            }

            offset += reclen;
        }
    }

    Ok(())
}

// --------------------------------------------------
// Recursive reconciliation
// --------------------------------------------------

fn reconcile(
    root: &Path,
    watcher: &mut Watcher,
    files: &mut FileIndex,
) -> Result<Duration> {
    println!("Starting recursive reconciliation...");
    let start = Instant::now();
    let mut valid_watches = HashSet::new();

    // Rebuild the index from the current filesystem state.
    files.clear();
    scan_tree(root, watcher, &mut valid_watches, files)?;
    watcher.remove_stale_watches(&valid_watches);

    let duration = start.elapsed();
    println!(
        "Reconciliation completed: {} files, {} directories, {:?}",
        files.len(),
        valid_watches.len(),
        duration
    );
    Ok(duration)
}

// --------------------------------------------------
// Prometheus
// --------------------------------------------------

fn write_metric(
    prom_file: &Path,
    directory: &Path,
    files: &FileIndex,
    last_scan_duration: Duration,
) -> Result<()> {
    let directory = directory.to_string_lossy();
    let escaped = directory
        .replace('\\', "\\\\")
        .replace('"', "\\\"")
        .replace('\n', "\\n");

    let now_ns = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .context("System clock is before UNIX epoch")?
        .as_nanos() as i128;

    let (oldest_timestamp, oldest_age) = match files.oldest_mtime_ns() {
        Some(mtime_ns) => {
            let timestamp = mtime_ns as f64 / 1_000_000_000.0;
            let age = (now_ns - mtime_ns).max(0) as f64 / 1_000_000_000.0;
            (timestamp, age)
        }
        None => (0.0, 0.0),
    };

    let content = format!(
        "# HELP files_count Current number of regular files recursively.\n\
         # TYPE files_count gauge\n\
         files_count{{directory=\"{}\"}} {}\n\
         # HELP oldest_file_timestamp_seconds Modification timestamp of the oldest regular file.\n\
         # TYPE oldest_file_timestamp_seconds gauge\n\
         oldest_file_timestamp_seconds{{directory=\"{}\"}} {:.9}\n\
         # HELP oldest_file_age_seconds Age in seconds of the oldest regular file.\n\
         # TYPE oldest_file_age_seconds gauge\n\
         oldest_file_age_seconds{{directory=\"{}\"}} {:.3}\n\
         # HELP file_counter_last_run_timestamp_seconds Unix timestamp of the last successful metric publication.\n\
         # TYPE file_counter_last_run_timestamp_seconds gauge\n\
         file_counter_last_run_timestamp_seconds{{directory=\"{}\"}} {:.3}\n\
         # HELP file_counter_last_scan_duration_seconds Duration of the most recent full directory scan/reconciliation.\n\
         # TYPE file_counter_last_scan_duration_seconds gauge\n\
         file_counter_last_scan_duration_seconds{{directory=\"{}\"}} {:.6}\n",
        escaped,
        files.len(),
        escaped,
        oldest_timestamp,
        escaped,
        oldest_age,
        escaped,
        now_ns as f64 / 1_000_000_000.0,
        escaped,
        last_scan_duration.as_secs_f64(),
    );

    let temp_file = prom_file.with_extension(format!("{}.tmp", std::process::id()));
    fs::write(&temp_file, content)
        .context("Failed to write temporary metric")?;
    fs::rename(&temp_file, prom_file)
        .context("Failed to publish metric")?;

    Ok(())
}

// --------------------------------------------------
// systemd notification
// --------------------------------------------------

fn notify_systemd(state: &str) -> Result<()> {
    let Some(socket_path) = std::env::var_os("NOTIFY_SOCKET") else {
        return Ok(());
    };

    let socket = UnixDatagram::unbound()?;

    socket
        .connect(&socket_path)
        .context("Cannot connect to systemd notification socket")?;

    socket
        .send(state.as_bytes())
        .context("Cannot notify systemd")?;

    Ok(())
}

// --------------------------------------------------
// Inotify event processing
// --------------------------------------------------

fn process_events(
    watcher: &mut Watcher,
    buffer: &mut [u8],
    files: &mut FileIndex,
) -> Result<bool> {
    let mut reconcile_required = false;

    loop {
        let nread = unsafe {
            libc::read(
                watcher.fd,
                buffer.as_mut_ptr() as *mut libc::c_void,
                buffer.len(),
            )
        };

        if nread < 0 {
            let error = io::Error::last_os_error();
            if error.kind() == io::ErrorKind::WouldBlock {
                break;
            }
            if error.kind() == io::ErrorKind::Interrupted {
                continue;
            }
            return Err(error).context("inotify read failed");
        }

        if nread == 0 {
            break;
        }

        let nread = nread as usize;
        let mut offset = 0;

        while offset < nread {
            let header_size = std::mem::size_of::<libc::inotify_event>();
            if offset + header_size > nread {
                bail!("Invalid inotify event");
            }

            let event = unsafe {
                std::ptr::read_unaligned(
                    buffer.as_ptr().add(offset) as *const libc::inotify_event,
                )
            };

            let event_size = header_size + event.len as usize;
            if offset + event_size > nread {
                bail!("Invalid inotify event length");
            }

            let mask = event.mask;

            if mask & libc::IN_Q_OVERFLOW != 0 {
                println!("WARNING: inotify queue overflow");
                reconcile_required = true;
                offset += event_size;
                continue;
            }

            if mask & libc::IN_IGNORED != 0 {
                watcher.wd_to_path.remove(&event.wd);
                offset += event_size;
                continue;
            }

            let Some(parent) = watcher.wd_to_path.get(&event.wd).cloned() else {
                offset += event_size;
                continue;
            };

            let name_ptr = unsafe {
                buffer.as_ptr().add(offset + header_size) as *const libc::c_char
            };

            let name = if event.len > 0 {
                let name_c = unsafe { std::ffi::CStr::from_ptr(name_ptr) };
                Some(std::ffi::OsStr::from_bytes(name_c.to_bytes()))
            } else {
                None
            };

            let path = name
                .map(|name| parent.join(name))
                .unwrap_or_else(|| parent.clone());

            let is_directory = mask & libc::IN_ISDIR != 0;

            if is_directory {
                if mask & (libc::IN_CREATE | libc::IN_MOVED_TO) != 0 {
                    match scan_tree(
                        &path,
                        watcher,
                        &mut HashSet::new(),
                        files,
                    ) {
                        Ok(()) => {}
                        Err(error) => {
                            eprintln!(
                                "Could not scan new directory {}: {}",
                                path.display(),
                                error
                            );
                            reconcile_required = true;
                        }
                    }
                }

                if mask & (libc::IN_DELETE | libc::IN_MOVED_FROM) != 0 {
                    watcher.remove_subtree(&path);
                    reconcile_required = true;
                }
            } else {
                if mask & (libc::IN_DELETE | libc::IN_MOVED_FROM) != 0 {
                    files.remove(&path);
                }

                if mask & (
                    libc::IN_CREATE
                        | libc::IN_MOVED_TO
                        | libc::IN_CLOSE_WRITE
                        | libc::IN_ATTRIB
                ) != 0 {
                    if let Err(error) = refresh_file(&path, files) {
                        eprintln!(
                            "Could not refresh file metadata for {}: {}",
                            path.display(),
                            error
                        );
                        reconcile_required = true;
                    }
                }
            }

            offset += event_size;
        }
    }

    Ok(reconcile_required)
}

// --------------------------------------------------
// Main event loop
// --------------------------------------------------

fn run(
    args: &Args,
    watcher: &mut Watcher,
    mut files: FileIndex,
    mut last_scan_duration: Duration,
) -> Result<()> {
    let mut buffer = vec![0u8; BUFFER_SIZE];
    let publish_interval = Duration::from_millis(args.interval_ms);
    let reconcile_interval = Duration::from_secs(args.reconcile_interval_sec);
    let mut next_publish = Instant::now() + publish_interval;
    let mut next_reconcile = Instant::now() + reconcile_interval;

    loop {
        let now = Instant::now();
        let timeout = next_publish
            .min(next_reconcile)
            .saturating_duration_since(now);
        let timeout_ms = timeout.as_millis().min(i32::MAX as u128) as i32;

        let mut poll_fd = libc::pollfd {
            fd: watcher.fd,
            events: libc::POLLIN,
            revents: 0,
        };

        let result = unsafe { libc::poll(&mut poll_fd, 1, timeout_ms) };
        if result < 0 {
            let error = io::Error::last_os_error();
            if error.kind() == io::ErrorKind::Interrupted {
                continue;
            }
            return Err(error).context("poll failed");
        }

        if result > 0 {
            if poll_fd.revents & libc::POLLIN != 0 {
                let needs_reconcile =
                    process_events(watcher, &mut buffer, &mut files)?;

                if needs_reconcile {
                    last_scan_duration = reconcile(&args.directory, watcher, &mut files)?;
                    next_reconcile = Instant::now() + reconcile_interval;
                }
            }

            if poll_fd.revents & (libc::POLLERR | libc::POLLHUP | libc::POLLNVAL) != 0 {
                bail!("Unexpected inotify poll error: {}", poll_fd.revents);
            }
        }

        let now = Instant::now();

        if now >= next_reconcile {
            last_scan_duration = reconcile(&args.directory, watcher, &mut files)?;
            next_reconcile = Instant::now() + reconcile_interval;
        }

        if now >= next_publish {
            write_metric(
                &args.prom_file,
                &args.directory,
                &files,
                last_scan_duration,
            )?;
            println!(
                "Current file count: {}, oldest file age: {:.3}s",
                files.len(),
                files.oldest_mtime_ns()
                    .map(|mtime| (now_unix_ns() - mtime).max(0) as f64 / 1e9)
                    .unwrap_or(0.0)
            );
            next_publish = Instant::now() + publish_interval;
        }
    }
}

fn now_unix_ns() -> i128 {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|duration| duration.as_nanos() as i128)
        .unwrap_or(0)
}

// --------------------------------------------------
// Main event loop
// --------------------------------------------------

// --------------------------------------------------
// Main
// --------------------------------------------------

fn main() -> Result<()> {
    let args = Args::parse();

    if args.interval_ms == 0 {
        bail!("interval-ms must be greater than zero");
    }

    if args.reconcile_interval_sec == 0 {
        bail!("reconcile-interval-sec must be greater than zero");
    }

    if !args.directory.is_dir() {
        bail!(
            "Directory does not exist: {}",
            args.directory.display()
        );
    }

    if let Some(parent) = args.prom_file.parent() {
        fs::create_dir_all(parent)?;
    }

    // Remove stale metric from previous execution.
    let _ = fs::remove_file(&args.prom_file);

    // Initialize inotify before scanning.
    let mut watcher = Watcher::new()?;

    println!(
        "Scanning directory recursively: {}",
        args.directory.display()
    );

    let start = Instant::now();

    // Initial recursive scan and watch registration.
    let mut valid_watches = HashSet::new();

    let mut files = FileIndex::default();
    files.exclude(args.prom_file.clone());
    files.exclude(
        args.prom_file
            .with_extension(format!("{}.tmp", std::process::id())),
    );
    scan_tree(
        &args.directory,
        &mut watcher,
        &mut valid_watches,
        &mut files,
    )?;

    let initial_scan_duration = start.elapsed();
    println!(
        "Initial scan completed: {} files, {} directories, {:?}",
        files.len(),
        valid_watches.len(),
        initial_scan_duration
    );

    // Publish initial metric.
    write_metric(
        &args.prom_file,
        &args.directory,
        &files,
        initial_scan_duration,
    )?;

    // Notify systemd that initialization is complete.
    notify_systemd("READY=1")?;

    println!("File counter is ready.");

    // Single-threaded event loop.
    run(&args, &mut watcher, files, initial_scan_duration)?;

    Ok(())
}

