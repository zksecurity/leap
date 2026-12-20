include!("modules.rs");
#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

/// The command-line checker. Its helpers are items of `main`, which the extraction takes as one opaque declaration.
fn main() {
    use std::io::Read;

    /// The process status for a check or setup failure. The Arena reserves 0, 1 and 2 for checker verdicts.
    const FAILURE: i32 = 3;

    /// The export as the library reads it, recording a failure to read it as a host failure (`ingest::HOST_FAILURE`).
    struct HostRead<R>(R);

    impl<R: Read> Read for HostRead<R> {
        fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
            loop {
                #[cfg(feature = "fault-injection")]
                let result = if ingest::injected("read") { Err(std::io::Error::other("injected read failure")) } else { self.0.read(buf) };
                #[cfg(not(feature = "fault-injection"))]
                let result = self.0.read(buf);
                match result {
                    // An interrupted read is retried, as the library's reader would otherwise take it for a failure.
                    Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                    Err(e) => {
                        ingest::note_host_failure();
                        return Err(e);
                    }
                    Ok(n) => return Ok(n),
                }
            }
        }
    }

    // A worker panic must reach the process boundary even when the library catches it.
    let report = std::panic::take_hook();
    std::panic::set_hook(Box::new(move |info| {
        report(info);
        std::process::exit(FAILURE);
    }));

    if std::env::args_os().nth(1).is_some() {
        eprintln!("usage: leap-kernel");
        std::process::exit(FAILURE);
    }
    let threads = match std::env::var("KERNEL_THREADS") {
        Ok(v) => v.parse::<std::num::NonZeroUsize>().unwrap_or_else(|_| {
            eprintln!("KERNEL_THREADS must be a positive integer");
            std::process::exit(FAILURE)
        }),
        Err(_) => std::thread::available_parallelism().unwrap_or(std::num::NonZeroUsize::MIN),
    };
    // The export's size, when standard input is a file.
    let size = Some("/dev/stdin").and_then(|path| std::fs::metadata(path).ok().filter(|m| m.is_file()).map(|m| m.len()));
    let worker = std::thread::Builder::new()
        .name("commit".into())
        .stack_size(parse::STACK_BYTES)
        .spawn(move || {
            let input = parse::Input::new(threads);
            let (r, count) = input.read_and_check(HostRead(std::io::stdin()), size);
            let status = verified_driver::status(r.as_ref().err());
            match r {
                Ok(()) => eprintln!("checked {count} declaration groups ({threads} threads configured)"),
                Err(e) => eprintln!("{e}"),
            }
            status
        })
        .unwrap_or_else(|error| {
            eprintln!("cannot create checker thread: {error}");
            std::process::exit(FAILURE)
        });
    let status = worker.join().unwrap_or(FAILURE);
    // Once the commit thread is joined, the check's jobs have settled; the checking pool's threads are detached, not
    // joined. A host failure is not a verdict, whatever the check made of it.
    if ingest::HOST_FAILURE.load(std::sync::atomic::Ordering::SeqCst) {
        eprintln!("the host failed while checking the export, so it has no verdict");
        std::process::exit(FAILURE);
    }
    std::process::exit(status);
}
