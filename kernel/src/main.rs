include!("modules.rs");
#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

fn main() {
    // The Arena reserves 0, 1 and 2 for checker verdicts. A worker panic
    // must reach the process boundary even when the library catches it.
    let failure = 3;
    let report = std::panic::take_hook();
    std::panic::set_hook(Box::new(move |info| {
        report(info);
        std::process::exit(failure);
    }));

    if std::env::args_os().nth(1).is_some() {
        eprintln!("usage: leap-kernel");
        std::process::exit(failure);
    }
    let threads = match std::env::var("KERNEL_THREADS") {
        Ok(v) => v.parse::<std::num::NonZeroUsize>().unwrap_or_else(|_| {
            eprintln!("KERNEL_THREADS must be a positive integer");
            std::process::exit(failure)
        }),
        Err(_) => std::thread::available_parallelism().unwrap_or(std::num::NonZeroUsize::MIN),
    };
    let worker = std::thread::Builder::new()
        .name("commit".into())
        .stack_size(parse::STACK_BYTES)
        .spawn(move || {
            // The standalone export reader runs with vlean OFF and refuses VLean.sound.
            let input = parse::Input::new(threads, false);
            // The export's size, when standard input is a file.
            let size = std::fs::metadata("/dev/stdin")
                .ok()
                .filter(|m| m.is_file())
                .map(|m| m.len());
            let (r, count) = input.read_and_check(std::io::stdin(), size);
            let status = verified_driver::status(r.as_ref().err());
            match r {
                Ok(()) => {
                    eprintln!(
                        "checked {} declaration groups ({} threads configured)",
                        count, threads
                    );
                }
                Err(e) => {
                    // Decode the leading component of a standalone export name.
                    // A numeric root this large cannot be an expression handle.
                    let message = e.to_string();
                    let marker = "#18446744073709551615";
                    let mut output = String::new();
                    let mut rest = message.as_str();
                    let mut quoted = false;
                    let mut literal = false;
                    let mut escaped = false;
                    let mut boundary = true;
                    while let Some(c) = rest.chars().next() {
                        if !quoted && !literal && boundary
                            && let Some(after) = rest.strip_prefix(marker)
                            && !after.starts_with(|c: char| c.is_ascii_digit())
                        {
                            if after.starts_with(".#") || after.starts_with(".rec") {
                                rest = &after[1..];
                            } else {
                                output.push_str("[anonymous]");
                                rest = after;
                            }
                            boundary = false;
                            continue;
                        }
                        if literal {
                            if !escaped && c == '"' {
                                literal = false;
                            }
                            escaped = !escaped && c == '\\';
                        } else if quoted {
                            quoted = c != '»';
                        } else {
                            quoted = c == '«';
                            literal = c == '"';
                        }
                        boundary = c.is_whitespace() || matches!(c, '(' | '[' | '{' | '\'' | ':' | ',' | '=');
                        output.push(c);
                        rest = &rest[c.len_utf8()..];
                    }
                    eprintln!("{output}");
                }
            }
            status
        })
        .unwrap_or_else(|error| {
            eprintln!("cannot create checker thread: {error}");
            std::process::exit(failure)
        });
    std::process::exit(worker.join().unwrap_or(failure));
}
