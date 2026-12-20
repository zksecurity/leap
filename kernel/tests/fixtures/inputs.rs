// The generated fixture directory and its inputs, for test binaries that need nothing else from `fixtures`.
use std::{path::PathBuf, process::Command, sync::LazyLock};

pub(crate) static ROOT: LazyLock<PathBuf> = LazyLock::new(|| {
    let output = Command::new("python3")
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .args(["-B", "tests/fixtures/generate.py"])
        .output()
        .expect("run kernel fixture generator");
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    PathBuf::from(String::from_utf8(output.stdout).unwrap().trim())
});

macro_rules! text {
    ($name:literal) => {{
        static DATA: std::sync::OnceLock<String> = std::sync::OnceLock::new();
        DATA.get_or_init(|| {
            let path = $crate::fixtures::ROOT.join(concat!($name, ".ndjson"));
            std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
        }).as_str()
    }};
}
pub(crate) use text;
