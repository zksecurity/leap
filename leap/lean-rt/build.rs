//! Links libuv 1.48 as stock Lean links it: the static library of the pinned toolchain, copied alone into the build's
//! output directory so that the toolchain's other libraries stay off the search path.
use std::path::PathBuf;

fn main() {
    let elan = lean_version(&PathBuf::from(std::env::var("CARGO_MANIFEST_DIR").unwrap()).join("../lean-meta/lean-toolchain"));
    let home = std::env::var("HOME").unwrap();
    let lib = PathBuf::from(home).join(".elan/toolchains").join(elan).join("lib/libuv.a");
    let out = PathBuf::from(std::env::var("OUT_DIR").unwrap());
    std::fs::copy(&lib, out.join("libuv.a")).unwrap_or_else(|e| panic!("{}: {e}", lib.display()));
    println!("cargo:rustc-link-search=native={}", out.display());
    println!("cargo:rustc-link-lib=static=uv");
    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo:rerun-if-changed={}", lib.display());
}

/// The Lean version leap targets, from its one source, `leap/lean-meta/lean-toolchain` (`leanprover/lean4:vX.Y.Z`), as
/// the crate's environment: LEAN_TOOLCHAIN, LEAN_VERSION (X.Y.Z), LEAN_VERSION_MAJOR, _MINOR and _PATCH, LEAN_ELAN (elan's
/// directory of the toolchain) and LEAN_GITHASH (the toolchain's `lean --githash`). Returns LEAN_ELAN.
fn lean_version(file: &std::path::Path) -> String {
    println!("cargo:rerun-if-changed={}", file.display());
    let toolchain = std::fs::read_to_string(file).unwrap_or_else(|e| panic!("{}: {e}", file.display())).trim().to_string();
    let version = toolchain.strip_prefix("leanprover/lean4:v").unwrap_or_else(|| panic!("{}: not leanprover/lean4:vX.Y.Z", file.display())).to_string();
    let parts: Vec<&str> = version.split('.').collect();
    assert!(parts.len() == 3 && parts.iter().all(|p| p.parse::<u64>().is_ok()), "{}: not a Lean release X.Y.Z: {version}", file.display());
    let elan = format!("leanprover--lean4---v{version}");
    let lean = std::path::PathBuf::from(std::env::var("HOME").unwrap()).join(".elan/toolchains").join(&elan).join("bin/lean");
    let githash = std::process::Command::new(&lean).arg("--githash").output().unwrap_or_else(|e| panic!("{}: {e}", lean.display()));
    assert!(githash.status.success(), "{} --githash failed", lean.display());
    let githash = String::from_utf8(githash.stdout).unwrap().trim().to_string();
    println!("cargo:rerun-if-changed={}", lean.display());
    for (name, value) in [("LEAN_TOOLCHAIN", toolchain.as_str()), ("LEAN_VERSION", version.as_str()), ("LEAN_VERSION_MAJOR", parts[0]),
        ("LEAN_VERSION_MINOR", parts[1]), ("LEAN_VERSION_PATCH", parts[2]), ("LEAN_ELAN", elan.as_str()), ("LEAN_GITHASH", githash.as_str())] {
        println!("cargo:rustc-env={name}={value}");
    }
    elan
}
