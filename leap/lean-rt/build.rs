//! Links libuv 1.48 as stock Lean links it: the static library of the pinned toolchain, copied alone into the build's
//! output directory so that the toolchain's other libraries stay off the search path.
use std::path::PathBuf;

fn main() {
    let elan = lean_version(std::path::Path::new("../lean-meta/lean-toolchain"));
    let home = std::env::var("HOME").unwrap();
    let tc = PathBuf::from(home).join(".elan/toolchains").join(elan);
    let out = PathBuf::from(std::env::var("OUT_DIR").unwrap());

    let uv = tc.join("lib/libuv.a");
    std::fs::copy(&uv, out.join("libuv.a")).unwrap_or_else(|e| panic!("{}: {e}", uv.display()));

    // Link stock Lean's CaDiCaL C++ binding (`cadical.cpp.o` from `libleanrt.a`) and `libcadical.a`
    // against leap's C ABI (`capi.rs`), keeping `cadical.cpp.o` whole so `dlsym` resolves every `lean_cadical_*`.
    let leanrt = tc.join("lib/lean/libleanrt.a");
    let cadical_o = out.join("cadical.cpp.o");
    let st = std::process::Command::new("ar").args(["x", leanrt.to_str().unwrap(), "cadical.cpp.o"]).current_dir(&out).status()
        .unwrap_or_else(|e| panic!("ar x cadical.cpp.o: {e}"));
    assert!(st.success() && cadical_o.is_file(), "extracting cadical.cpp.o from {}", leanrt.display());
    let glue_a = out.join("libcadical_glue.a");
    let _ = std::fs::remove_file(&glue_a);
    let st = std::process::Command::new("ar").args(["rcs", glue_a.to_str().unwrap(), "cadical.cpp.o"]).current_dir(&out).status()
        .unwrap_or_else(|e| panic!("ar rcs libcadical_glue.a: {e}"));
    assert!(st.success(), "archiving libcadical_glue.a");

    for (src_rel, dst_name) in [
        ("lib/lean/libcadical.a", "libcadical.a"),
        ("lib/libc++.a", "libc++.a"),
        ("lib/libc++abi.a", "libc++abi.a"),
    ] {
        let src = tc.join(src_rel);
        std::fs::copy(&src, out.join(dst_name)).unwrap_or_else(|e| panic!("{}: {e}", src.display()));
        println!("cargo:rerun-if-changed={}", src.display());
    }

    println!("cargo:rustc-link-search=native={}", out.display());
    // rust-lld, which links on x86-64, takes a symbol from an archive wherever the archive is. GNU ld, which links on
    // aarch64, only from one after its use: there libuv, which leap-sys uses too, whose archive comes after lean-rt's, is
    // linked whole, and the archives CaDiCaL's glue uses stay out of lean-rt's own, which comes before the glue, and
    // follow the glue in this order.
    let gnu_ld = std::env::var("CARGO_CFG_TARGET_ARCH").unwrap() == "aarch64";
    println!("cargo:rustc-link-lib=static{}=uv", if gnu_ld { ":+whole-archive" } else { "" });
    println!("cargo:rustc-link-lib=static:+whole-archive=cadical_glue");
    let unbundled = if gnu_ld { ":-bundle" } else { "" };
    println!("cargo:rustc-link-lib=static{unbundled}=cadical");
    println!("cargo:rustc-link-lib=static{unbundled}=c++");
    println!("cargo:rustc-link-lib=static{unbundled}=c++abi");
    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo:rerun-if-changed={}", uv.display());
    println!("cargo:rerun-if-changed={}", leanrt.display());
    prepared_src_hash();
}

/// Compile-time BLAKE3 digest of the interpreter preparation sources so [`prepared::open_prepared`]
/// does not embed or re-hash ~1.5 MiB of Rust source strings on every process start.
fn prepared_src_hash() {
    let mut h = blake3::Hasher::new();
    for file in ["src/prog.rs", "src/inline.rs", "src/ir.rs", "src/interp.rs", "src/prepared.rs", "src/view.rs", "src/views.rs"] {
        println!("cargo:rerun-if-changed={file}");
        let bytes = std::fs::read(file).unwrap_or_else(|e| panic!("{file}: {e}"));
        h.update(&bytes);
    }
    println!("cargo:rustc-env=LEAP_PREPARED_SRC_HASH={}", h.finalize().to_hex());
}

/// The Lean version leap targets, from its one source, `leap/lean-meta/lean-toolchain` (`leanprover/lean4:vX.Y.Z`), as
/// the crate's environment: LEAN_TOOLCHAIN, LEAN_VERSION (X.Y.Z), LEAN_VERSION_MAJOR, _MINOR and _PATCH, LEAN_ELAN (elan's
/// directory of the toolchain) and LEAN_GITHASH (the toolchain's `lean --githash`), plus the patch table generated from
/// `leap/lean-meta/lean-patches.tsv` into `$OUT_DIR/lean_patches.rs`. Returns LEAN_ELAN.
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
    lean_patches(file.parent().unwrap().join("lean-patches.tsv").as_path(), &version, parts[0], parts[1], &githash);
    elan
}

fn lean_patches(file: &std::path::Path, base_version: &str, major: &str, minor: &str, base_githash: &str) {
    println!("cargo:rerun-if-changed={}", file.display());
    let text = std::fs::read_to_string(file).unwrap_or_else(|e| panic!("{}: {e}", file.display()));
    let mut rows: Vec<(String, u64, String, u64)> = Vec::new();
    for (idx, raw) in text.lines().enumerate() {
        let line = raw.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let cols: Vec<&str> = line.split('\t').collect();
        assert_eq!(cols.len(), 3, "{}:{}: expected 3 tab-separated columns (version, githash, openssl_version)", file.display(), idx + 1);
        let (ver, gh, ssl) = (cols[0], cols[1], cols[2]);
        assert!(ver.len() < 33, "{}:{}: Lean version too long for .olean header: {ver}", file.display(), idx + 1);
        let vparts: Vec<&str> = ver.split('.').collect();
        assert!(vparts.len() == 3 && vparts[0] == major && vparts[1] == minor,
            "{}:{}: patch version {ver} is not on line {major}.{minor}", file.display(), idx + 1);
        let patch: u64 = vparts[2].parse().unwrap_or_else(|e| panic!("{}:{}: invalid patch number in {ver}: {e}", file.display(), idx + 1));
        assert!(gh.len() == 40 && gh.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')),
            "{}:{}: invalid 40-char hex githash {gh}", file.display(), idx + 1);
        let ssl_hex = ssl.strip_prefix("0x").unwrap_or_else(|| panic!("{}:{}: openssl_version must start with 0x: {ssl}", file.display(), idx + 1));
        let openssl = u64::from_str_radix(ssl_hex, 16)
            .unwrap_or_else(|e| panic!("{}:{}: invalid openssl_version {ssl}: {e}", file.display(), idx + 1));
        if let Some((prev_ver, prev_patch, _, _)) = rows.last() {
            assert!(patch > *prev_patch, "{}:{}: patch {ver} must be strictly newer than {prev_ver}", file.display(), idx + 1);
        }
        rows.push((ver.to_owned(), patch, gh.to_owned(), openssl));
    }
    assert!(!rows.is_empty(), "{}: no patch rows listed", file.display());
    assert_eq!(rows[0].0, base_version, "{}: first row ({}) must match lean-toolchain ({base_version})", file.display(), rows[0].0);
    assert_eq!(rows[0].2, base_githash, "{}: base row githash ({}) does not match installed lean --githash ({base_githash})", file.display(), rows[0].2);

    let mut code = String::from("pub const PATCHES: &[LeanPatch] = &[\n");
    for (ver, patch, gh, openssl) in &rows {
        code.push_str(&format!(
            "    LeanPatch {{ version: {ver:?}, patch: {patch}, githash: {gh:?}, openssl_version: {openssl:#x} }},\n"
        ));
    }
    code.push_str("];\n");
    let out = PathBuf::from(std::env::var("OUT_DIR").unwrap()).join("lean_patches.rs");
    std::fs::write(&out, code).unwrap_or_else(|e| panic!("{}: {e}", out.display()));
}
