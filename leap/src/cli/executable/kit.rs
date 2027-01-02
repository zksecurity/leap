//! A release pins its optional compiler download by digest. Install under that
//! digest, so a failed update cannot disturb a running compiler or linker.
#![forbid(unsafe_code)]
use crate::artifact::{Hash, hex};
use crate::cli::{TOOLCHAIN, TempPath, distribution_root, fail, lock_file, release_tag};
use sha2::{Digest, Sha256};
use std::path::{Path, PathBuf};

fn read(path: &Path) -> Result<serde_json::Value, String> {
    let bytes = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    serde_json::from_slice(&bytes).map_err(|e| format!("{}: {e}", path.display()))
}

pub(super) struct Obtained {
    pub dir: PathBuf,
    pub abi_sha256: String,
    pub abi_bytes: Vec<u8>,
    pub loaders_sha256: String,
    pub loaders_bytes: Vec<u8>,
}

fn release_platform() -> String {
    #[cfg(target_os = "macos")]
    {
        format!("darwin-{}", std::env::consts::ARCH)
    }
    #[cfg(not(target_os = "macos"))]
    {
        format!("linux-{}", std::env::consts::ARCH)
    }
}

pub(super) fn obtain(base: &Hash, offline: bool) -> Result<Obtained, String> {
    let missing = "no native ABI record for this build";
    let root = distribution_root().ok_or(missing)?;
    let meta = read(&root.join("metadata.json"))?;
    let patch = lean_rt::patches::active().version;
    let entry = &meta["executableKits"][patch];
    let sum = entry["sha256"].as_str().ok_or(missing)?;
    let abi = entry["abi"].as_str().ok_or(missing)?;
    let loaders = entry["loaders"].as_str().ok_or(missing)?;
    let platform = release_platform();
    if sum.len() != 64
        || !sum.bytes().all(|b| b.is_ascii_hexdigit())
        || meta["toolchain"] != TOOLCHAIN
        || meta["platform"] != platform
        || !meta["revision"]
            .as_str()
            .is_some_and(|s| s.starts_with(super::super::LEAP_COMMIT))
        || meta["buildId"] != env!("LEAP_BUILD_ID")
        || meta["baseKey"] != hex(base)
    {
        return Err(missing.into());
    }
    let kits = crate::elab::lean_meta::TrustedCacheDirs::for_subdir("executable-kits", Vec::new());
    let kit = if let Some(dir) = kits.write_dir {
        let kit = dir.join(sum);
        let _lock = lock_file(&dir.join("lock"), true).unwrap_or_else(|e| fail(&format!("{}: {e}", dir.display())));
        if !kit.is_dir() {
            if offline {
                return Err("the native kit is not installed. Run leap build online to fetch it".into());
            }
            let tag = release_tag(&root).ok_or(missing)?;
            let name = format!("leap-kit-{tag}-{patch}-{platform}.tar.zst");
            let url = format!("https://github.com/zksecurity/leap/releases/download/{tag}/{name}");
            install(&dir, &kit, &url, sum).unwrap_or_else(|e| fail(&format!("installing {name}: {e}")));
        }
        kit
    } else if let Some(found) = kits.read_dirs.iter().map(|d| d.join(sum)).find(|k| k.is_dir()) {
        found
    } else {
        return Err("the native kit is not installed in the home cache. Run leap build with a writable home cache to fetch it".into());
    };
    let record = read(&kit.join("identity.json"))?;
    for key in ["buildId", "baseKey", "toolchain", "platform", "revision"] {
        if record[key] != meta[key] {
            return Err(format!("native kit {key} mismatch"));
        }
    }
    if record["patch"] != patch || record["abi"] != abi || record["loaders"] != loaders {
        return Err(format!("native kit does not match Lean {patch}"));
    }
    let table = std::fs::read(kit.join("abi.tsv")).map_err(|_| missing)?;
    let digest = format!("{:x}", Sha256::digest(&table));
    if abi != digest {
        return Err("native ABI record is damaged".into());
    }
    let loaders_table = std::fs::read(kit.join("loaders.tsv")).map_err(|_| missing)?;
    let loaders_digest = format!("{:x}", Sha256::digest(&loaders_table));
    if loaders != loaders_digest {
        return Err("native runtime-loader record is damaged".into());
    }
    Ok(Obtained {
        dir: kit,
        abi_sha256: digest,
        abi_bytes: table,
        loaders_sha256: loaders_digest,
        loaders_bytes: loaders_table,
    })
}

fn install(dir: &Path, kit: &Path, url: &str, sum: &str) -> std::io::Result<()> {
    let stage = TempPath::new(dir.join(format!(".tmp-{}", leap_sys::fs::unique_name())));
    std::fs::create_dir(stage.path())?;
    let archive = stage.path().join("kit.tar.zst");
    let status = std::process::Command::new("curl")
        .args([
            "--fail",
            "--silent",
            "--show-error",
            "--location",
            "--proto",
            "=https",
            "--output",
        ])
        .arg(&archive)
        .arg(url)
        .status()?;
    if !status.success() {
        return Err(std::io::Error::other(format!("download failed ({status})")));
    }
    let mut file = std::fs::File::open(&archive)?;
    let mut hash = Sha256::new();
    std::io::copy(&mut file, &mut hash)?;
    if format!("{:x}", hash.finalize()) != sum {
        return Err(std::io::Error::other("SHA-256 mismatch"));
    }
    std::io::Seek::rewind(&mut file)?;
    tar::Archive::new(zstd::Decoder::new(file)?).unpack(stage.path())?;
    std::fs::rename(stage.path().join("kit"), kit)
}
