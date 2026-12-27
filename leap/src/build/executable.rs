//! C side outputs for the union of the executable closures. One slot per
//! module in the workspace, under the workspace's executable lock. The entry
//! binds the checked artifact to its full compilation inputs and generated C.
#![forbid(unsafe_code)]
use crate::artifact::{Hash, hex};
use rustc_hash::FxHashMap;
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub(crate) struct FileStamp {
    pub len: u64,
    pub mtime_sec: i64,
    pub mtime_nsec: i64,
    pub ino: u64,
}

pub(crate) fn file_stamp(path: &Path) -> Option<FileStamp> {
    let meta = std::fs::symlink_metadata(path).ok()?;
    if !meta.is_file() {
        return None;
    }
    Some(FileStamp {
        len: meta.len(),
        mtime_sec: meta.mtime(),
        mtime_nsec: meta.mtime_nsec(),
        ino: meta.ino(),
    })
}

#[derive(serde::Serialize, serde::Deserialize)]
pub(crate) struct Slot {
    pub dir: PathBuf,
    pub inputs: Hash,
    pub reusable: Option<Hash>,
    /// Verified record read during `Slot::new`, reused when no build ran so a no-op
    /// does not read and hash `module.c` twice.
    #[serde(skip)]
    pub initial: Option<Record>,
}

#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub(crate) struct Record {
    inputs: Hash,
    pub artifact: Hash,
    // None records an outstanding leanir compilation. There is no C file
    // in this case, but the checked artifact is still reusable.
    pub references: Option<Vec<String>>,
    /// Content hash of `module.c` (blake3 of empty slice when `references.is_none()`).
    pub source_hash: Hash,
    /// Local metadata stamp of `module.c` at `save` time (outside `digest`), so no-op builds
    /// verify unchanged C outputs via `lstat` and trust `source_hash` without re-reading `module.c`.
    pub c_stamp: Option<FileStamp>,
    digest: Hash,
}

impl Slot {
    pub fn path(&self) -> PathBuf {
        self.dir.join("module.c")
    }

    pub fn read(&self) -> Option<Record> {
        let mut rec: Record = serde_json::from_slice(&std::fs::read(self.dir.join("record.json")).ok()?).ok()?;
        if rec.inputs != self.inputs {
            return None;
        }
        let source_hash: Hash = match rec.references {
            Some(_) => {
                if rec.c_stamp.is_some() && file_stamp(&self.path()) == rec.c_stamp {
                    rec.source_hash
                } else {
                    blake3::hash(&std::fs::read(self.path()).ok()?).into()
                }
            }
            None => blake3::hash(&[]).into(),
        };
        let digest = Self::digest_hash(&source_hash, rec.references.as_deref(), &rec.artifact, &rec.inputs);
        if digest != rec.digest {
            return None;
        }
        rec.source_hash = source_hash;
        Some(rec)
    }

    fn digest_hash(source_hash: &Hash, refs: Option<&[String]>, artifact: &Hash, inputs: &Hash) -> Hash {
        let mut h = blake3::Hasher::new();
        h.update(&[u8::from(refs.is_some())])
            .update(inputs)
            .update(artifact)
            .update(source_hash);
        for symbol in refs.unwrap_or_default() {
            h.update(&(symbol.len() as u64).to_le_bytes()).update(symbol.as_bytes());
        }
        h.finalize().into()
    }

    #[cfg(test)]
    fn digest(source: &[u8], refs: Option<&[String]>, artifact: &Hash, inputs: &Hash) -> Hash {
        Self::digest_hash(&blake3::hash(source).into(), refs, artifact, inputs)
    }

    pub fn new(base: &Path, name: &str, inputs: Hash) -> Self {
        let dir = base.join(hex(blake3::hash(name.as_bytes()).as_bytes()));
        let mut slot = Self {
            dir,
            inputs,
            reusable: None,
            initial: None,
        };
        if let Some(rec) = slot.read() {
            slot.reusable = Some(rec.artifact);
            slot.initial = Some(rec);
        }
        slot
    }

    pub fn save(&self, artifact: Hash, output: Option<crate::elab::lean_meta::emit_c::Emitted>) -> Result<(), String> {
        let path = self.path();
        let write = |err| format!("writing {}: {err}", path.display());
        let (source, references, c_stamp) = if let Some(output) = output {
            crate::cli::write_atomic(&path, output.source.as_bytes()).map_err(write)?;
            (output.source, Some(output.references), file_stamp(&path))
        } else {
            if let Err(e) = std::fs::remove_file(&path)
                && e.kind() != std::io::ErrorKind::NotFound
            {
                return Err(write(e));
            }
            (String::new(), None, None)
        };
        let source_hash: Hash = blake3::hash(source.as_bytes()).into();
        let rec = Record {
            artifact,
            inputs: self.inputs,
            source_hash,
            c_stamp,
            digest: Self::digest_hash(&source_hash, references.as_deref(), &artifact, &self.inputs),
            references,
        };
        let bytes = serde_json::to_vec(&rec).map_err(|e| write(e.into()))?;
        crate::cli::write_atomic(&self.dir.join("record.json"), &bytes).map_err(write)
    }
}

pub(crate) type Slots = FxHashMap<String, Slot>;
static OUTPUTS: OnceLock<Slots> = OnceLock::new();
pub(crate) const REQUEST: &str = "LEAP_EXECUTABLE_SOURCES";

/// Install the request once in the build worker, before it forks any lanes.
pub(super) fn configure(layout: &mut super::layout::Layout) {
    let Some(path) = std::env::var_os(REQUEST) else { return };
    let slots: Slots =
        serde_json::from_slice(&std::fs::read(path).expect("executable C request")).expect("executable C slots");
    for (name, olean) in layout.names.iter().zip(&mut layout.oleans) {
        if slots.contains_key(name) {
            *olean = None;
        }
    }
    assert!(OUTPUTS.set(slots).is_ok());
}

pub(super) fn slot(name: &str) -> Option<&'static Slot> {
    OUTPUTS.get()?.get(name)
}

pub(super) fn accepts(name: &str, artifact: &Hash) -> bool {
    slot(name).is_none_or(|slot| slot.reusable.as_ref() == Some(artifact))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn postponed_is_distinct_from_c_with_no_references() {
        let artifact = [1; 32];
        let inputs = [2; 32];
        assert_ne!(
            Slot::digest(&[], None, &artifact, &inputs),
            Slot::digest(&[], Some(&[]), &artifact, &inputs),
        );
    }

    #[test]
    fn slot_stamp_hits_and_detects_modified_c() {
        let root = std::env::temp_dir().join(format!("leap-slot-stamp-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let artifact = [3; 32];
        let inputs = [4; 32];
        let slot = Slot::new(&root, "Mod", inputs);
        slot.save(
            artifact,
            Some(crate::elab::lean_meta::emit_c::Emitted {
                source: "int main(void) { return 0; }\n".into(),
                references: vec!["l_foo".into()],
            }),
        )
        .unwrap();
        let rec = slot.read().expect("stamp hit");
        assert_eq!(rec.artifact, artifact);
        assert!(rec.c_stamp.is_some());
        // Modifying module.c changes its stamp and fails digest validation. The file system's clock can stand still between
        // two writes, so the time is set.
        std::fs::write(slot.path(), "int main(void) { return 1; }\n").unwrap();
        let later = std::time::SystemTime::now() + std::time::Duration::from_secs(10);
        std::fs::File::options().append(true).open(slot.path()).unwrap().set_modified(later).unwrap();
        assert!(slot.read().is_none());
        let _ = std::fs::remove_dir_all(&root);
    }
}
