//! C side outputs for the union of the executable closures. One slot per
//! module in the workspace, under the workspace's executable lock. The entry
//! binds the checked artifact to its full compilation inputs and generated C.
#![forbid(unsafe_code)]
use crate::artifact::{Hash, hex};
use rustc_hash::FxHashMap;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

#[derive(serde::Serialize, serde::Deserialize)]
pub(crate) struct Slot {
    pub dir: PathBuf,
    pub inputs: Hash,
    pub reusable: Option<Hash>,
}

#[derive(serde::Serialize, serde::Deserialize)]
struct Record {
    inputs: Hash,
    artifact: Hash,
    references: Vec<String>,
    digest: Hash,
}

impl Slot {
    pub fn path(&self) -> PathBuf {
        self.dir.join("module.c")
    }

    pub fn read(&self) -> Option<(Hash, Vec<String>)> {
        let rec: Record = serde_json::from_slice(&std::fs::read(self.dir.join("record.json")).ok()?).ok()?;
        if rec.inputs != self.inputs {
            return None;
        }
        let source = std::fs::read(self.path()).ok()?;
        let digest = Self::digest(&source, &rec.references, &rec.artifact, &rec.inputs);
        (digest == rec.digest).then_some((rec.artifact, rec.references))
    }

    fn digest(source: &[u8], refs: &[String], artifact: &Hash, inputs: &Hash) -> Hash {
        let mut h = blake3::Hasher::new();
        h.update(inputs)
            .update(artifact)
            .update(blake3::hash(source).as_bytes());
        for symbol in refs {
            h.update(&(symbol.len() as u64).to_le_bytes()).update(symbol.as_bytes());
        }
        h.finalize().into()
    }

    pub fn new(base: &Path, name: &str, inputs: Hash) -> Self {
        let dir = base.join(hex(blake3::hash(name.as_bytes()).as_bytes()));
        let mut slot = Self {
            dir,
            inputs,
            reusable: None,
        };
        slot.reusable = slot.read().map(|(hash, _)| hash);
        slot
    }

    pub fn save(&self, artifact: Hash, output: crate::elab::lean_meta::emit_c::Emitted) -> Result<(), String> {
        let source = output.source.as_bytes();
        let digest = Self::digest(source, &output.references, &artifact, &self.inputs);
        let rec = Record {
            artifact,
            inputs: self.inputs,
            references: output.references,
            digest,
        };
        crate::cli::write_atomic(&self.path(), source)
            .and_then(|_| crate::cli::write_atomic(&self.dir.join("record.json"), &serde_json::to_vec(&rec)?))
            .map_err(|e| format!("writing {}: {e}", self.path().display()))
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
