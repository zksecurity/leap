//! A module's local theorem bodies. The header carries a read handle. Its
//! producer publishes a closed term once, using the same store-independent
//! representation as a module artifact. A signature lookup does no I/O.
#![forbid(unsafe_code)]
use super::{Const, Env, Expr, Name, Store};
use crate::build::const_section::{self, ConstSection, SharedStoreSink};
use std::fs::File;
use std::os::unix::fs::FileExt;
use std::sync::atomic::{AtomicU32, AtomicU64, Ordering};
use std::sync::{Arc, OnceLock};

#[derive(Debug)]
struct Storage {
    file: File,
    end: AtomicU64,
}

impl Storage {
    fn open() -> std::io::Result<Self> {
        let dir = crate::elab::lean_meta::cache_dir();
        std::fs::create_dir_all(&dir)?;
        let file = crate::meta::discr::unlinked_temp(&dir, "proofs")?;
        Ok(Self { file, end: AtomicU64::new(0) })
    }

    fn write(&self, bytes: &[u8]) -> Result<Range, String> {
        let len = bytes.len();
        let offset = self.end.fetch_update(Ordering::Relaxed, Ordering::Relaxed, |n| n.checked_add(len as u64))
            .map_err(|_| "the proof file is full")?;
        self.file.write_all_at(bytes, offset).map_err(|e| format!("writing theorem body: {e}"))?;
        Ok(Range { offset, len })
    }
}

/// One unlinked file shared by the module's proof producers and readers.
/// Each write gets disjoint space; readers see a range only after its write.
#[derive(Default)]
pub(crate) struct ProofArchive {
    storage: OnceLock<Result<Arc<Storage>, String>>,
    next: AtomicU32,
}

impl ProofArchive {
    pub(crate) fn reserve(&self) -> Result<(ProofPublisher, ProofValue), String> {
        let storage = self.storage.get_or_init(|| Storage::open().map(Arc::new)
            .map_err(|e| format!("opening the proof file: {e}"))).clone()?;
        let id = self.next.fetch_add(1, Ordering::Relaxed);
        let slot = Arc::new(Slot { storage, id, result: OnceLock::new() });
        Ok((ProofPublisher(Arc::clone(&slot)), ProofValue(slot)))
    }

    pub(crate) fn ready(&self, st: &Store, env: &Env, c: &Const) -> Result<ProofValue, String> {
        let (writer, value) = self.reserve()?;
        writer.publish(st, env, c)?;
        Ok(value)
    }
}

#[derive(Clone, Copy, Debug)]
struct Range {
    offset: u64,
    len: usize,
}

#[derive(Debug)]
struct Slot {
    storage: Arc<Storage>,
    id: u32,
    result: OnceLock<Result<Range, String>>,
}

/// The job owns the only publisher, even while queued. An exit at any
/// point (including startup failure) releases every dependent reader.
pub(crate) struct ProofPublisher(Arc<Slot>);

impl ProofPublisher {
    pub(crate) fn publish(self, st: &Store, env: &Env, c: &Const) -> Result<(), String> {
        let bytes = const_section::write(st, &[c], env);
        let range = self.0.storage.write(&bytes);
        let status = range.clone().map(|_| ());
        self.0.result.set(range).expect("a single theorem producer");
        status
    }
}

impl Drop for ProofPublisher {
    fn drop(&mut self) {
        if self.0.result.get().is_none() {
            let _ = self.0.result.set(Err("theorem producer exited before publication".into()));
        }
    }
}

/// A reader can be copied into a later command's view without exposing
/// later declarations. Expression IDs and decode memos stay in their store.
#[derive(Clone, Debug)]
pub(crate) struct ProofValue(Arc<Slot>);

impl ProofValue {
    pub(crate) fn id(&self) -> u32 { self.0.id }

    fn read<T>(&self, f: impl FnOnce(ConstSection<'_>, u32) -> T) -> Result<T, String> {
        let range = self.0.result.wait().as_ref().map_err(Clone::clone)?;
        let mut bytes = vec![0; range.len];
        self.0.storage.file.read_exact_at(&mut bytes, range.offset)
            .map_err(|e| format!("reading theorem body: {e}"))?;
        let section = ConstSection::parse(&bytes)?;
        let root = section.theorem_root(0)?;
        Ok(f(section, root))
    }

    pub(crate) fn decode(&self, st: &Store) -> Result<Expr, String> {
        self.read(|section, root| section.decode_expr(root, &mut SharedStoreSink { st }, &mut Default::default()))
    }

    pub(crate) fn used_constants(&self, st: &Store) -> Result<Vec<Name>, String> {
        self.read(|section, root| section.used_constants(root, &mut SharedStoreSink { st }, &mut Default::default()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::env::{Block, Kind};

    #[test]
    fn dropping_the_only_producer_unblocks_the_reader() {
        let archive = ProofArchive::default();
        let (writer, value) = archive.reserve().unwrap();
        let reader = std::thread::spawn(move || value.decode(&Store::empty()));
        drop(writer);
        assert!(reader.join().unwrap().unwrap_err().contains("exited before publication"));
    }

    #[test]
    fn theorem_readers_use_their_own_store() {
        let archive = ProofArchive::default();
        let jobs: Vec<_> = (0..8).map(|_| archive.reserve().unwrap()).collect();
        let (writers, readers): (Vec<_>, Vec<_>) = jobs.into_iter().unzip();
        drop(archive);
        std::thread::scope(|s| {
            for (i, writer) in writers.into_iter().enumerate() {
                s.spawn(move || {
                    let mut st = Store::empty();
                    let name = st.names.of("result");
                    let n = st.names.of(&format!("dependency{i}"));
                    let v = st.cnst(n, &[]);
                    let c = Const { name, lparams: Vec::new(), ty: st.prop(),
                        kind: Kind::Thm { value: v.into(), all: Block::Alone }, unsafe_: false };
                    writer.publish(&st, &Env::new(Vec::new()), &c).unwrap();
                });
            }
            for start in 0..3 {
                let readers = &readers;
                s.spawn(move || {
                    let mut st = Store::empty();
                    for i in 0..start { st.names.of(&format!("padding{i}")); }
                    for (i, reader) in readers.iter().enumerate().rev() {
                        let n = st.names.of(&format!("dependency{i}"));
                        assert_eq!(reader.used_constants(&st).unwrap(), [n]);
                        let term = reader.decode(&st).unwrap();
                        let expected = st.cnst(n, &[]);
                        assert_eq!(term, st.persist(expected).unwrap());
                    }
                });
            }
        });
    }
}
