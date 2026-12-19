//! A module's immutable declarations. Workers index each command's names,
//! sharing its file-backed records until a lookup needs a particular type
//! or definition. A theorem's body has its own producer and read handle.
#![forbid(unsafe_code)]
use super::{Const, Env, Expr, Name, Store};
use crate::elab::{ProofEquations, lean_meta::{Documentation, ProofUpdates}};
use crate::kernel::worker::CheckLimit;
use crate::modules::Exported;
use crate::build::const_section::{self, ConstSection, SharedStoreSink};
use std::fs::File;
use std::os::unix::fs::FileExt;
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, Ordering};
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

    fn write(&self, bytes: &[u8], alignment: u64) -> Result<Range, String> {
        let len = bytes.len();
        let end = self.end.try_update(Ordering::Relaxed, Ordering::Relaxed, |n| {
            n.checked_next_multiple_of(alignment)?.checked_add(len as u64)
        }).map_err(|_| "the proof file is full")?;
        let offset = end.next_multiple_of(alignment);
        self.file.write_all_at(bytes, offset).map_err(|e| format!("writing a proof archive record: {e}"))?;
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
    fn storage(&self) -> Result<Arc<Storage>, String> {
        self.storage.get_or_init(|| Storage::open().map(Arc::new)
            .map_err(|e| format!("opening the proof file: {e}"))).clone()
    }

    pub(crate) fn reserve(&self) -> Result<(ProofPublisher, ProofValue), String> {
        let storage = self.storage()?;
        let id = self.next.fetch_add(1, Ordering::Relaxed);
        let slot = Arc::new(Slot { storage, id, result: OnceLock::new(), rendezvous: AtomicBool::new(false) });
        Ok((ProofPublisher(Arc::clone(&slot)), ProofValue(slot)))
    }

    pub(crate) fn capture_declarations(&self, st: &Store, env: &Env, cs: &[&Const])
        -> Result<Option<PublishedDeclarations>, String>
    {
        if cs.is_empty() { return Ok(None); }
        let mut proofs = Vec::with_capacity(cs.len());
        for &c in cs {
            let proof = match &c.kind {
                super::Kind::Thm { value, .. } => Some(match value.local_proof() {
                    Some(value) => value.clone(),
                    None => {
                        // An inline proof can precede pool activation.
                        let (writer, value) = self.reserve()?;
                        if env.index_of(c.name).is_some_and(|i| env.is_commit_abandoned(i)) {
                            writer.abandon(st, env, c)?;
                        } else {
                            writer.publish(st, env, c)?;
                        }
                        value
                    }
                }),
                _ => None,
            };
            proofs.push(proof);
        }
        let bytes = const_section::write_headers(st, cs);
        let layout = const_section::ConstSectionLayout::parse(&bytes)?;
        let storage = self.storage()?;
        // A mapping starts on its own page, even if an earlier writer is
        // still filling a range. No byte it covers can ever change.
        let Range { offset, len } = storage.write(&bytes, crate::artifact::PAGE as u64)?;
        let (mmap, prefix) = crate::artifact::map_immutable_range(&storage.file, offset as usize, len)
            .map_err(|e| format!("mapping a command's declarations: {e}"))?;
        let bytes = super::MappedSlice::Mmap { mmap, prefix, len };
        Ok(Some(PublishedDeclarations(Arc::new(HeaderBlock { bytes, layout, proofs: proofs.into() }))))
    }
}

struct HeaderBlock {
    bytes: super::MappedSlice,
    layout: const_section::ConstSectionLayout,
    proofs: Box<[Option<ProofValue>]>,
}

impl HeaderBlock {
    fn section(&self) -> ConstSection<'_> {
        ConstSection::from_layout(self.bytes.data(), self.layout)
    }
}

/// A step's readers share the block even after the step log is pruned.
/// Only declared names and their arities are needed to extend the index.
pub(crate) struct PublishedDeclarations(Arc<HeaderBlock>);

impl PublishedDeclarations {
    pub(crate) fn install(&self, m: &mut crate::meta::Meta, exports: &[(Exported, CheckLimit)]) {
        let section = self.0.section();
        assert_eq!(section.const_count(), exports.len());
        let mut memo = Default::default();
        for (row, &(export, limit)) in exports.iter().enumerate() {
            let (id, lparams) = section.const_name_and_lparams(row);
            let name = section.decode_name(id, &mut SharedStoreSink { st: &m.st }, &mut memo);
            let header = Header { block: Arc::clone(&self.0), row };
            m.add_proof_header(name, lparams, header, export, limit);
        }
    }
}

#[derive(Clone)]
pub(crate) struct Header {
    block: Arc<HeaderBlock>,
    row: usize,
}

impl Header {
    pub(super) fn proof(&self) -> Option<&ProofValue> {
        self.block.proofs[self.row].as_ref()
    }

    pub(crate) fn decode(&self, st: &Store) -> Const {
        self.block.section().decode_header(self.row, self.proof(), st)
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
    result: OnceLock<Result<Publication, String>>,
    /// The producer and every observer exchange this flag. The second side
    /// either sends a wakeup or acquires the already published result.
    rendezvous: AtomicBool,
}

/// A dropped Lean promise has fallback information for elaboration, but
/// no declaration in the checked environment. An infrastructure failure
/// instead resolves the slot to an error, never a Lean fallback.
#[derive(Debug)]
enum Publication {
    Committed {
        body: Range,
        children: Option<Children>,
        records: Option<Range>,
        extensions: ProofExtensions,
    },
    Abandoned { fallback: Range },
}

/// Extension entries whose payloads are not stored in the record stream.
#[derive(Debug, Default)]
pub(crate) struct ProofExtensions {
    pub docs: Option<Arc<Documentation>>,
    pub updates: Option<Arc<ProofUpdates>>,
    pub equations: Option<Arc<ProofEquations>>,
}

pub(super) enum CheckedProof {
    Committed(Option<CheckedChildren>),
    Abandoned,
}

/// A checked prefix includes declarations produced inside a proof. Their
/// indices are relative to the producing task, independent of the order
/// in which the parent installs those declarations.
#[derive(Debug)]
struct Children {
    range: Range,
    before: usize,
    entries: Box<[ChildEntry]>,
}

#[derive(Debug)]
struct ChildEntry {
    name_hash: u64,
    export: Exported,
    limit: CheckLimit,
    checked_row: usize,
    /// Equal only within one publication. A direct proof declaration has
    /// no realization and reads the enclosing proof's extensions.
    realization: Option<u32>,
}

/// The elaboration view can differ from the axiom submitted after a
/// refusal. Both readers use the same row unless that happened.
#[derive(Clone, Copy)]
pub(crate) struct Child<'a> {
    pub(crate) constant: &'a Const,
    pub(crate) export: Exported,
    pub(crate) replacement: Option<&'a Const>,
    pub(crate) limit: CheckLimit,
    pub(crate) realization: Option<u32>,
}

#[derive(Clone)]
pub(crate) struct CheckedChildren {
    pub(crate) declarations: Box<[Const]>,
    pub(crate) before: usize,
}

pub(crate) struct ChildRows<'a> {
    proof: &'a ProofValue,
    children: &'a Children,
}

impl ChildRows<'_> {
    pub(crate) fn len(&self) -> usize { self.children.entries.len() }

    pub(crate) fn matching(&self, hash: u64, realized: bool) -> impl Iterator<Item = usize> {
        self.children.entries.iter().enumerate().rev().filter_map(move |(i, entry)| {
            (entry.name_hash == hash && (!realized || entry.realization.is_some())).then_some(i)
        })
    }

    pub(crate) fn realization(&self, i: usize) -> Option<u32> { self.children.entries[i].realization }

    /// Materializing a branch reads the section once and shares the
    /// decoding memo across all its declarations.
    pub(crate) fn declarations<const CHECKED: bool>(&self, st: &Store) -> Result<Vec<(Const, Exported)>, String> {
        let bytes = self.proof.bytes(self.children.range)?;
        let section = ConstSection::parse(&bytes)?;
        let mut memo = Default::default();
        Ok(self.children.entries.iter().enumerate().map(|(i, entry)| {
            let at = if CHECKED { entry.checked_row } else { i };
            (section.decode_const(at, None, &mut SharedStoreSink { st }, &mut memo), entry.export)
        }).collect())
    }

    pub(crate) fn read(&self, st: &Store, i: usize) -> Result<(Const, Exported), String> {
        let bytes = self.proof.bytes(self.children.range)?;
        let section = ConstSection::parse(&bytes)?;
        let c = section.decode_const(i, None, &mut SharedStoreSink { st }, &mut Default::default());
        Ok((c, self.children.entries[i].export))
    }
}

/// The job owns the only publisher, even while queued. An exit at any
/// point (including startup failure) releases every dependent reader.
pub(crate) struct ProofPublisher(Arc<Slot>);

impl ProofPublisher {
    pub(crate) fn publish(self, st: &Store, env: &Env, c: &Const) -> Result<(), String> {
        self.publish_branch(st, env, c, &[], 0, &[], ProofExtensions::default())
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn publish_branch(
        self, st: &Store, env: &Env, c: &Const, children: &[Child<'_>], before: usize, records: &[u8],
        extensions: ProofExtensions,
    ) -> Result<(), String> {
        let publication = (|| {
            let children = if children.is_empty() {
                None
            } else {
                let mut cs: Vec<_> = children.iter().map(|d| d.constant).collect();
                let entries = children.iter().enumerate().map(|(i, d)| {
                    let checked_row = if let Some(replacement) = d.replacement {
                        cs.push(replacement);
                        cs.len() - 1
                    } else { i };
                    ChildEntry {
                        name_hash: st.names.lean_hash(d.constant.name),
                        export: d.export, limit: d.limit, checked_row, realization: d.realization,
                    }
                }).collect();
                let range = self.0.storage.write(&const_section::write(st, &cs, env), 1)?;
                Some(Children { range, before, entries })
            };
            // A branch can replay extension entries for existing declarations.
            let records = if records.is_empty() { None } else { Some(self.0.storage.write(records, 1)?) };
            let body = self.0.storage.write(&const_section::write(st, &[c], env), 1)?;
            Ok(Publication::Committed { body, children, records, extensions })
        })();
        self.complete(publication)
    }

    pub(crate) fn abandon(self, st: &Store, env: &Env, info: &Const) -> Result<(), String> {
        let bytes = const_section::write(st, &[info], env);
        let publication = self.0.storage.write(&bytes, 1).map(|fallback| Publication::Abandoned { fallback });
        self.complete(publication)
    }

    fn complete(self, publication: Result<Publication, String>) -> Result<(), String> {
        let status = publication.as_ref().map(|_| ()).map_err(Clone::clone);
        self.0.result.set(publication).expect("a single theorem producer");
        status
    }
}

impl Drop for ProofPublisher {
    fn drop(&mut self) {
        if self.0.result.get().is_none() {
            let _ = self.0.result.set(Err("theorem producer exited before publication".into()));
        }
        // Every exit, including a panic, resolves the task in each observing runtime.
        if self.0.rendezvous.swap(true, Ordering::AcqRel) {
            lean_rt::tasks::notify_shared_completion();
        }
    }
}

/// A reader can be copied into a later command's view without exposing
/// later declarations. Expression IDs and decode memos stay in their store.
#[derive(Clone, Debug)]
pub(crate) struct ProofValue(Arc<Slot>);

impl ProofValue {
    pub(crate) fn id(&self) -> u32 { self.0.id }

    fn bytes(&self, range: Range) -> Result<Vec<u8>, String> {
        let mut bytes = vec![0; range.len];
        self.0.storage.file.read_exact_at(&mut bytes, range.offset)
            .map_err(|e| format!("reading a proof archive record: {e}"))?;
        Ok(bytes)
    }

    fn publication(&self) -> Result<&Publication, String> {
        self.0.result.wait().as_ref().map_err(Clone::clone)
    }

    pub(crate) fn wait_for_publication(&self) -> Result<(), String> {
        self.publication().map(drop)
    }

    pub(crate) fn is_pending(&self) -> bool {
        self.0.result.get().is_none()
    }

    /// A completed publication can rule out a realization without a
    /// disk read. Pending proofs still require Lean's reserved-name test
    /// before the reader decides whether to wait.
    pub(crate) fn may_realize(&self, hash: u64) -> bool {
        match self.0.result.get() {
            None | Some(Err(_)) => true,
            Some(Ok(Publication::Committed { children: Some(children), .. })) =>
                children.entries.iter().any(|entry| entry.realization.is_some() && entry.name_hash == hash),
            Some(Ok(_)) => false,
        }
    }

    /// Register before polling. A reader racing publication sees the result on its first
    /// poll, even if the producer has already checked for observers.
    pub(crate) fn observe_commit(&self) -> impl Fn() -> Option<Result<bool, String>> + use<> {
        self.0.rendezvous.swap(true, Ordering::AcqRel);
        let slot = Arc::clone(&self.0);
        move || slot.result.get().map(|r| {
            r.as_ref().map(|p| matches!(p, Publication::Committed { .. })).map_err(Clone::clone)
        })
    }

    pub(crate) fn updates(&self) -> Result<Option<&ProofUpdates>, String> {
        Ok(match self.publication()? {
            Publication::Committed { extensions, .. } => extensions.updates.as_deref(),
            Publication::Abandoned { .. } => None,
        })
    }

    pub(crate) fn documentation(&self) -> Result<Option<&Arc<Documentation>>, String> {
        Ok(match self.publication()? {
            Publication::Committed { extensions, .. } => extensions.docs.as_ref(),
            Publication::Abandoned { .. } => None,
        })
    }

    pub(crate) fn equations(&self) -> Result<Option<&ProofEquations>, String> {
        Ok(match self.publication()? {
            Publication::Committed { extensions, .. } => extensions.equations.as_deref(),
            Publication::Abandoned { .. } => None,
        })
    }

    pub(super) fn abandoned(&self) -> bool {
        matches!(self.0.result.wait(), Ok(Publication::Abandoned { .. }))
    }

    pub(super) fn checked(&self, st: &Store, mut record: impl FnMut(Name, CheckLimit))
        -> Result<CheckedProof, String>
    {
        let children = match self.publication()? {
            Publication::Abandoned { .. } => return Ok(CheckedProof::Abandoned),
            Publication::Committed { children: None, .. } => return Ok(CheckedProof::Committed(None)),
            Publication::Committed { children: Some(children), .. } => children,
        };
        let bytes = self.bytes(children.range)?;
        let section = ConstSection::parse(&bytes)?;
        let mut memo = Default::default();
        let declarations = children.entries.iter().map(|entry| {
            let c = section.decode_const(entry.checked_row, None, &mut SharedStoreSink { st }, &mut memo);
            record(c.name, entry.limit);
            c
        }).collect();
        Ok(CheckedProof::Committed(Some(CheckedChildren { declarations, before: children.before })))
    }

    /// The declarations and realizations visible after `commitConst`.
    /// The hash is only a filter. Readers compare the decoded name in
    /// their own store before using a candidate.
    pub(crate) fn children(&self) -> Result<Option<ChildRows<'_>>, String> {
        let Publication::Committed { children: Some(children), .. } = self.publication()? else { return Ok(None) };
        Ok(Some(ChildRows { proof: self, children }))
    }

    pub(crate) fn records(&self, names: &mut crate::name::Names) -> Result<Vec<crate::record::Record>, String> {
        let Publication::Committed { records: Some(range), .. } = self.publication()? else { return Ok(Vec::new()) };
        crate::record_bin::decode(names, &self.bytes(*range)?)
    }

    fn read<T>(&self, f: impl FnOnce(ConstSection<'_>, u32) -> T) -> Result<T, String> {
        let range = match self.publication()? {
            Publication::Committed { body, .. } => *body,
            Publication::Abandoned { fallback } => *fallback,
        };
        let bytes = self.bytes(range)?;
        let section = ConstSection::parse(&bytes)?;
        let root = section.theorem_root(0)?;
        Ok(f(section, root))
    }

    pub(crate) fn same_producer(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }

    pub(crate) fn fold(&self, st: &Store, mut emit: impl FnMut(crate::expr::E) -> Expr) -> Result<Expr, String> {
        self.read(|section, root| {
            section.fold_expr(root, &mut SharedStoreSink { st }, &mut Default::default(), |_, e| emit(e))
        })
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
    fn uncommitted_theorem_keeps_its_signature_outside_the_kernel() {
        use crate::kernel::worker::CheckLimit;
        use crate::meta::Meta;
        let mut main = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let base = main.snapshot_for_proof_worker();
        let archive = ProofArchive::default();
        let (writer, value) = archive.reserve().unwrap();
        let name = main.st.names.of("result");
        let u = main.st.names.of("u");
        let signature = Const {
            name, lparams: vec![u], ty: main.st.prop(), unsafe_: false,
            kind: Kind::Thm { value: super::super::LazyExpr::local(value), all: Block::Alone },
        };
        let block = archive.capture_declarations(&main.st, &main.env, &[&signature]).unwrap().unwrap();
        let mut reader = base.install();
        block.install(&mut reader, &[(Exported::AsIs, CheckLimit::default())]);
        let result = reader.st.names.of("result");
        let i = reader.env.index_of(result).unwrap();
        // Access to the already committed signature must not join the publisher.
        assert_eq!(reader.env.lparam_count(result), Some(1));
        let fallback = Const {
            name, lparams: Vec::new(), ty: main.st.prop(), unsafe_: false,
            kind: Kind::Thm { value: main.st.prop().into(), all: Block::Alone },
        };
        writer.abandon(&main.st, &main.env, &fallback).unwrap();
        assert!(reader.env.is_commit_abandoned(i));
        assert!(!reader.env.prepare_proof_header(&reader.st, i, |_, _| unreachable!()).unwrap());
        assert!(reader.env.checked_children(i).is_none());
        assert!(reader.env.consts.get_if_decoded(i - reader.env.imported_len()).is_none());
        let param = reader.st.names.of("u");
        assert_eq!(reader.env.at(&reader.st, i).lparams, [param]);
    }

    #[test]
    fn records_are_published_without_auxiliary_declarations() {
        use crate::record::{Record, Tag};
        let (writer, value) = ProofArchive::default().reserve().unwrap();
        let mut st = Store::empty();
        let entry = Record::Tag(Tag::Protected, st.names.of("existing"));
        let records = crate::record_bin::encode(&st.names, [&entry]);
        let proof = Const {
            name: st.names.of("result"), lparams: Vec::new(), ty: st.prop(), unsafe_: false,
            kind: Kind::Thm { value: st.prop().into(), all: Block::Alone },
        };
        writer.publish_branch(&st, &Env::new(Vec::new()), &proof, &[], 0, &records, ProofExtensions::default()).unwrap();
        let mut reader = Store::empty();
        reader.names.of("other");
        assert!(value.children().unwrap().is_none());
        let entries = value.records(&mut reader.names).unwrap();
        assert_eq!(entries, [Record::Tag(Tag::Protected, reader.names.of("existing"))]);
    }

    #[test]
    fn only_a_published_proof_can_rule_out_a_realization() {
        let (writer, value) = ProofArchive::default().reserve().unwrap();
        let mut st = Store::empty();
        let proof = Const {
            name: st.names.of("result"), lparams: Vec::new(), ty: st.prop(), unsafe_: false,
            kind: Kind::Thm { value: st.prop().into(), all: Block::Alone },
        };
        let realized = Const { name: st.names.of("subject.eq_1"), ..proof.clone() };
        let helper = Const { name: st.names.of("result.helper"), ..proof.clone() };
        let hash = st.names.lean_hash(realized.name);
        let other = st.names.lean_hash(helper.name);
        assert!(value.may_realize(hash) && value.may_realize(other));
        let children = [
            Child { constant: &realized, export: Exported::AsIs, replacement: None, limit: CheckLimit::default(), realization: Some(realized.name.0) },
            Child { constant: &helper, export: Exported::AsIs, replacement: None, limit: CheckLimit::default(), realization: None },
        ];
        writer.publish_branch(&st, &Env::new(Vec::new()), &proof, &children, 2, &[], ProofExtensions::default()).unwrap();
        assert!(value.may_realize(hash));
        assert!(!value.may_realize(other));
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

    #[test]
    fn published_declarations_share_storage_and_decode_only_the_selected_header() {
        use crate::env::{Const, Env, Kind, Store};
        use crate::info::Info;
        use crate::meta::Meta;
        use crate::kernel::worker::CheckLimit;

        let mut main = Meta::new(Store::empty(), Env::new(Vec::new()), Info::default());
        let base = main.snapshot_for_proof_worker();
        let archive = ProofArchive::default();
        let (writer, value) = archive.reserve().unwrap();
        let result = main.st.names.of("result");
        let ordinary = main.st.names.of("ordinary");
        let dependency = main.st.names.of("before");
        let dependency_ty = main.st.prop();
        let v = main.st.cnst(dependency, &[]);
        let ty = main.st.persist(v).unwrap();
        let constants = [
            Const { name: dependency, lparams: Vec::new(), ty: dependency_ty, kind: Kind::Axiom, unsafe_: false },
            Const { name: result, lparams: Vec::new(), ty, unsafe_: false,
                kind: Kind::Thm { value: super::super::LazyExpr::local(value), all: Block::Alone } },
            Const { name: ordinary, lparams: Vec::new(), ty: dependency_ty, unsafe_: false,
                kind: Kind::Def { value: ty, hints: crate::env::Hints::Abbrev, all: Block::Alone, partial: false } },
        ];
        let block = archive.capture_declarations(&main.st, &main.env, &constants.each_ref())
            .unwrap().unwrap();
        let future = main.st.names.of("after");
        main.env.push(Const { name: future, lparams: Vec::new(), ty: dependency_ty, kind: Kind::Axiom, unsafe_: false });
        let mut readers = Vec::new();
        for start in 1..4 {
            let mut reader = base.install();
            for i in 0..start { reader.st.names.of(&format!("local{i}")); }
            let initial = reader.st.ex.persisted_len();
            block.install(&mut reader, &[(Exported::AsIs, CheckLimit::default()); 3]);
            let n = reader.st.names.of("result");
            let previous = reader.st.names.of("before");
            let after = reader.st.names.of("after");
            assert!(reader.env.index_of(after).is_none());
            assert_eq!(reader.env.lparam_count(n), Some(0));
            assert_eq!(reader.st.ex.persisted_len(), initial);
            let d = reader.env.index_of(previous).unwrap();
            assert!(reader.env.consts.get_if_decoded(d - reader.env.imported_len()).is_none());
            let c = reader.env.get(&reader.st, n).unwrap();
            let Kind::Thm { value, .. } = &c.kind else { panic!("expected theorem") };
            assert!(value.local_proof().is_some() && value.get_ready().is_none());
            assert!(reader.env.consts.get_if_decoded(d - reader.env.imported_len()).is_none());
            readers.push((reader, n, previous));
        }
        drop(block);
        drop(archive);
        let done = Const { name: result, lparams: Vec::new(), ty, unsafe_: false,
            kind: Kind::Thm { value: ty.into(), all: Block::Alone } };
        writer.publish(&main.st, &main.env, &done).unwrap();
        for (mut reader, n, previous) in readers {
            let x = reader.st.cnst(previous, &[]);
            let expected = reader.st.persist(x).unwrap();
            let c = reader.env.get(&reader.st, n).unwrap();
            assert_eq!(c.ty, expected);
            let Kind::Thm { value, .. } = &c.kind else { panic!("expected theorem") };
            assert_eq!(reader.env.thm_value(&reader.st, value), expected);
            let name = reader.st.names.of("ordinary");
            let c = reader.env.get(&reader.st, name).unwrap();
            assert!(matches!(c.kind, Kind::Def { value, .. } if value == expected));
        }
    }
}
