//! Kernel-owned producer and loader for trusted stock-export bases.
//!
//! `create` ingests stock's export once and atomically replaces its base.
//! `load` validates and bulk-copies it, leaving all export-index maps and value
//! stores fresh. Snapshots are trusted local state, not an untrusted input format.
use crate::{
    env::{Decl, Hints, Identity, Kind, NameKey, Rule},
    flat::{self, Data, Image, *},
    parse::{
        Input,
        artifact::{Digest, decode_bootstrap_registry, encode_bootstrap_registry},
    },
    scope_backend::Meta,
    storage::{Decoder, StableHash, table},
    term::{Node, Univ, level_record},
};
use num_bigint::BigUint;
use std::{
    fs::{self, File, OpenOptions},
    io::{self, BufReader, BufWriter, Seek, Write},
    num::NonZeroUsize,
    path::{Path, PathBuf},
    sync::Arc,
};

#[path = "snapshot/decode.rs"]
mod decode;
#[path = "snapshot/encode.rs"]
mod encode;
#[path = "snapshot/pages.rs"]
mod pages;
#[path = "snapshot/thaw.rs"]
mod thaw;
use decode::*;
use encode::encode;
use thaw::from_image;
pub use thaw::{Frozen, freeze, thaw};

/// Bases kept per export: the current kernel's and the most recent other one.
const KEPT_BASES: usize = 2;

/// The trusted base of `export` for this kernel build, keyed by its ABI
/// fingerprint so that binaries of different kernel builds keep separate bases.
pub fn path(export: &Path) -> PathBuf {
    let mut path = export.as_os_str().to_os_string();
    path.push(".kernelbase-");
    path.push(env!("KERNEL_BASE_ABI"));
    PathBuf::from(path)
}

/// Remove the oldest bases of `export` beyond `KEPT_BASES`, never the current one.
fn prune_bases(export: &Path) -> io::Result<()> {
    let (Some(dir), Some(name)) = (export.parent(), export.file_name()) else {
        return Ok(());
    };
    let dir = if dir.as_os_str().is_empty() {
        Path::new(".")
    } else {
        dir
    };
    let mut prefix = name.to_os_string();
    prefix.push(".kernelbase-");
    let prefix = prefix.to_string_lossy().into_owned();
    let current = path(export);
    let mut bases = Vec::new();
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let file = entry.file_name().to_string_lossy().into_owned();
        if !file.starts_with(&prefix) || file.ends_with(".tmp") || entry.path() == current {
            continue;
        }
        bases.push((entry.metadata()?.modified()?, entry.path()));
    }
    bases.sort();
    while bases.len() + 1 > KEPT_BASES {
        let (_, oldest) = bases.remove(0);
        let _ = fs::remove_file(oldest);
    }
    Ok(())
}

/// Build the trusted base next to an export. Unsafe and partial constants retain
/// their safety flags; the stock export is trusted rather than rechecked.
pub fn create(export: &Path) -> io::Result<PathBuf> {
    let source = flat::identity(export)?;
    let file = File::open(export)?;
    let mut input = Input::new(NonZeroUsize::MIN);
    input
        .read_trusted(BufReader::with_capacity(1 << 22, file), Some(source.0))
        .map_err(|e| io::Error::other(e.to_string()))?;
    if flat::identity(export)? != source {
        return Err(io::Error::other("export changed while reading"));
    }
    write(&input, export)?;
    Ok(path(export))
}

/// Write a quiescent reader's state as a trusted base. Export indices and all
/// evaluation/substitution caches are excluded from the format.
pub(crate) fn write(input: &Input, export: &Path) -> io::Result<()> {
    input.ensure_quiescent()?;
    let source = flat::identity(export)?;
    let destination = path(export);
    write_staged(&destination, input, &[], source)?.rename_unchanged(&destination, export, source)?;
    prune_bases(export)
}

/// Encode `input` into a fresh temporary file beside `destination`, synced to disk and not yet renamed into place.
fn write_staged(destination: &Path, input: &Input, bootstrap: &[u8], source: (u64, u64)) -> io::Result<Staged> {
    let (staged, file) = Staged::create(destination)?;
    let writer = encode(input, bootstrap, source, BufWriter::with_capacity(1 << 22, file))?;
    let file = match writer.into_inner() {
        Ok(file) => file,
        Err(error) => return Err(error.into_error()),
    };
    file.sync_all()?;
    Ok(staged)
}

/// The temporary file of a base being written, removed unless it was renamed into place: on an error and on a panic
/// inside the encoder alike.
struct Staged {
    path: PathBuf,
    renamed: bool,
}

impl Staged {
    /// A new temporary file beside `destination`, named for this process.
    fn create(destination: &Path) -> io::Result<(Staged, File)> {
        let mut temp = destination.as_os_str().to_os_string();
        temp.push(format!(".{}.tmp", std::process::id()));
        let path = PathBuf::from(temp);
        let file = OpenOptions::new().write(true).create_new(true).open(&path)?;
        Ok((Staged { path, renamed: false }, file))
    }

    /// Rename the temporary file into place at `destination`.
    fn rename(mut self, destination: &Path) -> io::Result<()> {
        fs::rename(&self.path, destination)?;
        self.renamed = true;
        Ok(())
    }

    /// Rename the temporary file into place at `destination` when `export` still has the identity `source` the base
    /// was encoded from.
    fn rename_unchanged(self, destination: &Path, export: &Path, source: (u64, u64)) -> io::Result<()> {
        if flat::identity(export)? != source {
            return Err(flat::bad("export changed while snapshotting"));
        }
        self.rename(destination)
    }
}

impl Drop for Staged {
    fn drop(&mut self) {
        if !self.renamed {
            let _ = fs::remove_file(&self.path);
        }
    }
}

/// The bytes of a base file, for [`load_mapped`]: an 8-byte aligned mapping
/// of the file at [`path`] that does not change while the input lives.
pub(crate) type Backing = flat::Backing;

/// [`load_mapped`] from a heap copy of the base file, for tests.
#[cfg(test)]
pub(crate) fn load(export: &Path, threads: NonZeroUsize) -> io::Result<Input> {
    from_export_image(Image::read(&path(export), flat::identity(export)?)?, threads)
}

/// Load an existing base with fresh NDJSON indices from the caller's mapping of
/// the base file at [`path`]: the term, level, name and declaration records stay
/// in the mapping and are decoded when touched. The display-name index shares
/// the same backing. This never reads or parses the export body.
pub fn load_mapped(export: &Path, backing: Backing, threads: NonZeroUsize) -> io::Result<Input> {
    from_export_image(Image::load(backing, flat::identity(export)?)?, threads)
}

fn from_export_image(image: Arc<Image>, threads: NonZeroUsize) -> io::Result<Input> {
    if !image.bootstrap().is_empty() {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "expected an export base"));
    }
    let input = from_image(image, threads)?;
    input.check_quotient_members().map_err(|error| io::Error::new(io::ErrorKind::InvalidData, error.to_string()))?;
    Ok(input)
}

const BOOTSTRAP_SOURCE: (u64, u64) = (0, 0);

/// Save the committed dependency replay at `destination`.
/// `input` is a fresh kernel populated by importing `sections` in order.
/// Each section is identified by its caller module index and content hash.
pub fn write_bootstrap(
    input: &Input,
    destination: &Path,
    sections: &[(u32, Digest)],
    toolchain: Digest,
) -> io::Result<()> {
    input.ensure_quiescent()?;
    let registry = encode_bootstrap_registry(input, sections, toolchain)
        .map_err(|error| io::Error::other(error.to_string()))?;
    write_staged(destination, input, &registry, BOOTSTRAP_SOURCE)?.rename(destination)
}

/// Load a recorded dependency replay from its immutable mapping and check its
/// registry against the expected ordered replay and toolchain.
pub fn load_bootstrap_mapped(
    backing: Backing,
    sections: &[(u32, Digest)],
    toolchain: Digest,
    threads: NonZeroUsize,
) -> io::Result<Input> {
    let image = Image::load(backing, BOOTSTRAP_SOURCE)?;
    let mut input = from_image(image.clone(), threads)?;
    decode_bootstrap_registry(&mut input, &image, sections, toolchain)
        .and_then(|()| input.check_quotient_members())
        .map_err(|error| io::Error::new(io::ErrorKind::InvalidData, error.to_string()))?;
    Ok(input)
}

/// An import root's input ([`Input::new_root`]'s kind): the recorded dependency replay at its immutable mapping, as
/// [`load_bootstrap_mapped`] loads it, for the declarations a running Lean program adds to an environment of its own
/// imports. It publishes nothing.
pub fn load_bootstrap_mapped_root(
    backing: Backing,
    sections: &[(u32, Digest)],
    toolchain: Digest,
    threads: NonZeroUsize,
) -> io::Result<Input> {
    load_bootstrap_mapped(backing, sections, toolchain, threads).map(Input::into_root)
}

#[cfg(test)]
mod tests {
    use super::thaw::freeze_within;
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};
    #[test]
    fn frozen_is_send_and_sync() {
        fn shared<T: Send + Sync>() {}
        shared::<Frozen>();
    }

    /// An input over a loaded image, the fixture's terms in its pages.
    fn image_backed() -> Input {
        from_image(encoded(&fixture()), NonZeroUsize::MIN).unwrap()
    }

    #[test]
    fn freezing_refuses_a_root_and_an_open_transaction_and_hands_the_input_back() {
        let frozen = freeze(image_backed()).unwrap_or_else(|(e, _)| panic!("{e}"));
        let (_, root) = freeze(thaw(&frozen, NonZeroUsize::MIN).into_root()).map(|_| ()).unwrap_err();
        assert!(root.is_root());
        let mut open = thaw(&frozen, NonZeroUsize::MIN);
        let nodes = open.t.nodes.len();
        let checkpoint = open.checkpoint().unwrap();
        let sort = open.t.node(Node::Sort(1));
        let (_, mut open) = freeze(open).map(|_| ()).unwrap_err();
        assert_eq!(open.t.nodes[sort as usize], Node::Sort(1));
        open.rollback(checkpoint).unwrap();
        assert_eq!(open.t.nodes.len(), nodes);
        assert!(freeze(open).is_ok());
    }

    /// A freeze refused because a fork holds an arena seals nothing: the refused input rewinds as before.
    #[test]
    fn a_refused_freeze_seals_nothing() {
        let mut input = fixture();
        assert!(input.t.scope.nodes.freeze());
        let (fork, lease) = input.t.scope.nodes.fork_leased();
        let (_, mut input) = freeze(input).map(|_| ()).unwrap_err();
        assert!(input.t.nodes.base().can_rewind(0) && input.t.meta.base().can_rewind(0));
        drop(fork);
        input.t.scope.nodes.retire(lease);
        assert!(freeze(input).is_ok());
    }

    /// The caches other inputs read through count toward the freeze budget, a map's included, and a budget trim
    /// leaves them: it does not evict under a reader.
    #[test]
    fn shared_caches_are_counted_and_pinned() {
        use crate::storage::PageCache;
        let frozen = freeze(image_backed()).unwrap_or_else(|(e, _)| panic!("{e}"));
        let mut one = thaw(&frozen, NonZeroUsize::MIN);
        let _other = thaw(&frozen, NonZeroUsize::MIN);
        assert!(one.env.name_intern.iter().count() > 0);
        assert!(frozen.name_intern.shared_page_bytes() > 0);
        let last = one.t.nodes.len() - 1;
        let _ = &one.t.nodes[last];
        let decoded = one.t.nodes.base().pages().unwrap().bytes();
        assert!(decoded > 0 && frozen.nodes.shared_page_bytes() == decoded);
        crate::parse::pages::trim(&mut one, 0);
        assert_eq!(one.t.nodes.base().pages().unwrap().bytes(), decoded);
    }

    /// Past the budget, a freeze gives the new base fresh image caches; the inputs of the old base keep reading
    /// theirs, which ends with them.
    #[test]
    fn a_freeze_past_the_budget_gives_fresh_caches_and_the_old_ones_end_with_their_readers() {
        use crate::storage::PageCache;
        let first = freeze(image_backed()).unwrap_or_else(|(e, _)| panic!("{e}"));
        let reader = thaw(&first, NonZeroUsize::MIN);
        let installer = thaw(&first, NonZeroUsize::MIN);
        let last = installer.t.nodes.len() - 1;
        assert_eq!(reader.t.nodes[last], installer.t.nodes[last]);
        let decoded = reader.t.nodes.base().pages().unwrap();
        assert!(decoded.bytes() > 0 && decoded.is_shared());
        let second = freeze_within(installer, 0).unwrap_or_else(|(e, _)| panic!("{e}"));
        let renewed = second.nodes.pages().unwrap();
        assert!(!renewed.same_cache(decoded));
        assert_eq!(renewed.bytes(), 0);
        assert!(first.nodes.pages().unwrap().same_cache(decoded));
        let next = thaw(&second, NonZeroUsize::MIN);
        assert_eq!(next.t.nodes[last], reader.t.nodes[last]);
        drop(first);
        assert!(!reader.t.nodes.base().pages().unwrap().is_shared());
        drop(next);
        assert!(!second.nodes.pages().unwrap().is_shared());
    }

    /// `input` encoded into memory through the base writer, and loaded back.
    fn encoded(input: &Input) -> Arc<Image> {
        let bytes = encode(input, &[], (0, 0), io::Cursor::new(Vec::new())).unwrap().into_inner();
        Image::load(flat::owned(&bytes), (0, 0)).unwrap()
    }
    struct Fixture(PathBuf);
    impl Fixture {
        fn new() -> Self {
            static NEXT: AtomicUsize = AtomicUsize::new(0);
            let dir = std::env::temp_dir().join(format!(
                "leap-base-test-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
            fs::create_dir(&dir).unwrap();
            let export = dir.join("export.ndjson");
            fs::write(&export, b"fixture").unwrap();
            Self(export)
        }
    }
    impl Drop for Fixture {
        fn drop(&mut self) {
            fs::remove_dir_all(self.0.parent().unwrap()).unwrap();
        }
    }
    /// A flush that rejects a declaration outside a checkpoint leaves it in the reader: no trusted base is written from
    /// that reader.
    #[test]
    fn a_failed_flush_refuses_the_snapshot() {
        use crate::declaration::{Declaration, Safety, Signature};
        let fixture = Fixture::new();
        let mut input = Input::new(NonZeroUsize::MIN);
        let name = input.env.name("bad");
        // `bad : Prop := Prop` is ill-typed: `Prop : Type`.
        let prop = input.t.node(Node::Sort(0));
        let declared = input.declare(Declaration::Definition {
            signature: Signature { name, params: vec![], ty: prop },
            value: prop,
            hints: Hints::Abbrev,
            safety: Safety::Safe,
        });
        let flushed = input.flush();
        assert!(declared.is_err() || flushed.is_err(), "the ill-typed definition is rejected");
        assert!(write(&input, &fixture.0).is_err());
    }

    /// The fixture's image with its kernel ABI fingerprint zeroed (the header's word after the hash name, which every
    /// change to the kernel's sources changes): the format's golden bytes, which an encoder change keeps or changes on
    /// purpose.
    #[test]
    fn the_fixture_image_has_its_golden_digest() {
        let mut bytes = encode(&fixture(), b"registry", (3, 4), io::Cursor::new(Vec::new())).unwrap().into_inner();
        bytes[40..48].fill(0);
        assert_eq!(blake3::hash(&bytes).to_hex().as_str(), "ef02df41ea055aa9d006247c23d8b236459e2af29a76be26413d0a5af083c8b4");
    }

    /// An input loaded from an image encodes to the image's own bytes.
    #[test]
    fn a_loaded_image_encodes_to_its_own_bytes() {
        let bytes = encode(&fixture(), b"registry", (3, 4), io::Cursor::new(Vec::new())).unwrap().into_inner();
        let image = Image::load(flat::owned(&bytes), (3, 4)).unwrap();
        let registry = image.bootstrap().to_vec();
        let loaded = from_image(image, NonZeroUsize::MIN).unwrap();
        assert_eq!(encode(&loaded, &registry, (3, 4), io::Cursor::new(Vec::new())).unwrap().into_inner(), bytes);
    }

    /// A staged base dropped before its rename, after a partial write or a panic, leaves neither its temporary file
    /// nor anything under its name.
    #[test]
    fn a_failed_write_leaves_no_file() {
        let f = Fixture::new();
        let dir = f.0.parent().unwrap();
        let destination = dir.join("base");
        let temp = dir.join(format!("base.{}.tmp", std::process::id()));
        {
            let (_staged, mut file) = Staged::create(&destination).unwrap();
            file.write_all(&[0; 4096]).unwrap();
            assert!(temp.exists());
        }
        assert!(!destination.exists() && !temp.exists());
        let panicked = std::panic::catch_unwind(|| {
            let (_staged, _file) = Staged::create(&destination).unwrap();
            panic!("the encoder panicked")
        });
        assert!(panicked.is_err());
        assert!(!destination.exists() && !temp.exists());
    }

    /// An empty section (here the registry) is written and loaded as one; a writer refuses a sink that is not empty, and
    /// sections out of order.
    #[test]
    fn the_writer_takes_empty_sections_in_order_into_an_empty_sink() {
        let bytes = encode(&fixture(), &[], (3, 4), io::Cursor::new(Vec::new())).unwrap().into_inner();
        assert!(Image::load(flat::owned(&bytes), (3, 4)).unwrap().bootstrap().is_empty());
        let mut used = io::Cursor::new(vec![1u8]);
        used.set_position(1);
        assert!(flat::Writer::new(used).is_err());
        let out_of_order = std::panic::catch_unwind(|| {
            let mut w = flat::Writer::new(io::Cursor::new(Vec::new())).unwrap();
            w.u32s(LEVELS, &[0; 3]).unwrap();
            let _ = w.u32s(NODES, &[0; 3]);
        });
        assert!(out_of_order.is_err());
    }

    fn fixture() -> Input {
        let mut input = Input::new(NonZeroUsize::MIN);
        let prefix = input.env.name("test");
        input.env.str_name(prefix, "a.b");
        input.env.num_name(prefix, BigUint::from(1u32) << 90);
        input.t.level(Univ::Param(prefix));
        input.t.succ(0);
        input.t.max(1, 2);
        input.t.imax(2, 1);
        let sort = input.t.node(Node::Sort(0));
        input.t.constant(prefix, &[0, 1]);
        input
            .t
            .node(Node::Nat(Arc::new(BigUint::from(1u32) << 150)));
        input.t.node(Node::Str(Arc::new("héllo".into())));
        for i in 0..600 {
            input.t.node(Node::Bound(i));
        }
        let kinds = vec![
            Kind::Axiom,
            Kind::Opaque,
            Kind::Definition {
                value: sort,
                hints: Hints::Opaque,
            },
            Kind::Definition {
                value: sort,
                hints: Hints::Abbrev,
            },
            Kind::Definition {
                value: sort,
                hints: Hints::Regular(17),
            },
            Kind::Inductive {
                params: 2,
                indices: 3,
                ctors: vec![prefix],
                recursive: true,
                reflexive: true,
                nested: 7,
                all: vec![prefix],
                result: 1,
                index: 0,
            },
            Kind::Constructor {
                induct: prefix,
                params: 2,
                fields: 4,
            },
            Kind::Recursor {
                params: 1,
                indices: 2,
                motives: 3,
                minors: 4,
                rules: vec![Rule {
                    ctor: prefix,
                    nfields: 5,
                    rhs: sort,
                }],
                k: true,
                induct: prefix,
            },
            Kind::Quot("lift".into()),
        ];
        for (i, kind) in kinds.into_iter().enumerate() {
            let name = input.env.name(&format!("decl{i}"));
            input
                .env
                .insert(Decl {
                    name,
                    params: vec![prefix],
                    ty: sort,
                    kind,
                    unsafe_: i % 2 == 0,
                    partial: i % 3 == 0,
                    identity: None,
                })
                .unwrap();
            input.count += 1;
        }
        input
    }
    #[test]
    fn loading_restores_canonical_free_variable_nodes() {
        let f = Fixture::new();
        let mut original = fixture();
        let free = original.t.free_variable(5).unwrap();
        write(&original, &f.0).unwrap();
        let mut loaded = load(&f.0, NonZeroUsize::MIN).unwrap();
        assert_eq!(loaded.t.free_names.get(&(5, 0, 0)), Some(free));
        let len = loaded.t.nodes.len();
        assert_eq!(loaded.t.free_variable(5), Some(free));
        assert_eq!(loaded.t.nodes.len(), len);
    }

    #[test]
    fn loading_restores_every_free_variable_pair() {
        let f = Fixture::new();
        let mut original = fixture();
        let free: Vec<_> = [5, 7, 9].into_iter().map(|v| (v, original.t.free_variable(v).unwrap())).collect();
        write(&original, &f.0).unwrap();
        let loaded = load(&f.0, NonZeroUsize::MIN).unwrap();
        for (v, node) in free {
            assert_eq!(loaded.t.free_names.get(&(v, 0, 0)), Some(node));
        }
    }

    #[test]
    fn colliding_term_hints_survive_fork_rewind_and_snapshot() {
        use crate::verified_node_eq::fingerprint;

        let mut input = Input::new(NonZeroUsize::MIN);
        let sort = Node::Sort(0);
        let bound = Node::Bound((fingerprint(&sort) as u32)
            .wrapping_sub(fingerprint(&Node::Bound(0)) as u32));
        assert_ne!(fingerprint(&sort), fingerprint(&bound));
        assert_eq!(fingerprint(&sort) as u32, fingerprint(&bound) as u32);
        let first = input.t.node(sort.clone());
        input.t.freeze();
        let checkpoint = input.t.checkpoint();
        let (mut fork, lease) = input.t.fork_leased();
        let second = input.t.node(bound.clone());
        assert_ne!(first, second);
        assert_eq!(fork.node(bound.clone()), second);
        assert_eq!(fork.node(sort.clone()), first);
        drop(fork);
        input.t.retire(lease);
        input.t.freeze();
        assert_eq!(input.t.node(sort.clone()), first);

        let mut loaded = from_image(encoded(&input), NonZeroUsize::MIN).unwrap();
        assert_eq!(loaded.t.node(bound.clone()), second);
        assert_eq!(loaded.t.node(sort.clone()), first);
        let third = loaded.t.node(Node::Bound(0));
        let mut reloaded = from_image(encoded(&loaded), NonZeroUsize::MIN).unwrap();
        assert_eq!(reloaded.t.node(sort.clone()), first);
        assert_eq!(reloaded.t.node(bound.clone()), second);
        assert_eq!(reloaded.t.node(Node::Bound(0)), third);

        input.t.rewind(checkpoint);
        assert_eq!(input.t.node(Node::Bound(0)), second);
        assert_eq!(input.t.node(sort), first);
        assert_ne!(input.t.node(bound), second);
    }
    #[test]
    fn the_hint_index_finds_the_nodes_hash_consing_found() {
        use crate::verified_node_eq::fingerprint;

        let mut input = fixture();
        // Large buckets (applications of a few heads) and fingerprints equal in their low word.
        let heads: Vec<u32> = (0..4).map(|i| input.t.node(Node::Bound(100_000 + i))).collect();
        for i in 0..4000u32 {
            let x = input.t.node(Node::Bound(i));
            input.t.node(Node::App(heads[(i % 4) as usize], x));
            input.t.node(Node::Lam(x, heads[(i % 4) as usize]));
        }
        let sort = Node::Sort(0);
        input.t.node(sort.clone());
        input.t.node(Node::Bound((fingerprint(&sort) as u32).wrapping_sub(fingerprint(&Node::Bound(0)) as u32)));
        input.t.freeze();
        let nodes: Vec<Node> = (0..input.t.nodes.len()).map(|i| input.t.nodes[i].clone()).collect();
        let mut loaded = from_image(encoded(&input), NonZeroUsize::MIN).unwrap();
        let mut reloaded = from_image(encoded(&loaded), NonZeroUsize::MIN).unwrap();
        let mut checked = 0;
        for n in nodes.into_iter().filter(|n| !matches!(n, Node::Free(_))) {
            let expected = input.t.node(n.clone());
            assert_eq!(loaded.t.node(n.clone()), expected, "{n:?}");
            assert_eq!(reloaded.t.node(n), expected);
            checked += 1;
        }
        assert!(checked > 12_000);
    }
    #[test]
    fn a_malformed_hint_index_is_a_miss() {
        let input = fixture();
        let nodes: Vec<Node> = (0..input.t.nodes.len()).map(|i| input.t.nodes[i].clone()).collect();
        let mut image = Arc::try_unwrap(encoded(&input)).ok().expect("a fresh image");
        let keys = image.u32s(HINT_TABLE).len();
        let records = image.u32s(HINTS).len() / 2;
        // Offsets running backwards and past the records, and ids past the nodes.
        image.sections[HINT_TABLE - 1] = Data::U32(Arc::new((0..keys as u32).map(|k| (keys as u32 - k) * 7).collect()));
        image.sections[HINTS - 1] = Data::U32(Arc::new((0..records as u32 * 2).map(|i| if i % 2 == 0 { i } else { u32::MAX - i }).collect()));
        let mut loaded = from_image(Arc::new(image), NonZeroUsize::MIN).unwrap();
        for n in nodes.into_iter().filter(|n| !matches!(n, Node::Free(_))) {
            let id = loaded.t.node(n.clone());
            assert_eq!(loaded.t.nodes[id as usize], n);
        }
    }
    #[test]
    fn page_budget_preserves_pinned_views_and_committed_overlays() {
        use crate::storage::PageCache;

        let original = fixture();
        let mut input = from_image(encoded(&original), NonZeroUsize::MIN).unwrap();
        let base_decl = input.env.name("decl5");
        let added_name = input.env.name("extension");
        let added_term = input.t.node(Node::Bound(9999));
        let mut decl = input.env.get(base_decl).unwrap().clone();
        decl.name = added_name;
        input.env.insert(decl).unwrap();
        input.t.freeze();

        for i in 0..original.t.nodes.len() {
            assert_eq!(input.t.nodes[i], original.t.nodes[i]);
            assert_eq!(input.t.meta[i], original.t.meta[i]);
        }
        // A view of a fork holds the pages it reads through the first trim.
        let (fork, lease) = input.t.fork_leased();
        let frozen = fork.frozen();
        let held = &frozen.nodes()[17];
        let bytes = frozen.nodes().pages().unwrap().bytes() + frozen.meta().pages().unwrap().bytes();
        assert!(bytes > 0);
        crate::parse::pages::trim(&mut input, bytes);
        assert_eq!(held, &original.t.nodes[17]);
        assert_eq!(input.env.decls().pages().unwrap().bytes(), 0);
        assert_eq!(input.env.name_intern.pages().unwrap().bytes(), 0);

        // The fork's family is retired before the second trim, which then finds the pages unheld.
        drop(frozen);
        drop(fork);
        input.t.retire(lease);
        crate::parse::pages::trim(&mut input, 0);
        assert_eq!(input.t.nodes.base().decoded_pages(), 0);
        assert_eq!(input.t.meta.base().decoded_pages(), 0);
        assert_eq!(input.t.node(Node::Bound(9999)), added_term);
        assert_eq!(input.env.name("extension"), added_name);
        assert_eq!(input.env.get(added_name).unwrap().name, added_name);
        assert_eq!(input.env.get(base_decl).unwrap().name, base_decl);
        for i in 0..original.t.nodes.len() {
            assert_eq!(input.t.nodes[i], original.t.nodes[i]);
            assert_eq!(input.t.meta[i], original.t.meta[i]);
        }
        // A second round includes pages decoded again after eviction.
        crate::parse::pages::trim(&mut input, bytes / 2);
        let nodes = input.t.nodes.base().pages().unwrap();
        let meta = input.t.meta.base().pages().unwrap();
        assert!(nodes.bytes() + meta.bytes() <= bytes / 2);
        assert!(nodes.bytes() + meta.bytes() > 0);
    }

    #[test]
    fn oversized_literal_payload_counts_toward_the_page_budget() {
        let mut original = Input::new(NonZeroUsize::MIN);
        let s = Arc::new("x".repeat(65536));
        let id = original.t.node(Node::Str(s.clone())) as usize;
        let mut input = from_image(encoded(&original), NonZeroUsize::MIN).unwrap();
        assert_eq!(input.t.nodes[id], Node::Str(s.clone()));
        crate::parse::pages::trim(&mut input, s.len() / 2);
        assert_eq!(input.t.nodes.base().decoded_pages(), 0);
        assert_eq!(input.t.nodes[id], Node::Str(s));
    }

    #[test]
    fn flat_roundtrip_preserves_handles_safety_and_lazy_forks() {
        let f = Fixture::new();
        let original = fixture();
        write(&original, &f.0).unwrap();
        let mut loaded = load(&f.0, NonZeroUsize::MIN).unwrap();
        assert_eq!(loaded.t.nodes.base().decoded_pages(),0);
        assert_eq!(original.count, loaded.count);
        for i in 0..original.t.nodes.len() {
            assert_eq!(original.t.nodes[i], loaded.t.nodes[i]);
            assert_eq!(original.t.meta[i], loaded.t.meta[i]);
        }
        for i in 0..original.t.u.levels.len() {
            assert_eq!(original.t.u.levels[i], loaded.t.u.levels[i]);
            assert_eq!(loaded.t.level(original.t.u.levels[i]), i as u32);
        }
        for i in 0..original.env.names().len() {
            assert_eq!(original.env.names()[i], loaded.env.names()[i]);
            assert!(original.env.same_name(i as u32, &loaded.env, i as u32));
            assert_eq!(
                loaded.env.name_intern.get(&original.env.name_keys()[i]),
                Some(&(i as u32))
            );
        }
        for (name, d) in original.env.decls().iter() {
            assert_eq!(format!("{d:?}"), format!("{:?}", loaded.env.decls()[name]));
        }
        let prefix = original.env.name_map()["test"];
        assert_eq!(loaded.t.constant(prefix, &[0, 1]), 1);
        let frozen_overlay = loaded.t.app(1, 0);
        let expected = loaded.t.nodes[frozen_overlay as usize].clone();
        let checkpoint = loaded.t.checkpoint();
        loaded.t.freeze();
        let (mut fork, fork_lease) = loaded.t.fork_leased();
        assert_eq!(fork.nodes[frozen_overlay as usize], expected);
        assert!(fork.nodes.try_get(usize::MAX).is_none());
        assert!(fork.nodes.try_get(checkpoint.0).is_none());
        let added = fork.app(0, 0);
        assert_eq!(fork.nodes[added as usize], Node::App(0, 0));
        assert_eq!(loaded.t.nodes.len(), checkpoint.0);
        fork.rewind(checkpoint);
        assert_eq!(fork.nodes.len(), checkpoint.0);
        assert_eq!(fork.app(0, 1), added);
        drop(fork);
        loaded.t.retire(fork_lease);
        let (snapshot, snapshot_lease) = loaded.env.snapshot_for_checking();
        let new_name = loaded.env.name("new.name");
        assert!(snapshot.name_map().get("new.name").is_none());
        assert_eq!(loaded.env.name_map().get("new.name"), Some(&new_name));
        let old = loaded.env.name_map()["decl0"];
        assert!(loaded.env.decls_mut().remove(&old));
        assert!(loaded.env.decls().get(&old).is_none());
        assert!(snapshot.decls().get(&old).is_some());
        drop(snapshot);
        loaded.env.retire_snapshot(snapshot_lease);
    }
    #[test]
    fn loader_rejects_bad_envelopes_before_records_are_decoded() {
        let f = Fixture::new();
        write(&fixture(), &f.0).unwrap();
        let good = fs::read(path(&f.0)).unwrap();
        // Magic, version, hash, ABI, source identity, section id/width/count/offset.
        for offset in [0, 8, 16, 40, 48, 88, 96, 104, 112] {
            let mut damaged = good.clone();
            damaged[offset] ^= 0x80;
            fs::write(path(&f.0), &damaged).unwrap();
            assert!(load(&f.0, NonZeroUsize::MIN).is_err(), "offset {offset}");
        }
        fs::write(path(&f.0), &good[..good.len() - 1]).unwrap();
        assert!(load(&f.0, NonZeroUsize::MIN).is_err());
        let mut appended = good;
        appended.push(0);
        fs::write(path(&f.0), appended).unwrap();
        assert!(load(&f.0, NonZeroUsize::MIN).is_err());
    }
    #[test]
    fn fresh_export_indices_and_checked_extension_survive_loading() {
        let f = Fixture::new();
        let text=b"{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Dependency\"}}\n{\"ie\":0,\"sort\":0}\n{\"axiom\":{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}\n";
        fs::write(&f.0, text).unwrap();
        create(&f.0).unwrap();
        let mut input = load(&f.0, NonZeroUsize::MIN).unwrap();
        let extension=b"{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Extension\"}}\n{\"in\":2,\"str\":{\"pre\":0,\"str\":\"Dependency\"}}\n{\"ie\":0,\"sort\":0}\n{\"ie\":1,\"const\":{\"name\":2,\"us\":[]}}\n{\"def\":{\"name\":1,\"levelParams\":[],\"type\":0,\"value\":1,\"hints\":\"abbrev\",\"safety\":\"safe\",\"all\":[1]}}\n";
        input.read(&extension[..], None).unwrap();
        assert_eq!(input.count, 2);
        assert!(input.env.get(input.env.name_map()["Extension"]).is_ok());
    }
    #[test]
    fn trusted_definitions_keep_unsafe_and_partial_flags() {
        let f = Fixture::new();
        let mut text = String::from(
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n{\"ie\":0,\"sort\":0}\n",
        );
        for (i, safety) in [(1, "unsafe"), (2, "partial")] {
            text.push_str(&format!(
                "{{\"in\":{i},\"str\":{{\"pre\":0,\"str\":\"{safety}\"}}}}\n"
            ));
            text.push_str(&format!("{{\"def\":{{\"name\":{i},\"levelParams\":[],\"type\":0,\"value\":0,\"hints\":\"abbrev\",\"safety\":\"{safety}\",\"all\":[{i}]}}}}\n"));
        }
        fs::write(&f.0, text).unwrap();
        create(&f.0).unwrap();
        let input = load(&f.0, NonZeroUsize::MIN).unwrap();
        let unsafe_decl = input.env.get(input.env.name_map()["unsafe"]).unwrap();
        assert!(unsafe_decl.unsafe_);
        assert!(!unsafe_decl.partial);
        let partial = input.env.get(input.env.name_map()["partial"]).unwrap();
        assert!(partial.partial);
        assert!(!partial.unsafe_);
    }
    #[test]
    fn encoding_a_mapped_base_does_not_populate_decoded_pages() {
        let f = Fixture::new();
        write(&fixture(), &f.0).unwrap();
        let original = fs::read(path(&f.0)).unwrap();
        let loaded = load(&f.0, NonZeroUsize::MIN).unwrap();
        let reencoded = encode(&loaded, &[], flat::identity(&f.0).unwrap(), io::Cursor::new(Vec::new()))
            .unwrap()
            .into_inner();
        assert_eq!(reencoded, original);
        assert_eq!(loaded.t.nodes.base().decoded_pages(), 0);
        assert_eq!(loaded.t.meta.base().decoded_pages(), 0);
        assert_eq!(loaded.t.u.levels.base().decoded_pages(), 0);
        assert_eq!(loaded.env.names().base().decoded_pages(), 0);
        assert_eq!(loaded.env.name_keys().base().decoded_pages(), 0);
        assert_eq!(crate::storage::PageCache::pages(loaded.env.decls()).unwrap().decoded_pages(), 0);
    }

    #[test]
    fn prefix_byte_copy_matches_full_encode_and_handles_escapes_and_mutations() {
        use crate::verified_node_eq::fingerprint;

        let extend = |input: &mut Input| {
            let p = input.env.name("ext_prefix");
            let s_name = input.env.str_name(p, "sub");
            let _n_name = input.env.num_name(p, BigUint::from(1u32) << 100);
            let l_new = input.t.level(Univ::Param(s_name));
            let l_max = input.t.max(l_new, 1);

            let sort = input.t.node(Node::Sort(l_max));
            let c_empty = input.t.constant(s_name, &[]);
            let c_args = input.t.constant(s_name, &[0, l_new, l_max]);
            let b0 = input.t.node(Node::Bound(0));
            let b29 = input.t.node(Node::Bound(29));
            let b70 = input.t.node(Node::Bound(70));
            let app = input.t.app(c_args, b29);
            let _app_hi = input.t.app(c_empty, b70);
            let _lam = input.t.node(Node::Lam(sort, app));
            let _pi = input.t.node(Node::Pi(sort, b0));
            let _let0 = input.t.node(Node::Let(sort, c_empty, 0));
            let _let1 = input.t.node(Node::Let(sort, c_empty, app));
            let _proj0 = input.t.node(Node::Proj(s_name, 0, 0));
            let _proj1 = input.t.node(Node::Proj(s_name, 2, app));
            let _nat0 = input.t.node(Node::Nat(Arc::new(BigUint::from(0u32))));
            let _nat_big = input.t.node(Node::Nat(Arc::new(BigUint::from(1u32) << 200)));
            let _str0 = input.t.node(Node::Str(Arc::new(String::new())));
            let _str1 = input.t.node(Node::Str(Arc::new("dense-utf8-λ".into())));
            let _free = input.t.free_variable(42).unwrap();

            // Add a node whose low 32-bit fingerprint collides with base Node::Sort(0).
            let colliding = Node::Bound(
                (fingerprint(&Node::Sort(0)) as u32).wrapping_sub(fingerprint(&Node::Bound(0)) as u32),
            );
            input.t.node(colliding);

            // Add a Recursor declaration with rules (exercises pool.words_pos() with non-zero base).
            let rec_name = input.env.name("ext_recursor");
            input
                .env
                .insert(Decl {
                    name: rec_name,
                    params: vec![p, s_name],
                    ty: sort,
                    kind: Kind::Recursor {
                        params: 1,
                        indices: 0,
                        motives: 1,
                        minors: 1,
                        rules: vec![Rule { ctor: s_name, nfields: 2, rhs: c_empty }],
                        k: false,
                        induct: p,
                    },
                    unsafe_: false,
                    partial: true,
                    identity: Some(Arc::new(Identity::Body { value: c_args, theorem: true })),
                })
                .unwrap();
            input.count += 1;
            input.t.freeze();
        };

        let mut full = fixture();
        let img1 = encoded(&full);
        let mut incremental = from_image(img1, NonZeroUsize::MIN).unwrap();

        extend(&mut full);
        extend(&mut incremental);

        let decoded_before = (
            incremental.t.nodes.base().decoded_pages(),
            incremental.t.meta.base().decoded_pages(),
            incremental.t.u.levels.base().decoded_pages(),
            incremental.env.names().base().decoded_pages(),
            incremental.env.name_keys().base().decoded_pages(),
            crate::storage::PageCache::pages(incremental.env.decls()).unwrap().decoded_pages(),
        );
        let full_bytes = encode(&full, b"reg", (7, 8), io::Cursor::new(Vec::new())).unwrap().into_inner();
        let inc_bytes = encode(&incremental, b"reg", (7, 8), io::Cursor::new(Vec::new())).unwrap().into_inner();

        // Prefix byte-copy did not populate any additional decoded page cache on `incremental`.
        let decoded_after = (
            incremental.t.nodes.base().decoded_pages(),
            incremental.t.meta.base().decoded_pages(),
            incremental.t.u.levels.base().decoded_pages(),
            incremental.env.names().base().decoded_pages(),
            incremental.env.name_keys().base().decoded_pages(),
            crate::storage::PageCache::pages(incremental.env.decls()).unwrap().decoded_pages(),
        );
        assert_eq!(decoded_after, decoded_before);

        let full_img = Image::load(flat::owned(&full_bytes), (7, 8)).unwrap();
        let inc_img = Image::load(flat::owned(&inc_bytes), (7, 8)).unwrap();
        for sec in [META, META_ESC, LEVELS, HINTS, HINT_TABLE, LEVEL_TABLE, NAME_TABLE, DISPLAY_TABLE, DECL_INDEX, FREE_NAMES] {
            assert_eq!(inc_img.section_bytes(sec), full_img.section_bytes(sec), "section {sec} mismatch");
        }

        let mut from_full = from_image(full_img, NonZeroUsize::MIN).unwrap();
        let mut from_inc = from_image(inc_img, NonZeroUsize::MIN).unwrap();
        assert_eq!(from_inc.count, from_full.count);
        assert_eq!(from_inc.t.nodes.len(), from_full.t.nodes.len());
        assert_eq!(from_full.t.nodes.len(), full.t.nodes.len());
        for i in 0..from_full.t.nodes.len() {
            assert_eq!(from_full.t.nodes[i], full.t.nodes[i], "full truth node {i}");
            assert_eq!(from_full.t.meta[i], full.t.meta[i], "full truth meta {i}");
            assert_eq!(from_inc.t.nodes[i], from_full.t.nodes[i], "node {i}");
            assert_eq!(from_inc.t.meta[i], from_full.t.meta[i], "meta {i}");
        }
        for i in 0..from_full.t.u.levels.len() {
            assert_eq!(from_inc.t.u.levels[i], from_full.t.u.levels[i], "level {i}");
        }
        for i in 0..from_full.env.names().len() {
            assert_eq!(from_inc.env.names()[i], from_full.env.names()[i], "display {i}");
            assert_eq!(from_inc.env.name_keys()[i], from_full.env.name_keys()[i], "name key {i}");
        }
        for (name, d) in from_full.env.decls().iter() {
            assert_eq!(format!("{d:?}"), format!("{:?}", from_inc.env.decls()[name]), "decl {name}");
        }
        assert_eq!(from_inc.t.free_variable(42), from_full.t.free_variable(42));

        // Shadow and remove base decls on an image-backed input and verify re-encoding reflects both.
        let decl0 = from_inc.env.name_map()["decl0"];
        let decl1 = from_inc.env.name_map()["decl1"];
        assert!(from_inc.env.decls_mut().remove(&decl0));
        let mut replacement = (*from_inc.env.decls()[&decl1]).clone();
        replacement.partial = !replacement.partial;
        from_inc.env.decls_mut().insert(decl1, Arc::new(replacement.clone()));
        let mutated = from_image(encoded(&from_inc), NonZeroUsize::MIN).unwrap();
        assert!(mutated.env.decls().get(&decl0).is_none());
        assert_eq!(mutated.env.decls()[&decl1].partial, replacement.partial);
    }

    #[test]
    fn malformed_dense_node_and_meta_escapes_are_rejected() {
        let mut image = Arc::try_unwrap(encoded(&fixture())).ok().expect("fresh image");
        let mut bad_nodes = image.u32s(NODES).to_vec();
        bad_nodes[0] = 7 | NODE_ESC_BIT;
        bad_nodes[1] = u32::MAX;
        bad_nodes[2] = 0;
        image.sections[NODES - 1] = Data::U32(Arc::new(bad_nodes));
        assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| decode_node(&image, 0))).is_err());

        let mut bad_pad = image.u32s(NODES).to_vec();
        bad_pad[0] = 7 | NODE_ESC_BIT;
        bad_pad[1] = 0;
        bad_pad[2] = 1;
        image.sections[NODES - 1] = Data::U32(Arc::new(bad_pad));
        assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| decode_node(&image, 0))).is_err());

        let mut bad_meta = image.u32s(META).to_vec();
        bad_meta[0] = META_ESC_BIT | (u32::MAX & !META_ESC_BIT);
        image.sections[META - 1] = Data::U32(Arc::new(bad_meta));
        assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| decode_meta(&image, 0))).is_err());
    }

    #[test]
    fn image_load_rejects_inconsistent_escape_counts_and_rewind_encodes_cleanly() {
        // Negative Image::load count check: corrupt NODES_ESC count above NODES count.
        let mut bytes = encode(&fixture(), b"reg", (1, 2), io::Cursor::new(Vec::new())).unwrap().into_inner();
        // Header layout: 8B magic + 4B version + 32B hash + 6*8B metadata = 92B, then 17 * 32B section entries.
        // Section 2 (NODES_ESC) entry starts at 92 + 32 = 124; its `n` field is at offset +16 = 140.
        let bad_n = (u32::MAX as u64).to_le_bytes();
        bytes[140..148].copy_from_slice(&bad_n);
        assert!(Image::load(flat::owned(&bytes), (1, 2)).is_err());

        // Rewind-then-encode on an image-backed input preserves exact prefix and remaining suffix.
        let mut inc = image_backed();
        let base_nodes = inc.t.nodes.len();
        let kept = inc.t.node(Node::Bound(4242));
        let cp = inc.t.checkpoint();
        let _discarded = inc.t.node(Node::Bound(4243));
        inc.t.rewind(cp);
        inc.t.freeze();
        assert_eq!(inc.t.nodes.len(), base_nodes + 1);
        let roundtripped = from_image(encoded(&inc), NonZeroUsize::MIN).unwrap();
        assert_eq!(roundtripped.t.nodes.len(), base_nodes + 1);
        assert_eq!(roundtripped.t.nodes[kept as usize], inc.t.nodes[kept as usize]);
        assert_eq!(roundtripped.t.meta[kept as usize], inc.t.meta[kept as usize]);
    }

    /// A frozen base carries the native verdicts of the operations it declares into every input thawed from it.
    #[test]
    fn a_thaw_starts_with_the_bases_native_verdicts() {
        let mut input = Input::new(NonZeroUsize::MIN);
        input.read(include_str!("../tests/nat-init-4.35.0.ndjson").as_bytes(), None).unwrap();
        let frozen = freeze(input).unwrap_or_else(|(e, _)| panic!("{e}"));
        let thawed = thaw(&frozen, NonZeroUsize::new(2).unwrap());
        let known = frozen.verdicts.0;
        assert!([known.nat, known.nat_zero, known.nat_succ, known.bool_true, known.bool_false].iter().all(Option::is_some));
        let verdicts = thawed.pooled_verdicts(known);
        assert_eq!(verdicts.len(), 14);
        assert!(verdicts.values().all(|&v| v));
        let refrozen = freeze(thawed).unwrap_or_else(|(e, _)| panic!("{e}"));
        assert_eq!(refrozen.verdicts, frozen.verdicts);
    }

    /// A base frozen while `Nat.mod` is named but not yet declared records no verdict for it, so an input thawed from
    /// the base checks it once it is declared.
    #[test]
    fn a_freeze_records_no_verdict_for_an_undeclared_spelling() {
        let text = include_str!("../tests/nat-init-4.35.0.ndjson");
        let cut = text.find("\n{\"def\":{\"all\":[1010],").unwrap() + 1;
        let mut input = Input::new(NonZeroUsize::MIN);
        input.read(text[..cut].as_bytes(), None).unwrap();
        let modulo = input.env.name_map()["Nat.mod"];
        assert!(!input.env.contains_decl(modulo));
        let frozen = freeze(input).unwrap_or_else(|(e, _)| panic!("{e}"));
        assert!(!frozen.verdicts.1.contains_key(&modulo));
        assert!(!frozen.verdicts.1.is_empty() && frozen.verdicts.1.values().all(|&v| v));
        let thawed = thaw(&frozen, NonZeroUsize::MIN);
        assert!(!thawed.pooled_verdicts(frozen.verdicts.0).contains_key(&modulo));
    }
}
