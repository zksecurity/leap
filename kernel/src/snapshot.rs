//! Kernel-owned producer and loader for trusted stock-export bases.
//!
//! `create` ingests stock's export once and atomically replaces its base.
//! `load` validates and bulk-copies it, leaving all export-index maps and value
//! stores fresh. Snapshots are trusted local state, not an untrusted input format.
use crate::{
    arena::{Arena, Interner},
    env::{Decl, Environment, Hints, Identity, InductiveKind, Kind, NameKey, RecursorKind, Rule},
    flat::{self, Data, Image, *},
    parse::{
        Input,
        artifact::{Digest, decode_bootstrap_registry, encode_bootstrap_registry},
    },
    scope_backend::{Meta, Storage, TermHints},
    storage::{Base, Map, StableHash, table},
    term::{Node, Terms, Univ, Universes, level_record},
};
use num_bigint::BigUint;
use std::{
    fs::{self, File, OpenOptions},
    io::{self, BufReader, BufWriter, Seek, Write},
    num::NonZeroUsize,
    path::{Path, PathBuf},
    sync::Arc,
};

#[path = "snapshot/pages.rs"]
mod pages;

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
pub fn write(input: &Input, export: &Path) -> io::Result<()> {
    input.ensure_quiescent()?;
    let source = flat::identity(export)?;
    let destination = path(export);
    write_image(&destination, |w| encode(input, &[], source, w), || {
        if flat::identity(export)? != source {
            return Err(io::Error::other("export changed while snapshotting"));
        }
        Ok(())
    })?;
    prune_bases(export)
}

fn write_image(
    destination: &Path,
    encode: impl FnOnce(BufWriter<File>) -> io::Result<BufWriter<File>>,
    before_rename: impl FnOnce() -> io::Result<()>,
) -> io::Result<()> {
    let mut temp = destination.as_os_str().to_os_string();
    temp.push(format!(".{}.tmp", std::process::id()));
    let temp = PathBuf::from(temp);
    let file = OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&temp)?;
    let mut staged = Staged { path: &temp, renamed: false };
    let result = (|| {
        encode(BufWriter::with_capacity(1 << 22, file))?
            .into_inner()
            .map_err(|e| e.into_error())?
            .sync_all()?;
        before_rename()?;
        fs::rename(&temp, destination)
    })();
    staged.renamed = result.is_ok();
    result
}

/// The temporary file of a base being written, removed unless it was renamed into place: on an error and on a panic
/// inside the encoder alike.
struct Staged<'a> {
    path: &'a Path,
    renamed: bool,
}

impl Drop for Staged<'_> {
    fn drop(&mut self) {
        if !self.renamed {
            let _ = fs::remove_file(self.path);
        }
    }
}

/// The bytes of a base file, for [`load_mapped`]: an 8-byte aligned mapping
/// of the file at [`path`] that does not change while the input lives.
pub type Backing = flat::Backing;

/// Load an existing base with fresh NDJSON indices (only anonymous name and
/// zero universe are predefined). This never reads or parses the export body.
/// The base file is copied into the heap; see [`load_mapped`].
pub fn load(export: &Path, threads: NonZeroUsize) -> io::Result<Input> {
    from_export_image(Image::read(&path(export), flat::identity(export)?)?, threads)
}

/// [`load`] from the caller's mapping of the base file at [`path`]: the term,
/// level, name and declaration records stay in the mapping and are decoded
/// when touched. The display-name index shares the same backing.
pub fn load_mapped(export: &Path, backing: Backing, threads: NonZeroUsize) -> io::Result<Input> {
    from_export_image(Image::load(backing, flat::identity(export)?)?, threads)
}

fn from_export_image(image: Arc<Image>, threads: NonZeroUsize) -> io::Result<Input> {
    if !image.bootstrap().is_empty() {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "expected an export base"));
    }
    from_image(image, threads)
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
    write_image(destination, |w| encode(input, &registry, BOOTSTRAP_SOURCE, w), || Ok(()))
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

/// A quiescent input's snapshot projection kept in memory: the declarations, names, terms, levels, module registry
/// and ownership that [`write_bootstrap`] writes and [`load_bootstrap_mapped`] reads back, without the codec, and no
/// export indices, value stores or traversal caches. It keeps every native module identity named, as a fork of the
/// input would, where an image keeps those of its sections. Nothing mutates it; every input [`thaw`] makes reads its tables:
/// an image's records through one decode cache, the values written since as sealed chunks, and a copy of each map's
/// entries since the image.
pub struct Frozen {
    nodes: Base<Node>,
    meta: Base<Meta>,
    hints: Option<Arc<crate::hint_index::HintIndex>>,
    free_names: crate::verified_cache::Cache,
    levels: Base<Univ>,
    level_map: Map<Univ, u32>,
    names: Base<Arc<str>>,
    name_keys: Base<NameKey>,
    name_map: Map<Arc<str>, crate::term::Name>,
    name_intern: Map<NameKey, crate::term::Name>,
    decls: Map<crate::term::Name, Arc<Decl>>,
    views: crate::parse::FrozenViews,
    count: usize,
}

/// Freeze `input`, which must be quiescent ([`Input::ensure_quiescent`]) and not an import root's, and which no fork
/// or checking family may hold: what [`write_bootstrap`] would write of it, kept in memory. A refused input comes back
/// unchanged.
pub fn freeze(input: Input) -> Result<Arc<Frozen>, (io::Error, Input)> {
    freeze_within(input, crate::parse::pages::LIMIT)
}

/// [`freeze`], giving the base fresh image caches when the shared ones hold more than `budget` decoded bytes.
fn freeze_within(mut input: Input, budget: usize) -> Result<Arc<Frozen>, (io::Error, Input)> {
    if let Err(error) = input.ensure_quiescent() {
        return Err((error, input));
    }
    if input.in_module() {
        return Err((io::Error::other("freezing an input inside a module"), input));
    }
    // Every refusal before anything is sealed: a refused input keeps its rewind floor.
    let t = &input.t;
    if t.scope.nodes.leased() || t.scope.meta.leased() || t.u.levels.leased() || t.u.map.leased() || input.env.held() {
        return Err((io::Error::other("freezing an input that a fork or a checking family holds"), input));
    }
    let held = || io::Error::other("freezing an input that a fork or a checking family holds");
    let Some(nodes) = input.t.scope.nodes.seal_shared() else { return Err((held(), input)) };
    let Some(meta) = input.t.scope.meta.seal_shared() else { return Err((held(), input)) };
    let Some(levels) = input.t.u.levels.seal_shared() else { return Err((held(), input)) };
    let Some(level_map) = input.t.u.map.frozen_map() else { return Err((held(), input)) };
    let Some((names, name_keys, name_map, name_intern, decls)) = input.env.freeze_tables() else {
        return Err((held(), input));
    };
    let views = input.freeze_views();
    let mut frozen = Frozen {
        nodes,
        meta,
        hints: input.t.scope.hints.packed.clone(),
        free_names: input.t.scope.free_names.fork(),
        levels,
        level_map,
        names,
        name_keys,
        name_map,
        name_intern,
        decls,
        views,
        count: input.count,
    };
    // The input's own handles are gone before the caches are weighed: only other inputs' readers count.
    drop(input);
    // Nothing is evicted from a cache other inputs read: past the budget, the new base reads its image through
    // fresh caches, and the old ones end with the inputs reading them.
    if frozen.shared_page_bytes() > budget {
        frozen.renew_pages();
    }
    Ok(Arc::new(frozen))
}

impl Frozen {
    /// The bytes decoded in this base's image caches that other inputs read through too.
    fn shared_page_bytes(&self) -> usize {
        self.nodes.shared_page_bytes()
            + self.meta.shared_page_bytes()
            + self.levels.shared_page_bytes()
            + self.names.shared_page_bytes()
            + self.name_keys.shared_page_bytes()
            + self.level_map.shared_page_bytes()
            + self.name_map.shared_page_bytes()
            + self.name_intern.shared_page_bytes()
            + self.decls.shared_page_bytes()
    }
    fn renew_pages(&mut self) {
        self.nodes.renew_pages();
        self.meta.renew_pages();
        self.levels.renew_pages();
        self.names.renew_pages();
        self.name_keys.renew_pages();
        self.level_map.renew_pages();
        self.name_map.renew_pages();
        self.name_intern.renew_pages();
        self.decls.renew_pages();
    }
}

/// A fresh input over `base`: what [`load_bootstrap_mapped`] gives for the image [`write_bootstrap`] would write of
/// the frozen input, the same handles and declarations, with `threads` checking threads. Inputs thawed from one base
/// are independent of each other and of it.
pub fn thaw(base: &Arc<Frozen>, threads: NonZeroUsize) -> Input {
    let mut terms = Terms::new();
    terms.scope = Storage {
        nodes: Arena::from_base(base.nodes.share()),
        meta: Arena::from_base(base.meta.share()),
        hints: TermHints { packed: base.hints.clone(), ..TermHints::default() },
        free_names: base.free_names.fork(),
        ..Storage::default()
    };
    terms.u = Universes { levels: Arena::from_base(base.levels.share()), map: Interner::from_base(base.level_map.clone()) };
    let mut input = Input::new(threads);
    input.t = terms;
    input.env = Environment::from_loaded(
        Arena::from_base(base.names.share()),
        Arena::from_base(base.name_keys.share()),
        base.name_map.clone(),
        base.name_intern.clone(),
        base.decls.clone(),
    );
    input.count = base.count;
    input.thaw_views(&base.views);
    input
}

/// An import root's input over `base` ([`thaw`], as [`load_bootstrap_mapped_root`] loads a root's).
pub fn thaw_root(base: &Arc<Frozen>, threads: NonZeroUsize) -> Input {
    thaw(base, threads).into_root()
}

fn from_image(image: Arc<Image>, threads: NonZeroUsize) -> io::Result<Input> {
    let nodes = Arena::from_base(base(image.clone(), image.records(NODES), decode_node));
    let meta = Arena::from_base(base(image.clone(), image.records(META), decode_meta));
    let hints = crate::hint_index::HintIndex::new(image.clone());
    let levels = Arena::from_base(base(
        image.clone(),
        image.records(LEVELS),
        decode_level,
    ));
    let level_map = Map::from_mapped_hash(
        base(image.clone(), image.records(LEVELS), decode_level_entry),
        crate::storage::packed::HashSlots::new(&image, LEVEL_TABLE),
    );
    let mut terms = Terms::new();
    terms.scope = Storage {
        nodes,
        meta,
        hints: TermHints::from_packed(hints),
        ..Storage::default()
    };
    for pair in image.u32s(FREE_NAMES).chunks_exact(2) {
        terms.scope.free_names.insert((pair[0], 0, 0), pair[1]);
    }
    terms.u = Universes {
        levels,
        map: Interner::from_base(level_map),
    };
    let names = Arena::from_base(base(
        image.clone(),
        image.records(NAMES),
        decode_display,
    ));
    let name_keys = Arena::from_base(base(image.clone(), image.records(NAMES), decode_name));
    let name_map = Map::from_mapped_hash(
        base(image.clone(), image.records(NAMES), decode_display_entry),
        crate::storage::packed::HashSlots::new(&image, DISPLAY_TABLE),
    );
    let name_intern = Map::from_mapped_hash(
        base(image.clone(), image.records(NAMES), decode_name_entry),
        crate::storage::packed::HashSlots::new(&image, NAME_TABLE),
    );
    let decls = Map::from_dense(
        base(image.clone(), image.records(DECLS), decode_decl_entry),
        image.index(DECL_INDEX),
    );
    let mut input = Input::new(threads);
    input.t = terms;
    input.env = Environment::from_loaded(names, name_keys, name_map, name_intern, decls);
    input.count = image.count;
    Ok(input)
}

fn base<T: pages::Footprint>(image: Arc<Image>, len: usize, decode: fn(&Image, usize) -> T) -> Base<T> {
    Base::from_packed(len, crate::storage::packed::Pages::new(image, len, decode, pages::decoded_bytes::<T>))
}

fn record(image: &Image, section: usize, width: usize, i: usize) -> &[u32] {
    let start = i.checked_mul(width).expect("record offset overflow");
    &image.u32s(section)[start..start + width]
}
fn bytes(image: &Image, lo: u32, hi: u32, len: u32) -> &[u8] {
    let offset = usize::try_from((lo as u64) | (hi as u64) << 32).expect("byte offset overflow");
    &image.bytes()[offset
        ..offset
            .checked_add(len as usize)
            .expect("byte range overflow")]
}
fn words(image: &Image, offset: u32, len: u32) -> &[u32] {
    &image.u32s(WORDS)[offset as usize..offset as usize + len as usize]
}
const NODE_ESC_BIT: u32 = 1 << 31;
const META_ESC_BIT: u32 = 1 << 31;
const META_POLY_BIT: u32 = 1 << 30;
const META_MASK_BITS: u32 = (1 << 30) - 1;

fn decode_node(image: &Image, i: usize) -> Node {
    let r = record(image, NODES, 3, i);
    let (tag, a, b, c) = if r[0] & NODE_ESC_BIT == 0 {
        (r[0], r[1], r[2], 0)
    } else {
        assert_eq!(r[2], 0, "invalid escaped base node padding");
        let e = record(image, NODES_ESC, 3, r[1] as usize);
        (r[0] & !NODE_ESC_BIT, e[0], e[1], e[2])
    };
    match tag {
        0 => Node::Bound(a),
        1 => Node::Free(a),
        2 => Node::Sort(a),
        3 => Node::Const(a, crate::term::universe_args(words(image, b, c))),
        4 => Node::App(a, b),
        5 => Node::Lam(a, b),
        6 => Node::Pi(a, b),
        7 => Node::Let(a, b, c),
        8 => Node::Proj(a, b, c),
        9 => Node::Nat(Arc::new(BigUint::from_bytes_le(bytes(image, a, b, c)))),
        10 => Node::Str(Arc::new(
            String::from_utf8(bytes(image, a, b, c).to_vec()).expect("base literal UTF-8"),
        )),
        _ => panic!("invalid base node tag"),
    }
}
fn decode_meta(image: &Image, i: usize) -> Meta {
    let w = image.u32s(META)[i];
    if w & META_ESC_BIT == 0 {
        let mask = (w & META_MASK_BITS) as u64;
        let loose = (64 - mask.leading_zeros()) as u64;
        Meta::new(loose, mask, 0, w & META_POLY_BIT != 0)
    } else {
        let idx = (w & !META_ESC_BIT) as usize;
        let start = idx.checked_mul(3).expect("meta escape offset overflow");
        let m = &image.u64s(META_ESC)[start..start + 3];
        assert!(m[2] >> 33 == 0, "invalid metadata flags");
        Meta::new(m[0], m[1], m[2] as u32, m[2] >> 32 != 0)
    }
}
fn decode_level(image: &Image, i: usize) -> Univ {
    let r = record(image, LEVELS, 3, i);
    match r[0] {
        0 => Univ::Zero,
        1 => Univ::Param(r[1]),
        2 => Univ::Succ(r[1]),
        3 => Univ::Max(r[1], r[2]),
        4 => Univ::IMax(r[1], r[2]),
        _ => panic!("invalid base level tag"),
    }
}
fn decode_level_entry(image: &Image, i: usize) -> (Univ, u32) {
    (decode_level(image, i), i as u32)
}
fn decode_name(image: &Image, i: usize) -> NameKey {
    let r = record(image, NAMES, 8, i);
    match r[0] {
        0 => NameKey::Root,
        1 => NameKey::Str(
            r[1],
            std::str::from_utf8(bytes(image, r[2], r[3], r[4]))
                .expect("base name UTF-8")
                .into(),
        ),
        2 => NameKey::Num(r[1], BigUint::from_bytes_le(bytes(image, r[2], r[3], r[4]))),
        _ => panic!("invalid base name tag"),
    }
}
fn decode_name_entry(image: &Image, i: usize) -> (NameKey, u32) {
    (decode_name(image, i), i as u32)
}
fn decode_display(image: &Image, i: usize) -> Arc<str> {
    let r = record(image, NAMES, 8, i);
    std::str::from_utf8(bytes(image, r[5], r[6], r[7]))
        .expect("base display UTF-8")
        .into()
}
fn decode_display_entry(image: &Image, i: usize) -> (Arc<str>, u32) {
    (decode_display(image, i), i as u32)
}
fn decode_decl_entry(image: &Image, i: usize) -> (u32, Arc<Decl>) {
    let r = record(image, DECLS, 8, i);
    let p = words(image, r[6], r[7]);
    let kind = match r[4] {
        0 => Kind::Axiom,
        1 => Kind::Definition {
            value: p[0],
            hints: match p[1] {
                0 => Hints::Opaque,
                1 => Hints::Abbrev,
                2 => Hints::Regular(p[2]),
                _ => panic!("invalid base hint tag"),
            },
        },
        2 => Kind::Opaque,
        3 => Kind::Inductive(Box::new(crate::env::InductiveKind {
            params: p[0] as usize,
            indices: p[1] as usize,
            recursive: p[2] != 0,
            reflexive: p[7] != 0,
            nested: p[8] as usize,
            ctors: words(image, p[3], p[4]).to_vec(),
            all: words(image, p[5], p[6]).to_vec(),
            result: p[9],
            index: p[10],
        })),
        4 => Kind::Constructor {
            induct: p[0],
            params: p[1],
            fields: p[2],
        },
        5 => {
            let mut rules = Vec::with_capacity(p[7] as usize);
            for rule in words(
                image,
                p[6],
                p[7].checked_mul(3).expect("rule count overflow"),
            )
            .chunks_exact(3)
            {
                rules.push(Rule {
                    ctor: rule[0],
                    nfields: rule[1] as usize,
                    rhs: rule[2],
                });
            }
            Kind::Recursor(Box::new(crate::env::RecursorKind {
                params: p[0] as usize,
                indices: p[1] as usize,
                motives: p[2] as usize,
                minors: p[3] as usize,
                k: p[4] != 0,
                induct: p[5],
                rules,
            }))
        }
        6 => Kind::Quot(Box::new(
            String::from_utf8(bytes(image, p[0], p[1], p[2]).to_vec())
                .expect("base quotient UTF-8"),
        )),
        _ => panic!("invalid base declaration tag"),
    };
    let prefix = match r[4] { 0 | 2 => 0, 1 | 4 | 6 => 3, 3 => 11, 5 => 8, _ => unreachable!() };
    let identity = &p[prefix..];
    let identity = match identity[0] {
        0 => None,
        1 | 2 => Some(Arc::new(Identity::Body { value: identity[1], theorem: identity[0] == 2 })),
        5 => Some(Arc::new(Identity::theorem(
            identity[1..5].iter().fold(0u128, |f, &w| f << 32 | w as u128),
        ))),
        3 => Some(Arc::new(Identity::Inductive(Box::new(crate::env::InductiveIdentity {
            params: identity[1] as usize, indices: identity[2] as usize,
            nested: identity[3] as usize, recursive: identity[4] != 0, reflexive: identity[5] != 0,
            ctors: words(image, identity[6], identity[7]).to_vec(),
            all: words(image, identity[8], identity[9]).to_vec(),
            unsafe_: identity[10] != 0,
        })))),
        4 => Some(Arc::new(Identity::Constructor {
            induct: identity[1], params: identity[2], fields: identity[3], unsafe_: identity[4] != 0,
        })),
        _ => panic!("invalid declaration identity tag"),
    };
    assert!(r[5] & !3 == 0, "invalid declaration flags");
    (
        r[0],
        Arc::new(Decl {
            name: r[0],
            params: crate::expr_ast::UniverseArgs::from_slice(words(image, r[1], r[2])),
            ty: r[3],
            kind,
            unsafe_: r[5] & 1 != 0,
            partial: r[5] & 2 != 0,
            identity,
        }),
    )
}

struct Pools {
    words_base: u32,
    bytes_base: u64,
    words: Vec<u32>,
    bytes: Vec<u8>,
}
fn narrow(n: usize) -> u32 {
    u32::try_from(n).expect("snapshot exceeds u32 representation")
}
impl Pools {
    fn new(words_base: u32, bytes_base: u64) -> Self {
        Self { words_base, bytes_base, words: Vec::new(), bytes: Vec::new() }
    }
    fn words_pos(&self) -> u32 {
        self.words_base
            .checked_add(narrow(self.words.len()))
            .expect("snapshot exceeds u32 representation")
    }
    fn words(&mut self, words: &[u32]) -> (u32, u32) {
        let start = self.words_pos();
        self.words.extend_from_slice(words);
        self.words_pos();
        (start, narrow(words.len()))
    }
    fn bytes(&mut self, bytes: &[u8]) -> [u32; 3] {
        let offset = self
            .bytes_base
            .checked_add(self.bytes.len() as u64)
            .expect("snapshot bytes overflow");
        self.bytes.extend_from_slice(bytes);
        [offset as u32, (offset >> 32) as u32, narrow(bytes.len())]
    }
}

/// If every core table of `input` shares one immutable flat image prefix (a loaded base extended with overlays),
/// return that image so [`encode`] can copy its unchanged prefix sections as bytes without decoding them.
fn shared_base_image(input: &Input) -> Option<&Arc<Image>> {
    let (img, n_nodes) = input.t.nodes.image_prefix()?;
    let (m_img, n_meta) = input.t.meta.image_prefix()?;
    let (l_img, n_levels) = input.t.u.levels.image_prefix()?;
    let (nm_img, n_names) = input.env.names().image_prefix()?;
    let (nk_img, n_name_keys) = input.env.name_keys().image_prefix()?;
    let (d_img, n_decls) = input.env.decls().image_prefix()?;
    if Arc::ptr_eq(img, m_img)
        && Arc::ptr_eq(img, l_img)
        && Arc::ptr_eq(img, nm_img)
        && Arc::ptr_eq(img, nk_img)
        && Arc::ptr_eq(img, d_img)
        && n_nodes == img.records(NODES)
        && n_meta == img.records(META)
        && n_levels == img.records(LEVELS)
        && n_names == img.records(NAMES)
        && n_name_keys == img.records(NAMES)
        && n_decls == img.records(DECLS)
        && input.t.hints.packed.as_ref().is_some_and(|h| Arc::ptr_eq(h.image(), img))
    {
        Some(img)
    } else {
        None
    }
}

fn encode_decl_record(name: u32, d: &Decl, pool: &mut Pools) -> [u32; 8] {
    let (ps, nps) = pool.words(&d.params);
    let (kind, mut payload) = match &d.kind {
        Kind::Axiom => (0, vec![]),
        Kind::Opaque => (2, vec![]),
        Kind::Definition { value, hints } => {
            let (tag, height) = match hints {
                Hints::Opaque => (0, 0),
                Hints::Abbrev => (1, 0),
                Hints::Regular(h) => (2, *h),
            };
            (1, vec![*value, tag, height])
        }
        Kind::Inductive(ind) => {
            let (cs, ncs) = pool.words(&ind.ctors);
            let (all, nall) = pool.words(&ind.all);
            (
                3,
                vec![
                    narrow(ind.params),
                    narrow(ind.indices),
                    ind.recursive as u32,
                    cs,
                    ncs,
                    all,
                    nall,
                    ind.reflexive as u32,
                    narrow(ind.nested),
                    ind.result,
                    ind.index,
                ],
            )
        }
        Kind::Constructor {
            induct,
            params,
            fields,
        } => (4, vec![*induct, *params, *fields]),
        Kind::Recursor(rec) => {
            let offset = pool.words_pos();
            for rule in &rec.rules {
                pool.words
                    .extend_from_slice(&[rule.ctor, narrow(rule.nfields), rule.rhs]);
            }
            pool.words_pos();
            (
                5,
                vec![
                    narrow(rec.params),
                    narrow(rec.indices),
                    narrow(rec.motives),
                    narrow(rec.minors),
                    rec.k as u32,
                    rec.induct,
                    offset,
                    narrow(rec.rules.len()),
                ],
            )
        }
        Kind::Quot(s) => (6, pool.bytes(s.as_bytes()).to_vec()),
    };
    match d.identity.as_deref() {
        None => payload.push(0),
        Some(Identity::Body { value, theorem }) => payload.extend_from_slice(&[if *theorem { 2 } else { 1 }, *value]),
        Some(Identity::Theorem { fingerprint }) => {
            let fp = Identity::fingerprint_u128(*fingerprint);
            payload.extend_from_slice(&[
                5, (fp >> 96) as u32, (fp >> 64) as u32, (fp >> 32) as u32, fp as u32,
            ]);
        }
        Some(Identity::Inductive(ind)) => {
            let (cs, ncs) = pool.words(&ind.ctors);
            let (all, nall) = pool.words(&ind.all);
            payload.extend_from_slice(&[3, narrow(ind.params), narrow(ind.indices), narrow(ind.nested),
                ind.recursive as u32, ind.reflexive as u32, cs, ncs, all, nall, ind.unsafe_ as u32]);
        }
        Some(Identity::Constructor { induct, params, fields, unsafe_ }) =>
            payload.extend_from_slice(&[4, *induct, *params, *fields, *unsafe_ as u32]),
    }
    let (payload, n) = pool.words(&payload);
    [
        name,
        ps,
        nps,
        d.ty,
        kind,
        d.unsafe_ as u32 | (d.partial as u32) << 1,
        payload,
        n,
    ]
}

fn hashes_from_base_table(old_table: &[u64], base_len: usize, total_len: usize) -> Vec<u32> {
    let mut hashes = vec![0u32; total_len];
    let mut seen_bits = vec![0u64; base_len.div_ceil(64)];
    let mut seen = 0usize;
    for &entry in old_table {
        if entry != 0 {
            let id = (entry as u32).checked_sub(1).expect("invalid base table slot") as usize;
            assert!(id < base_len, "base table id out of range");
            let mask = 1u64 << (id & 63);
            assert!(seen_bits[id >> 6] & mask == 0, "duplicate base table id");
            seen_bits[id >> 6] |= mask;
            hashes[id] = (entry >> 32) as u32;
            seen += 1;
        }
    }
    assert_eq!(seen, base_len, "incomplete base hash table");
    hashes
}

#[inline]
fn old_hint_key(nk: u32, old_nodes: u32, node_count: u32, old_names: u32, name_count: u32) -> Option<u32> {
    if nk < old_nodes {
        Some(nk)
    } else if nk >= node_count && nk < node_count + old_names {
        Some(old_nodes + (nk - node_count))
    } else if nk == node_count + name_count {
        Some(old_nodes + old_names)
    } else {
        None
    }
}

/// Stream the `total_keys + 1` prefix-sum offsets of `HINT_TABLE` directly to `out` in 64 KiB chunks,
/// avoiding a multi-hundred-MiB in-memory `Vec<u32>` during restage.
fn stream_hint_table<W: Write + Seek>(
    out: &mut flat::Writer<W>,
    total_keys: usize,
    mut bucket_len: impl FnMut(u32) -> u32,
) -> io::Result<u32> {
    const CHUNK: usize = 16_384;
    let mut buf = Vec::with_capacity(CHUNK);
    let mut offset = 0u32;
    for nk in 0..total_keys as u32 {
        buf.push(offset);
        if buf.len() == CHUNK {
            out.u32s(HINT_TABLE, &buf)?;
            buf.clear();
        }
        offset = offset.checked_add(bucket_len(nk)).expect("hint index exhausted");
    }
    buf.push(offset);
    out.u32s(HINT_TABLE, &buf)?;
    Ok(offset)
}

/// Write `input` as a base to `w`, from `source`, with `bootstrap` as its replay registry (empty for an export's
/// base): the one encoder of every base. When `input` extends a loaded flat image, its unchanged prefix sections are
/// copied verbatim as bytes without decoding old records; only newly added suffix records are encoded.
fn encode<W: Write + Seek>(input: &Input, bootstrap: &[u8], source: (u64, u64), w: W) -> io::Result<W> {
    let mut out = flat::Writer::new(w)?;
    let base_img = shared_base_image(input);
    let mut pool = match base_img {
        Some(img) => Pools::new(narrow(img.records(WORDS)), img.records(BYTES) as u64),
        None => Pools::new(0, 0),
    };

    // Section 1: NODES, and Section 2: NODES_ESC.
    // The canonical free-variable node of each variable, so that a loaded
    // input interns locals onto the same nodes as the input it was saved from.
    let mut free_names = Vec::new();
    let (nodes_start, mut nodes_esc_count) = match base_img {
        Some(img) => {
            out.put(NODES, img.section_bytes(NODES))?;
            for pair in img.u32s(FREE_NAMES).chunks_exact(2) {
                if input.t.scope.free_names.get(&(pair[0], 0, 0)) == Some(pair[1]) {
                    free_names.extend_from_slice(pair);
                }
            }
            (img.records(NODES), narrow(img.records(NODES_ESC)))
        }
        None => (0, 0),
    };
    let mut nodes_esc: Vec<u32> = Vec::new();
    for i in nodes_start..input.t.nodes.len() {
        let (tag, a, b, c) = input.t.nodes.with_uncached(i, |node| match node {
            Node::Bound(a) => (0u32, *a, 0, 0),
            Node::Free(a) => {
                if input.t.scope.free_names.get(&(*a, 0, 0)) == Some(i as u32) {
                    free_names.extend_from_slice(&[*a, i as u32]);
                }
                (1, *a, 0, 0)
            }
            Node::Sort(a) => (2, *a, 0, 0),
            Node::Const(a, us) => {
                if us.is_empty() {
                    (3, *a, 0, 0)
                } else {
                    let (off, len) = pool.words(us);
                    (3, *a, off, len)
                }
            }
            Node::App(a, b) => (4, *a, *b, 0),
            Node::Lam(a, b) => (5, *a, *b, 0),
            Node::Pi(a, b) => (6, *a, *b, 0),
            Node::Let(a, b, c) => (7, *a, *b, *c),
            Node::Proj(a, b, c) => (8, *a, *b, *c),
            Node::Nat(n) => {
                let [a, b, c] = pool.bytes(&n.to_bytes_le());
                (9, a, b, c)
            }
            Node::Str(s) => {
                let [a, b, c] = pool.bytes(s.as_bytes());
                (10, a, b, c)
            }
        });
        if c == 0 {
            out.u32s(NODES, &[tag, a, b])?;
        } else {
            let esc = nodes_esc_count;
            nodes_esc_count = nodes_esc_count.checked_add(1).expect("node escape table overflow");
            nodes_esc.extend_from_slice(&[a, b, c]);
            out.u32s(NODES, &[tag | NODE_ESC_BIT, esc, 0])?;
        }
    }
    if let Some(img) = base_img {
        out.put(NODES_ESC, img.section_bytes(NODES_ESC))?;
    }
    out.u32s(NODES_ESC, &nodes_esc)?;
    drop(nodes_esc);

    // Section 3: META, and Section 4: META_ESC.
    let (meta_start, mut meta_esc_count) = match base_img {
        Some(img) => {
            out.put(META, img.section_bytes(META))?;
            (img.records(META), narrow(img.records(META_ESC)))
        }
        None => (0, 0),
    };
    let mut meta_esc: Vec<u64> = Vec::new();
    for i in meta_start..input.t.meta.len() {
        let m = input.t.meta.with_uncached(i, |m| *m);
        let loose = m.loose();
        let mask = m.mask();
        if m.free == 0 && mask <= META_MASK_BITS as u64 && loose == (64 - mask.leading_zeros()) as u64 {
            out.u32s(META, &[(mask as u32) | ((m.polymorphic as u32) << 30)])?;
        } else {
            assert!(meta_esc_count < META_ESC_BIT, "meta escape table overflow");
            out.u32s(META, &[META_ESC_BIT | meta_esc_count])?;
            meta_esc.extend_from_slice(&[loose, mask, m.free as u64 | (m.polymorphic as u64) << 32]);
            meta_esc_count += 1;
        }
    }
    if let Some(img) = base_img {
        out.put(META_ESC, img.section_bytes(META_ESC))?;
    }
    out.u64s(META_ESC, &meta_esc)?;
    drop(meta_esc);

    // Section 5: LEVELS.
    let total_levels = input.t.u.levels.len();
    let (levels_start, mut level_hashes) = match base_img {
        Some(img) => {
            out.put(LEVELS, img.section_bytes(LEVELS))?;
            let base_len = img.records(LEVELS);
            (base_len, hashes_from_base_table(img.u64s(LEVEL_TABLE), base_len, total_levels))
        }
        None => (0, vec![0u32; total_levels]),
    };
    for i in levels_start..total_levels {
        let level = input.t.u.levels.with_uncached(i, |l| *l);
        out.u32s(LEVELS, &level_record(level))?;
        level_hashes[i] = level.stable_hash();
    }

    // Section 6: NAMES.
    let total_names = input.env.names().len();
    let (names_start, mut name_hashes, mut display_hashes) = match base_img {
        Some(img) => {
            out.put(NAMES, img.section_bytes(NAMES))?;
            let base_len = img.records(NAMES);
            (
                base_len,
                hashes_from_base_table(img.u64s(NAME_TABLE), base_len, total_names),
                hashes_from_base_table(img.u64s(DISPLAY_TABLE), base_len, total_names),
            )
        }
        None => (0, vec![0u32; total_names], vec![0u32; total_names]),
    };
    for i in names_start..total_names {
        let (record, name_hash, display_hash) = input.env.name_keys().with_uncached(i, |key| {
            input.env.names().with_uncached(i, |display_str| {
                let (tag, pre, component) = match key {
                    NameKey::Root => (0, 0, [0, 0, 0]),
                    NameKey::Str(pre, s) => (1, *pre, pool.bytes(s.as_bytes())),
                    NameKey::Num(pre, n) => (2, *pre, pool.bytes(&n.to_bytes_le())),
                };
                let display = pool.bytes(display_str.as_bytes());
                (
                    [
                        tag,
                        pre,
                        component[0],
                        component[1],
                        component[2],
                        display[0],
                        display[1],
                        display[2],
                    ],
                    key.stable_hash(),
                    display_str.stable_hash(),
                )
            })
        });
        out.u32s(NAMES, &record)?;
        name_hashes[i] = name_hash;
        display_hashes[i] = display_hash;
    }

    // Section 7: DECLS.
    let mut written = 0usize;
    let mut decl_index = vec![0; total_names];
    if let Some(img) = base_img {
        let base_decls = img.u32s(DECLS);
        let base_count = img.records(DECLS);
        let decls = input.env.decls();
        let local = decls.sorted_local_entries();
        let (mut bi, mut li) = (0usize, 0usize);
        while bi < base_count || li < local.len() {
            while bi < base_count && decls.is_overridden_or_removed(&base_decls[bi * 8]) {
                bi += 1;
            }
            if bi < base_count && (li == local.len() || base_decls[bi * 8] < *local[li].0) {
                let rec = &base_decls[bi * 8..bi * 8 + 8];
                written += 1;
                decl_index[rec[0] as usize] = narrow(written);
                out.u32s(DECLS, rec)?;
                bi += 1;
            } else if li < local.len() {
                let (&name, d) = local[li];
                let rec = encode_decl_record(name, d, &mut pool);
                written += 1;
                decl_index[name as usize] = narrow(written);
                out.u32s(DECLS, &rec)?;
                li += 1;
            }
        }
    } else {
        input.env.decls().try_for_each_sorted_uncached(|name, d| -> io::Result<()> {
            let rec = encode_decl_record(*name, d, &mut pool);
            written += 1;
            decl_index[*name as usize] = narrow(written);
            out.u32s(DECLS, &rec)
        })?;
    }

    // Section 8: WORDS, and Section 9: BYTES.
    if let Some(img) = base_img {
        out.put(WORDS, img.section_bytes(WORDS))?;
    }
    out.u32s(WORDS, &pool.words)?;
    if let Some(img) = base_img {
        out.put(BYTES, img.section_bytes(BYTES))?;
    }
    out.put(BYTES, &pool.bytes)?;
    drop(pool);

    // Section 10: HINTS, and Section 11: HINT_TABLE.
    // Every hinted node, the base's and the input's own, under its key in the image written here.
    {
        let (node_count, name_count) = (narrow(input.t.nodes.len()), narrow(total_names));
        let total_keys = crate::hint_index::keys(node_count, name_count);
        if let Some(img) = base_img {
            let old_nodes = narrow(img.records(NODES));
            let old_names = narrow(img.records(NAMES));
            let old_dir = img.u32s(HINT_TABLE);
            let old_hints = img.u32s(HINTS);
            let mut new_entries: Vec<(u32, u64, u32)> = Vec::new();
            for (_, &head) in input.t.hints.heads.entries() {
                let mut next = Some(head);
                while let Some(id) = next {
                    let (key, fp) = input.t.nodes.with_uncached(id as usize, |node| {
                        (
                            crate::hint_index::key(node, node_count, name_count).expect("a hinted node of the image"),
                            crate::verified_node_eq::fingerprint(node),
                        )
                    });
                    new_entries.push((key, fp, id));
                    next = input.t.hints.previous.get(&id).copied();
                }
            }
            new_entries.sort_unstable_by_key(|&(key, hash, id)| (key, hash as u32, hash, std::cmp::Reverse(id)));
            let mut written_hints = 0u32;
            let mut ni = 0usize;
            for nk in 0..total_keys as u32 {
                let old_bucket = match old_hint_key(nk, old_nodes, node_count, old_names, name_count) {
                    Some(ok) => {
                        let lo = old_dir[ok as usize] as usize;
                        let hi = old_dir[ok as usize + 1] as usize;
                        &old_hints[lo * 2..hi * 2]
                    }
                    None => &[],
                };
                let mut ni_end = ni;
                while ni_end < new_entries.len() && new_entries[ni_end].0 == nk {
                    ni_end += 1;
                }
                if ni == ni_end {
                    if !old_bucket.is_empty() {
                        out.u32s(HINTS, old_bucket)?;
                        written_hints = written_hints
                            .checked_add((old_bucket.len() / 2) as u32)
                            .expect("hint index exhausted");
                    }
                } else if old_bucket.is_empty() {
                    for &(_, hash, id) in &new_entries[ni..ni_end] {
                        out.u32s(HINTS, &[hash as u32, id])?;
                    }
                    written_hints = written_hints
                        .checked_add((ni_end - ni) as u32)
                        .expect("hint index exhausted");
                } else {
                    let old_pairs = old_bucket.len() / 2;
                    let (mut oi, mut nj) = (0usize, ni);
                    while oi < old_pairs && nj < ni_end {
                        let (old_low, old_id) = (old_bucket[oi * 2], old_bucket[oi * 2 + 1]);
                        let (_, new_hash, new_id) = new_entries[nj];
                        let new_low = new_hash as u32;
                        let take_old = match old_low.cmp(&new_low) {
                            std::cmp::Ordering::Less => true,
                            std::cmp::Ordering::Greater => false,
                            std::cmp::Ordering::Equal => {
                                let old_hash = input.t.nodes.with_uncached(old_id as usize, crate::verified_node_eq::fingerprint);
                                (old_hash, std::cmp::Reverse(old_id)) <= (new_hash, std::cmp::Reverse(new_id))
                            }
                        };
                        if take_old {
                            out.u32s(HINTS, &[old_low, old_id])?;
                            oi += 1;
                        } else {
                            out.u32s(HINTS, &[new_low, new_id])?;
                            nj += 1;
                        }
                        written_hints = written_hints.checked_add(1).expect("hint index exhausted");
                    }
                    if oi < old_pairs {
                        out.u32s(HINTS, &old_bucket[oi * 2..])?;
                        written_hints = written_hints
                            .checked_add((old_pairs - oi) as u32)
                            .expect("hint index exhausted");
                    }
                    while nj < ni_end {
                        let (_, new_hash, new_id) = new_entries[nj];
                        out.u32s(HINTS, &[new_hash as u32, new_id])?;
                        nj += 1;
                        written_hints = written_hints.checked_add(1).expect("hint index exhausted");
                    }
                }
                ni = ni_end;
            }
            assert_eq!(ni, new_entries.len(), "a hinted node's key beyond the index");
            let mut dir_ni = 0usize;
            let dir_total = stream_hint_table(&mut out, total_keys, |nk| {
                let old_count = match old_hint_key(nk, old_nodes, node_count, old_names, name_count) {
                    Some(ok) => old_dir[ok as usize + 1] - old_dir[ok as usize],
                    None => 0,
                };
                let start = dir_ni;
                while dir_ni < new_entries.len() && new_entries[dir_ni].0 == nk {
                    dir_ni += 1;
                }
                old_count.checked_add((dir_ni - start) as u32).expect("hint index exhausted")
            })?;
            assert_eq!(dir_ni, new_entries.len(), "a hinted node's key beyond the index");
            assert_eq!(dir_total, written_hints, "hint directory total mismatch");
        } else {
            let mut ids: Vec<u32> = input.t.hints.packed.as_ref().map_or_else(Vec::new, |packed| packed.ids().collect());
            for (_, &head) in input.t.hints.heads.entries() {
                let mut next = Some(head);
                while let Some(id) = next {
                    ids.push(id);
                    next = input.t.hints.previous.get(&id).copied();
                }
            }
            let mut entries: Vec<(u32, u64, u32)> = ids.into_iter().map(|id| {
                input.t.nodes.with_uncached(id as usize, |node| {
                    let key = crate::hint_index::key(node, node_count, name_count).expect("a hinted node of the image");
                    (key, crate::verified_node_eq::fingerprint(node), id)
                })
            }).collect();
            entries.sort_unstable_by_key(|&(key, hash, id)| (key, hash as u32, hash, std::cmp::Reverse(id)));
            const HINT_CHUNK: usize = 16_384;
            let mut hint_buf = Vec::with_capacity(HINT_CHUNK);
            for &(_, hash, id) in &entries {
                hint_buf.push(hash as u32);
                hint_buf.push(id);
                if hint_buf.len() == HINT_CHUNK {
                    out.u32s(HINTS, &hint_buf)?;
                    hint_buf.clear();
                }
            }
            if !hint_buf.is_empty() {
                out.u32s(HINTS, &hint_buf)?;
            }
            let mut ei = 0usize;
            let dir_total = stream_hint_table(&mut out, total_keys, |nk| {
                let start = ei;
                while ei < entries.len() && entries[ei].0 == nk {
                    ei += 1;
                }
                (ei - start) as u32
            })?;
            assert_eq!(ei, entries.len(), "a hinted node's key beyond the index");
            assert_eq!(dir_total as usize, entries.len(), "hint directory total mismatch");
        }
    }
    out.u64s(LEVEL_TABLE, &table(&level_hashes))?;
    drop(level_hashes);
    out.u64s(NAME_TABLE, &table(&name_hashes))?;
    drop(name_hashes);
    out.u64s(DISPLAY_TABLE, &table(&display_hashes))?;
    drop(display_hashes);
    out.u32s(DECL_INDEX, &decl_index)?;
    drop(decl_index);
    out.u32s(FREE_NAMES, &free_names)?;
    drop(free_names);
    out.put(BOOTSTRAP, bootstrap)?;
    out.finish(input.count, source)
}

#[cfg(test)]
mod tests {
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
        let (_, root) = freeze(thaw_root(&frozen, NonZeroUsize::MIN)).map(|_| ()).unwrap_err();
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

    /// A base written into a sink that fails part way, or by an encoder that panics, leaves neither its temporary file
    /// nor anything under its name.
    #[test]
    fn a_failed_write_leaves_no_file() {
        let f = Fixture::new();
        let dir = f.0.parent().unwrap();
        let destination = dir.join("base");
        let temp = dir.join(format!("base.{}.tmp", std::process::id()));
        let failed = write_image(&destination, |mut w| {
            w.write_all(&[0; 4096])?;
            Err(io::Error::other("the sink failed"))
        }, || Ok(()));
        assert!(failed.is_err());
        assert!(!destination.exists() && !temp.exists());
        let panicked = std::panic::catch_unwind(|| write_image(&destination, |_| panic!("the encoder panicked"), || Ok(())));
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
            Kind::Inductive(Box::new(InductiveKind {
                params: 2,
                indices: 3,
                ctors: vec![prefix],
                recursive: true,
                reflexive: true,
                nested: 7,
                all: vec![prefix],
                result: 1,
                index: 0,
            })),
            Kind::Constructor {
                induct: prefix,
                params: 2,
                fields: 4,
            },
            Kind::Recursor(Box::new(RecursorKind {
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
            })),
            Kind::Quot(Box::new("lift".into())),
        ];
        for (i, kind) in kinds.into_iter().enumerate() {
            let name = input.env.name(&format!("decl{i}"));
            input
                .env
                .insert(Decl {
                    name,
                    params: crate::term::universe_args(&[prefix]),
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
                    params: crate::term::universe_args(&[p, s_name]),
                    ty: sort,
                    kind: Kind::Recursor(Box::new(RecursorKind {
                        params: 1,
                        indices: 0,
                        motives: 1,
                        minors: 1,
                        rules: vec![Rule { ctor: s_name, nfields: 2, rhs: c_empty }],
                        k: false,
                        induct: p,
                    })),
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
}
