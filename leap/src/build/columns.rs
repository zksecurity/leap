//! Artifacts as a pack carries them: the files of a group ([`encode`]), split into columns of like values, which zstd
//! compresses better and reads faster than the files: the imports with their artifacts as references to those of the group's files
//! before, the expression nodes of the Constants sections and the objects of the compacted regions field by field, with what
//! they refer to as [`References`], and everything else as it is. [`decode`] gives the same files
//! again, byte for byte, which a packer checks ([`encode`]).
//!
//! A group, little-endian: the number of files and each one's length (`u32`, `u64`), each column's length (`u64`), then the
//! columns. The [`Column::Layout`] column says per file what its bytes are, range after range, each range's coder and length.
use std::collections::HashMap;

/// The columns of a group, in the order they lie in it.
#[derive(Clone, Copy)]
#[repr(usize)]
enum Column {
    /// Each file's ranges: a coder's code and the range's length, then what the coder needs.
    Layout,
    /// Bytes as they are.
    Plain,
    /// Imports with their artifacts: each first seen in the group, as it lies in its file.
    Import,
    /// Runs of these imports, each run where it begins among the group's and how long it is.
    ImportRun,
    /// Names in a Constants section: how each one's prefix is told, with whether its last part is a number, the next
    /// symbol or an earlier one ([`NAME_NUMBER`], [`NAME_NEXT`]).
    NameShape,
    /// The prefixes of names, as [`References`] tell them.
    Prefix,
    /// The last parts of names: numbers, and symbols by how many come after them so far.
    Part,
    /// Tables of ascending numbers: how much each is above the one before.
    Step,
    /// Nodes: the shape of each, its kind with how each child is told.
    NodeShape,
    /// Applications: the function, and the argument, as [`References`] tell them.
    Function,
    Argument,
    /// Constants: name and universe list.
    Constant,
    ConstantLevels,
    /// Binders: name, what kind of binder when not a plain one, type, body.
    BinderName,
    BinderInfo,
    BinderType,
    BinderBody,
    /// The fields of the other nodes.
    Other,
    /// Objects: which of the group's headers each has, and each header the first time.
    Header,
    NewHeader,
    /// The sizes of arrays and strings.
    Size,
    /// The text of strings.
    Text,
    /// How each field that holds an object is told, and whether a name's hash is as computed.
    Field,
    /// Fields that point to an object of their region, as [`References`] tell them.
    Pointer,
    /// Fields that hold a small number.
    Boxed,
    /// What else objects hold, whole.
    Scalar,
}
const COLUMNS: usize = Column::Scalar as usize + 1;

/// The coders of a file's ranges.
const PLAIN: u8 = 0;
const IMPORTS: u8 = 1;
const NAMES: u8 = 2;
const NODES: u8 = 3;
const OBJECTS: u8 = 4;
const ASCENDING: u8 = 5;

/// A node of a Constants section, and a pair of words that belongs to one (`super::const_section`).
const NODE: usize = 8;
const NAME: usize = 16;
/// A name's shape, besides how its prefix is told: its last part is a number, or the first symbol that no name before has;
/// or its record is no such name's and follows whole.
const NAME_NUMBER: u8 = 1 << 2;
const NAME_NEXT: u8 = 1 << 3;
const NAME_WHOLE: u8 = 1 << 4;
/// Node opcodes (`crate::expr`'s) that columns of their own serve.
const CONST: u32 = 4;
const APP: u32 = 5;
const LAM: u32 = 6;
const PI: u32 = 7;
/// A node's shape: its kind in the lowest three bits, then two bits each on how its first and its second child are told
/// ([`Told`]), then whether a binder is no plain one. A node that is [`SHAPE_WHOLE`] has its five words in [`Column::Other`].
const SHAPE_WHOLE: u8 = 0;
const SHAPE_APP: u8 = 1;
const SHAPE_LAM: u8 = 2;
const SHAPE_PI: u8 = 3;
const SHAPE_CONST: u8 = 4;
const BINDER_INFO: u8 = 1 << 7;

/// How a node's child is told.
#[derive(Clone, Copy, PartialEq, Debug)]
#[repr(u8)]
enum Told {
    /// The latest node that is no other's child yet, which costs nothing more: most often a child is written right before
    /// its parent.
    Latest = 0,
    /// By how many others were referred to since it was last, which is no more than [`REACH`] references ago: a reference mostly repeats a
    /// recent one.
    Recent = 1,
    /// By how many nodes that are no other's child yet come after it, less than [`PENDING`].
    Pending = 2,
    /// By the distance to it: a node before the first of these [`References`], or one past [`PENDING`] or [`REACH`].
    Before = 3,
}

impl Told {
    fn of(bits: u8) -> Told {
        match bits & 3 { 0 => Told::Latest, 1 => Told::Recent, 2 => Told::Pending, _ => Told::Before }
    }
}

/// The most nodes that are no other's child yet that may come after one told as [`Told::Pending`], and the longest string of a name whose
/// hash is told as [`COMPUTED`]: following a reference moves those nodes, and computing a hash reads that string, so that without a bound
/// a small group could take a reader hours.
const PENDING: usize = 4096;
const HASHED: usize = 4096;
/// How many references ago the one may be that [`Told::Recent`] tells: a reader goes back over them.
const REACH: usize = 1 << 18;

/// The references among nodes that are written children first, as [`encode`] tells them and [`decode`] follows them: both
/// keep the nodes that are no other's child yet, in order, and the order in which the others were last referred to.
///
/// A recent one is found from the end of the times: most are near it.
#[derive(Default)]
struct References {
    /// The nodes written that no other referred to yet.
    pending: Vec<u32>,
    /// The references so far, by the time of each: the node, for the latest reference to it.
    times: Vec<u32>,
    /// The times that are the latest of their node, a bit each, and how many each [`SPAN`] of them has.
    latest: Vec<u64>,
    spans: Vec<u32>,
    room: usize,
    /// The time of the latest reference to each node, which the encoder alone keeps.
    time_of: HashMap<u32, u32>,
}

/// The place in `word` of the bit that `n` others are above: `word` has more than `n`.
#[inline]
fn nth_from_top(mut word: u64, n: u32) -> usize {
    for _ in 0..n { word &= !(1 << (63 - word.leading_zeros())); }
    63 - word.leading_zeros() as usize
}

/// How many words of bits a span has.
const SPAN: usize = 32;

impl References {
    /// About nodes to be written from here on, with `n` references at most.
    fn start(&mut self, n: usize) {
        self.pending.clear();
        self.times.clear();
        self.latest.clear();
        self.latest.resize(n / 64 + 1, 0);
        self.spans.clear();
        self.spans.resize(self.latest.len().div_ceil(SPAN), 0);
        self.room = n;
        self.time_of.clear();
    }

    /// The node `node` is written.
    #[inline]
    fn written(&mut self, node: u32) { self.pending.push(node); }

    /// `node` is referred to now.
    #[inline]
    fn refer(&mut self, node: u32) -> Result<(), String> {
        let time = self.times.len();
        if time >= self.room { return Err("more references than nodes have children".into()); }
        self.times.push(node);
        self.latest[time / 64] |= 1 << (time % 64);
        self.spans[time / 64 / SPAN] += 1;
        Ok(())
    }

    /// The time `time` is no node's latest any more.
    #[inline]
    fn past(&mut self, time: usize) {
        self.latest[time / 64] &= !(1 << (time % 64));
        self.spans[time / 64 / SPAN] -= 1;
    }

    /// How many nodes' latest times come after `time`.
    fn after(&self, time: usize) -> u32 {
        let (word, last) = (time / 64, self.times.len() / 64);
        let mut n = (self.latest[word] >> (time % 64) >> 1).count_ones();
        let span_end = ((word / SPAN + 1) * SPAN).min(last + 1);
        n += self.latest[(word + 1).min(span_end)..span_end].iter().map(|w| w.count_ones()).sum::<u32>();
        n + self.spans[word / SPAN + 1..].iter().sum::<u32>()
    }

    /// The latest time that `n` nodes' latest times come after: none past [`REACH`].
    #[inline]
    fn recent(&self, n: u32) -> Option<usize> {
        let first = self.times.len().saturating_sub(REACH);
        self.recent_from(first / 64, n).filter(|&time| time >= first)
    }

    /// [`References::recent`] in the words from `first` on.
    #[inline]
    fn recent_from(&self, first: usize, mut n: u32) -> Option<usize> {
        let mut word = self.times.len() / 64;
        // Back to the end of a span, then span after span, then within it.
        loop {
            let ones = self.latest[word].count_ones();
            if n < ones { return Some(64 * word + nth_from_top(self.latest[word], n)); }
            n -= ones;
            if word <= first { return None; }
            word -= 1;
            if word % SPAN == SPAN - 1 {
                while n >= self.spans[word / SPAN] {
                    n -= self.spans[word / SPAN];
                    word = word.checked_sub(SPAN).filter(|&word| word >= first)?;
                }
            }
        }
    }

    /// How `node`, a child of the node about to be written, is told: with the number that [`Told`] says.
    fn tell(&mut self, node: u32, next: u32) -> (Told, u32) {
        if self.pending.last() == Some(&node) {
            self.pending.pop();
            self.time_of.insert(node, self.times.len() as u32);
            self.refer(node).expect("room for the children");
            return (Told::Latest, 0);
        }
        let time = self.times.len() as u32;
        let told = match self.time_of.insert(node, time) {
            // Its old time stays its latest for both sides, before all that they reach.
            Some(last) if (time - last) as usize > REACH => (Told::Before, next - node),
            Some(last) => {
                let after = self.after(last as usize);
                self.past(last as usize);
                (Told::Recent, after)
            }
            None => match self.pending.iter().rev().take(PENDING).position(|&p| p == node) {
                Some(after) => {
                    self.pending.remove(self.pending.len() - 1 - after);
                    (Told::Pending, after as u32)
                }
                None => (Told::Before, next - node),
            },
        };
        self.refer(node).expect("room for the children");
        told
    }

    /// The node that [`References::tell`] told so.
    #[inline]
    fn follow(&mut self, told: Told, number: impl FnOnce() -> Result<u32, String>, next: u32) -> Result<u32, String> {
        let node = match told {
            Told::Latest => self.pending.pop().ok_or("a child before the first node")?,
            Told::Recent => {
                let time = self.recent(number()?).ok_or("a child less recent than all")?;
                let node = self.times[time];
                self.past(time);
                node
            }
            Told::Pending => {
                let after = number()? as usize;
                if after >= PENDING { return Err("a child before too many".into()); }
                let at = self.pending.len().checked_sub(after + 1).ok_or("a child before the first node")?;
                self.pending.remove(at)
            }
            Told::Before => next.checked_sub(number()?).ok_or("a child before the first node")?,
        };
        self.refer(node)?;
        Ok(node)
    }
}

/// How a field is told, after [`Told`]'s ways: as a number, or as the word it is.
const BOXED: u8 = 4;
const WHOLE: u8 = 5;
/// Whether a name's hash is what its parts give, or follows whole.
const COMPUTED: u8 = 6;
const GIVEN: u8 = 7;

/// A compacted region (`lean_rt::region`): its magic, and where its base address, the size of its data and its first
/// object are. The data begins with the word before the first object.
const REGION: &[u8; 5] = b"olean";
const REGION_BASE: usize = 80;
const REGION_SIZE: usize = 88;
const REGION_DATA: usize = 96;
const FIRST_OBJECT: usize = 104;
/// The tags of the objects that a region's coder takes apart. A constructor's tag is its number, its header tells its
/// size and how many of its fields hold objects.
const MAX_CONSTRUCTOR: u8 = 244;
const ARRAY: u8 = 246;
const STRING: u8 = 249;

/// An object's shape, by its header's word.
#[derive(Clone, Copy)]
enum Object {
    Constructor { fields: usize, scalars: usize },
    /// `Name.str` or `Name.num`: two fields, then the name's hash.
    Name,
    Array,
    String,
}

impl Object {
    /// None for one that the coder does not take apart: another tag, or a header with more than its tag's shape.
    fn of(header: u64) -> Option<Object> {
        let [0, 0, 0, 0, size0, size1, fields, tag] = header.to_le_bytes() else { return None };
        let size = usize::from(u16::from_le_bytes([size0, size1]));
        match tag {
            1 | 2 if size == 32 && fields == 2 => Some(Object::Name),
            0..=MAX_CONSTRUCTOR => {
                let scalars = size.checked_sub(8 + 8 * usize::from(fields))?;
                (size % 8 == 0).then_some(Object::Constructor { fields: fields.into(), scalars })
            }
            ARRAY if size == 0 && fields == 0 => Some(Object::Array),
            STRING if size == 0 && fields == 0 => Some(Object::String),
            _ => None,
        }
    }
}

fn u32_at(b: &[u8], at: usize) -> Option<u32> { Some(u32::from_le_bytes(b.get(at..at.checked_add(4)?)?.try_into().ok()?)) }
fn u64_at(b: &[u8], at: usize) -> Option<u64> { Some(u64::from_le_bytes(b.get(at..at.checked_add(8)?)?.try_into().ok()?)) }

fn put(out: &mut Vec<u8>, mut x: u64) {
    while x >= 0x80 {
        out.push(x as u8 | 0x80);
        x >>= 7;
    }
    out.push(x as u8);
}

/// A signed number as an unsigned one, small when it is near zero.
fn zigzag(x: i64) -> u64 { ((x << 1) ^ (x >> 63)) as u64 }
fn unzigzag(x: u64) -> i64 { (x >> 1) as i64 ^ -((x & 1) as i64) }

/// The ranges of an artifact's file that a coder other than [`PLAIN`] takes, in order, none overlapping another.
struct Range {
    coder: u8,
    at: usize,
    len: usize,
    /// Of nodes: how many pairs of words come before them.
    pairs: usize,
}

/// Where the coded ranges of the artifact (or its prefix) `file` lie: none in a file of another form.
fn ranges(file: &[u8]) -> Vec<Range> {
    let mut out = Vec::new();
    if !file.starts_with(crate_magic()) { return out; }
    let read = (|| -> Option<()> {
        let header = u32_at(file, 12)? as usize;
        let (imports, end) = import_list(file, header)?;
        out.push(Range { coder: IMPORTS, at: imports, len: end - imports, pairs: 0 });
        // The directory ends the header: its count, then an entry each of section, offset, length and hash.
        let count = u32_at(file, end)? as usize;
        if count.checked_mul(56).and_then(|n| n.checked_add(end + 8)) != Some(header) { return None; }
        for i in 0..count {
            let entry = end + 8 + 56 * i;
            let section = u32_at(file, entry)?;
            let at = usize::try_from(u64_at(file, entry + 8)?).ok()?;
            let len = usize::try_from(u64_at(file, entry + 16)?).ok()?.min(file.len().saturating_sub(at));
            // A prefix ends before its last sections begin.
            let Some(bytes) = file.get(at..at + len) else { continue };
            match section {
                1 => constants(bytes, at, &mut out),
                3 | 6 | 8 => out.extend(region(bytes).map(|len| Range { coder: OBJECTS, at, len, pairs: 0 })),
                _ => {}
            }
        }
        Some(())
    })();
    assert!(read.is_some(), "an artifact with a header of another layout");
    out.sort_by_key(|r| r.at);
    out.retain(|r| r.len > 0);
    let apart = out.first().is_none_or(|r| r.at >= 8) && out.windows(2).all(|w| w[0].at + w[0].len <= w[1].at);
    if !apart { out.clear(); }
    out
}

fn crate_magic() -> &'static [u8] { b"leapmod\0" }

/// Where the direct imports with their artifacts (`crate::artifact::Imports`) begin and end in an artifact's header of `header` bytes.
fn import_list(file: &[u8], header: usize) -> Option<(usize, usize)> {
    // The header: magic, version, length, Lean's version, the origin, the base's hash; the module's name; its direct
    // imports, each a name and its visibility; then the hash of the import closure, whether a stand-in is in it, and how many
    // direct imports have an artifact outside the toolchain.
    let string = |at: usize| Some((at + 4 + u32_at(file, at)? as usize).next_multiple_of(8));
    let mut at = string(MODULE_AT)?;
    let direct = u32_at(file, at)?;
    at += 4;
    for _ in 0..direct { at = string(at + 4)?; }
    at += 32 + 4;
    let count = u32_at(file, at)?;
    let imports = at + 4;
    at = imports;
    for _ in 0..count { at = import_end(file, at)?.next_multiple_of(8); }
    (at <= header).then_some((imports, at))
}

/// Where the module's name lies in an artifact's header.
const MODULE_AT: usize = 0x58;

/// Where the import at `at` ends: its hash, whether it is a stand-in, its name. Zeros follow it up to a
/// multiple of 8 in its file.
fn import_end(file: &[u8], at: usize) -> Option<usize> {
    let name = at + 36;
    Some(name + 4 + u32_at(file, name)? as usize).filter(|&end| end <= file.len())
}

/// The ranges of the Constants section, of which its file has `bytes` at `at`: its names, the ends of its symbols, the
/// places of its constants' records and its nodes (`super::const_section`).
fn constants(bytes: &[u8], at: usize, out: &mut Vec<Range>) {
    let word = |i: usize| u32_at(bytes, 8 + 4 * i).map(|x| x as usize);
    for (coder, from, count, width) in [(NAMES, 17, 4, NAME), (ASCENDING, 18, 5, 4), (ASCENDING, 20, 1, 4)] {
        let (Some(from), Some(count)) = (word(from), word(count)) else { return };
        let Some(len) = count.checked_mul(width).filter(|len| len.checked_add(from).is_some_and(|end| end <= bytes.len())) else { continue };
        if coder == ASCENDING && !ascending(&bytes[from..from + len]) { continue; }
        out.push(Range { coder, at: at + from, len, pairs: 0 });
    }
    // The nodes that no proof alone has, right after their pairs. Those of the proofs are in no pack's prefix.
    let (Some(first), Some(pairs), Some(nodes), Some(count)) = (word(32), word(30), word(29), word(12)) else { return };
    let Some(end) = count.checked_mul(NODE).and_then(|n| nodes.checked_add(n)).filter(|&end| end <= bytes.len()) else { return };
    if pairs.checked_mul(NODE).and_then(|n| first.checked_add(n)) == Some(nodes) && pairs_in_order(&bytes[nodes..end], pairs) {
        out.push(Range { coder: NODES, at: at + first, len: end - first, pairs });
    }
}

/// Whether the numbers (`u32`) of `bytes` never descend.
fn ascending(bytes: &[u8]) -> bool {
    bytes.chunks_exact(4).map(|b| u32::from_le_bytes(b.try_into().expect("4 bytes"))).is_sorted()
}

/// The files `files` as one group, which [`decode`]s to them.
pub(crate) fn encode(files: &[&[u8]]) -> Vec<u8> {
    let mut columns: [Vec<u8>; COLUMNS] = std::array::from_fn(|_| Vec::new());
    let mut imports: HashMap<&[u8], u64> = HashMap::new();
    let mut headers: HashMap<u64, u64> = HashMap::new();
    for file in files {
        let ranges = ranges(file);
        let mut at = 0;
        for r in &ranges {
            plain(&mut columns, &file[at..r.at]);
            let bytes = &file[r.at..r.at + r.len];
            columns[Column::Layout as usize].push(r.coder);
            put(&mut columns[Column::Layout as usize], r.len as u64);
            match r.coder {
                IMPORTS => encode_imports(&mut columns, file, r.at..r.at + r.len, &mut imports),
                NAMES => encode_names(&mut columns, bytes),
                ASCENDING => {
                    let mut last = 0;
                    for b in bytes.chunks_exact(4) {
                        let x = u32::from_le_bytes(b.try_into().expect("4 bytes"));
                        put(&mut columns[Column::Step as usize], (x - last).into());
                        last = x;
                    }
                }
                NODES => encode_nodes(&mut columns, bytes, r.pairs),
                _ => encode_objects(&mut columns, bytes, &mut headers),
            }
            at = r.at + r.len;
        }
        plain(&mut columns, &file[at..]);
    }
    let mut out = Vec::with_capacity(12 + 8 * (files.len() + COLUMNS) + columns.iter().map(Vec::len).sum::<usize>());
    out.extend_from_slice(&u32::try_from(files.len()).expect("a group's files").to_le_bytes());
    for file in files { out.extend_from_slice(&(file.len() as u64).to_le_bytes()); }
    for column in &columns { out.extend_from_slice(&(column.len() as u64).to_le_bytes()); }
    for column in &columns { out.extend_from_slice(column); }
    let mut left = files.iter();
    decode(&out, usize::MAX, |file| if left.next().is_some_and(|f| *f == file) { Ok(()) } else { Err("another file".into()) })
        .unwrap_or_else(|e| panic!("a group that does not decode to its files: {e}"));
    out
}

fn plain(columns: &mut [Vec<u8>; COLUMNS], bytes: &[u8]) {
    if bytes.is_empty() { return; }
    columns[Column::Layout as usize].push(PLAIN);
    put(&mut columns[Column::Layout as usize], bytes.len() as u64);
    columns[Column::Plain as usize].extend_from_slice(bytes);
}

fn encode_imports<'a>(columns: &mut [Vec<u8>; COLUMNS], file: &'a [u8], range: std::ops::Range<usize>, seen: &mut HashMap<&'a [u8], u64>) {
    let run = |columns: &mut [Vec<u8>; COLUMNS], from: u64, n: u64| {
        put(&mut columns[Column::ImportRun as usize], from);
        put(&mut columns[Column::ImportRun as usize], n);
    };
    let (mut at, mut from, mut n) = (range.start, 0, 0);
    while at < range.end {
        let end = import_end(file, at).expect("an import");
        let import = &file[at..end];
        let next = seen.len() as u64;
        let id = *seen.entry(import).or_insert_with(|| {
            columns[Column::Import as usize].extend_from_slice(import);
            next
        });
        if n > 0 && id == from + n { n += 1; } else {
            if n > 0 { run(columns, from, n); }
            (from, n) = (id, 1);
        }
        at = end.next_multiple_of(8);
    }
    if n > 0 { run(columns, from, n); }
}

/// Records of names: the prefix, whether the last part is a number, and the number or the symbol.
fn encode_names(columns: &mut [Vec<u8>; COLUMNS], bytes: &[u8]) {
    let mut references = References::default();
    references.start(bytes.len() / NAME);
    let mut symbols = 0;
    for (i, name) in bytes.chunks_exact(NAME).enumerate() {
        let i = i as u32;
        let (prefix, number, part) = (u32_at(name, 0).expect("a name"), u32_at(name, 4).expect("a name"), u64_at(name, 8).expect("a name"));
        let shape = if prefix >= i || number > 1 || number == 0 && part > symbols {
            for x in [prefix.into(), number.into(), part] { put(&mut columns[Column::Part as usize], x); }
            NAME_WHOLE
        } else {
            let (told, at) = references.tell(prefix, i);
            if told != Told::Latest { put(&mut columns[Column::Prefix as usize], at.into()); }
            told as u8 | if number == 1 {
                put(&mut columns[Column::Part as usize], part);
                NAME_NUMBER
            } else if part == symbols {
                symbols += 1;
                NAME_NEXT
            } else {
                put(&mut columns[Column::Part as usize], symbols - 1 - part);
                0
            }
        };
        columns[Column::NameShape as usize].push(shape);
        references.written(i);
    }
}

fn decode_names(columns: &mut [Read<'_>], n: usize, out: &mut Vec<u8>) -> Result<(), String> {
    let shapes = columns[Column::NameShape as usize].take(n)?;
    let mut references = References::default();
    references.start(n);
    let mut symbols = 0u64;
    for (i, &shape) in shapes.iter().enumerate() {
        let i = i as u32;
        let (prefix, number, part) = if shape == NAME_WHOLE {
            let part = &mut columns[Column::Part as usize];
            (part.small()?, part.small()?, part.number()?)
        } else {
            let prefix = references.follow(Told::of(shape), || columns[Column::Prefix as usize].small(), i)?;
            match shape & !3 {
                NAME_NUMBER => (prefix, 1, columns[Column::Part as usize].number()?),
                NAME_NEXT => {
                    symbols += 1;
                    (prefix, 0, symbols - 1)
                }
                0 => (prefix, 0, symbols.checked_sub(columns[Column::Part as usize].number()?).and_then(|n| n.checked_sub(1)).ok_or("a symbol before the first")?),
                _ => return Err(format!("a name of an unknown shape {shape}")),
            }
        };
        out.extend_from_slice(&prefix.to_le_bytes());
        out.extend_from_slice(&number.to_le_bytes());
        out.extend_from_slice(&part.to_le_bytes());
        references.written(i);
    }
    Ok(())
}

/// A node's kind, above the bits of its first word that hold a field or the place of its pairs.
const KIND: u32 = 28;
const LOW: u32 = (1 << KIND) - 1;
const LET: u32 = crate::expr::T_LET;
const WHOLE_NODE: u32 = 15;

/// How many pairs of words a node of the kind `kind` has.
fn pairs_of(kind: u32) -> usize {
    match kind {
        LAM | PI => 1,
        LET | WHOLE_NODE => 2,
        _ => 0,
    }
}

fn words_at(b: &[u8], i: usize) -> [u32; 2] { [0, 4].map(|j| u32::from_le_bytes(b[NODE * i + j..NODE * i + j + 4].try_into().expect("4 bytes"))) }

/// Whether each of the nodes `nodes` has its pairs right after those of the node before, and they are the `pairs` pairs.
fn pairs_in_order(nodes: &[u8], pairs: usize) -> bool {
    let mut next = 0;
    for i in 0..nodes.len() / NODE {
        let [head, _] = words_at(nodes, i);
        let n = pairs_of(head >> KIND);
        if n > 0 && (head & LOW) as usize != next { return false; }
        next += n;
    }
    next == pairs
}

/// The nodes of a Constants section that no proof alone has: `bytes` is their `count` pairs of words, which are in the nodes' order, then the nodes.
fn encode_nodes(columns: &mut [Vec<u8>; COLUMNS], bytes: &[u8], count: usize) {
    put(&mut columns[Column::Layout as usize], count as u64);
    let (pairs, nodes) = bytes.split_at(NODE * count);
    let mut references = References::default();
    references.start(2 * (nodes.len() / NODE));
    let child = |columns: &mut [Vec<u8>; COLUMNS], column: Column, references: &mut References, node: u32, next: u32| -> u8 {
        let (told, number) = references.tell(node, next);
        if told != Told::Latest { put(&mut columns[column as usize], number.into()); }
        told as u8
    };
    let mut at = 0;
    for i in 0..nodes.len() / NODE {
        let [head, b] = words_at(nodes, i);
        let (kind, x) = (head >> KIND, head & LOW);
        let own = at..at + pairs_of(kind);
        at = own.end;
        let i = i as u32;
        let shape = match kind {
            // The second child is told first: it was written last.
            APP if x < i && b < i => {
                let argument = child(columns, Column::Argument, &mut references, b, i);
                let function = child(columns, Column::Function, &mut references, x, i);
                SHAPE_APP | function << 3 | argument << 5
            }
            CONST => {
                put(&mut columns[Column::Constant as usize], x.into());
                put(&mut columns[Column::ConstantLevels as usize], b.into());
                SHAPE_CONST
            }
            LAM | PI if words_at(pairs, own.start)[1] < i && b < i => {
                let [name, ty] = words_at(pairs, own.start);
                let info = (name >> KIND) as u8;
                put(&mut columns[Column::BinderName as usize], (name & LOW).into());
                if info != 0 { columns[Column::BinderInfo as usize].push(info); }
                let body = child(columns, Column::BinderBody, &mut references, b, i);
                let ty = child(columns, Column::BinderType, &mut references, ty, i);
                (if kind == LAM { SHAPE_LAM } else { SHAPE_PI }) | ty << 3 | body << 5 | if info != 0 { BINDER_INFO } else { 0 }
            }
            _ => {
                let other = &mut columns[Column::Other as usize];
                put(other, kind.into());
                if own.is_empty() { put(other, x.into()); }
                for y in std::iter::once(b).chain(own.flat_map(|p| words_at(pairs, p))) { put(other, y.into()); }
                SHAPE_WHOLE
            }
        };
        columns[Column::NodeShape as usize].push(shape);
        references.written(i);
    }
}

/// The length of the compacted region that `bytes` begins with, its header and its data.
fn region(bytes: &[u8]) -> Option<usize> {
    if !bytes.starts_with(REGION) { return None; }
    let end = usize::try_from(u64_at(bytes, REGION_SIZE)?).ok()?.checked_add(REGION_DATA)?;
    (end >= FIRST_OBJECT && end <= bytes.len() && end % 8 == 0).then_some(end)
}

/// The size of the object at `at` of the region `bytes` with its padding, when the coder takes it apart: an array with no
/// room to spare, a string with none that is text with its length.
fn object_end(bytes: &[u8], at: usize, object: Object) -> Option<usize> {
    let size = |k: usize| usize::try_from(u64_at(bytes, at + 8 * k)?).ok();
    let end = match object {
        Object::Constructor { fields, scalars } => at + 8 + 8 * fields + scalars,
        Object::Name => at + 32,
        Object::Array => {
            if size(1)? != size(2)? { return None; }
            size(1)?.checked_mul(8)?.checked_add(at + 24)?
        }
        Object::String => {
            let n = size(1)?;
            let end = (at + 32).checked_add(n)?;
            let text = bytes.get(at + 32..end)?;
            let padded = bytes.get(end..end.next_multiple_of(8))?;
            if n == 0 || size(2)? != n || text[n - 1] != 0 || size(3)? != characters(&text[..n - 1]) || padded.iter().any(|&b| b != 0) { return None; }
            end.next_multiple_of(8)
        }
    };
    (end <= bytes.len()).then_some(end)
}

/// How many characters the UTF-8 text `text` has.
fn characters(text: &[u8]) -> usize { text.iter().filter(|&&b| b & 0xc0 != 0x80).count() }

/// The hash of the name at `at` in the region `bytes`, whose address is `base`, from its parts there: none when one is not
/// what a name has.
fn name_hash(bytes: &[u8], base: u64, at: usize) -> Option<u64> {
    let word = |k: usize| u64_at(bytes, at + 8 * k);
    let place = |address: u64| usize::try_from(address.checked_sub(base)?).ok().filter(|&p| p < at);
    let prefix = match word(1)? {
        1 => 1723,
        address => u64_at(bytes, place(address)?.checked_add(24)?)?,
    };
    let part = match bytes[at + 7] {
        1 => {
            let string = place(word(2)?)?;
            let n = usize::try_from(u64_at(bytes, string.checked_add(8)?)?).ok()?;
            let text = bytes.get(string + 32..(string + 32).checked_add(n.checked_sub(1)?)?)?;
            if text.len() > HASHED { return None; }
            lean_rt::name::string_hash(text)
        }
        _ => word(2).filter(|w| w % 2 == 1)? >> 1,
    };
    Some(lean_rt::name::mix_hash(prefix, part))
}

fn encode_objects(columns: &mut [Vec<u8>; COLUMNS], bytes: &[u8], headers: &mut HashMap<u64, u64>) {
    let base = u64_at(bytes, REGION_BASE).expect("a region's header");
    // The objects up to one that the coder does not take apart; what is left goes as it is.
    let mut objects = Vec::new();
    let mut end = FIRST_OBJECT;
    while let Some(object) = u64_at(bytes, end).and_then(Object::of) {
        let Some(next) = object_end(bytes, end, object) else { break };
        objects.push((end, object));
        end = next;
    }
    put(&mut columns[Column::Layout as usize], objects.len() as u64);
    columns[Column::Plain as usize].extend_from_slice(&bytes[..FIRST_OBJECT]);
    columns[Column::Plain as usize].extend_from_slice(&bytes[end..]);
    let mut number_at = vec![u32::MAX; end / 8];
    let mut references = References::default();
    references.start(end / 8);
    let field = |columns: &mut [Vec<u8>; COLUMNS], references: &mut References, number_at: &[u32], at: usize, next: u32| {
        let word = u64_at(bytes, at).expect("a field");
        let target = word.checked_sub(base).filter(|p| p % 8 == 0).and_then(|p| number_at.get(usize::try_from(p / 8).ok()?));
        let told = match target {
            Some(&target) if target < next => {
                let (told, number) = references.tell(target, next);
                if told != Told::Latest { put(&mut columns[Column::Pointer as usize], number.into()); }
                told as u8
            }
            _ if word % 2 == 1 => {
                put(&mut columns[Column::Boxed as usize], word >> 1);
                BOXED
            }
            _ => {
                columns[Column::Scalar as usize].extend_from_slice(&word.to_le_bytes());
                WHOLE
            }
        };
        columns[Column::Field as usize].push(told);
    };
    for (i, &(at, object)) in objects.iter().enumerate() {
        let i = i as u32;
        let header = u64_at(bytes, at).expect("an object's header");
        let next = headers.len() as u64;
        let id = *headers.entry(header).or_insert_with(|| {
            columns[Column::NewHeader as usize].extend_from_slice(&header.to_le_bytes());
            next
        });
        put(&mut columns[Column::Header as usize], id);
        let mut fields = |columns: &mut [Vec<u8>; COLUMNS], from: usize, n: usize| {
            // The last field first: its object was written last.
            for k in (0..n).rev() { field(columns, &mut references, &number_at, from + 8 * k, i); }
        };
        match object {
            Object::Constructor { fields: n, scalars } => {
                fields(columns, at + 8, n);
                let from = at + 8 + 8 * n;
                columns[Column::Scalar as usize].extend_from_slice(&bytes[from..from + scalars]);
            }
            Object::Name => {
                fields(columns, at + 8, 2);
                let hash = u64_at(bytes, at + 24).expect("a name's hash");
                let computed = name_hash(bytes, base, at) == Some(hash);
                columns[Column::Field as usize].push(if computed { COMPUTED } else { GIVEN });
                if !computed { columns[Column::Scalar as usize].extend_from_slice(&hash.to_le_bytes()); }
            }
            Object::Array => {
                let n = u64_at(bytes, at + 8).expect("an array's size");
                put(&mut columns[Column::Size as usize], n);
                fields(columns, at + 24, n as usize);
            }
            Object::String => {
                let n = u64_at(bytes, at + 8).expect("a string's size");
                put(&mut columns[Column::Size as usize], n);
                columns[Column::Text as usize].extend_from_slice(&bytes[at + 32..at + 31 + n as usize]);
            }
        }
        number_at[at / 8] = i;
        references.written(i);
    }
}

/// A column being read.
struct Read<'a>(&'a [u8]);

fn short() -> String { "a column ends early".into() }

impl<'a> Read<'a> {
    #[inline]
    fn byte(&mut self) -> Result<u8, String> {
        let (&b, rest) = self.0.split_first().ok_or_else(short)?;
        self.0 = rest;
        Ok(b)
    }
    #[inline]
    fn take(&mut self, n: usize) -> Result<&'a [u8], String> {
        let (b, rest) = self.0.split_at_checked(n).ok_or_else(short)?;
        self.0 = rest;
        Ok(b)
    }
    #[inline]
    fn number(&mut self) -> Result<u64, String> {
        let first = self.byte()?;
        if first < 0x80 { return Ok(first.into()); }
        let mut x = u64::from(first & 0x7f);
        for shift in (7..64).step_by(7) {
            let b = self.byte()?;
            x |= u64::from(b & 0x7f) << shift;
            if b < 0x80 { return Ok(x); }
        }
        Err("a number past 64 bits".into())
    }
    #[inline]
    fn small(&mut self) -> Result<u32, String> { u32::try_from(self.number()?).map_err(|_| "a number past 32 bits".into()) }
    fn len(&mut self) -> Result<usize, String> { usize::try_from(self.number()?).map_err(|_| "a length out of range".into()) }
}

/// The files of the group `group`, as [`encode`] had them, each given to `file` in order; refused when they have more than `limit` bytes together,
/// before any is made. What is made never outgrows its file's length, whatever the columns say.
pub(crate) fn decode(group: &[u8], limit: usize, mut file: impl FnMut(&[u8]) -> Result<(), String>) -> Result<(), String> {
    let mut rest = Read(group);
    let count = u32::from_le_bytes(rest.take(4)?.try_into().expect("4 bytes")) as usize;
    let mut word = || -> Result<usize, String> {
        usize::try_from(u64::from_le_bytes(rest.take(8)?.try_into().expect("8 bytes"))).map_err(|_| "a length out of range".to_string())
    };
    let lengths = (0..count).map(|_| word()).collect::<Result<Vec<_>, String>>()?;
    let sizes = (0..COLUMNS).map(|_| word()).collect::<Result<Vec<_>, String>>()?;
    let mut columns: Vec<Read<'_>> = sizes.into_iter().map(|n| rest.take(n).map(Read)).collect::<Result<_, String>>()?;
    if !rest.0.is_empty() { return Err("bytes after the columns".into()); }
    if lengths.iter().try_fold(0usize, |sum, &n| sum.checked_add(n)).is_none_or(|sum| sum > limit) { return Err("a group of too many bytes".into()); }
    let mut imports: Vec<&[u8]> = Vec::new();
    let mut headers: Vec<u64> = Vec::new();
    let mut out = Vec::new();
    for length in lengths {
        out.clear();
        while out.len() < length {
            let coder = columns[Column::Layout as usize].byte()?;
            let len = columns[Column::Layout as usize].len()?;
            let end = out.len().checked_add(len).filter(|&end| end <= length).ok_or("a range past its file")?;
            match coder {
                PLAIN => out.extend_from_slice(columns[Column::Plain as usize].take(len)?),
                IMPORTS => decode_imports(&mut columns, end, &mut imports, &mut out)?,
                NAMES => decode_names(&mut columns, len / NAME, &mut out)?,
                ASCENDING => {
                    let mut last = 0u32;
                    for _ in 0..len / 4 {
                        last = last.checked_add(columns[Column::Step as usize].small()?).ok_or("a number past 32 bits")?;
                        out.extend_from_slice(&last.to_le_bytes());
                    }
                }
                NODES => decode_nodes(&mut columns, len, &mut out)?,
                OBJECTS => decode_objects(&mut columns, end, &mut headers, &mut out)?,
                _ => return Err(format!("a range of an unknown coder {coder}")),
            }
            if out.len() != end { return Err("a range of another length than it says".into()); }
        }
        file(&out)?;
    }
    if columns.iter().any(|c| !c.0.is_empty()) { return Err("a column with more than the files' ranges".into()); }
    Ok(())
}

fn decode_imports<'a>(columns: &mut [Read<'a>], end: usize, seen: &mut Vec<&'a [u8]>, out: &mut Vec<u8>) -> Result<(), String> {
    while out.len() < end {
        let from = columns[Column::ImportRun as usize].len()?;
        let n = columns[Column::ImportRun as usize].len()?;
        if n == 0 { return Err("an empty run of imports".into()); }
        for id in from..from.checked_add(n).ok_or("a run of imports out of range")? {
            if id == seen.len() {
                let column = &mut columns[Column::Import as usize];
                let len = import_end(column.0, 0).ok_or_else(short)?;
                seen.push(column.take(len)?);
            }
            out.extend_from_slice(seen.get(id).ok_or("an import before its first")?);
            out.resize(out.len().next_multiple_of(8), 0);
            if out.len() > end { return Err("a run of imports past their list".into()); }
        }
    }
    Ok(())
}

/// The `len` bytes that [`encode_nodes`] split.
fn decode_nodes(columns: &mut [Read<'_>], len: usize, out: &mut Vec<u8>) -> Result<(), String> {
    let count = columns[Column::Layout as usize].len()?;
    let n = (len / NODE).checked_sub(count).ok_or("more pairs of words than their range holds")?;
    // Each node has a shape, and at most two pairs: what is there bounds what is made of it.
    let shapes = columns[Column::NodeShape as usize].take(n)?;
    if count > 2 * n { return Err("more pairs of words than the nodes have".into()); }
    let base = out.len();
    out.resize(base + NODE * (count + n), 0);
    let (pairs, nodes) = out[base..].split_at_mut(NODE * count);
    let set = |to: &mut [u8], i: usize, [a, b]: [u32; 2]| {
        to[NODE * i..NODE * i + 4].copy_from_slice(&a.to_le_bytes());
        to[NODE * i + 4..NODE * (i + 1)].copy_from_slice(&b.to_le_bytes());
    };
    let mut references = References::default();
    references.start(2 * n);
    let child = |columns: &mut [Read<'_>], column: Column, references: &mut References, told: u8, next: u32| {
        references.follow(Told::of(told), || columns[column as usize].small(), next)
    };
    let low = |x: u32| if x <= LOW { Ok(x) } else { Err("a field past 28 bits".to_string()) };
    let mut at = 0;
    for (k, &shape) in shapes.iter().enumerate() {
        let i = k as u32;
        // The node's kind, its field below the kind when it has no pairs, its second word, and its pairs.
        let (kind, x, b, own) = match shape & 7 {
            SHAPE_APP => {
                let argument = child(columns, Column::Argument, &mut references, shape >> 5, i)?;
                (APP, child(columns, Column::Function, &mut references, shape >> 3, i)?, argument, [[0; 2]; 2])
            }
            SHAPE_CONST => (CONST, columns[Column::Constant as usize].small()?, columns[Column::ConstantLevels as usize].small()?, [[0; 2]; 2]),
            binder @ (SHAPE_LAM | SHAPE_PI) => {
                let info = if shape & BINDER_INFO != 0 { columns[Column::BinderInfo as usize].byte()? } else { 0 };
                if info >= 16 { return Err("binder information past 4 bits".into()); }
                let name = low(columns[Column::BinderName as usize].small()?)?;
                let body = child(columns, Column::BinderBody, &mut references, shape >> 5, i)?;
                let ty = child(columns, Column::BinderType, &mut references, shape >> 3, i)?;
                (if binder == SHAPE_LAM { LAM } else { PI }, 0, body, [[u32::from(info) << KIND | name, ty], [0; 2]])
            }
            SHAPE_WHOLE => {
                let other = &mut columns[Column::Other as usize];
                let kind = other.small()?;
                if kind > WHOLE_NODE { return Err(format!("a node of the kind {kind}")); }
                let x = if pairs_of(kind) == 0 { other.small()? } else { 0 };
                let b = other.small()?;
                let mut own = [[0; 2]; 2];
                for word in own[..pairs_of(kind)].as_flattened_mut() { *word = other.small()?; }
                (kind, x, b, own)
            }
            _ => return Err(format!("a node of an unknown shape {shape}")),
        };
        let has = pairs_of(kind);
        if at + has > count { return Err("more pairs of words than the range says".into()); }
        set(nodes, k, [kind << KIND | if has == 0 { low(x)? } else { low(at as u32)? }, b]);
        for (j, pair) in own[..has].iter().enumerate() { set(pairs, at + j, *pair); }
        at += has;
        references.written(i);
    }
    if at != count { return Err("fewer pairs of words than the range says".into()); }
    Ok(())
}

/// A region of objects up to `end` in the file `out`.
fn decode_objects(columns: &mut [Read<'_>], end: usize, headers: &mut Vec<u64>, out: &mut Vec<u8>) -> Result<(), String> {
    let start = out.len();
    let count = columns[Column::Layout as usize].len()?;
    out.extend_from_slice(columns[Column::Plain as usize].take(FIRST_OBJECT)?);
    let base = u64_at(out, start + REGION_BASE).expect("a region's header");
    let room = end.checked_sub(start + FIRST_OBJECT).ok_or("a region shorter than its header")? / 8;
    if count > room { return Err("more objects than their region has room for".into()); }
    let mut places: Vec<u32> = Vec::with_capacity(count);
    let mut references = References::default();
    references.start(room);
    let word = |b: &[u8]| u64::from_le_bytes(b.try_into().expect("8 bytes"));
    let fields = |columns: &mut [Read<'_>], references: &mut References, places: &[u32], out: &mut Vec<u8>, n: usize| -> Result<(), String> {
        let from = out.len();
        let to = n.checked_mul(8).and_then(|n| n.checked_add(from)).filter(|&to| to <= end).ok_or("an object past its region")?;
        out.resize(to, 0);
        for field in out[from..].chunks_exact_mut(8).rev() {
            let value = match columns[Column::Field as usize].byte()? {
                told @ 0..=3 => {
                    let object = references.follow(Told::of(told), || columns[Column::Pointer as usize].small(), places.len() as u32)?;
                    base.wrapping_add(8 * u64::from(*places.get(object as usize).ok_or("a field of a later object")?))
                }
                BOXED => columns[Column::Boxed as usize].number()? << 1 | 1,
                WHOLE => word(columns[Column::Scalar as usize].take(8)?),
                told => return Err(format!("a field told in an unknown way {told}")),
            };
            field.copy_from_slice(&value.to_le_bytes());
        }
        Ok(())
    };
    for i in 0..count {
        let at = out.len();
        let id = columns[Column::Header as usize].len()?;
        if id == headers.len() { headers.push(word(columns[Column::NewHeader as usize].take(8)?)); }
        let header = *headers.get(id).ok_or("an object's header before its first")?;
        out.extend_from_slice(&header.to_le_bytes());
        match Object::of(header).ok_or("a header of no object")? {
            Object::Constructor { fields: n, scalars } => {
                fields(columns, &mut references, &places, out, n)?;
                out.extend_from_slice(columns[Column::Scalar as usize].take(scalars)?);
            }
            Object::Name => {
                fields(columns, &mut references, &places, out, 2)?;
                let hash = match columns[Column::Field as usize].byte()? {
                    COMPUTED => name_hash(&out[start..], base, at - start).ok_or("a name's hash of no name's parts")?,
                    GIVEN => word(columns[Column::Scalar as usize].take(8)?),
                    told => return Err(format!("a name's hash told in an unknown way {told}")),
                };
                out.extend_from_slice(&hash.to_le_bytes());
            }
            Object::Array => {
                let n = columns[Column::Size as usize].number()?;
                out.extend_from_slice(&n.to_le_bytes());
                out.extend_from_slice(&n.to_le_bytes());
                fields(columns, &mut references, &places, out, usize::try_from(n).map_err(|_| "an array past its region")?)?;
            }
            Object::String => {
                let n = columns[Column::Size as usize].number()?;
                let text = columns[Column::Text as usize].take(usize::try_from(n).ok().and_then(|n| n.checked_sub(1)).ok_or("a string of no size")?)?;
                for x in [n, n, characters(text) as u64] { out.extend_from_slice(&x.to_le_bytes()); }
                out.extend_from_slice(text);
                out.push(0);
                out.resize(start + (out.len() - start).next_multiple_of(8), 0);
            }
        }
        if out.len() > end { return Err("an object past its region".into()); }
        places.push(((at - start) / 8) as u32);
        references.written(i as u32);
    }
    let left = end - out.len();
    out.extend_from_slice(columns[Column::Plain as usize].take(left)?);
    Ok(())
}

/// The columns of a kernel image's registry ([`encode_registry`]).
#[derive(Clone, Copy)]
#[repr(usize)]
enum Rows {
    /// The registry up to its owner table, and each module's name and direct imports, as they are.
    Plain,
    /// The declarations' owners: the module of each, and its row there.
    OwnerModule,
    OwnerRow,
    /// The modules' rows of names, levels (with whether each has parameters) and terms, and how many each has.
    Count,
    Name,
    Level,
    LevelParameter,
    Term,
    /// The modules' rows of declarations: name, name shown, address, place in its block.
    Declaration,
    Display,
    Address,
    Member,
}
const ROWS: usize = Rows::Member as usize + 1;
/// What precedes the registry's modules: its magic and the toolchain; and the size of each module's identity there.
const REGISTRY_HEAD: usize = 20 + 32;
const IDENTITY: usize = 4 + 32 + 1;
/// The size of a row of declarations: its two names, its address and its place.
const DECLARATION: usize = 44;

/// `rows` as runs of numbers that each follow the one before: where a run begins from the end of the last, and how many
/// more it has.
fn put_runs(out: &mut Vec<u8>, rows: impl Iterator<Item = u32>) {
    let mut rows = rows.peekable();
    let mut last = 0u32;
    while let Some(first) = rows.next() {
        put(out, zigzag(i64::from(first) - i64::from(last)));
        last = first;
        let mut more = 0;
        while let Some(next) = rows.next_if(|&x| Some(x) == last.checked_add(1)) {
            last = next;
            more += 1;
        }
        put(out, more);
    }
}

/// `n` rows of [`put_runs`] in `runs`, each given to `row`.
fn read_runs(runs: &mut Read<'_>, n: usize, mut row: impl FnMut(u32)) -> Result<(), String> {
    let (mut left, mut last) = (n, 0i64);
    while left > 0 {
        let first = last.checked_add(unzigzag(runs.number()?)).and_then(|x| u32::try_from(x).ok()).ok_or("a row out of range")?;
        let more = runs.len()?;
        if more >= left || first.checked_add(more as u32).is_none() { return Err("a run past its rows".into()); }
        for x in 0..=more as u32 { row(first + x); }
        last = i64::from(first) + more as i64;
        left -= more + 1;
    }
    Ok(())
}

/// The most bytes that a registry's owner table has here, and that a module of it has: runs tell many rows in few bytes, and a reader makes room
/// for all of them at once.
const TABLE: usize = 256 << 20;

/// Where the modules' parts of the registry `registry` lie: where the first begins, then where each ends. None when it has another form.
pub(super) fn registry_parts(registry: &[u8]) -> Option<Vec<usize>> {
    let count = |at: usize| u32_at(registry, at).map(|n| n as usize);
    let modules = count(REGISTRY_HEAD)?;
    let owners = (REGISTRY_HEAD + 4 + modules.checked_mul(IDENTITY)?).next_multiple_of(4);
    let mut at = (owners + 4).checked_add(count(owners)?.checked_mul(8)?)?;
    let mut parts = vec![at];
    for _ in 0..modules {
        // Its name, its imports, its names, levels and terms, and its declarations.
        for width in [1, 4, 4, 5, 4, DECLARATION] { at = at.checked_add(4)?.checked_add(count(at)?.checked_mul(width)?)?; }
        parts.push(at);
    }
    (at == registry.len()).then_some(parts)
}

/// The kernel image's registry `registry` (`kernel/src/artifact/io/bootstrap.rs`) by its columns, little-endian: how many of its first modules
/// have the same part as those of the toolchain image's registry `base`, and are left out (`u64`), each
/// column's length (`u64`), then the columns. None when it has another form, or a part past [`TABLE`].
pub(crate) fn encode_registry(registry: &[u8], base: &[u8]) -> Option<Vec<u8>> {
    let parts = registry_parts(registry)?;
    let shared = registry_parts(base).map_or(0, |theirs| {
        parts.windows(2).zip(theirs.windows(2)).take_while(|(own, their)| registry[own[0]..own[1]] == base[their[0]..their[1]]).count()
    });
    let mut columns: [Vec<u8>; ROWS] = std::array::from_fn(|_| Vec::new());
    let count = |at: usize| u32_at(registry, at).map(|n| n as usize);
    let modules = count(REGISTRY_HEAD)?;
    let owners_at = (REGISTRY_HEAD + 4 + modules.checked_mul(IDENTITY)?).next_multiple_of(4);
    let owners = registry.get(owners_at + 4..)?.get(..count(owners_at)?.checked_mul(8).filter(|&n| n <= TABLE)?)?;
    let row = |b: &[u8]| u32::from_le_bytes(b[..4].try_into().expect("4 bytes"));
    let mut at = owners_at + 4;
    columns[Rows::Plain as usize].extend_from_slice(&registry[..at]);
    put_runs(&mut columns[Rows::OwnerModule as usize], owners.chunks_exact(8).map(row));
    put_runs(&mut columns[Rows::OwnerRow as usize], owners.chunks_exact(8).map(|b| row(&b[4..])));
    at = parts[shared];
    for _ in shared..modules {
        let from = at;
        at = at.checked_add(4)?.checked_add(count(at)?)?;
        at = at.checked_add(4)?.checked_add(count(at)?.checked_mul(4)?)?;
        columns[Rows::Plain as usize].extend_from_slice(registry.get(from..at)?);
        let mut table = |width: usize| -> Option<&[u8]> {
            let n = count(at)?;
            put(&mut columns[Rows::Count as usize], n as u64);
            let rows = registry.get(at + 4..)?.get(..n.checked_mul(width)?)?;
            at += 4 + rows.len();
            if at - from > TABLE { return None; }
            Some(rows)
        };
        let (names, levels, terms, declarations) = (table(4)?, table(5)?, table(4)?, table(DECLARATION)?);
        put_runs(&mut columns[Rows::Name as usize], names.chunks_exact(4).map(row));
        put_runs(&mut columns[Rows::Level as usize], levels.chunks_exact(5).map(row));
        columns[Rows::LevelParameter as usize].extend(levels.chunks_exact(5).map(|b| b[4]));
        put_runs(&mut columns[Rows::Term as usize], terms.chunks_exact(4).map(row));
        put_runs(&mut columns[Rows::Declaration as usize], declarations.chunks_exact(DECLARATION).map(row));
        put_runs(&mut columns[Rows::Display as usize], declarations.chunks_exact(DECLARATION).map(|b| row(&b[4..])));
        for b in declarations.chunks_exact(DECLARATION) {
            columns[Rows::Address as usize].extend_from_slice(&b[8..40]);
            put(&mut columns[Rows::Member as usize], row(&b[40..]).into());
        }
    }
    if at != registry.len() { return None; }
    let mut out = Vec::with_capacity(8 + 8 * ROWS + columns.iter().map(Vec::len).sum::<usize>());
    out.extend_from_slice(&(shared as u64).to_le_bytes());
    for column in &columns { out.extend_from_slice(&(column.len() as u64).to_le_bytes()); }
    for column in &columns { out.extend_from_slice(column); }
    Some(out)
}

/// The registry of `size` bytes whose columns are `columns` ([`encode_registry`]), made with the toolchain image's registry `base`, given to `out`
/// piece after piece.
pub(crate) fn decode_registry(columns: &[u8], base: &[u8], size: usize, mut out: impl FnMut(&[u8]) -> Result<(), String>) -> Result<(), String> {
    let mut rest = Read(columns);
    let mut word = || usize::try_from(u64::from_le_bytes(rest.take(8)?.try_into().expect("8 bytes"))).map_err(|_| "a length out of range".to_string());
    let shared = word()?;
    let mut sizes = [0usize; ROWS];
    for size in &mut sizes { *size = word()?; }
    let mut columns: Vec<Read<'_>> = sizes.into_iter().map(|n| rest.take(n).map(Read)).collect::<Result<_, String>>()?;
    if !rest.0.is_empty() { return Err("bytes after the columns".into()); }
    let count = |b: &[u8]| u32::from_le_bytes(b.try_into().expect("4 bytes")) as usize;
    let plain = columns[Rows::Plain as usize].0;
    let modules = count(plain.get(REGISTRY_HEAD..REGISTRY_HEAD + 4).ok_or_else(short)?);
    let owners_at = modules.checked_mul(IDENTITY).map(|n| (REGISTRY_HEAD + 4 + n).next_multiple_of(4)).ok_or_else(short)?;
    let head = columns[Rows::Plain as usize].take(owners_at.checked_add(4).ok_or_else(short)?)?;
    let past = || "rows past their registry".to_string();
    let mut left = size.checked_sub(head.len()).ok_or_else(past)?;
    out(head)?;
    let owners = count(&head[owners_at..]);
    let mut buf: Vec<u8> = Vec::new();
    // A row fills its bytes in `buf`, which has room for all of them: as many as the columns have, not as a count says.
    let fill = |columns: &mut [Read<'_>], column: Rows, buf: &mut Vec<u8>, n: usize, at: usize, width: usize| -> Result<(), String> {
        let mut to = at;
        read_runs(&mut columns[column as usize], n, |x| {
            buf[to..to + 4].copy_from_slice(&x.to_le_bytes());
            to += width;
        })
    };
    buf.resize(owners.checked_mul(8).filter(|&n| n <= left.min(TABLE)).ok_or_else(past)?, 0);
    fill(&mut columns, Rows::OwnerModule, &mut buf, owners, 0, 8)?;
    fill(&mut columns, Rows::OwnerRow, &mut buf, owners, 4, 8)?;
    out(&buf)?;
    left -= buf.len();
    if shared > 0 {
        let parts = registry_parts(base).filter(|parts| shared <= modules && shared < parts.len()).ok_or("more modules of the toolchain's than there are")?;
        let same = &base[parts[0]..parts[shared]];
        left = left.checked_sub(same.len()).ok_or_else(past)?;
        out(same)?;
    }
    for _ in shared..modules {
        buf.clear();
        let plain = &mut columns[Rows::Plain as usize];
        for width in [1, 4] {
            let n = plain.take(4)?;
            let bytes = plain.take(count(n).checked_mul(width).ok_or_else(short)?)?;
            if buf.len() + n.len() + bytes.len() > left.min(TABLE) { return Err(past()); }
            buf.extend_from_slice(n);
            buf.extend_from_slice(bytes);
        }
        let table = |columns: &mut [Read<'_>], buf: &mut Vec<u8>, width: usize| -> Result<(usize, usize), String> {
            let n = columns[Rows::Count as usize].small()?;
            buf.extend_from_slice(&n.to_le_bytes());
            let at = buf.len();
            buf.resize((n as usize).checked_mul(width).and_then(|n| n.checked_add(at)).filter(|&n| n <= left.min(TABLE)).ok_or_else(past)?, 0);
            Ok((n as usize, at))
        };
        let (n, at) = table(&mut columns, &mut buf, 4)?;
        fill(&mut columns, Rows::Name, &mut buf, n, at, 4)?;
        let (n, at) = table(&mut columns, &mut buf, 5)?;
        fill(&mut columns, Rows::Level, &mut buf, n, at, 5)?;
        for (i, &b) in columns[Rows::LevelParameter as usize].take(n)?.iter().enumerate() { buf[at + 5 * i + 4] = b; }
        let (n, at) = table(&mut columns, &mut buf, 4)?;
        fill(&mut columns, Rows::Term, &mut buf, n, at, 4)?;
        let (n, at) = table(&mut columns, &mut buf, DECLARATION)?;
        fill(&mut columns, Rows::Declaration, &mut buf, n, at, DECLARATION)?;
        fill(&mut columns, Rows::Display, &mut buf, n, at + 4, DECLARATION)?;
        for row in buf[at..].chunks_exact_mut(DECLARATION) {
            row[8..40].copy_from_slice(columns[Rows::Address as usize].take(32)?);
            row[40..].copy_from_slice(&columns[Rows::Member as usize].small()?.to_le_bytes());
        }
        left = left.checked_sub(buf.len()).ok_or_else(past)?;
        out(&buf)?;
    }
    if left > 0 || columns.iter().any(|c| !c.0.is_empty()) { return Err("another registry than its columns are of".into()); }
    Ok(())
}

/// The columns of a kernel image's terms ([`encode_terms`]).
#[derive(Clone, Copy)]
#[repr(usize)]
enum Terms {
    /// Each term's kind in the lowest four bits, then two bits each on how its two children are told ([`Told`]).
    Shape,
    First,
    Second,
    /// Constants: name, and universe levels.
    Constant,
    ConstantLevels,
    /// The fields of terms that are no reference to a term.
    Other,
    /// What the kernel keeps of a term's variables and levels ([`Derived`]), byte-transposed: of a term without children, of
    /// one before the first encoded with it when it is first referred to, and of one for which [`derive`] gives another.
    Derived,
    /// The last of these: how many terms with children come before each since the one before.
    Corrected,
}
const TERMS: usize = Terms::Corrected as usize + 1;
/// A term's row (`PackedNode` in `kernel/src/scope_backend.rs`): two fields, what is derived (`u32`), the kind, what is
/// derived (`u8`, `u16`).
const TERM: usize = 16;
const TERM_KIND: usize = 12;
const DERIVED: [usize; 7] = [8, 9, 10, 11, 13, 14, 15];
type Derived = [u8; DERIVED.len()];
const TERM_CONST: u8 = 3;
const TERM_APP: u8 = 4;
const TERM_PI: u8 = 6;
const TERM_LET: u8 = 7;
const TERM_PROJ: u8 = 8;
/// How many terms are encoded at a time, each time on their own: a decoder holds as many for each of its threads.
const TERMS_AT_ONCE: usize = 1 << 20;

fn derived_at(row: &[u8]) -> Derived { DERIVED.map(|j| row[j]) }

/// What the kernel derives for an application or, with `binder`, a binder from its children's (`import_binary` in
/// `kernel/src/scope_backend.rs`): which variables are free (`u32`, all ones when unknown), whether it has level parameters,
/// and up to which variable. Not for variables past those, which the kernel keeps elsewhere: a packer checks each.
#[inline]
fn derive(a: Derived, b: Derived, binder: bool) -> Derived {
    let split = |d: Derived| (u32::from_le_bytes([d[0], d[1], d[2], d[3]]), d[4], u16::from_le_bytes([d[5], d[6]]));
    let ((free_a, flags_a, bound_a), (free_b, flags_b, bound_b)) = (split(a), split(b));
    let free = if free_a == u32::MAX || free_b == u32::MAX { u32::MAX } else { free_a | free_b >> u32::from(binder) };
    let bound = bound_a.max(bound_b.saturating_sub(binder.into()));
    let ([f0, f1, f2, f3], [b0, b1]) = (free.to_le_bytes(), bound.to_le_bytes());
    [f0, f1, f2, f3, flags_a | flags_b, b0, b1]
}

/// The rows from the `first`th on of a kernel image's terms `terms`, by their columns, little-endian: for each [`TERMS_AT_ONCE`] of them their size (`u64`) with each column's length (`u64`), then the columns. None when
/// they are no terms, each after its children.
pub(crate) fn encode_terms(terms: &[u8], first: u32) -> Option<Vec<u8>> {
    let parts: Vec<(u32, &[u8])> = terms.get(first as usize * TERM..)?.chunks(TERMS_AT_ONCE * TERM).enumerate().map(|(k, rows)| (first + (k * TERMS_AT_ONCE) as u32, rows)).collect();
    super::par::map(&parts, |&(first, rows)| encode_some_terms(rows, first, terms)).into_iter().collect::<Option<Vec<_>>>().map(|parts| parts.concat())
}

fn encode_some_terms(rows: &[u8], first: u32, terms: &[u8]) -> Option<Vec<u8>> {
    let derived_of = |term: u32| derived_at(&terms[term as usize * TERM..][..TERM]);
    let mut derived: Vec<Derived> = Vec::new();
    let mut since = 0;
    let mut columns: [Vec<u8>; TERMS] = std::array::from_fn(|_| Vec::new());
    let mut references = References::default();
    references.start(2 * (rows.len() / TERM));
    for (i, row) in rows.chunks_exact(TERM).enumerate() {
        let id = first + i as u32;
        let (a, b) = (u32_at(row, 0).expect("a row"), u32_at(row, 4).expect("a row"));
        let kind = row[TERM_KIND];
        let children = match kind { TERM_APP..=TERM_PI => a.max(b), TERM_LET | TERM_PROJ => a, _ => 0 };
        if kind >= 16 || children >= id && children > 0 { return None; }
        let mut child = |column: Terms, term: u32| -> u8 {
            let (told, number) = references.tell(term, id);
            if told != Told::Latest { put(&mut columns[column as usize], number.into()); }
            if told == Told::Before { derived.push(derived_of(term)); }
            told as u8
        };
        let shape = match kind {
            TERM_APP..=TERM_PI => {
                let second = child(Terms::Second, b);
                kind | child(Terms::First, a) << 4 | second << 6
            }
            TERM_LET | TERM_PROJ => {
                let shape = kind | child(Terms::First, a) << 4;
                put(&mut columns[Terms::Other as usize], b.into());
                shape
            }
            TERM_CONST => {
                put(&mut columns[Terms::Constant as usize], a.into());
                put(&mut columns[Terms::ConstantLevels as usize], b.into());
                kind
            }
            _ => {
                put(&mut columns[Terms::Other as usize], a.into());
                put(&mut columns[Terms::Other as usize], b.into());
                kind
            }
        };
        columns[Terms::Shape as usize].push(shape);
        references.written(id);
        let own = derived_at(row);
        if matches!(kind, TERM_APP..=TERM_PI) {
            if derive(derived_of(a), derived_of(b), kind != TERM_APP) == own { since += 1; } else {
                put(&mut columns[Terms::Corrected as usize], since);
                since = 0;
                derived.push(own);
            }
        } else {
            derived.push(own);
        }
    }
    for j in 0..DERIVED.len() { columns[Terms::Derived as usize].extend(derived.iter().map(|d| d[j])); }
    let size = 8 * TERMS + columns.iter().map(Vec::len).sum::<usize>();
    let mut out = Vec::with_capacity(8 + size);
    out.extend_from_slice(&(size as u64).to_le_bytes());
    for column in &columns { out.extend_from_slice(&(column.len() as u64).to_le_bytes()); }
    for column in &columns { out.extend_from_slice(column); }
    Some(out)
}

/// The rows that `terms` reads the columns of ([`encode_terms`]), the first the image's `first`th, given to `out` in order, some at once.
pub(crate) fn decode_terms(mut terms: impl std::io::Read, first: u32, mut out: impl FnMut(&[u8]) -> Result<(), String>) -> Result<(), String> {
    use std::io::Read as _;
    let mut read = |n: u64| -> Result<Vec<u8>, String> {
        let mut bytes = Vec::new();
        terms.by_ref().take(n).read_to_end(&mut bytes).map_err(|e| e.to_string())?;
        Ok(bytes)
    };
    let mut first = u64::from(first);
    loop {
        let mut parts = Vec::with_capacity(TERM_DECODERS);
        while parts.len() < TERM_DECODERS {
            let size = read(8)?;
            if size.is_empty() { break; }
            let size = u64::from_le_bytes(size.try_into().map_err(|_| short())?);
            let columns = read(size)?;
            if columns.len() as u64 != size { return Err(short()); }
            parts.push((u32::try_from(first).map_err(|_| "a term out of range")?, columns));
            first += TERMS_AT_ONCE as u64;
        }
        if parts.is_empty() { return Ok(()); }
        for rows in super::par::map(&parts, |(first, columns)| decode_some_terms(columns, *first)) { out(&rows?)?; }
    }
}

/// How many threads decode an image's terms.
const TERM_DECODERS: usize = 4;

fn decode_some_terms(columns: &[u8], first: u32) -> Result<Vec<u8>, String> {
    let mut rest = Read(columns);
    let mut sizes = [0usize; TERMS];
    for size in &mut sizes {
        *size = usize::try_from(u64::from_le_bytes(rest.take(8)?.try_into().expect("8 bytes"))).map_err(|_| "a length out of range")?;
    }
    let mut columns: Vec<Read<'_>> = sizes.into_iter().map(|n| rest.take(n).map(Read)).collect::<Result<_, String>>()?;
    if !rest.0.is_empty() { return Err("bytes after the columns".into()); }
    let shapes = std::mem::replace(&mut columns[Terms::Shape as usize], Read(&[])).0;
    let n = shapes.len();
    if n > TERMS_AT_ONCE || first.checked_add(n as u32).is_none() { return Err("more terms than are encoded at a time".into()); }
    let derived = std::mem::replace(&mut columns[Terms::Derived as usize], Read(&[])).0;
    let given = derived.len() / DERIVED.len();
    let mut next = 0;
    let mut give = || -> Result<Derived, String> {
        if next == given { return Err(short()); }
        next += 1;
        Ok(std::array::from_fn(|j| derived[j * given + next - 1]))
    };
    // The terms before the first that these refer to.
    let mut before: HashMap<u32, Derived> = HashMap::new();
    let corrected = |columns: &mut [Read<'_>]| -> Result<Option<u64>, String> {
        let gaps = &mut columns[Terms::Corrected as usize];
        if gaps.0.is_empty() { Ok(None) } else { gaps.number().map(Some) }
    };
    let mut until = corrected(&mut columns)?;
    let mut references = References::default();
    references.start(2 * n);
    let child = |columns: &mut [Read<'_>], references: &mut References, column: Terms, told: u8, id: u32| {
        references.follow(Told::of(told), || columns[column as usize].small(), id)
    };
    let mut out = vec![0u8; TERM * n];
    for (i, &shape) in shapes.iter().enumerate() {
        let id = first + i as u32;
        let kind = shape & 15;
        let (rows, row) = out.split_at_mut(TERM * i);
        let row = &mut row[..TERM];
        let (a, b) = match kind {
            TERM_APP..=TERM_PI => {
                let b = child(&mut columns, &mut references, Terms::Second, shape >> 6, id)?;
                if Told::of(shape >> 6) == Told::Before { before.insert(b, give()?); }
                let a = child(&mut columns, &mut references, Terms::First, shape >> 4, id)?;
                if Told::of(shape >> 4) == Told::Before { before.insert(a, give()?); }
                (a, b)
            }
            TERM_LET | TERM_PROJ => {
                let a = child(&mut columns, &mut references, Terms::First, shape >> 4, id)?;
                if Told::of(shape >> 4) == Told::Before { before.insert(a, give()?); }
                (a, columns[Terms::Other as usize].small()?)
            }
            TERM_CONST => (columns[Terms::Constant as usize].small()?, columns[Terms::ConstantLevels as usize].small()?),
            _ => (columns[Terms::Other as usize].small()?, columns[Terms::Other as usize].small()?),
        };
        row[..4].copy_from_slice(&a.to_le_bytes());
        row[4..8].copy_from_slice(&b.to_le_bytes());
        row[TERM_KIND] = kind;
        let own = match (kind, until) {
            (TERM_APP..=TERM_PI, Some(0)) => {
                until = corrected(&mut columns)?;
                give()?
            }
            (TERM_APP..=TERM_PI, _) => {
                until = until.map(|n| n - 1);
                let of = |term: u32| match term.checked_sub(first) {
                    Some(i) => rows.get(i as usize * TERM..).and_then(|rows| rows.get(..TERM)).map(derived_at),
                    None => before.get(&term).copied(),
                };
                derive(of(a).ok_or("a term before its child")?, of(b).ok_or("a term before its child")?, kind != TERM_APP)
            }
            _ => give()?,
        };
        for (j, b) in DERIVED.into_iter().zip(own) { row[j] = b; }
        references.written(id);
    }
    if next * DERIVED.len() != derived.len() || columns.iter().any(|c| !c.0.is_empty()) { return Err("a column with more than the terms".into()); }
    Ok(out)
}

#[cfg(test)]
pub(super) mod tests {
    use super::*;

    /// Numbers that look random, the same each time.
    pub(crate) struct Dice(pub u64);
    impl Dice {
        pub(crate) fn below(&mut self, n: usize) -> usize {
            self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (self.0 >> 33) as usize % n
        }
    }

    fn words(words: &[u32]) -> Vec<u8> { words.iter().flat_map(|w| w.to_le_bytes()).collect() }
    fn longs(words: &[u64]) -> Vec<u8> { words.iter().flat_map(|w| w.to_le_bytes()).collect() }

    /// A Constants section of `n` nodes over names, with symbols and places of records, as `const_section` lays it out:
    /// what the coder reads of its header, and the tables it takes.
    fn constants_section(dice: &mut Dice, n: usize) -> Vec<u8> {
        let mut names = longs(&[0, 0]);
        for i in 1..50u32 {
            let (number, part) = if i % 7 == 0 { (1, u64::MAX - u64::from(i)) } else { (0, u64::from(i) * 2 / 3) };
            names.extend(words(&[dice.below(i as usize) as u32, number]));
            names.extend(longs(&[part]));
        }
        let (mut nodes, mut pairs) = (Vec::new(), Vec::new());
        for i in 0..n as u32 {
            let mut child = |near: bool| if near { i - 1 } else { dice.below(i as usize) as u32 };
            let at = |pairs: &Vec<u32>| pairs.len() as u32 / 2;
            nodes.extend(match i % 6 {
                0 => [CONST << KIND | i % 50, i % 3],
                1 => {
                    let node = [LAM << KIND | at(&pairs), child(true)];
                    pairs.extend([(i % 4) << KIND | i % 50, child(false)]);
                    node
                }
                2 => [APP << KIND | child(false), child(true)],
                3 => [APP << KIND | child(true), child(false)],
                4 => {
                    let node = [LET << KIND | at(&pairs), child(true)];
                    pairs.extend([i % 50, child(false), child(false), 0]);
                    node
                }
                // One whose fields fit no other form, and an application that is not of nodes before it.
                _ if i % 12 == 5 => {
                    let node = [WHOLE_NODE << KIND | at(&pairs), 9];
                    pairs.extend([u32::MAX, i, 0, 7]);
                    node
                }
                _ => [APP << KIND | (i + 9), i],
            });
        }
        let (count, (nodes, pairs)) = (pairs.len() / 2, (words(&nodes), words(&pairs)));
        let ends = words(&(0..40).map(|i| i * 3).collect::<Vec<_>>());
        let places = words(&[0, 12, 12, 90]);
        let mut header = [0u32; 35];
        let at = |table: usize| 140 + [&names, &ends, &places, &pairs, &nodes][..table].iter().map(|t| t.len()).sum::<usize>();
        for (word, value) in [(1, 4), (4, 50), (5, 40), (17, at(0)), (18, at(1)), (20, at(2)), (32, at(3)), (29, at(4)), (30, count), (12, n)] { header[2 + word] = value as u32; }
        [words(&header), names, ends, places, pairs, nodes].concat()
    }

    /// A compacted region: names with their hashes, one of them another than its own, strings, arrays, numbers, and an
    /// object that the coder does not take apart with one after it.
    fn objects(dice: &mut Dice) -> Vec<u8> {
        let base = 0x1f00_0000_0000u64;
        let mut out = vec![0u8; FIRST_OBJECT];
        out[..5].copy_from_slice(REGION);
        out[REGION_BASE..REGION_BASE + 8].copy_from_slice(&base.to_le_bytes());
        let header = |tag: u8, fields: u8, size: u16| u64::from(tag) << 56 | u64::from(fields) << 48 | u64::from(size) << 32;
        let (mut strings, mut names) = (Vec::new(), vec![(1u64, 1723u64)]);
        for i in 0..60 {
            let at = base + out.len() as u64;
            let text = format!("α{}", "x".repeat(i % 11));
            strings.push((at, text.clone()));
            out.extend(longs(&[header(STRING, 0, 0), text.len() as u64 + 1, text.len() as u64 + 1, text.chars().count() as u64]));
            out.extend(text.as_bytes());
            out.push(0);
            out.resize(out.len().next_multiple_of(8), 0);
            let at = base + out.len() as u64;
            let (prefix, hash) = names[dice.below(names.len())];
            let (tag, part, of) = if i % 9 == 0 { (2, (i as u64) << 1 | 1, i as u64) } else {
                let (at, text) = &strings[dice.below(strings.len())];
                (1, *at, lean_rt::name::string_hash(text.as_bytes()))
            };
            let hash = if i == 20 { 7 } else { lean_rt::name::mix_hash(hash, of) };
            out.extend(longs(&[header(tag, 2, 32), prefix, part, hash]));
            names.push((at, hash));
            let some: Vec<u64> = (0..dice.below(5)).map(|_| names[dice.below(names.len())].0).collect();
            out.extend(longs(&[header(ARRAY, 0, 0), some.len() as u64, some.len() as u64]));
            out.extend(longs(&some));
            out.extend(longs(&[header(5, 1, 24), base + 1 << 1, u64::MAX]));
        }
        out.extend(longs(&[header(250, 0, 0), 3, 4, header(ARRAY, 0, 0), 0, 0]));
        let size = (out.len() - REGION_DATA) as u64;
        out[REGION_SIZE..REGION_SIZE + 8].copy_from_slice(&size.to_le_bytes());
        out
    }

    /// Artifacts of a chain of modules, each importing those before it and one of the toolchain, one of them cut in its nodes.
    fn files() -> Vec<Vec<u8>> {
        use crate::artifact::{DirectImport, Header, Import, Origin, Section};
        let dir = std::env::temp_dir().join(format!("leap-columns-{}-{:?}", std::process::id(), std::thread::current().id()));
        let _ = std::fs::remove_dir_all(&dir);
        let mut dice = Dice(1);
        let mut closure: Vec<Import> = Vec::new();
        let mut files = Vec::new();
        for i in 0..5 {
            let module = format!("M{}", "a".repeat(i));
            let (constants, entries) = (constants_section(&mut dice, 400), objects(&mut dice));
            let sections = [(Section::Constants, &constants[..]), (Section::Records, b"records"), (Section::Entries, &entries[..]), (Section::Ir, b"no region")];
            let header = Header { module: module.clone(), origin: Origin::Built, base: [3; 32],
                direct: closure.iter().map(|i| &i.module[..]).chain(["Init"]).map(|module| DirectImport { module: module.into(), public: true, all: false, meta: false }).collect() };
            let hash = crate::kernel::recorded::store_for_test(&dir, &header, &closure, &sections).unwrap();
            files.push(std::fs::read(crate::artifact::path(&dir, &hash)).unwrap());
            closure.push(Import { module, hash, stand_in: i % 2 == 1 });
        }
        let cut = files[4].len() - 333;
        files[4].truncate(cut);
        files.push(b"no artifact".to_vec());
        files.push(Vec::new());
        let _ = std::fs::remove_dir_all(&dir);
        files
    }

    /// References to nodes with more than [`PENDING`] after them that are no other's child yet, and again to the same, some more than [`REACH`]
    /// ago: what was told is what is followed, and one told by more is refused.
    #[test]
    fn references_past_many_pending_nodes_are_followed() {
        let (mut dice, n) = (Dice(7), 3 * PENDING as u32);
        let (mut teller, mut follower) = (References::default(), References::default());
        for references in [&mut teller, &mut follower] {
            references.start(2 * n as usize);
            for node in 0..n { references.written(node); }
        }
        let mut ways = [0; 4];
        for next in n..2 * n {
            for node in [dice.below(n as usize) as u32, if next % 2 == 0 { next - 1 } else { dice.below(next as usize) as u32 }] {
                let (told, number) = teller.tell(node, next);
                ways[told as usize] += 1;
                assert_eq!(follower.follow(told, || Ok(number), next), Ok(node), "{told:?} {number}");
            }
            teller.written(next);
            follower.written(next);
        }
        assert!(ways.iter().all(|&n| n > 0), "{ways:?}");
        assert!(follower.follow(Told::Pending, || Ok(PENDING as u32), 2 * n).unwrap_err().contains("too many"));
        // One old node, then the same ones for longer than anything reaches, but for one reference to it on the way.
        let next = 9;
        for (between, is_reached) in [(REACH - 1, true), (REACH, false), (REACH + 200, false)] {
            let (mut teller, mut follower) = (References::default(), References::default());
            for references in [&mut teller, &mut follower] {
                references.start(3 * REACH);
                for node in 0..next { references.written(node); }
            }
            let nodes = [3].into_iter().chain((0..between).map(|k| 5 + k as u32 % 2)).chain([3, 5, 3, 6, 4]);
            for (k, node) in nodes.enumerate() {
                let (told, number) = teller.tell(node, next);
                if k == between + 1 { assert_eq!((told, number), if is_reached { (Told::Recent, 2) } else { (Told::Before, 6) }, "{between}"); }
                assert_eq!(follower.follow(told, || Ok(number), next), Ok(node), "{between}, {k}: {told:?} {number}");
            }
        }
        let mut old = References::default();
        old.start(REACH + 10);
        for node in [1, 2] { old.written(node); }
        old.follow(Told::Latest, || Ok(0), next).unwrap();
        for _ in 0..REACH { old.follow(Told::Before, || Ok(3), next).unwrap(); }
        assert!(old.follow(Told::Recent, || Ok(REACH as u32 + 5), next).is_err());
    }

    /// A name whose string is longer than [`HASHED`] has its hash as it is.
    #[test]
    fn a_name_s_hash_is_computed_up_to_a_length() {
        for (len, is_computed) in [(HASHED, true), (HASHED + 1, false)] {
            let text = vec![b'a'; len];
            let string = [longs(&[u64::from(STRING) << 56, len as u64 + 1, len as u64 + 1, len as u64]), text.clone(), vec![0]].concat();
            let mut bytes = string;
            bytes.resize(bytes.len().next_multiple_of(8), 0);
            let at = bytes.len();
            let base = 1 << 20;
            bytes.extend(longs(&[1 << 56 | 2 << 48 | 32 << 32, 1, base, 0]));
            assert_eq!(name_hash(&bytes, base, at), is_computed.then(|| lean_rt::name::mix_hash(1723, lean_rt::name::string_hash(&text))));
        }
    }

    /// A group decodes to its files ([`encode`] checks it), each coder taking its part, and is no larger than they need.
    #[test]
    fn a_group_decodes_to_its_files() {
        let files = files();
        let coders: std::collections::BTreeSet<u8> = files.iter().flat_map(|f| ranges(f)).map(|r| r.coder).collect();
        assert_eq!(coders.into_iter().collect::<Vec<_>>(), [IMPORTS, NAMES, NODES, OBJECTS, ASCENDING]);
        let group = encode(&files.iter().map(|f| &f[..]).collect::<Vec<_>>());
        let size: usize = files.iter().map(Vec::len).sum();
        assert!(group.len() * 3 < size * 2, "{} of {size}", group.len());
        // Nodes whose pairs lie in another order than the nodes stay as they are.
        let nodes = words(&[LAM << KIND | 1, 0, PI << KIND, 0]);
        assert!(!pairs_in_order(&nodes, 2) && pairs_in_order(&words(&[LAM << KIND, 0, LET << KIND | 1, 0]), 3));
        assert_eq!(encode(&[]).len(), 4 + 8 * COLUMNS);
    }

    /// The ranges of an artifact as `crate::artifact` and `super::const_section` write it are its parts of these kinds, whole; one whose header
    /// has more or less than its parts is not read as one with fewer ranges.
    #[test]
    fn the_ranges_are_those_of_a_written_artifact() {
        use crate::artifact::{Artifact, DirectImport, Header, Import, Origin, Section};
        use crate::env::{Const, Env, Kind, Store};
        let dir = std::env::temp_dir().join(format!("leap-columns-ranges-{}", std::process::id()));
        let mut st = Store::empty();
        let constants = ["a.b", "a.c", "d"].map(|n| {
            let (name, prop) = (st.names.of(n), st.prop());
            let binder = st.names.of("x");
            Const { name, lparams: vec![], ty: st.pi(binder, crate::expr::BI::Default, prop, prop), unsafe_: false, kind: Kind::Axiom }
        });
        let constants = super::super::const_section::write(&st, &constants.iter().collect::<Vec<_>>(), &Env::new(vec![]));
        let region = objects(&mut Dice(3));
        let at = |i: usize| u32_at(&constants, 8 + 4 * i).unwrap() as usize;
        for direct in [0, 1, 3] {
            let modules: Vec<String> = (0..direct).map(|i| format!("A.Import{i}")).collect();
            let header = Header { module: "M".into(), origin: Origin::Built, base: [7; 32],
                direct: modules.iter().map(|m| DirectImport { module: m.clone(), public: true, all: false, meta: false }).collect() };
            let closure: Vec<Import> = modules.iter().map(|m| Import { module: m.clone(), hash: [3; 32], stand_in: false }).collect();
            let sections = [(Section::Constants, &constants[..]), (Section::Entries, &region[..]), (Section::Ir, &region[..]), (Section::Records, b"records")];
            let hash = crate::kernel::recorded::store_for_test(&dir, &header, &closure, &sections).unwrap();
            let path = crate::artifact::path(&dir, &hash);
            let (a, mut bytes) = (Artifact::map(&path, &hash).unwrap(), std::fs::read(&path).unwrap());
            let found: Vec<(u8, usize, usize)> = ranges(&bytes).iter().map(|r| (r.coder, r.at, r.len)).collect();
            let (of, header_len) = (|section| a.place(section).unwrap().0, u32_at(&bytes, 12).unwrap());
            let c = of(Section::Constants);
            let mut wanted = vec![(NAMES, c + at(17), at(4) * NAME), (ASCENDING, c + at(18), at(5) * 4), (ASCENDING, c + at(20), at(1) * 4), (NODES, c + at(32), at(30) * NODE + at(12) * NODE),
                (OBJECTS, of(Section::Entries), super::region(&region).unwrap()), (OBJECTS, of(Section::Ir), super::region(&region).unwrap())];
            assert!(wanted.iter().all(|&(_, _, len)| len > 0), "{wanted:?}");
            if direct > 0 {
                let (from, end) = import_list(&bytes, header_len as usize).unwrap();
                wanted.push((IMPORTS, from, end - from));
            }
            wanted.sort_by_key(|&(_, at, _)| at);
            assert_eq!(found, wanted, "{direct} imports");
            for other in [header_len + 8, header_len - 56] {
                bytes[12..16].copy_from_slice(&other.to_le_bytes());
                assert!(std::panic::catch_unwind(|| ranges(&bytes)).is_err(), "a header of {other} bytes");
            }
        }
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// A group with bytes changed or missing decodes to other files or is refused: it neither panics nor runs on.
    #[test]
    fn a_damaged_group_is_no_panic() {
        let files = files();
        let group = encode(&files.iter().map(|f| &f[..]).collect::<Vec<_>>());
        let mut dice = Dice(2);
        for _ in 0..3000 {
            let mut damaged = group.clone();
            for _ in 0..=dice.below(3) {
                let at = dice.below(damaged.len());
                damaged[at] = dice.below(256) as u8;
            }
            let _ = decode(&damaged, 1 << 20, |_| Ok(()));
        }
        for n in (0..group.len()).step_by(97) { assert!(decode(&group[..n], 1 << 20, |_| Ok(())).is_err(), "{n}"); }
    }

    /// A group that says it has more bytes than its reader takes is refused before any of it is made.
    #[test]
    fn a_group_past_its_limit_is_refused() {
        let files = files();
        let size: usize = files.iter().map(Vec::len).sum();
        let group = encode(&files.iter().map(|f| &f[..]).collect::<Vec<_>>());
        let made = |group: &[u8], limit: usize| { let mut n = 0; (decode(group, limit, |_| { n += 1; Ok(()) }).is_ok(), n) };
        assert_eq!(made(&group, size), (true, files.len()));
        assert_eq!(made(&group, size - 1), (false, 0));
        // The first file's length, near what a word holds.
        for length in [u64::MAX, u64::MAX / 2, 1 << 40] {
            let mut huge = group.clone();
            huge[4..12].copy_from_slice(&length.to_le_bytes());
            assert_eq!(made(&huge, size), (false, 0));
        }
    }

    /// A kernel image's terms, `n` of them.
    pub(crate) fn image_terms(dice: &mut Dice, n: u32) -> Vec<u8> {
        let mut terms: Vec<u8> = Vec::with_capacity(n as usize * TERM);
        for id in 0..n {
            let kind = if id < 10 { 0 } else { [0, 3, 4, 4, 4, 5, 6, 7, 8, 9][dice.below(10)] };
            let mut child = || if dice.below(2) == 0 { id - 1 } else { id - 1 - dice.below((id as usize - 1).min(3000)) as u32 };
            let (a, b) = match kind { TERM_APP..=TERM_PI => (child(), child()), TERM_LET | TERM_PROJ => (child(), 17), _ => (id % 100, id % 3) };
            let of = |term: u32| derived_at(&terms[term as usize * TERM..][..TERM]);
            let derived = match kind {
                TERM_APP..=TERM_PI if id % 97 != 0 => derive(of(a), of(b), kind != TERM_APP),
                _ => [id as u8, 0, 0, 0, (id % 2) as u8, (id % 5) as u8, 0],
            };
            let mut row = [0; TERM];
            row[..4].copy_from_slice(&a.to_le_bytes());
            row[4..8].copy_from_slice(&b.to_le_bytes());
            row[TERM_KIND] = kind;
            for (j, b) in DERIVED.into_iter().zip(derived) { row[j] = b; }
            terms.extend(row);
        }
        terms
    }

    /// Terms decode to their rows, across what is encoded at a time, most without what the kernel derives; and damaged ones
    /// do not panic.
    #[test]
    fn terms_decode_to_their_rows() {
        let mut dice = Dice(3);
        let (first, n) = (1000, TERMS_AT_ONCE as u32 + 5000);
        let mut terms = image_terms(&mut dice, first + n);
        let columns = encode_terms(&terms, first).unwrap();
        let mut back = Vec::new();
        decode_terms(&columns[..], first, |rows| { back.extend_from_slice(rows); Ok(()) }).unwrap();
        assert!(back == terms[first as usize * TERM..]);
        let some = encode_terms(&terms[..(first as usize + 500) * TERM], first).unwrap();
        for _ in 0..3000 {
            let mut damaged = some.clone();
            let at = dice.below(damaged.len());
            damaged[at] = dice.below(256) as u8;
            let _ = decode_terms(&damaged[..], first, |_| Ok(()));
        }
        terms[first as usize * TERM + TERM_KIND] = TERM_APP;
        terms[first as usize * TERM..][..4].copy_from_slice(&(first + 1).to_le_bytes());
        assert!(encode_terms(&terms, first).is_none(), "a child after its term");
    }

    /// A kernel image's registry.
    pub(crate) fn image_registry(dice: &mut Dice) -> Vec<u8> {
        let modules = 5;
        let mut registry = vec![7u8; REGISTRY_HEAD];
        registry.extend(words(&[modules]));
        registry.extend((0..modules as usize * IDENTITY).map(|i| i as u8));
        registry.resize(registry.len().next_multiple_of(4), 0);
        registry.extend(words(&[3, 0, 1, 0, 2, 4, 0]));
        for m in 0..modules {
            registry.extend(words(&[2]));
            registry.extend(b"Ab");
            registry.extend(words(&[m]));
            registry.extend(words(&(0..m).collect::<Vec<_>>()));
            for width in [4, 5, 4, DECLARATION] {
                let n = dice.below(40) as u32;
                registry.extend(words(&[n]));
                let mut id = 100 * m;
                for i in 0..n {
                    id = if i % 6 == 5 { id / 2 } else { id + 1 };
                    registry.extend(words(&[id]));
                    registry.extend((4..width).map(|k| (k as u32 * id) as u8));
                }
            }
        }
        registry
    }

    /// A registry decodes to its bytes, one of another form is none, and damaged ones do not panic.
    #[test]
    fn a_registry_decodes_to_its_bytes() {
        let mut dice = Dice(4);
        let registry = image_registry(&mut dice);
        let parts = registry_parts(&registry).unwrap();
        assert_eq!((parts.len(), parts.last()), (6, Some(&registry.len())));
        // A toolchain's of another head, with the first modules the same, all of them, or none.
        let toolchain = |same: usize, modules: u32| {
            let mut base = vec![9u8; REGISTRY_HEAD];
            base.extend(words(&[modules]));
            base.extend((0..modules as usize * IDENTITY).map(|i| !i as u8));
            base.resize(base.len().next_multiple_of(4), 0);
            base.extend(words(&[0]));
            for m in 0..modules as usize {
                let mut part = registry[parts[m]..parts[m + 1]].to_vec();
                if m >= same { part[4] ^= 1; }
                base.extend(part);
            }
            base
        };
        for (shared, base) in [(0, Vec::new()), (0, toolchain(0, 3)), (2, toolchain(2, 2)), (2, toolchain(2, 4)), (5, toolchain(5, 5)), (5, registry.clone())] {
            let columns = encode_registry(&registry, &base).unwrap();
            assert_eq!(u64::from_le_bytes(columns[..8].try_into().unwrap()), shared);
            let mut back = Vec::new();
            decode_registry(&columns, &base, registry.len(), |bytes| { back.extend_from_slice(bytes); Ok(()) }).unwrap();
            assert!(back == registry);
            for _ in 0..1000 {
                let mut damaged = columns.clone();
                let at = dice.below(damaged.len());
                damaged[at] = dice.below(256) as u8;
                let _ = decode_registry(&damaged, &base, registry.len(), |_| Ok(()));
            }
            // More modules than either has, and another size than the registry's.
            for more in [6, u64::MAX] {
                let more = [&more.to_le_bytes()[..], &columns[8..]].concat();
                assert!(decode_registry(&more, &base, registry.len(), |_| Ok(())).is_err());
            }
            for size in (0..registry.len()).step_by(7).chain([parts[0], registry.len() - 1, registry.len() + 1]) {
                let mut given = 0;
                assert!(decode_registry(&columns, &base, size, |bytes| { given += bytes.len(); Ok(()) }).is_err() && given <= size, "{given} of {size}");
            }
        }
        let columns = encode_registry(&registry, &[]).unwrap();
        assert!(encode_registry(&registry[..registry.len() - 1], &[]).is_none());
        // A table of more rows than a reader makes room for, whatever size the registry says it has.
        let owners = (REGISTRY_HEAD + 4 + 5 * IDENTITY).next_multiple_of(4);
        let mut huge = columns.clone();
        huge[8 + 8 * ROWS + owners..][..4].copy_from_slice(&u32::MAX.to_le_bytes());
        assert!(decode_registry(&huge, &[], usize::MAX, |_| Ok(())).unwrap_err().contains("rows past their registry"));
    }
}
