//! A listing's theorem proofs against its kernel section, which has a fingerprint of each and not the proof.
//!
//! The kernel makes the fingerprint (`kernel/src/declaration/identical.rs`) of a proof's structure, with each constant by the
//! module that declares it and its row there: every module is one the build named to the kernel. It finds a proof that is another one. It is no commitment to the proof: it is
//! 128 bits of a hash that isn't cryptographic.
use super::Part;
use crate::build::const_section::ConstSection;
use crate::expr::{E, ProjIndex};
use crate::level::LNode;
use rustc_hash::FxHashMap;

/// How sure it is which constant of the kernel's a name stands for, or the names of a proof.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Doubt {
    /// The module's own.
    Sure,
    /// The only one found.
    Only,
    /// Chosen among several.
    Chosen,
    /// None was found.
    Missing,
}

/// What a name of the listing stands for: a module and a row there.
#[derive(Clone, Copy, Debug)]
pub(super) struct Place<'a> {
    pub(super) doubt: Doubt,
    pub(super) module: &'a str,
    pub(super) row: u32,
}

const SEED: u128 = 0x243f_6a88_85a3_08d3_1319_8a2e_0370_7344;

const fn mix(mut h: u64, word: u64) -> u64 {
    h ^= word;
    h = h.wrapping_mul(0x9e37_79b9_7f4a_7c15);
    h ^= h >> 31;
    h = h.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    h ^= h >> 29;
    h.wrapping_mul(0x94d0_49bb_1331_11eb)
}

const fn absorb(h: u128, word: u64) -> u128 {
    (mix((h >> 64) as u64, word) as u128) << 64 | mix(h as u64, word.rotate_left(29) ^ 0xa409_3822_299f_31d0) as u128
}

/// The hash of each tag alone, with which every node's begins.
const TAGGED: [u128; 41] = {
    let mut tags = [0; 41];
    let mut tag = 0;
    while tag < tags.len() {
        tags[tag] = absorb(SEED, tag as u64);
        tag += 1;
    }
    tags
};

fn tagged(tag: usize) -> u128 { TAGGED[tag] }

fn absorb_wide(h: u128, word: u128) -> u128 { absorb(absorb(h, (word >> 64) as u64), word as u64) }

/// The words of `bytes` from the lowest, the last filled up with zeros.
fn words(bytes: &[u8]) -> impl Iterator<Item = u64> + '_ {
    bytes.chunks(8).map(|chunk| {
        let mut word = [0; 8];
        word[..chunk.len()].copy_from_slice(chunk);
        u64::from_le_bytes(word)
    })
}

fn absorb_bytes(h: u128, bytes: &[u8]) -> u128 { words(bytes).fold(absorb(h, bytes.len() as u64), absorb) }

fn absorb_number(h: u128, bytes: &[u8]) -> u128 {
    let digits = &bytes[..bytes.iter().rposition(|&b| b != 0).map_or(0, |i| i + 1)];
    words(digits).fold(absorb(h, digits.len().div_ceil(8) as u64), absorb)
}

/// Values by the numbers of a listing's nodes or names: of all, or of a few of a listing that can be large.
pub(super) enum ById<T> {
    All(Vec<Option<T>>),
    Few(FxHashMap<u32, T>),
}

impl<T: Copy> ById<T> {
    pub(super) fn get(&self, id: u32) -> Option<T> {
        match self {
            Self::All(values) => values.get(id as usize).copied().flatten(),
            Self::Few(values) => values.get(&id).copied(),
        }
    }

    pub(super) fn set(&mut self, id: u32, value: T) {
        match self {
            Self::All(values) => values[id as usize] = Some(value),
            Self::Few(values) => { values.insert(id, value); }
        }
    }
}

/// The fingerprints of a listing's universe levels.
pub(super) fn levels(listing: &ConstSection<'_>) -> Vec<u128> {
    // The names of universe parameters, each after its prefix.
    let mut names = vec![0; listing.name_count().max(1)];
    names[0] = tagged(30);
    for id in 1..listing.name_count() as u32 {
        let (prefix, part) = listing.name_part(id);
        assert!(prefix < id, "a name before its prefix");
        let prefix = names[prefix as usize];
        names[id as usize] = match part {
            Part::Str(s) => absorb_bytes(absorb_wide(tagged(31), prefix), s.as_bytes()),
            Part::Num(n) => absorb_number(absorb_wide(tagged(32), prefix), &n.to_le_bytes()),
        };
    }
    let mut levels = vec![0; listing.level_count().max(1)];
    levels[0] = tagged(0);
    for id in 1..listing.level_count() as u32 {
        let of = |level: crate::level::Level| {
            assert!(level.0 < id, "a level before its operand");
            levels[level.0 as usize]
        };
        levels[id as usize] = match listing.level_view(id) {
            LNode::Zero => tagged(0),
            LNode::Param(name) => absorb_wide(tagged(1), names[name.0 as usize]),
            LNode::Succ(a) => absorb_wide(tagged(2), of(a)),
            LNode::Max(a, b) => absorb_wide(absorb_wide(tagged(3), of(a)), of(b)),
            LNode::IMax(a, b) => absorb_wide(absorb_wide(tagged(4), of(a)), of(b)),
            LNode::MVar(_) => unreachable!("a level metavariable in a listing"),
        };
    }
    levels
}

/// The nodes to compute fingerprints of, which have all those below them.
pub(super) enum Nodes<'a> {
    Below(&'a Below),
    /// In order.
    These(&'a [u32]),
}

/// The fingerprints of some of a listing's nodes, each with the doubt about the constants in it. Without a constant for a
/// name, or of what no proof has, a fingerprint says nothing.
pub(super) enum Prints {
    /// By the numbers of the nodes, in two tables: a pair of them would take almost twice the memory.
    All(Vec<u128>, Vec<Doubt>),
    Few(FxHashMap<u32, (u128, Doubt)>),
}

impl Prints {
    fn get(&self, node: u32) -> Option<(u128, Doubt)> {
        match self {
            Self::All(prints, doubts) => Some((*prints.get(node as usize)?, doubts[node as usize])),
            Self::Few(prints) => prints.get(&node).copied(),
        }
    }

    /// Whether the term `node` has the fingerprint `recorded`, and the doubt about its constants; none for no node.
    pub(super) fn is(&self, node: u32, recorded: u128) -> Option<(bool, Doubt)> {
        let (print, doubt) = self.get(node)?;
        Some((doubt != Doubt::Missing && print == recorded, doubt))
    }

    #[cfg(test)]
    pub(super) fn of(&self, node: u32) -> u128 { self.get(node).expect("a node").0 }
}

/// The fingerprints of the listing's `nodes`, by those of its `levels` and the places of its names.
pub(super) fn fingerprints(listing: &ConstSection<'_>, levels: &[u128], places: &ById<Place<'_>>, nodes: Nodes<'_>) -> Prints {
    let constant = |place: Place<'_>| (absorb(absorb_bytes(tagged(40), place.module.as_bytes()), place.row.into()), place.doubt);
    let constants = match places {
        ById::All(places) => ById::All(places.iter().map(|place| place.map(constant)).collect()),
        ById::Few(places) => ById::Few(places.iter().map(|(&id, &place)| (id, constant(place))).collect()),
    };
    const NOTHING: (u128, Doubt) = (0, Doubt::Missing);
    let print = |node: u32, prints: &Prints| {
        // A node is after those it has.
        let of = |child: crate::expr::Expr| prints.get(child.0).unwrap_or(NOTHING);
        let named = |name: crate::name::Name| constants.get(name.0).unwrap_or(NOTHING);
        let compound = |tag, parts: &[(u128, Doubt)]| parts.iter().fold((tagged(tag), Doubt::Sure), |(h, doubt), &(part, other)| (absorb_wide(h, part), doubt.max(other)));
        match listing.expr_view(node) {
            E::BVar(i) => (absorb(tagged(10), i.into()), Doubt::Sure),
            E::Sort(level) => (absorb_wide(tagged(12), levels[level.0 as usize]), Doubt::Sure),
            E::Const(name, args) => {
                let (constant, doubt) = named(name);
                let args = listing.level_list(args.0);
                let h = absorb(absorb_wide(tagged(13), constant), args.len() as u64);
                (args.fold(h, |h, level| absorb_wide(h, levels[level as usize])), doubt)
            }
            E::App(a, b) => compound(14, &[of(a), of(b)]),
            E::Lam(_, _, a, b) => compound(15, &[of(a), of(b)]),
            E::Pi(_, _, a, b) => compound(16, &[of(a), of(b)]),
            E::Let(_, a, b, c, nd) => compound(if nd { 22 } else { 17 }, &[of(a), of(b), of(c)]),
            E::Proj(name, ProjIndex::Small(field), a) => {
                let ((structure, doubt), (a, other)) = (named(name), of(a));
                (absorb_wide(absorb(absorb_wide(tagged(18), structure), field.into()), a), doubt.max(other))
            }
            E::Nat(n) => (absorb_number(tagged(19), &n.to_le_bytes()), Doubt::Sure),
            E::BigNat(n) => (absorb_number(tagged(19), listing.bignat(n)), Doubt::Sure),
            E::Str(s) => (absorb_bytes(tagged(20), listing.str_lit(s)), Doubt::Sure),
            E::ByteArray(b) => (absorb_bytes(tagged(21), listing.byte_array_lit(b)), Doubt::Sure),
            E::MData(_, a) => of(a),
            E::Proj(_, ProjIndex::Big(_), _) | E::FVar(_) | E::MVar(_) => NOTHING,
        }
    };
    match nodes {
        Nodes::Below(below) => {
            let mut made = Prints::All(vec![0; below.count], vec![Doubt::Missing; below.count]);
            for node in (0..below.count as u32).filter(|&node| below.has(node)) {
                let (print, doubt) = print(node, &made);
                let Prints::All(prints, doubts) = &mut made else { unreachable!() };
                prints[node as usize] = print;
                doubts[node as usize] = doubt;
            }
            made
        }
        Nodes::These(nodes) => {
            let mut made = Prints::Few(FxHashMap::with_capacity_and_hasher(nodes.len(), Default::default()));
            for &node in nodes {
                let print = print(node, &made);
                let Prints::Few(prints) = &mut made else { unreachable!() };
                prints.insert(node, print);
            }
            made
        }
    }
}

/// Some of a listing's nodes, with all those below them, by their numbers.
pub(super) struct Below {
    /// How many there are up to the last.
    count: usize,
    marks: Vec<u64>,
}

impl Below {
    fn has(&self, node: u32) -> bool { self.marks[node as usize / 64] >> (node % 64) & 1 != 0 }
}

/// The nodes of the terms `roots` of the listing, in one pass over it, and the names of the constants and structures in them, in order.
pub(super) fn below(listing: &ConstSection<'_>, roots: impl IntoIterator<Item = u32>) -> (Below, Vec<u32>) {
    let mut marks = vec![0u64; listing.total_node_count().div_ceil(64)];
    let mut last = None;
    for root in roots.into_iter().filter(|&root| (root as usize) < listing.total_node_count()) {
        marks[root as usize / 64] |= 1 << (root % 64);
        last = last.max(Some(root));
    }
    let mut seen = vec![false; listing.name_count()];
    for word in (0..last.map_or(0, |last| last as usize / 64 + 1)).rev() {
        // The highest first: a node is after those it has, which can be of the same word.
        let mut left = marks[word];
        while left != 0 {
            let bit = 63 - left.leading_zeros();
            let node = word as u32 * 64 + bit;
            let mut mark = |child: crate::expr::Expr| if child.0 < node { marks[child.0 as usize / 64] |= 1 << (child.0 % 64); };
            match listing.expr_view(node) {
                E::Const(name, _) => seen[name.0 as usize] = true,
                E::Proj(name, _, a) => {
                    seen[name.0 as usize] = true;
                    mark(a);
                }
                E::App(a, b) | E::Lam(_, _, a, b) | E::Pi(_, _, a, b) => { mark(a); mark(b); }
                E::Let(_, a, b, c, _) => { mark(a); mark(b); mark(c); }
                E::MData(_, a) => mark(a),
                _ => {}
            }
            left = marks[word] & ((1 << bit) - 1);
        }
    }
    (Below { count: last.map_or(0, |last| last as usize + 1), marks }, (0..seen.len() as u32).filter(|&id| seen[id as usize]).collect())
}

/// The nodes of the terms `roots`, in order, and the names of the constants and structures in them.
pub(super) fn reached(listing: &ConstSection<'_>, roots: impl IntoIterator<Item = u32>) -> (Vec<u32>, Vec<u32>) {
    let (mut names, mut seen) = (rustc_hash::FxHashSet::default(), rustc_hash::FxHashSet::default());
    let mut todo: Vec<u32> = roots.into_iter().collect();
    while let Some(node) = todo.pop() {
        if node as usize >= listing.total_node_count() || !seen.insert(node) { continue; }
        match listing.expr_view(node) {
            E::Const(name, _) => { names.insert(name.0); }
            E::Proj(name, _, a) => {
                names.insert(name.0);
                todo.push(a.0);
            }
            E::App(a, b) | E::Lam(_, _, a, b) | E::Pi(_, _, a, b) => todo.extend([a.0, b.0]),
            E::Let(_, a, b, c, _) => todo.extend([a.0, b.0, c.0]),
            E::MData(_, a) => todo.push(a.0),
            _ => {}
        }
    }
    let sorted = |set: rustc_hash::FxHashSet<u32>| {
        let mut ids: Vec<u32> = set.into_iter().collect();
        ids.sort_unstable();
        ids
    };
    (sorted(seen), sorted(names))
}

/// Whether the name `id` of `a` is the name `other` of `b`.
pub(super) fn same_name(a: &ConstSection<'_>, mut id: u32, b: &ConstSection<'_>, mut other: u32) -> bool {
    while id != 0 && other != 0 {
        let ((prefix, part), (other_prefix, other_part)) = (a.name_part(id), b.name_part(other));
        if part != other_part { return false; }
        (id, other) = (prefix, other_prefix);
    }
    id == other
}
