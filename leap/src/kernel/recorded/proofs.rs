//! A listing's theorem proofs against its kernel section, which has a fingerprint of each and not the proof.
//!
//! The kernel makes the fingerprint (`kernel/src/declaration/identical.rs`) of a proof's structure, with each constant by the
//! module that declares it and its row there. It finds a proof that is another one. It is no commitment to the proof: it is
//! 128 bits of a hash that isn't cryptographic.
use super::Part;
use crate::build::const_section::ConstSection;
use crate::expr::{E, ProjIndex};
use crate::level::LNode;

/// What a name of the listing stands for.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) enum Place<'a> {
    /// The constant of a module's row.
    At(&'a str, u32),
    /// One of several constants, of which the listing doesn't say which the kernel took.
    Several,
    /// No constant.
    Nowhere,
}

const SEED: u128 = 0x243f_6a88_85a3_08d3_1319_8a2e_0370_7344;

fn mix(mut h: u64, word: u64) -> u64 {
    h ^= word;
    h = h.wrapping_mul(0x9e37_79b9_7f4a_7c15);
    h ^= h >> 31;
    h = h.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    h ^= h >> 29;
    h.wrapping_mul(0x94d0_49bb_1331_11eb)
}

fn absorb(h: u128, word: u64) -> u128 {
    (mix((h >> 64) as u64, word) as u128) << 64 | mix(h as u64, word.rotate_left(29) ^ 0xa409_3822_299f_31d0) as u128
}

fn tagged(tag: u64) -> u128 { absorb(SEED, tag) }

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

/// The fingerprint of a term, if it is known: `SEVERAL` for one with a constant that is one of several, else `NONE` for one with
/// a name of no constant, or with what no proof has. No other term's is as low, but for a chance of one in 2^127.
type Print = u128;
const NONE: Print = 0;
const SEVERAL: Print = 1;

fn unknown(prints: &[Print]) -> Option<Print> { prints.iter().copied().filter(|&p| p <= SEVERAL).min() }

/// The fingerprint of each of the listing's nodes, by the places of its names.
pub(super) fn fingerprints(listing: &ConstSection<'_>, place: &[Place<'_>]) -> Vec<Print> {
    // The names of universe parameters, each after its prefix.
    let mut names = vec![NONE; listing.name_count().max(1)];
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
    let mut levels = vec![NONE; listing.level_count().max(1)];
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
            LNode::MVar(_) => NONE,
        };
    }
    drop(names);
    let constants: Vec<Print> = place.iter().map(|place| match *place {
        Place::At(module, row) => absorb(absorb_bytes(tagged(40), module.as_bytes()), row.into()),
        Place::Several => SEVERAL,
        Place::Nowhere => NONE,
    }).collect();
    let mut prints: Vec<Print> = Vec::with_capacity(listing.total_node_count());
    for node in 0..listing.total_node_count() as u32 {
        // A node is after those it has.
        let of = |child: crate::expr::Expr| prints.get(child.0 as usize).copied().unwrap_or(NONE);
        let compound = |tag, parts: &[Print]| unknown(parts).unwrap_or_else(|| parts.iter().fold(tagged(tag), |h, &part| absorb_wide(h, part)));
        let print = match listing.expr_view(node) {
            E::BVar(i) => absorb(tagged(10), i.into()),
            E::Sort(level) => compound(12, &[levels[level.0 as usize]]),
            E::Const(name, args) => {
                let args = listing.level_list(args.0);
                let constant = constants[name.0 as usize];
                unknown(&[constant]).unwrap_or_else(|| {
                    let h = absorb(absorb_wide(tagged(13), constant), args.len() as u64);
                    args.fold(h, |h, level| absorb_wide(h, levels[level as usize]))
                })
            }
            E::App(a, b) => compound(14, &[of(a), of(b)]),
            E::Lam(_, _, a, b) => compound(15, &[of(a), of(b)]),
            E::Pi(_, _, a, b) => compound(16, &[of(a), of(b)]),
            E::Let(_, a, b, c, _) => compound(17, &[of(a), of(b), of(c)]),
            E::Proj(name, ProjIndex::Small(field), a) => {
                let (structure, a) = (constants[name.0 as usize], of(a));
                unknown(&[structure, a]).unwrap_or_else(|| absorb_wide(absorb(absorb_wide(tagged(18), structure), field.into()), a))
            }
            E::Nat(n) => absorb_number(tagged(19), &n.to_le_bytes()),
            E::BigNat(n) => absorb_number(tagged(19), listing.bignat(n)),
            E::Str(s) => absorb_bytes(tagged(20), listing.str_lit(s)),
            E::MData(_, a) => of(a),
            E::Proj(_, ProjIndex::Big(_), _) | E::FVar(_) | E::MVar(_) => NONE,
        };
        prints.push(print);
    }
    prints
}

/// Whether the proof of the fingerprint `listed` is the one the kernel section has `recorded`; none when it isn't known, as the
/// proof names a constant that is one of several.
pub(super) fn same(listed: Print, recorded: u128) -> Option<bool> {
    (listed != SEVERAL).then_some(listed == recorded)
}

/// The names of the listing's constants and structures, by their nodes.
pub(super) fn named(listing: &ConstSection<'_>) -> Vec<u32> {
    let mut seen = vec![false; listing.name_count()];
    for node in 0..listing.total_node_count() as u32 {
        if let E::Const(name, _) | E::Proj(name, ..) = listing.expr_view(node) { seen[name.0 as usize] = true; }
    }
    (0..seen.len() as u32).filter(|&id| seen[id as usize]).collect()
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
