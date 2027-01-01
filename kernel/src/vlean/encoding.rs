//! vlean object hash encodings (`vlean/docs/hashing.md`, version 6).

use super::poseidon2::{compress, Digest, ZERO};
use num_bigint::BigUint;

/// Hashing format version.
#[cfg(test)]
pub const HASH_VERSION: u32 = 6;

/// Exclusive upper bound of every small header field (section 2, rule 2).
pub const SMALL_LIMIT: u64 = 1 << 30;

/// Base of Nat digits: `2^24` (section 4).
pub const NAT_BASE_BITS: u32 = 24;

/// Number of packed values held inline in a header (section 2).
pub const INLINE: usize = 6;

/// Object tags (`docs/hashing.md` section 3).
#[allow(dead_code)]
pub mod tag {
    pub const LEVEL_ZERO: u32 = 1;
    pub const LEVEL_SUCC: u32 = 2;
    pub const LEVEL_MAX: u32 = 3;
    pub const LEVEL_IMAX: u32 = 4;
    pub const LEVEL_PARAM: u32 = 5;
    pub const LEVEL_LIST: u32 = 6;
    pub const EXPR_BVAR: u32 = 16;
    pub const EXPR_SORT: u32 = 17;
    pub const EXPR_CONST: u32 = 18;
    pub const EXPR_APP: u32 = 19;
    pub const EXPR_LAM: u32 = 20;
    pub const EXPR_PI: u32 = 21;
    pub const EXPR_LET: u32 = 22;
    pub const EXPR_PROJ: u32 = 23;
    pub const EXPR_NAT: u32 = 24;
    pub const EXPR_STR: u32 = 25;
    pub const EXPR_SELF: u32 = 26;
    pub const NAME_ANON: u32 = 32;
    pub const NAME_STR: u32 = 33;
    pub const NAME_NUM: u32 = 34;
    pub const ADDR_AXIOM: u32 = 48;
    pub const ADDR_DEF: u32 = 49;
    pub const ADDR_THM: u32 = 50;
    pub const ADDR_OPAQUE: u32 = 51;
    pub const ADDR_BLOCK: u32 = 52;
    pub const IND_SPEC: u32 = 53;
    pub const ADDR_MEMBER: u32 = 54;
    pub const ADDR_QUOT_PKG: u32 = 55;
    pub const ADDR_QUOT: u32 = 56;
    pub const BLOCK_INTERFACE: u32 = 58;
    pub const MEMBER_INTERFACE: u32 = 59;
    pub const MEMBER_REFERENCE: u32 = 60;
    pub const MEMBER_INTERFACES: u32 = 61;
    pub const INFO_AXIOM: u32 = 64;
    pub const INFO_DEF: u32 = 65;
    pub const INFO_THM: u32 = 66;
    pub const INFO_OPAQUE: u32 = 67;
    pub const INFO_IND: u32 = 68;
    pub const INFO_CTOR: u32 = 69;
    pub const INFO_REC: u32 = 70;
    pub const REC_RULE: u32 = 71;
    pub const INFO_QUOT: u32 = 72;
    pub const AXSET: u32 = 80;
    pub const CORE: u32 = 81;
    pub const LEAF: u32 = 82;
    pub const NODE: u32 = 83;
    pub const EMPTY: u32 = 84;
    pub const EXPORT_NODE: u32 = 85;
    pub const EXPORT_EMPTY: u32 = 86;
    pub const IMPORTS: u32 = 87;
}

/// Roles of inductive block members (`docs/hashing.md` section 5.2).
pub mod role {
    pub const INDUCTIVE: u64 = 0;
    pub const CONSTRUCTOR: u64 = 1;
    pub const RECURSOR: u64 = 2;
}

/// Quotient member kinds (`docs/hashing.md` section 5.3).
pub mod quot_kind {
    pub const QUOT: u64 = 0;
    pub const MK: u64 = 1;
    pub const LIFT: u64 = 2;
    pub const IND: u64 = 3;
}

/// Address and info digest pair for a declaration.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AddrInfo {
    pub address: Digest,
    pub info: Digest,
}

/// Errors produced when encoding or hashing a Lean declaration.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HashError {
    /// A small header field is `2^30` or more.
    SmallFieldTooLarge(u64),
    /// A free variable appeared in a closed hashed term.
    FreeVariable,
    /// A level parameter was not found in the declaration's parameter list.
    UnboundLevelParam(u32),
    /// A referenced declaration is missing from the environment.
    UnknownConstant(u32),
    /// A referenced declaration is `unsafe` or `partial`.
    UnsafeDeclaration(u32),
    /// A `Kind::Opaque` declaration lacked its `Identity` record.
    MissingIdentity(u32),
    /// An inductive block or quotient declaration had malformed metadata or missing members.
    MalformedDeclaration(u32),
    /// A structural name contained the reserved `_leap_copy` component.
    ReservedCopyName(u32),
    /// Two distinct reachable constant handles mapped to the same original display name.
    AmbiguousDisplayName(u32),
    /// Cyclic declaration dependency encountered while resolving addresses.
    CyclicDependency(u32),
    /// A projection targeted an inductive type of the block currently being structurally hashed.
    SelfProjection(u32),
    /// A literal support or axiom pin did not match Lean 4.36's canonical address.
    PinMismatch(super::pins::PinId),
    /// An anonymous name appeared as a declaration or target name.
    AnonymousName,
    /// The target theorem used a reserved basis, arithmetic, interface, or annotation name.
    ReservedTarget(u32),
    /// A reached declaration collided with the target theorem's original name.
    TargetNameCollision(u32),
    /// An unpermitted axiom (e.g. `sorryAx`, `VLean.sound`, custom axiom, or unmasked standard axiom) was reached.
    ForbiddenAxiom(u32),
    /// Statement hashing was cancelled by the active checking budget.
    Cancelled,
}

pub type Result<T> = std::result::Result<T, HashError>;

#[inline(always)]
fn small(x: u64) -> Result<u32> {
    if x >= SMALL_LIMIT {
        return Err(HashError::SmallFieldTooLarge(x));
    }
    Ok(x as u32)
}

pub fn header(tag_val: u32, fields: &[u64]) -> Result<Digest> {
    assert!(fields.len() <= 7, "a header holds at most 7 small fields");
    let mut h = ZERO;
    h[0] = tag_val;
    let mut i = 0;
    while i < fields.len() {
        h[1 + i] = small(fields[i])?;
        i += 1;
    }
    Ok(h)
}

/// Absorbs `hdr` from `ZERO`, then folds in each payload digest.
pub fn hash_object(hdr: &Digest, payload: &[Digest]) -> Digest {
    let mut state = compress(&ZERO, hdr);
    let mut i = 0;
    while i < payload.len() {
        state = compress(&state, &payload[i]);
        i += 1;
    }
    state
}

pub fn hash_tagged(tag_val: u32, fields: &[u64], payload: &[Digest]) -> Result<Digest> {
    let hdr = header(tag_val, fields)?;
    Ok(hash_object(&hdr, payload))
}

/// Hash of an object whose header holds `n` and up to 6 inline values, followed by `prefix`
/// payload digests and 8-element blocks for any remaining values.
pub fn hash_packed(tag_val: u32, values: &[u32], prefix: &[Digest]) -> Result<Digest> {
    let mut h = header(tag_val, &[values.len() as u64])?;
    let inline_count = if values.len() < INLINE { values.len() } else { INLINE };
    let mut i = 0;
    while i < inline_count {
        h[2 + i] = small(values[i] as u64)?;
        i += 1;
    }
    let mut state = compress(&ZERO, &h);
    let mut p = 0;
    while p < prefix.len() {
        state = compress(&state, &prefix[p]);
        p += 1;
    }
    let mut pos = INLINE;
    while pos < values.len() {
        let mut block = ZERO;
        let mut j = 0;
        while j < 8 && pos + j < values.len() {
            block[j] = small(values[pos + j] as u64)?;
            j += 1;
        }
        state = compress(&state, &block);
        pos += 8;
    }
    Ok(state)
}

/// Base-`2^24` digits of a `BigUint`, least significant first, without trailing zeros (`0` -> `[]`).
pub fn biguint_base24_digits(n: &BigUint) -> Vec<u32> {
    let words = n.to_u32_digits();
    if words.is_empty() {
        return Vec::new();
    }
    let mut out = Vec::with_capacity((words.len() * 4 + 2) / 3);
    let mut acc: u64 = 0;
    let mut bits: u32 = 0;
    let mut i = 0;
    while i < words.len() {
        acc |= (words[i] as u64) << bits;
        bits += 32;
        while bits >= NAT_BASE_BITS {
            out.push((acc & 0x00FF_FFFF) as u32);
            acc >>= NAT_BASE_BITS;
            bits -= NAT_BASE_BITS;
        }
        i += 1;
    }
    if acc != 0 {
        out.push(acc as u32);
    }
    while let Some(&0) = out.last() {
        out.pop();
    }
    out
}

pub fn code_points(s: &str) -> Vec<u32> {
    let mut out = Vec::with_capacity(s.len());
    for c in s.chars() {
        out.push(c as u32);
    }
    out
}

// Section 4: levels, expressions, names
//
// Precomputed `compress(&ZERO, &[tag, 0, ..., 0])` states for constant-header tags.
// Each constant is unit-tested against `compress(&ZERO, &header)`.

const H_LEVEL_ZERO: Digest = [1559650617, 366314141, 1327563575, 1910825347, 115865924, 254944415, 1015327424, 1711277112];
const H_LEVEL_SUCC: Digest = [1447922234, 13048709, 1688257983, 1724448334, 739743355, 42394516, 712569316, 1606215992];
const H_LEVEL_MAX: Digest = [1297816737, 1384611654, 1246005140, 1070009089, 1603651479, 1811723124, 1029462474, 1342685028];
const H_LEVEL_IMAX: Digest = [702236721, 166979458, 1057221839, 1154405037, 982120232, 258131825, 395487056, 789961464];
const H_LEVEL_LIST_EMPTY: Digest = [217452746, 1975890343, 1449415862, 1748057559, 958773945, 1470159607, 674568430, 64004435];
const H_EXPR_SORT: Digest = [1855749570, 1699462347, 1209080988, 1019880425, 107910371, 174104633, 1815158182, 776003074];
const H_EXPR_CONST: Digest = [357350770, 1531728554, 275362017, 1965749727, 1778614976, 61156781, 1726714097, 1505684356];
const H_EXPR_APP: Digest = [1269811600, 547937348, 1784520994, 45720687, 352189810, 1827798750, 401177367, 866562623];
const H_EXPR_LAM: Digest = [1073980038, 91472648, 1674617680, 515004276, 1347648583, 12643804, 883692044, 1817250147];
const H_EXPR_PI: Digest = [54068152, 655953557, 1717697572, 820713097, 1393299861, 1945989872, 11702002, 1817997704];
const H_EXPR_LET: Digest = [486957972, 468935953, 1007461833, 1142082709, 1140813273, 209953887, 124523514, 1119778108];
const H_NAME_ANON: Digest = [451593516, 1612988968, 300411116, 10881608, 840005599, 491635191, 673210238, 1945741516];
const H_ADDR_QUOT_PKG: Digest = [598440360, 887865003, 353149014, 170398805, 1324036700, 1711803022, 1621382793, 419984316];
const H_BLOCK_INTERFACE: Digest = [1109567834, 679048029, 1723931697, 1108531538, 1004863635, 1570687278, 728725414, 1699725152];

pub fn level_zero() -> Digest {
    H_LEVEL_ZERO
}

pub fn level_succ(l: &Digest) -> Digest {
    compress(&H_LEVEL_SUCC, l)
}

pub fn level_max(a: &Digest, b: &Digest) -> Digest {
    compress(&compress(&H_LEVEL_MAX, a), b)
}

pub fn level_imax(a: &Digest, b: &Digest) -> Digest {
    compress(&compress(&H_LEVEL_IMAX, a), b)
}

pub fn level_param(i: u64) -> Result<Digest> {
    hash_tagged(tag::LEVEL_PARAM, &[i], &[])
}

pub fn level_list(levels: &[Digest]) -> Result<Digest> {
    if levels.is_empty() {
        return Ok(H_LEVEL_LIST_EMPTY);
    }
    hash_tagged(tag::LEVEL_LIST, &[levels.len() as u64], levels)
}

pub fn expr_bvar(i: u64) -> Result<Digest> {
    hash_tagged(tag::EXPR_BVAR, &[i], &[])
}

pub fn expr_sort(l: &Digest) -> Digest {
    compress(&H_EXPR_SORT, l)
}

pub fn expr_const(address: &Digest, levels: &Digest) -> Digest {
    compress(&compress(&H_EXPR_CONST, address), levels)
}

pub fn expr_app(f: &Digest, a: &Digest) -> Digest {
    compress(&compress(&H_EXPR_APP, f), a)
}

pub fn expr_lam(ty: &Digest, body: &Digest) -> Digest {
    compress(&compress(&H_EXPR_LAM, ty), body)
}

pub fn expr_pi(ty: &Digest, body: &Digest) -> Digest {
    compress(&compress(&H_EXPR_PI, ty), body)
}

pub fn expr_let(ty: &Digest, value: &Digest, body: &Digest) -> Digest {
    let s = compress(&H_EXPR_LET, ty);
    compress(&compress(&s, value), body)
}

pub fn expr_proj(structure: &Digest, idx: u64, e: &Digest) -> Result<Digest> {
    hash_tagged(tag::EXPR_PROJ, &[idx], &[*structure, *e])
}

pub fn expr_nat_digits(digits: &[u32]) -> Result<Digest> {
    hash_packed(tag::EXPR_NAT, digits, &[])
}

pub fn expr_nat(n: &BigUint) -> Result<Digest> {
    let digits = biguint_base24_digits(n);
    expr_nat_digits(&digits)
}

pub fn expr_str(s: &str) -> Result<Digest> {
    let cps = code_points(s);
    hash_packed(tag::EXPR_STR, &cps, &[])
}

pub fn expr_self(i: u64, levels: &Digest) -> Result<Digest> {
    hash_tagged(tag::EXPR_SELF, &[i], &[*levels])
}

pub fn name_anon() -> Digest {
    H_NAME_ANON
}

pub fn name_str(prefix: &Digest, s: &str) -> Result<Digest> {
    let cps = code_points(s);
    hash_packed(tag::NAME_STR, &cps, &[*prefix])
}

pub fn name_num(prefix: &Digest, n: &BigUint) -> Result<Digest> {
    let digits = biguint_base24_digits(n);
    hash_packed(tag::NAME_NUM, &digits, &[*prefix])
}

// Section 5: declarations

pub fn axiom(u: u64, name: &Digest, ty: &Digest) -> Result<AddrInfo> {
    Ok(AddrInfo {
        address: hash_tagged(tag::ADDR_AXIOM, &[u], &[*name, *ty])?,
        info: hash_tagged(tag::INFO_AXIOM, &[u], &[*ty])?,
    })
}

pub fn definition(u: u64, name: &Digest, ty: &Digest, value: &Digest) -> Result<AddrInfo> {
    Ok(AddrInfo {
        address: hash_tagged(tag::ADDR_DEF, &[u], &[*name, *ty, *value])?,
        info: hash_tagged(tag::INFO_DEF, &[u], &[*ty, *value])?,
    })
}

pub fn theorem(u: u64, name: &Digest, ty: &Digest) -> Result<AddrInfo> {
    Ok(AddrInfo {
        address: hash_tagged(tag::ADDR_THM, &[u], &[*name, *ty])?,
        info: hash_tagged(tag::INFO_THM, &[u], &[*ty])?,
    })
}

pub fn opaque(u: u64, name: &Digest, ty: &Digest, value: &Digest) -> Result<AddrInfo> {
    Ok(AddrInfo {
        address: hash_tagged(tag::ADDR_OPAQUE, &[u], &[*name, *ty, *value])?,
        info: hash_tagged(tag::INFO_OPAQUE, &[u], &[*name, *ty])?,
    })
}

pub fn ind_spec(name: &Digest, ty: &Digest, ctors: &[(Digest, Digest)]) -> Result<Digest> {
    let mut payload = Vec::with_capacity(2 + ctors.len() * 2);
    payload.push(*name);
    payload.push(*ty);
    let mut i = 0;
    while i < ctors.len() {
        payload.push(ctors[i].0);
        payload.push(ctors[i].1);
        i += 1;
    }
    hash_tagged(tag::IND_SPEC, &[ctors.len() as u64], &payload)
}

pub fn block_structure(u: u64, num_params: u64, specs: &[Digest]) -> Result<Digest> {
    hash_tagged(tag::ADDR_BLOCK, &[u, num_params, specs.len() as u64], specs)
}

pub fn member_reference(role_val: u64, i: u64, j: u64) -> Result<Digest> {
    hash_tagged(tag::MEMBER_REFERENCE, &[role_val, i, j], &[])
}

pub fn member_interface(role_val: u64, i: u64, j: u64, info: &Digest) -> Result<Digest> {
    hash_tagged(tag::MEMBER_INTERFACE, &[role_val, i, j], &[*info])
}

pub fn interface_root(interfaces: &[Digest]) -> Result<Digest> {
    hash_tagged(tag::MEMBER_INTERFACES, &[interfaces.len() as u64], interfaces)
}

pub fn bind_block(structure: &Digest, interfaces: &Digest) -> Digest {
    compress(&compress(&H_BLOCK_INTERFACE, structure), interfaces)
}

pub fn member_address(block: &Digest, role_val: u64, i: u64, j: u64) -> Result<Digest> {
    hash_tagged(tag::ADDR_MEMBER, &[role_val, i, j], &[*block])
}

pub fn inductive_info(
    name: &Digest,
    u: u64,
    num_params: u64,
    num_indices: u64,
    num_ctors: u64,
    is_rec: bool,
    ty: &Digest,
) -> Result<Digest> {
    hash_tagged(
        tag::INFO_IND,
        &[u, num_params, num_indices, num_ctors, if is_rec { 1 } else { 0 }],
        &[*name, *ty],
    )
}

pub fn constructor_info(
    name: &Digest,
    u: u64,
    num_params: u64,
    num_fields: u64,
    ty: &Digest,
) -> Result<Digest> {
    hash_tagged(tag::INFO_CTOR, &[u, num_params, num_fields], &[*name, *ty])
}

pub fn rec_rule(ctor: &Digest, nfields: u64, rhs: &Digest) -> Result<Digest> {
    hash_tagged(tag::REC_RULE, &[nfields], &[*ctor, *rhs])
}

#[allow(clippy::too_many_arguments)]
pub fn recursor_info(
    name: &Digest,
    u: u64,
    num_params: u64,
    num_indices: u64,
    num_motives: u64,
    num_minors: u64,
    k: bool,
    ty: &Digest,
    rules: &[Digest],
) -> Result<Digest> {
    let mut payload = Vec::with_capacity(2 + rules.len());
    payload.push(*name);
    payload.push(*ty);
    let mut i = 0;
    while i < rules.len() {
        payload.push(rules[i]);
        i += 1;
    }
    hash_tagged(
        tag::INFO_REC,
        &[
            u,
            num_params,
            num_indices,
            num_motives,
            num_minors,
            if k { 1 } else { 0 },
            rules.len() as u64,
        ],
        &payload,
    )
}

pub fn quot_package(eq_address: &Digest) -> Digest {
    compress(&H_ADDR_QUOT_PKG, eq_address)
}

pub fn quot_member(package: &Digest, kind: u64, u: u64, ty: &Digest) -> Result<AddrInfo> {
    Ok(AddrInfo {
        address: hash_tagged(tag::ADDR_QUOT, &[kind], &[*package])?,
        info: hash_tagged(tag::INFO_QUOT, &[u], &[*ty])?,
    })
}

/// Format a digest as 64 lowercase hexadecimal characters (eight big-endian 32-bit limbs).
pub fn to_hex(d: &Digest) -> String {
    let mut out = String::with_capacity(64);
    let mut i = 0;
    while i < 8 {
        let w = d[i];
        let mut k = 0u32;
        while k < 8 {
            let shift = (7 - k) * 4;
            let nibble = (w >> shift) & 0xF;
            out.push(hex_nibble(nibble));
            k += 1;
        }
        i += 1;
    }
    out
}

fn hex_nibble(n: u32) -> char {
    match n {
        0 => '0',
        1 => '1',
        2 => '2',
        3 => '3',
        4 => '4',
        5 => '5',
        6 => '6',
        7 => '7',
        8 => '8',
        9 => '9',
        10 => 'a',
        11 => 'b',
        12 => 'c',
        13 => 'd',
        14 => 'e',
        _ => 'f',
    }
}

#[cfg(test)]
mod header_tests {
    use super::*;

    #[test]
    fn precomputed_headers_match_compress() {
        let cases: &[(Digest, u32, &[u64])] = &[
            (H_LEVEL_ZERO, tag::LEVEL_ZERO, &[]),
            (H_LEVEL_SUCC, tag::LEVEL_SUCC, &[]),
            (H_LEVEL_MAX, tag::LEVEL_MAX, &[]),
            (H_LEVEL_IMAX, tag::LEVEL_IMAX, &[]),
            (H_LEVEL_LIST_EMPTY, tag::LEVEL_LIST, &[0]),
            (H_EXPR_SORT, tag::EXPR_SORT, &[]),
            (H_EXPR_CONST, tag::EXPR_CONST, &[]),
            (H_EXPR_APP, tag::EXPR_APP, &[]),
            (H_EXPR_LAM, tag::EXPR_LAM, &[]),
            (H_EXPR_PI, tag::EXPR_PI, &[]),
            (H_EXPR_LET, tag::EXPR_LET, &[]),
            (H_NAME_ANON, tag::NAME_ANON, &[]),
            (H_ADDR_QUOT_PKG, tag::ADDR_QUOT_PKG, &[]),
            (H_BLOCK_INTERFACE, tag::BLOCK_INTERFACE, &[]),
        ];
        for &(pre, t, fields) in cases {
            assert_eq!(pre, compress(&ZERO, &header(t, fields).unwrap()), "header tag {t}");
        }
    }
}
