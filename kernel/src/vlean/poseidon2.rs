//! Pure safe-Rust BabyBear Poseidon2 (width 16) permutation and feed-forward compression.
//!
//! Matches `vlean/docs/hashing.md` section 1 (`p = 2^31 - 2^27 + 1 = 2013265921`, S-box `x^7`,
//! 8 external rounds and 13 internal rounds with Plonky3's BabyBear round constants and linear layers).
//!
//! Internally represents field elements in Montgomery form (`x * 2^32 mod P`) during `permute`,
//! converting at entry and exit so callers only observe canonical elements in `[0, P)`.

/// BabyBear prime `p = 2^31 - 2^27 + 1`.
pub const P: u32 = 2_013_265_921;
const P64: u64 = P as u64;
/// `2^64 mod P` for converting canonical elements into Montgomery form (`R = 2^32`).
const R2: u32 = 1_172_168_163;
/// `-P^{-1} mod 2^32`, satisfying `P * NEG_P_INV ≡ -1 (mod 2^32)`.
const NEG_P_INV: u32 = 0x77ff_ffff;

/// A vlean digest: 8 canonical BabyBear field elements in `[0, P)`.
pub type Digest = [u32; 8];

/// The all-zero digest.
pub const ZERO: Digest = [0; 8];

/// Initial external round constants in Montgomery form (`c * 2^32 mod P`).
const INITIAL_M: [[u32; 16]; 4] = [
    [
        1582131512, 1899519471, 1641921850, 462688640, 1293997949, 1380417575, 1932416963,
        283521298, 1016708647, 35751290, 1270782647, 851730739, 795004022, 929571430, 523703523,
        1593957757,
    ],
    [
        895976710, 1742343460, 917700746, 1516725708, 1170237629, 785693164, 613651155, 352999196,
        678775274, 1005433272, 1704854670, 1174551920, 508930349, 530338447, 1327158816,
        1417652352,
    ],
    [
        1153538870, 583201050, 397833841, 1440603828, 454600685, 174490638, 171758601, 1998476616,
        1403697810, 1807736944, 450348306, 1458895865, 787037868, 1063762964, 1987002214,
        481645916,
    ],
    [
        1231767638, 1323639433, 238360103, 2012412459, 1024945356, 1108359895, 1284135849,
        606928406, 1021455954, 719347978, 659671051, 769588663, 805534062, 592213995, 1752728055,
        663410947,
    ],
];

/// Final external round constants in Montgomery form (`c * 2^32 mod P`).
const FINAL_M: [[u32; 16]; 4] = [
    [
        999830298, 304461056, 552699684, 450698925, 667466464, 1736509752, 1327760865, 1153241151,
        816675655, 1076172858, 1914832527, 1668723429, 1365579850, 975704528, 1031625628,
        1393317533,
    ],
    [
        1554700828, 1023828605, 1610378860, 347744760, 1909572073, 739227895, 428565985, 633143046,
        121797685, 94048546, 1369350241, 1250010422, 114268841, 515033604, 49052844, 1962329907,
    ],
    [
        1380892638, 1860017417, 64711457, 9758460, 1681838395, 710850601, 1020228997, 1414164790,
        1531515535, 36158805, 713604525, 89935127, 1870801994, 395985906, 1122769045, 1760811055,
    ],
    [
        819787042, 134654834, 1755145179, 18433016, 1701878989, 1782339297, 1483861396, 962480061,
        1857590724, 222440409, 63223417, 515206622, 1348364213, 973414686, 1591066884, 705852913,
    ],
];

/// Internal round constants in Montgomery form (`c * 2^32 mod P`).
const INTERNAL_M: [u32; 13] = [
    250494022, 528496384, 1472966118, 977089650, 1885890237, 1094557811, 147492661, 664163003,
    398852570, 336233633, 1628648315, 888594966, 586791090,
];

/// Diagonal vector `V` of the internal linear layer `1 + Diag(V)` in Montgomery form (`V[i] * 2^32 mod P`).
const DIAG_M: [u32; 16] = [
    1476395013, 268435454, 536870908, 134217727, 805306362, 1073741816, 1879048194, 1207959559,
    939524105, 16777216, 1073741824, 536870912, 32, 1996488705, 1744830465, 2013265889,
];

#[inline(always)]
fn add(a: u32, b: u32) -> u32 {
    let s = a + b;
    if s >= P { s - P } else { s }
}

/// Montgomery reduction: computes `x * 2^{-32} mod P` for `x < P^2`.
/// Since `x <= (P - 1)^2` and `q * P <= (2^32 - 1) * P`, `x + q * P < 2^64` never overflows.
#[inline(always)]
fn monty_reduce(x: u64) -> u32 {
    let q = (x as u32).wrapping_mul(NEG_P_INV);
    let t = x + (q as u64) * P64;
    let hi = (t >> 32) as u32;
    if hi >= P { hi - P } else { hi }
}

#[inline(always)]
fn monty_mul(a: u32, b: u32) -> u32 {
    monty_reduce((a as u64) * (b as u64))
}

#[inline(always)]
fn pow7_m(x: u32) -> u32 {
    let x2 = monty_mul(x, x);
    let x3 = monty_mul(x2, x);
    let x4 = monty_mul(x2, x2);
    monty_mul(x3, x4)
}

#[inline(always)]
fn apply_mat4(x0: u32, x1: u32, x2: u32, x3: u32) -> (u32, u32, u32, u32) {
    let t01 = add(x0, x1);
    let t23 = add(x2, x3);
    let t0123 = add(t01, t23);
    let t01123 = add(t0123, x1);
    let t01233 = add(t0123, x3);
    let y3 = add(t01233, add(x0, x0));
    let y1 = add(t01123, add(x2, x2));
    let y0 = add(t01123, t01);
    let y2 = add(t01233, t23);
    (y0, y1, y2, y3)
}

#[inline(always)]
fn external_linear_layer(s: &mut [u32; 16]) {
    let mut b = 0;
    while b < 16 {
        let (y0, y1, y2, y3) = apply_mat4(s[b], s[b + 1], s[b + 2], s[b + 3]);
        s[b] = y0;
        s[b + 1] = y1;
        s[b + 2] = y2;
        s[b + 3] = y3;
        b += 4;
    }
    let mut k = 0;
    while k < 4 {
        let sum = add(add(s[k], s[k + 4]), add(s[k + 8], s[k + 12]));
        s[k] = add(s[k], sum);
        s[k + 4] = add(s[k + 4], sum);
        s[k + 8] = add(s[k + 8], sum);
        s[k + 12] = add(s[k + 12], sum);
        k += 1;
    }
}

#[inline(always)]
fn internal_linear_layer(s: &mut [u32; 16]) {
    let mut total = s[0];
    let mut i = 1;
    while i < 16 {
        total = add(total, s[i]);
        i += 1;
    }
    let mut j = 0;
    while j < 16 {
        s[j] = add(total, monty_mul(DIAG_M[j], s[j]));
        j += 1;
    }
}

#[inline(always)]
fn external_round(s: &mut [u32; 16], rc: &[u32; 16]) {
    let mut i = 0;
    while i < 16 {
        s[i] = pow7_m(add(s[i], rc[i]));
        i += 1;
    }
    external_linear_layer(s);
}

/// Width-16 BabyBear Poseidon2 permutation over canonical elements in `[0, P)`.
pub fn permute(mut s: [u32; 16]) -> [u32; 16] {
    let mut i = 0;
    while i < 16 {
        s[i] = monty_mul(s[i], R2);
        i += 1;
    }
    external_linear_layer(&mut s);
    let mut r = 0;
    while r < 4 {
        external_round(&mut s, &INITIAL_M[r]);
        r += 1;
    }
    let mut r = 0;
    while r < 13 {
        s[0] = pow7_m(add(s[0], INTERNAL_M[r]));
        internal_linear_layer(&mut s);
        r += 1;
    }
    let mut r = 0;
    while r < 4 {
        external_round(&mut s, &FINAL_M[r]);
        r += 1;
    }
    let mut i = 0;
    while i < 16 {
        s[i] = monty_reduce(s[i] as u64);
        i += 1;
    }
    s
}

/// Feed-forward compression `left8(P(a || b)) + a`.
pub fn compress(a: &Digest, b: &Digest) -> Digest {
    let mut state = [0u32; 16];
    let mut i = 0;
    while i < 8 {
        state[i] = a[i];
        state[8 + i] = b[i];
        i += 1;
    }
    let out = permute(state);
    let mut digest = [0u32; 8];
    let mut i = 0;
    while i < 8 {
        digest[i] = add(out[i], a[i]);
        i += 1;
    }
    digest
}
