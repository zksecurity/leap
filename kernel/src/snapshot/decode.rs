//! The record decoders of a loaded base: each reads record `i` of its section from the image, and panics on a
//! malformed record in range.
use super::*;

/// One page-cache decoder per base `from_image` makes: `Site` decodes records of type `T` with `decode` and
/// charges their footprint.
macro_rules! decoders {
    ($($site:ident: $t:ty = $decode:ident;)*) => {$(
        pub(super) struct $site;
        impl Decoder<$t> for $site {
            fn decode(image: &Image, i: usize) -> $t {
                $decode(image, i)
            }
            fn decoded_bytes(page: &[$t]) -> usize {
                pages::decoded_bytes(page)
            }
        }
    )*};
}
decoders! {
    Nodes: Node = decode_node;
    Metas: Meta = decode_meta;
    Levels: Univ = decode_level;
    LevelEntries: (Univ, u32) = decode_level_entry;
    Displays: Arc<str> = decode_display;
    NameKeys: NameKey = decode_name;
    DisplayEntries: (Arc<str>, u32) = decode_display_entry;
    NameEntries: (NameKey, u32) = decode_name_entry;
    DeclEntries: (u32, Arc<Decl>) = decode_decl_entry;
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
pub(super) const NODE_ESC_BIT: u32 = 1 << 31;
pub(super) const META_ESC_BIT: u32 = 1 << 31;
pub(super) const META_POLY_BIT: u32 = 1 << 30;
pub(super) const META_MASK_BITS: u32 = (1 << 30) - 1;

pub(super) fn decode_node(image: &Image, i: usize) -> Node {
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
pub(super) fn decode_meta(image: &Image, i: usize) -> Meta {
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
pub(super) fn decode_level(image: &Image, i: usize) -> Univ {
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
pub(super) fn decode_level_entry(image: &Image, i: usize) -> (Univ, u32) {
    (decode_level(image, i), i as u32)
}
pub(super) fn decode_name(image: &Image, i: usize) -> NameKey {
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
pub(super) fn decode_name_entry(image: &Image, i: usize) -> (NameKey, u32) {
    (decode_name(image, i), i as u32)
}
pub(super) fn decode_display(image: &Image, i: usize) -> Arc<str> {
    let r = record(image, NAMES, 8, i);
    std::str::from_utf8(bytes(image, r[5], r[6], r[7]))
        .expect("base display UTF-8")
        .into()
}
pub(super) fn decode_display_entry(image: &Image, i: usize) -> (Arc<str>, u32) {
    (decode_display(image, i), i as u32)
}
pub(super) fn decode_decl_entry(image: &Image, i: usize) -> (u32, Arc<Decl>) {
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
        3 => Kind::Inductive {
            params: p[0] as usize,
            indices: p[1] as usize,
            recursive: p[2] != 0,
            reflexive: p[7] != 0,
            nested: p[8] as usize,
            ctors: words(image, p[3], p[4]).to_vec(),
            all: words(image, p[5], p[6]).to_vec(),
            result: p[9],
            index: p[10],
        },
        4 => Kind::Constructor {
            induct: p[0],
            params: p[1] as usize,
            fields: p[2] as usize,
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
            Kind::Recursor {
                params: p[0] as usize,
                indices: p[1] as usize,
                motives: p[2] as usize,
                minors: p[3] as usize,
                k: p[4] != 0,
                induct: p[5],
                rules,
            }
        }
        6 => Kind::Quot(
            String::from_utf8(bytes(image, p[0], p[1], p[2]).to_vec())
                .expect("base quotient UTF-8"),
        ),
        _ => panic!("invalid base declaration tag"),
    };
    let prefix = match r[4] { 0 | 2 => 0, 1 | 4 | 6 => 3, 3 => 11, 5 => 8, _ => unreachable!() };
    let identity = &p[prefix..];
    let identity = match identity[0] {
        0 => None,
        1 | 2 => Some(Arc::new(Identity::Body { value: identity[1], theorem: identity[0] == 2 })),
        5 => Some(Arc::new(Identity::Theorem {
            fingerprint: identity[1..5].iter().fold(0u128, |f, &w| f << 32 | w as u128),
        })),
        3 => Some(Arc::new(Identity::Inductive {
            params: identity[1] as usize, indices: identity[2] as usize,
            nested: identity[3] as usize, recursive: identity[4] != 0, reflexive: identity[5] != 0,
            ctors: words(image, identity[6], identity[7]).to_vec(),
            all: words(image, identity[8], identity[9]).to_vec(),
            unsafe_: identity[10] != 0,
        })),
        4 => Some(Arc::new(Identity::Constructor {
            induct: identity[1], params: identity[2] as usize, fields: identity[3] as usize, unsafe_: identity[4] != 0,
        })),
        _ => panic!("invalid declaration identity tag"),
    };
    assert!(r[5] & !3 == 0, "invalid declaration flags");
    (
        r[0],
        Arc::new(Decl {
            name: r[0],
            params: words(image, r[1], r[2]).to_vec(),
            ty: r[3],
            kind,
            unsafe_: r[5] & 1 != 0,
            partial: r[5] & 2 != 0,
            identity,
        }),
    )
}
