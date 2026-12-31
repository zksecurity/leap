#![feature(fn_traits, try_reserve_kind, hint_must_use, slice_index_methods, temporary_niche_types)]
#![allow(dead_code, unused_imports, deprecated)]
// This example is compiled beside the stamped kernel source and its locked dependencies.
include!("../src/modules.rs");

use num_bigint::BigUint;
use num_traits::{One, Zero};
use rustc_hash::{FxBuildHasher, FxHasher};
use smallvec::{Array as SmallArray, SmallVec};
use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasher, Hasher};

fn check(name: &str, applied: &str, result: impl std::fmt::Display) {
    println!("{name}\t{name}{applied} = {result}");
}

fn checked_property(name: &str, applied: &str, expected: &str) {
    check(name, applied, format!("{expected} /- asserted Rust property -/"));
}

fn main() {
    assert!(cfg!(all(
        target_arch = "x86_64",
        target_endian = "little",
        target_pointer_width = "64"
    )));
    // The shipped kernel's and the extraction's arithmetic: debug assertions and overflow checks off.
    assert!(!cfg!(debug_assertions));
    assert_eq!(std::hint::black_box(usize::MAX) + std::hint::black_box(1), 0);
    assert_eq!(std::hint::black_box(1u64) << std::hint::black_box(65u32), 2);

    check_kernel_constants();
    numbers();
    big_uint_arithmetic();
    options();
    lazy_adapters();
    hash_maps();
    composite_hashes();
    basics();
    texts_and_vecs();
    tuples_and_numbers();
    iterators();
    small_vecs();
    remaining_items();
    contract_relations();
    iterator_members();
    iterator_members_b();
    json_members();
    boundary_inputs();
    zip_builders();
    small_items();
    adapter_builders();
    cow_and_ranges();
    small_vec_and_boxed();
    texts();
    collections();
    adapters();
    sequences();
    comparator_short_circuit();
    iterator_minimum();
    shared_calls();
    big_uint_representation();
    classed_properties();
    image_additions();
    linked_list();
    let unit: () = Default::default();
    check(
        "Tuple.Insts.CoreDefaultDefault.default",
        "",
        format!("ok {unit:?}"),
    );
    let opt: Option<u32> = Default::default();
    check(
        "core.option.Option.Insts.CoreDefaultDefault.default",
        " U32",
        if opt.is_some() {
            "ok (some 0#u32)"
        } else {
            "ok none"
        },
    );
    let text = String::new();
    check("alloc.string.String.new", "", format!("ok {text:?}"));
    let vec: Vec<u8> = Default::default();
    checked_property(
        "alloc.vec.Vec.Insts.CoreDefaultDefault.default",
        " U8",
        "ok (alloc.vec.Vec.new U8)",
    );
    assert!(vec.is_empty());

    for (name, value) in [("Zero.zero", BigUint::zero()), ("One.one", BigUint::one())] {
        check(
            &format!("num_bigint.biguint.BigUint.Insts.Num_traitsIdentities{name}"),
            "",
            format!("ok ⟨{value}⟩"),
        );
    }
    let builder: FxBuildHasher = Default::default();
    let FxBuildHasher = builder;
    checked_property(
        "rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default",
        "",
        "ok ()",
    );
    let pair: (bool, u32) = Default::default();
    check(
        "Pair.Insts.CoreDefaultDefault.default",
        " ⟨ok false⟩ ⟨ok 0#u32⟩",
        format!("ok ({}, {}#u32)", pair.0, pair.1),
    );
    let triple: (u8, bool, u32) = Default::default();
    check(
        "TupleVUT.Insts.CoreDefaultDefault.default",
        " ⟨ok 0#u8⟩ ⟨ok false⟩ ⟨ok 0#u32⟩",
        format!("ok ({}#u8, {}, {}#u32)", triple.0, triple.1, triple.2),
    );
    let map: HashMap<u8, u32, FxBuildHasher> = Default::default();
    let set: HashSet<u8, FxBuildHasher> = Default::default();
    assert!(map.is_empty() && set.is_empty());
    checked_property(
        "std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default",
        " U8 U32 (S := Unit) ⟨ok ()⟩",
        "ok ⟨⟨[], by simp⟩, by simp⟩",
    );
    checked_property(
        "std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default",
        " U8 (S := Unit) ⟨ok ()⟩",
        "ok ⟨⟨⟨[], by simp⟩, by simp⟩⟩",
    );
    let small: SmallVec<[u32; 4]> = SmallVec::new();
    assert!(small.is_empty());
    checked_property(
        "smallvec.SmallVec.new",
        " (A := Array U32 4#usize) (Clause0_Item := U32) ⟨ok 4#usize⟩",
        "ok ⟨alloc.vec.Vec.new _⟩",
    );
    for (width, actual) in [
        (4, <[u32; 4] as SmallArray>::size()),
        (8, <[u32; 8] as SmallArray>::size()),
        (16, <[u32; 16] as SmallArray>::size()),
    ] {
        check(
            &format!("ArrayT{width}.Insts.SmallvecArray.size"),
            " U32",
            format!("ok {actual}#usize"),
        );
    }
    for x in 0u8..=255 {
        check(
            "core.num.U8.is_ascii_digit",
            &format!(" {x}#u8"),
            format!("ok {}", x.is_ascii_digit()),
        );
    }
    for n in [
        0u64,
        1,
        2,
        3,
        7,
        8,
        63,
        64,
        1 << 32,
        1 << 63,
        u64::MAX - 1,
        u64::MAX,
    ] {
        check(
            "core.num.U64.trailing_zeros",
            &format!(" {n}#u64"),
            format!("ok {}#u32", n.trailing_zeros()),
        );
        check(
            "core.num.U64.count_ones",
            &format!(" {n}#u64"),
            format!("ok {}#u32", n.count_ones()),
        );
        let z = usize::try_from(n).expect("the kernel image targets x86-64");
        check(
            "core.num.Usize.trailing_zeros",
            &format!(" {z}#usize"),
            format!("ok {}#u32", z.trailing_zeros()),
        );
        let pow = z
            .checked_next_power_of_two()
            .map(|p| format!("(some {p}#usize)"))
            .unwrap_or_else(|| "none".into());
        check(
            "core.num.Usize.checked_next_power_of_two",
            &format!(" {z}#usize"),
            format!("ok {pow}"),
        );
        for k in [1u64, 2, 3, 1 << 63, u64::MAX] {
            check(
                "core.num.U64.div_ceil",
                &format!(" {n}#u64 {k}#u64"),
                format!("ok {}#u64", n.div_ceil(k)),
            );
        }
    }
    for a in [0u32, 1, 2, 65535, 65536, u32::MAX] {
        for b in [0u32, 1, 2, 65535, 65536, u32::MAX] {
            check(
                "core.num.U32.saturating_mul",
                &format!(" {a}#u32 {b}#u32"),
                format!("ok {}#u32", a.saturating_mul(b)),
            );
        }
    }
    for len in [0, 1, 2, 3, 4, 7, 8, 15, 16, 17, 31, 32, 33] {
        let v: Vec<u8> = (0..len).map(|i| (i * 13 + 19) as u8).collect();
        let mut h: FxHasher = builder.build_hasher();
        h.write(&v);
        let lean = v
            .iter()
            .map(|b| format!("{b}#u8"))
            .collect::<Vec<_>>()
            .join(", ");
        let name = "rustc_hash.FxHasher.Insts.CoreHashHasher.write";
        guard(
            name,
            format!(
                "returns ({name} ⟨[]⟩ (Slice.from [{lean}] (by scalar_tac))) (fun h => KernelModel.fxFinish h.writes == {}#u64)",
                h.finish()
            ),
        );
        check(
            "rustc_hash.FxHasher.Insts.CoreHashHasher.finish",
            &format!(" ⟨[[{lean}]]⟩"),
            format!("ok {}#u64", h.finish()),
        );
    }
}

fn guard(name: &str, expression: String) {
    println!("{name}\t#guard {expression}");
}

fn option<T>(x: Option<T>, show: impl FnOnce(T) -> String) -> String {
    x.map(|v| format!("(some {})", show(v)))
        .unwrap_or_else(|| "none".into())
}

fn bytes(xs: &[u8]) -> String {
    format!(
        "[{}]",
        xs.iter()
            .map(|x| format!("{x}#u8"))
            .collect::<Vec<_>>()
            .join(", ")
    )
}

fn numbers() {
    for n in [0u128, 1, 2, 31, 32, 63, 64, u64::MAX as u128, u128::MAX] {
        let a = BigUint::from(n);
        let prefix = "num_bigint.biguint.BigUint";
        for (f, result) in [
            ("Insts.Num_traitsIdentitiesZero.is_zero", a.is_zero()),
            ("Insts.Num_traitsIdentitiesOne.is_one", a.is_one()),
        ] {
            check(
                &format!("{prefix}.{f}"),
                &format!(" ⟨{n}⟩"),
                format!("ok {result}"),
            );
        }
        let name = format!("{prefix}.bits");
        guard(&name, format!("({name} ⟨{n}⟩).reducesTo {}#u64", a.bits()));
        for b in [1u32, 3, 32] {
            for (method, value) in [
                ("Insts.CoreOpsArithDivBigUintBigUint.div", &a / b),
                ("Insts.CoreOpsArithRemBigUintBigUint.rem", &a % b),
            ] {
                check(
                    &format!("{prefix}.{method}"),
                    &format!(" ⟨{n}⟩ ⟨{b}⟩"),
                    format!("ok ⟨{value}⟩"),
                );
            }
            check(
                &format!("{prefix}.Insts.CoreOpsBitShlU32BigUint.shl"),
                &format!(" ⟨{n}⟩ {b}#u32"),
                format!("ok ⟨{}⟩", &a << b),
            );
        }
    }
    for n in [0u32, 65, 0xd7ff, 0xd800, 0xdfff, 0xe000, 0x10ffff, 0x110000] {
        let ch = option(char::from_u32(n), |c| format!("(Char.ofNat {})", c as u32));
        check(
            "core.char.methods.Char.from_u32",
            &format!(" {n}#u32"),
            format!("ok {ch}"),
        );
    }
    for x in [0u8, 47, 48, 57, 58, 255] {
        let f = "core.num.U8.is_ascii_digit.Insts";
        let name = format!("{f}.CoreOpsFunctionFnOnceTupleShared0U8Bool.call_once");
        guard(
            &name,
            format!("({name} () {x}#u8).reducesTo {}", x.is_ascii_digit()),
        );
        let name = format!("{f}.CoreOpsFunctionFnMutTupleShared0U8Bool.call_mut");
        guard(
            &name,
            format!("({name} () {x}#u8).reducesTo ({}, ())", x.is_ascii_digit()),
        );
    }
}

fn big_uint_arithmetic() {
    use num_integer::Integer;
    use num_traits::ToPrimitive;
    let prefix = "num_bigint.biguint.BigUint";
    for (x, y) in [(0u128, 0u64), (1, 7), (15, 5), (u32::MAX as u128 + 1, 15),
                   (i64::MAX as u128, 1), (i64::MAX as u128 + 1, 99),
                   (u64::MAX as u128, u64::MAX), (u128::MAX, u64::MAX)] {
        let a = BigUint::from(x);
        let b = BigUint::from(y);
        let args = format!(" ⟨{x}⟩ ⟨{y}⟩");
        let mut dest = a.clone();
        dest.clone_from(&b);
        for (method, value) in [
            ("CoreOpsArithAddBigUintBigUint.add", a.clone() + b.clone()),
            ("CoreOpsArithMulBigUintBigUint.mul", a.clone() * b.clone()),
            ("CoreOpsArithMulShared0BigUintBigUint.mul", a.clone() * &b),
            ("CoreOpsBitBitAndBigUintBigUint.bitand", a.clone() & b.clone()),
            ("CoreOpsBitBitOrBigUintBigUint.bitor", a.clone() | b.clone()),
            ("CoreOpsBitBitXorBigUintBigUint.bitxor", a.clone() ^ b.clone()),
            ("Num_integerIntegerParseBigIntError.gcd", a.gcd(&b)),
            ("CoreCloneClone.clone_from", dest),
        ] {
            check(&format!("{prefix}.Insts.{method}"), &args, format!("ok ⟨{value}⟩"));
        }
        check("Shared0BigUint.Insts.CoreOpsArithAddBigUintBigUint.add", &args, format!("ok ⟨{}⟩", &a + b.clone()));
        check("Shared0BigUint.Insts.CoreOpsArithAddU64BigUint.add", &format!(" ⟨{x}⟩ {y}#u64"), format!("ok ⟨{}⟩", &a + y));
        for (method, result) in [
            (format!("{prefix}.Insts.CoreOpsArithSubBigUintBigUint.sub"), std::panic::catch_unwind(|| a.clone() - b.clone())),
            ("Shared0BigUint.Insts.CoreOpsArithSubBigUintBigUint.sub".into(), std::panic::catch_unwind(|| &a - b.clone())),
        ] {
            match result {
                Ok(value) => check(&method, &args, format!("ok ⟨{value}⟩")),
                Err(_) => guard(&method, format!("panics ({method}{args})")),
            }
        }
        check(&format!("{prefix}.Insts.CoreCmpPartialEqBigUint.eq"), &args, format!("ok {}", a.eq(&b)));
        let ordering = option(a.partial_cmp(&b), |ord| match ord {
            std::cmp::Ordering::Less => ".lt".into(),
            std::cmp::Ordering::Equal => ".eq".into(),
            std::cmp::Ordering::Greater => ".gt".into(),
        });
        check(&format!("{prefix}.Insts.CoreCmpPartialOrdBigUint.partial_cmp"), &args, format!("ok {ordering}"));
        check(&format!("{prefix}.Insts.CoreCloneClone.clone"), &format!(" ⟨{x}⟩"), format!("ok ⟨{}⟩", a.clone()));
        let digits = a.to_u32_digits();
        let name = format!("{prefix}.digits");
        guard(&name, format!("{name} {x} == {}", words(&digits)));
        let name = format!("{prefix}.digitsValue");
        guard(&name, format!("{name} {} == {}", words(&digits), BigUint::new(digits.clone())));
        let name = format!("{prefix}.decimal");
        guard(&name, format!("{name} ⟨{x}⟩ == \"{a}\""));
        for (method, result) in [
            ("to_u32", option(a.to_u32(), |v| format!("{v}#u32"))),
            ("to_u64", option(a.to_u64(), |v| format!("{v}#u64"))),
            ("to_i64", option(a.to_i64(), |v| format!("{v}#i64"))),
        ] {
            let name = format!("{prefix}.Insts.Num_traitsCastToPrimitive.{method}");
            guard(&name, format!("({name} ⟨{x}⟩).reducesTo {result}"));
        }
        let k = y as u32;
        let mut incremented = a.clone();
        incremented += k;
        check(&format!("{prefix}.Insts.CoreOpsArithAddAssignU32.add_assign"), &format!(" ⟨{x}⟩ {k}#u32"), format!("ok ⟨{incremented}⟩"));
        check(&format!("{prefix}.Insts.CoreConvertFromU32.from"), &format!(" {k}#u32"), format!("ok ⟨{}⟩", BigUint::from(k)));
        check(&format!("{prefix}.Insts.CoreConvertFromU64.from"), &format!(" {y}#u64"), format!("ok ⟨{}⟩", BigUint::from(y)));
        let exponent = k % 5;
        check(&format!("{prefix}.pow"), &format!(" ⟨{x}⟩ {exponent}#u32"), format!("ok ⟨{}⟩", a.pow(exponent)));
    }
}

fn words(xs: &[u32]) -> String {
    format!(
        "[{}]",
        xs.iter()
            .map(|x| format!("{x}#u32"))
            .collect::<Vec<_>>()
            .join(", ")
    )
}

fn sequences() {
    let name = "core.num.nonzero.NonZeroUsizeNonZeroUsizeInner.MIN";
    guard(
        name,
        format!(
            "returns {name} (fun | .mkUsize n => n.val == {}#usize)",
            std::num::NonZeroUsize::MIN.get()
        ),
    );
    let name = "rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher.build_hasher";
    let h = FxBuildHasher.build_hasher();
    guard(
        name,
        format!(
            "returns ({name} ()) (fun h => h.writes.isEmpty && KernelModel.fxFinish h.writes == {}#u64)",
            h.finish()
        ),
    );
    for xs in [&[][..], &[2u32][..], &[2, 4, 4, 4, 9][..]] {
        let v = format!(
            "(alloc.vec.Vec.from ({} : List U32) (by scalar_tac))",
            words(xs)
        );
        let s = format!("(Slice.from ({} : List U32) (by scalar_tac))", words(xs));
        let mut vec = xs.to_vec();
        let popped = option(vec.pop(), |x| format!("{x}#u32"));
        let rest = words(&vec);
        let name = "alloc.vec.Vec.pop";
        guard(
            name,
            format!("returns ({name} Unit {v}) (fun (x,v) => x == {popped} && v.val == {rest})"),
        );
        let name = "alloc.vec.into_iter.DoubleEndedIteratorIntoIter.next_back";
        let mut iter = xs.to_vec().into_iter();
        let last = option(iter.next_back(), |x| format!("{x}#u32"));
        guard(
            name,
            format!(
                "returns ((core.iter.traits.double_ended.DoubleEndedIteratorVecIntoIter U32).next_back {v}) (fun (x,it) => x == {last} && it.val == {})",
                words(iter.as_slice())
            ),
        );
        let name = "core.slice.Slice.split_first";
        let first = option(xs.split_first(), |(x, tail)| {
            format!("({x}#u32, {})", words(tail))
        });
        guard(
            name,
            format!("returns ({name} {s}) (fun o => (o.map fun (x,t) => (x,t.val)) == {first})"),
        );
        let name = "core.slice.Slice.last_mut";
        let mut tail = xs.to_vec();
        let mut cell = tail.last_mut();
        let last = option(cell.as_deref().copied(), |x| format!("{x}#u32"));
        if let Some(last) = cell.as_deref_mut() {
            *last = 11;
        }
        guard(
            name,
            format!(
                "returns ({name} {s}) (fun (x,back) => x == {last} && (back (some 11#u32)).val == {})",
                words(&tail)
            ),
        );
        for i in [0, xs.len().saturating_sub(1)] {
            if i < xs.len() {
                let mut v1 = xs.to_vec();
                let swapped = v1.swap_remove(i);
                let name = "alloc.vec.Vec.swap_remove";
                guard(
                    name,
                    format!(
                        "returns ({name} Unit {v} {i}#usize) (fun (x,u) => x == {swapped}#u32 && u.val == {})",
                        words(&v1)
                    ),
                );
            }
        }
        let hi = xs.len().min(2);
        let mut extended = xs.to_vec();
        extended.extend_from_within(0..hi);
        let name = "alloc.vec.Vec.extend_from_within";
        guard(
            name,
            format!(
                "returns ({name} Unit core.clone.CloneU32 spanBounds {v} (0#usize, {hi}#usize)) (fun u => u.val == {})",
                words(&extended)
            ),
        );
        let mut remaining = xs.to_vec();
        let drained: Vec<_> = remaining.drain(0..hi).collect();
        let name = "alloc.vec.Vec.drain";
        guard(
            name,
            format!(
                "returns ({name} Unit spanBounds {v} (0#usize, {hi}#usize)) (fun (d,v) => d.remaining == {} && v.val == {})",
                words(&drained),
                words(&remaining)
            ),
        );
        for n in [0u32, 2, 4, 6, 9, 10] {
            let name = "core.slice.Slice.binary_search";
            let (arm, index) = match xs.binary_search(&n) {
                Ok(i) => ("Ok", i),
                Err(i) => ("Err", i),
            };
            guard(
                name,
                format!(
                    "returns ({name} core.cmp.OrdU32 {s} {n}#u32) (fun r => match r with | .{arm} i => i == {index}#usize | _ => false)"
                ),
            );
            let name = "core.slice.Slice.partition_point";
            guard(
                name,
                format!(
                    "({name} (lessThan {n}#u32) {s} ()).reducesTo {}#usize",
                    xs.partition_point(|x| *x < n)
                ),
            );
        }
        let name = "smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.next";
        let mut iter = SmallVec::<[u32; 4]>::from_slice(xs).into_iter();
        let next = option(iter.next(), |x| format!("{x}#u32"));
        guard(
            name,
            format!(
                "returns ({name} smallArray ⟨{}⟩) (fun (x,it) => x == {next} && it.remaining == {})",
                words(xs),
                words(iter.as_slice())
            ),
        );
    }
}

fn int_reply<T: std::fmt::Display>(
    answer: Result<T, std::num::ParseIntError>,
    suffix: &str,
) -> String {
    use std::num::IntErrorKind;
    match answer {
        Ok(n) => format!("fun r => match r with | .Ok n => n == {n}#{suffix} | _ => false"),
        Err(e) => {
            let kind = match e.kind() {
                IntErrorKind::Empty => "empty",
                IntErrorKind::InvalidDigit => "invalidDigit",
                IntErrorKind::PosOverflow => "posOverflow",
                other => panic!("unexpected unsigned integer error: {other:?}"),
            };
            format!("fun r => match r with | .Err .{kind} => true | _ => false")
        }
    }
}

fn texts() {
    for s in [
        "",
        "+",
        "++",
        "++1",
        "+0",
        "-1",
        "_",
        "_1",
        "1__",
        "0",
        "7",
        "9",
        "2A",
        "ff",
        "Z",
        "4294967295",
        "4294967296",
        "18446744073709551615",
        "18446744073709551616",
        "184467440737095516160x",
        "é",
    ] {
        let input = format!(
            "(Slice.from ({} : List U8) (by scalar_tac))",
            bytes(s.as_bytes())
        );
        let name = "U64.Insts.CoreStrTraitsFromStrParseIntError.from_str";
        guard(
            name,
            format!(
                "returns ({name} {input}) ({})",
                int_reply(s.parse::<u64>(), "u64")
            ),
        );
        for radix in [2, 10, 16, 36] {
            let name = "core.num.U32.from_str_radix";
            guard(
                name,
                format!(
                    "returns ({name} {input} {radix}#u32) ({})",
                    int_reply(u32::from_str_radix(s, radix), "u32")
                ),
            );
        }
        let name = "num_bigint.biguint.BigUint.Insts.CoreStrTraitsFromStrParseBigIntError.from_str";
        let pred = match s.parse::<BigUint>() {
            Ok(x) => format!("fun r => match r with | .Ok n => n.val == {x} | _ => false"),
            Err(e) => {
                let debug = format!("{e:?}");
                let kind = debug
                    .strip_prefix("ParseBigIntError { kind: ")
                    .and_then(|v| v.strip_suffix(" }"))
                    .unwrap();
                format!("fun r => match r with | .Err e => e.debugKind == \"{kind}\" | _ => false")
            }
        };
        guard(name, format!("returns ({name} {input}) ({pred})"));
        let name = "core.str.Str.bytes";
        let bytes_iter: Vec<_> = s.bytes().collect();
        guard(
            name,
            format!(
                "returns ({name} {input}) (fun it => it.source.i == 0 && it.source.slice.val == {})",
                bytes(&bytes_iter)
            ),
        );
    }
    let inputs: &[&[u8]] = &[
        b"",
        b"plain",
        b"\x7f",
        b"\xc2\x80",
        b"\xdf\xbf",
        b"\xe0\xa0\x80",
        b"\xed\x9f\xbf",
        b"\xef\xbf\xbf",
        b"\xf0\x90\x80\x80",
        b"\xf4\x8f\xbf\xbf",
        b"a\x80",
        b"a\xc0\xbf",
        b"a\xc2",
        b"a\xc2b",
        b"a\xe0\x9f\xbf",
        b"a\xed\xa0\x80",
        b"a\xe1\x80",
        b"a\xe1\x80z",
        b"a\xf4\x90\x80\x80",
        b"a\xf0\x8f\x80\x80",
        b"a\xf0\x90\x80",
        b"a\xf0\x90\x80z",
        b"a\xf5\x80\x80\x80",
        b"a\xff",
    ];
    let name = "core.str.converts.from_utf8";
    for &xs in inputs {
        let pred = match std::str::from_utf8(xs) {
            Ok(s) => format!(
                "fun r => match r with | .Ok s => s.val == {} | _ => false",
                bytes(s.as_bytes())
            ),
            Err(e) => format!(
                "fun r => match r with | .Err e => e.valid_up_to == {} && e.error_len == {} | _ => false",
                e.valid_up_to(),
                option(e.error_len(), |n| n.to_string())
            ),
        };
        guard(
            name,
            format!(
                "returns ({name} (Slice.from {} (by scalar_tac))) ({pred})",
                bytes(xs)
            ),
        );
    }
    let name = "StdModel.strOfString";
    for s in ["", "a", "a😀é"] {
        guard(
            name,
            format!(
                "returns ({name} {s:?}) (fun out => out.val == {})",
                bytes(s.as_bytes())
            ),
        );
    }
    struct Narrow(u64);
    impl num_traits::ToPrimitive for Narrow {
        fn to_i64(&self) -> Option<i64> {
            i64::try_from(self.0).ok()
        }
        fn to_u64(&self) -> Option<u64> {
            Some(self.0)
        }
    }
    for n in [0u64, u32::MAX as u64, u32::MAX as u64 + 1] {
        let reply = num_traits::ToPrimitive::to_u32(&Narrow(n));
        let name = "num_traits.cast.ToPrimitive.to_u32.default";
        guard(
            name,
            format!(
                "({name} narrow {n}#u64).reducesTo {}",
                option(reply, |n| format!("{n}#u32"))
            ),
        );
    }
    let name = "alloc.string.String.with_capacity";
    let max = usize::MAX;
    assert!(matches!(
        String::new().try_reserve_exact(max).unwrap_err().kind(),
        std::collections::TryReserveErrorKind::CapacityOverflow
    ));
    assert!(std::panic::catch_unwind(|| String::with_capacity(max)).is_err());
    guard(
        name,
        format!("panics ({name} (UScalar.mk (BitVec.ofNat _ {max})))"),
    );
    for s in ["", "a", "é", "a😀b"] {
        let input = format!("(Slice.from {} (by scalar_tac))", bytes(s.as_bytes()));
        for i in 0..=s.len() + 1 {
            guard(
                "StdModel.charBoundary",
                format!(
                    "StdModel.charBoundary {input} {i} == {}",
                    s.is_char_boundary(i)
                ),
            );
        }
        for t in ["", "aa", "é", "中"] {
            let other = format!("(Slice.from {} (by scalar_tac))", bytes(t.as_bytes()));
            let expect = match s.cmp(t) {
                std::cmp::Ordering::Less => "lt",
                std::cmp::Ordering::Equal => "eq",
                std::cmp::Ordering::Greater => "gt",
            };
            let name = "Str.Insts.CoreCmpOrd.cmp";
            guard(
                name,
                format!("({name} {input} {other}).reducesTo .{expect}"),
            );
        }
    }
    let name = "num_bigint.biguint.BigUint.decimalValue";
    for s in ["0", "123", "1_2_3", "123456789012345678901234567890"] {
        let expected = s.parse::<BigUint>().unwrap();
        guard(
            name,
            format!("{name} {} 0 == {expected}", bytes(s.as_bytes())),
        );
    }
    for n in [0, 1, 16] {
        let name = "alloc.string.String.with_capacity";
        guard(
            name,
            format!(
                "({name} {n}#usize).reducesTo {:?}",
                String::with_capacity(n)
            ),
        );
    }
}

// A comparison can abort the search. Label two probes so the first observed
// failure distinguishes order as well as which positions were visited.
fn comparator_short_circuit() {
    let name = "core.slice.Slice.binary_search";
    let xs = [0u32, 1, 2, 3, 4];
    for key in [0u32, 2, 4, 5] {
        for (first, second) in [(0, 1), (3, 4), (4, 3), (7, 8)] {
            let got = std::panic::catch_unwind(|| {
                xs.binary_search_by(|x| {
                    if *x == first {
                        std::panic::panic_any(1u8);
                    }
                    if *x == second {
                        std::panic::panic_any(2u8);
                    }
                    x.cmp(&key)
                })
            });
            let call = format!(
                "({name} (fallibleOrd {first}#u32 {second}#u32) (Slice.from {} (by scalar_tac)) {key}#u32)",
                words(&xs)
            );
            let pred = match got {
                Ok(Ok(i)) => format!("returns {call} (fun | .Ok i => i == {i}#usize | _ => false)"),
                Ok(Err(i)) => {
                    format!("returns {call} (fun | .Err i => i == {i}#usize | _ => false)")
                }
                Err(reason) => {
                    let which = reason
                        .downcast::<u8>()
                        .expect("unexpected comparator panic");
                    let err = match *which {
                        1 => "assertionFailure",
                        2 => "panic",
                        _ => unreachable!(),
                    };
                    format!("match {call}.match with | .vis (.fail .{err}) _ => true | _ => false")
                }
            };
            guard(name, pred);
        }
    }
}

fn collections() {
    let history = [2u32, 7, 11];
    let mut m: HashMap<u32, u32, FxBuildHasher> = HashMap::default();
    let mut set: HashSet<u32, FxBuildHasher> = HashSet::default();
    for x in history {
        m.insert(x, 2 * x);
        set.insert(x);
    }
    let pairs = |v: &[(u32, u32)]| {
        format!(
            "[{}]",
            v.iter()
                .map(|(x, y)| format!("({x}#u32,{y}#u32)"))
                .collect::<Vec<_>>()
                .join(",")
        )
    };
    let source = [(2u32, 4u32), (7, 14), (11, 22)];
    let fixture = "fixtureMap32";
    let cloned = m.clone();
    let name = "std.collections.hash.map.HashMap.Insts.CoreCloneClone.clone";
    let cloned_checks = source
        .iter()
        .map(|(k, _)| {
            format!(
                "out.contents.entries.lookup {k}#u32 == some {}#u32",
                cloned[k]
            )
        })
        .collect::<Vec<_>>()
        .join(" && ");
    println!(
        "{name}\texample : returns ({name} core.clone.CloneU32 core.clone.CloneU32 cloneUnit cloneUnit {fixture}) (fun out => out.contents.entries.length == {} && {cloned_checks}) = true := by obtain ⟨out, step, eq, _⟩ := Leap.Refinement.Models.hashMap_clone_spec core.clone.CloneU32 core.clone.CloneU32 cloneUnit cloneUnit (fun _ => rfl) (fun _ => rfl) {fixture}; rw [step]; change (_ && _) = true; simp only [eq]; decide +kernel",
        cloned.len()
    );
    let mut cleared = m.clone();
    cleared.clear();
    let name = "std.collections.hash.map.HashMap.clear";
    guard(
        name,
        format!(
            "returns ({name} {fixture}) (fun out => out.contents.entries.isEmpty == {})",
            cleared.is_empty()
        ),
    );
    let name = "BoxSlice.Insts.CoreConvertFromShared0Slice.from";
    let boxed = Box::<[u32]>::from(history.as_slice());
    guard(
        name,
        format!(
            "returns ({name} core.clone.CloneU32 (Slice.from {} (by scalar_tac))) (fun out => out.val == {})",
            words(&history),
            words(&boxed)
        ),
    );
    let name = "std.collections.hash.map.HashMap.entry";
    for k in [2u32, 7, 9] {
        let mut copy = m.clone();
        let reply = match copy.entry(k) {
            std::collections::hash_map::Entry::Occupied(e) => format!(
                "fun | (.Occupied e,_) => e.keyValue == {k}#u32 && e.value == {}#u32 | _ => false",
                e.get()
            ),
            std::collections::hash_map::Entry::Vacant(_) => format!(
                "fun | (.Vacant e,_) => e.keyValue == {k}#u32 && e.value.isNone | _ => false"
            ),
        };
        println!(
            "{name}\texample (hash : core.hash.Hash U32) (builder : core.hash.BuildHasher Unit Unit) : returns ({name} core.cmp.EqU32 hash builder {fixture} {k}#u32) ({reply}) = true := by simp [std.collections.hash.map.HashMap.entry, fixtureMap32, KernelModel.FiniteMap.search, returns, bind_ok, show 4 ≤ Usize.max by scalar_tac]"
        );
    }
    let items = m.iter().map(|(x, y)| (*x, *y)).collect::<Vec<_>>();
    for j in 0..=items.len() {
        let name = "std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next";
        let mut it = m.iter().skip(j);
        let got = option(it.next(), |(x, y)| format!("({x}#u32,{y}#u32)"));
        let rest = it.map(|(x, y)| (*x, *y)).collect::<Vec<_>>();
        guard(
            name,
            format!(
                "returns ({name} (K := U32) (V := U32) ⟨{}⟩) (fun (got,it) => got == {got} && it.remaining == {})",
                pairs(&items[j..]),
                pairs(&rest)
            ),
        );
    }
    let items = set.clone().into_iter().collect::<Vec<_>>();
    for j in 0..=items.len() {
        let name = "std.collections.hash.set.IntoIter.Insts.CoreIterTraitsIteratorIterator.next";
        let mut it = set.clone().into_iter().skip(j);
        let got = option(it.next(), |v| format!("{v}#u32"));
        guard(
            name,
            format!(
                "returns ({name} (K := U32) (A := Unit) ⟨{}⟩) (fun (got,it) => got == {got} && it.remaining == {})",
                words(&items[j..]),
                words(&it.collect::<Vec<_>>())
            ),
        );
    }
    let name = "num_bigint.biguint.BigUint.new";
    for words_in in [vec![], vec![0, 0], vec![0, 1, 0], vec![u32::MAX, 0, 1]] {
        let n = BigUint::new(words_in.clone());
        guard(
            name,
            format!(
                "returns ({name} (alloc.vec.Vec.from {} (by scalar_tac))) (fun v => v.val == {n})",
                words(&words_in)
            ),
        );
        let get = "num_bigint.biguint.BigUint.to_u32_digits";
        guard(
            get,
            format!(
                "returns ({get} ⟨{n}⟩) (fun v => v.val == {})",
                words(&n.to_u32_digits())
            ),
        );
    }
    let ord_sum = "Usize.Insts.CoreIterTraitsAccumSumUsize.sum";
    for xs in [vec![], vec![2usize, 3, 7]] {
        let show = xs
            .iter()
            .map(|n| format!("{n}#usize"))
            .collect::<Vec<_>>()
            .join(",");
        let size = xs.len();
        guard(
            ord_sum,
            format!(
                "({ord_sum} (StdModel.arrayIterator Usize {size}#usize) ⟨[{show}]⟩).reducesTo {}#usize",
                xs.into_iter().sum::<usize>()
            ),
        );
    }
}

fn array_from_fn<const N: usize>() {
    let name = "core.array.from_fn";
    for bad in [0, N / 2, N] {
        let mut count = 0usize;
        let result = panicked(|| std::array::from_fn::<_, N, _>(|i| {
            assert_ne!(i, bad);
            let pair = (i, count);
            count += 1;
            pair
        }));
        let call = format!("{name} (N := {N}#usize) (arrayElement {bad}#usize) 0#usize");
        match result {
            Some(xs) => {
                let pairs = xs.map(|(i, n)| format!("({i}#usize,{n}#usize)")).join(",");
                guard(name, format!("returns ({call}) (fun a => a.val == [{pairs}])"));
            }
            None => guard(name, format!("panics ({call})")),
        }
    }
}

fn adapters() {
    array_from_fn::<0>();
    array_from_fn::<4>();
    let a = [23u32, 13, 22, 11];
    let vec_input = format!("(alloc.vec.Vec.from {} (by scalar_tac))", words(&a));
    let arr = format!("(Array.from {} (by decide) : Array U32 4#usize)", words(&a));
    let mut sorted = a;
    sorted.sort_by_key(|x| x / 10);
    let name = "alloc.slice.Slice.sort_by_key";
    guard(
        name,
        format!(
            "returns ({name} tens core.cmp.OrdU32 (Slice.from {} (by scalar_tac)) ()) (fun s => s.val == {})",
            words(&a),
            words(&sorted)
        ),
    );
    let name = "core.array.Array.map";
    guard(
        name,
        format!(
            "returns ({name} tens {arr} ()) (fun a => a.val == {})",
            words(&a.map(|x| x / 10))
        ),
    );
    for src in [vec![], vec![3u32, 9], vec![8, 2, 1, 7, 5]] {
        let mut v = a.to_vec();
        v.clone_from(&src);
        let name = "alloc.vec.Vec.Insts.CoreCloneClone.clone_from";
        guard(
            name,
            format!(
                "returns ({name} core.clone.CloneU32 cloneUnit {vec_input} (alloc.vec.Vec.from {} (by scalar_tac))) (fun v => v.val == {})",
                words(&src),
                words(&v)
            ),
        );
    }
    for n in [0u32, 15, 30] {
        let mut it = a.into_iter();
        let pos = option(it.position(|x| x < n), |p| format!("{p}#usize"));
        let name = "core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.position";
        guard(
            name,
            format!(
                "returns ({name} (N := 4#usize) (lessThan {n}#u32) ⟨{}⟩ ()) (fun (p,i) => p == {pos} && i.remaining == {})",
                words(&a),
                words(it.as_slice())
            ),
        );
        for op in ["all", "any", "find", "position"] {
            let mut it = SmallVec::<[u32; 4]>::from_slice(&a).into_iter();
            let result = match op {
                "all" => it.all(|x| x < n).to_string(),
                "any" => it.any(|x| x < n).to_string(),
                "find" => option(it.find(|x| *x < n), |v| format!("{v}#u32")),
                "position" => option(it.position(|x| x < n), |p| format!("{p}#usize")),
                _ => unreachable!(),
            };
            let name = format!("smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.{op}");
            guard(
                &name,
                format!(
                    "returns ({name} smallArray (lessThan {n}#u32) ⟨{}⟩ ()) (fun (r,i) => r == {result} && i.remaining == {})",
                    words(&a),
                    words(it.as_slice())
                ),
            );
        }
    }
    let mut v = a.to_vec();
    let drained: Vec<_> = v.drain(1..3).collect();
    let name = "alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.count";
    guard(
        name,
        format!(
            "({name} (T := U32) (A := Unit) ⟨{}⟩).reducesTo {}#usize",
            words(&drained),
            drained.len()
        ),
    );
    let mut doc = json::Document::default();
    let name = "json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.count";
    let count = doc.parse("[1,2]").unwrap().elements().unwrap().count();
    let fixture = "⟨⟨toStr \"[1,2]\", ⟨alloc.vec.Vec.new _, alloc.vec.Vec.from [0#u32,1#u32] (by scalar_tac), alloc.vec.Vec.new _⟩, 2#u32⟩, 0#usize,2#usize⟩";
    guard(name, format!("({name} {fixture}).reducesTo {count}#usize"));
    let mut t = limits::CancelToken::never();
    assert!(!t.poll());
    assert!(!t.clone().poll());
    println!("limits.CancelToken.Insts.CoreCloneClone.clone\texample : limits.CancelToken.Insts.CoreCloneClone.clone ⟨⟨1, false⟩⟩ = ok ⟨⟨1, false⟩⟩ := by rfl");
    for t in [0usize, 8, usize::MAX] {
        let size = std::mem::size_of::<u32>();
        let mut xs = vec![5u32];
        let reply = match xs.try_reserve(t) {
            Ok(()) => {
                xs.reserve(t);
                assert_eq!(xs, [5]);
                "ok vecOne"
            }
            Err(e) => {
                assert!(matches!(
                    e.kind(),
                    std::collections::TryReserveErrorKind::CapacityOverflow
                ));
                assert!(
                    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| xs.reserve(t)))
                        .is_err()
                );
                "fail .maximumSizeExceeded"
            }
        };
        let name = "alloc.vec.Vec.reserve";
        println!(
            "{name}\texample (abi : core.mem.size_of U32 = ok {size}#usize) (arch : System.Platform.numBits = 64) : {name} Unit vecOne (UScalar.mk (BitVec.ofNat _ {t})) = {reply} := by simp only [{name}, abi, bind_ok, show vecOne.val.length = 1 from rfl, Usize.max, Usize.numBits, UScalarTy.numBits, UScalar.val, BitVec.toNat_ofNat, arch, show ({size}#usize).bv.toNat = {size} from rfl]; norm_num"
        );
        let name = "smallvec.SmallVec.with_capacity";
        let reply = if t == usize::MAX {
            assert!(matches!(
                SmallVec::<[u32; 4]>::new().try_reserve_exact(t),
                Err(smallvec::CollectionAllocErr::CapacityOverflow)
            ));
            assert!(std::panic::catch_unwind(|| SmallVec::<[u32; 4]>::with_capacity(t)).is_err());
            "fail .maximumSizeExceeded"
        } else {
            assert!(SmallVec::<[u32; 4]>::with_capacity(t).is_empty());
            "ok ⟨alloc.vec.Vec.new _⟩"
        };
        println!(
            "{name}\texample (abi : core.mem.size_of U32 = ok {size}#usize) (arch : System.Platform.numBits = 64) : {name} smallArray (UScalar.mk (BitVec.ofNat _ {t})) = {reply} := by simp only [{name}, abi, bind_ok, Usize.max, Usize.numBits, UScalarTy.numBits, UScalar.val, BitVec.toNat_ofNat, arch, show ({size}#usize).bv.toNat = {size} from rfl]; norm_num"
        );
    }
}

fn iterator_minimum() {
    use std::cmp::Ordering;

    #[derive(PartialEq, Eq)]
    struct DefaultMin(u32);
    impl PartialOrd for DefaultMin {
        fn partial_cmp(&self, rhs: &Self) -> Option<Ordering> { Some(self.cmp(rhs)) }
        fn lt(&self, rhs: &Self) -> bool { self.0 < rhs.0 }
    }
    impl Ord for DefaultMin {
        fn cmp(&self, _: &Self) -> Ordering { panic!("unexpected cmp") }
    }

    #[derive(PartialEq, Eq, PartialOrd)]
    struct OverrideMin(u32);
    impl Ord for OverrideMin {
        fn cmp(&self, rhs: &Self) -> Ordering { self.0.cmp(&rhs.0) }
        fn min(self, rhs: Self) -> Self {
            assert_ne!((self.0, rhs.0), (3, 5), "observed min override");
            if rhs < self { rhs } else { self }
        }
    }

    let name = "core.iter.traits.iterator.Iterator.min.default";
    for xs in [&[][..], &[8][..], &[8, 3, 3, 5][..], &[3, 3, 8][..], &[u32::MAX, 0, 1][..]] {
        let data = words(xs);
        let slice = format!("(Slice.from ({data} : List U32) (by scalar_tac))");
        let answer = option(xs.iter().min(), |n| format!("{n}#u32"));
        guard(name, format!("(core.slice.Slice.iter {slice} >>= {name} (core.iter.traits.iterator.IteratorSliceIter U32) (Shared0A.Insts.CoreCmpOrd core.cmp.OrdU32)).reducesTo {answer}"));
        let array = format!("(StdModel.arrayIterator U32 {}#usize)", xs.len());
        let reply = option(xs.iter().copied().map(DefaultMin).min(), |x| format!("{}#u32", x.0));
        guard(name, format!("({name} {array} probingOrd ⟨{data}⟩).reducesTo {reply}"));
        let call = format!("({name} {array} overrideMin ⟨{data}⟩)");
        match std::panic::catch_unwind(|| xs.iter().copied().map(OverrideMin).min()) {
            Ok(result) => {
                let reply = option(result, |x| format!("{}#u32", x.0));
                guard(name, format!("{call}.reducesTo {reply}"));
            }
            Err(payload) => {
                let message = payload.downcast_ref::<String>().expect("unexpected minimum panic");
                assert!(message.contains("observed min override"));
                guard(name, format!("panics {call}"));
            }
        }
    }
}

fn shared_calls() {
    use std::{cell::RefCell, panic::{catch_unwind, AssertUnwindSafe}};
    for (method, is_mutable) in [
        ("Fn.call", false), ("FnOnce.call_once", false), ("FnMut.call_mut", true),
    ] {
        let name = format!("Shared0F.Insts.CoreOpsFunction{method}");
        for x in [0u32, 1, 23] {
            let calls = RefCell::new(Vec::new());
            let bias = 17;
            let callee = |n: u32| {
                calls.borrow_mut().push(n);
                if n == 0 { std::panic::panic_any("refused callback"); }
                bias + n
            };
            let mut shared = &callee;
            let result = catch_unwind(AssertUnwindSafe(|| match method {
                "Fn.call" => Fn::call(&shared, (x,)),
                "FnOnce.call_once" => FnOnce::call_once(shared, (x,)),
                "FnMut.call_mut" => FnMut::call_mut(&mut shared, (x,)),
                _ => unreachable!(),
            }));
            assert_eq!(calls.borrow().as_slice(), [x]);
            let call = format!("{name} sharedCallback {bias} {x}");
            match result {
                Ok(y) if is_mutable => guard(&name, format!("({call}).reducesTo ({y}, {bias})")),
                Ok(y) => guard(&name, format!("({call}).reducesTo {y}")),
                Err(p) => {
                    assert_eq!(p.downcast_ref::<&str>(), Some(&"refused callback"));
                    guard(&name, format!("panics ({call})"));
                }
            }
            if method == "FnOnce.call_once" && x != 0 {
                let again = Fn::call(&callee, (42,));
                assert_eq!(calls.borrow().as_slice(), [x, 42]);
                guard(&name, format!("({call} >>= fun _ => sharedCallback.call {bias} 42).reducesTo {again}"));
            }
        }
    }
}

fn big_uint_representation() {
    for digits in [vec![], vec![0], vec![0, 0], vec![1, 0, 0],
                   vec![0, 1, 0], vec![u32::MAX, 1, u32::MAX, 5, 0]] {
        let a = BigUint::new(digits.clone());
        let target = "num_bigint.biguint.BigUint.digitsValue";
        guard(target, format!("{target} {} == {a}", words(&digits)));
        let canonical = BigUint::new(a.to_u32_digits());
        for b in [canonical, &a + BigUint::one()] {
            for target in ["num_bigint.biguint.instDecidableEqBigUint",
                           "num_bigint.biguint.instDecidableEqBigUint.decEq"] {
                guard(target, format!("(@decide _ ({target} ⟨{a}⟩ ⟨{b}⟩)) == {}", a == b));
            }
        }
    }
}

/// Rust-side properties behind the classed rows that have no value comparison: each boundary delegation agrees with
/// its target, the hash containers meet their capacity and order contracts, and `bool::then` runs its closure exactly
/// on `true`. These are assertions only; none of them is a comparison row.
fn classed_properties() {
    use std::fmt::{self, Debug, Display, Write as _};
    use std::hash::{DefaultHasher, Hash};
    use std::sync::Arc;
    let mut cases = 0usize;

    // Strings hash as str, vectors and arrays as slices under one hasher.
    fn hashed<B: BuildHasher>(build: &B, x: &(impl Hash + ?Sized)) -> u64 {
        let mut h = build.build_hasher();
        x.hash(&mut h);
        h.finish()
    }
    let fx = FxBuildHasher;
    let std_build = std::hash::BuildHasherDefault::<DefaultHasher>::default();
    for s in ["", "a", "Nat.succ", "αβγ", "\u{0}\u{ffff}"] {
        let owned = s.to_string();
        assert_eq!(hashed(&fx, &owned), hashed(&fx, s));
        assert_eq!(hashed(&std_build, &owned), hashed(&std_build, s));
        cases += 2;
    }
    for v in [vec![], vec![0u32], vec![1, 2, 3], vec![u32::MAX; 9]] {
        assert_eq!(hashed(&fx, &v), hashed(&fx, v.as_slice()));
        assert_eq!(hashed(&std_build, &v), hashed(&std_build, v.as_slice()));
        cases += 2;
    }
    for a in [[0u8; 32], [u8::MAX; 32], std::array::from_fn(|i| i as u8)] {
        assert_eq!(hashed(&fx, &a), hashed(&fx, a.as_slice()));
        assert_eq!(hashed(&std_build, &a), hashed(&std_build, a.as_slice()));
        cases += 2;
    }
    // `&T` hashes as `T`, and `hash_one` is build_hasher, hash, finish.
    for x in [0u32, 7, u32::MAX] {
        assert_eq!(hashed(&fx, &&x), hashed(&fx, &x));
        assert_eq!(hashed(&std_build, &&x), hashed(&std_build, &x));
        assert_eq!(fx.hash_one(x), hashed(&fx, &x));
        assert_eq!(std_build.hash_one(x), hashed(&std_build, &x));
        cases += 4;
    }

    // `Arc<T>` and `&T` format as `T`, with the formatter passed through.
    struct Padded(&'static str);
    impl Display for Padded {
        fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result { f.pad(self.0) }
    }
    impl Debug for Padded {
        fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result { write!(f, "P[{}|{:?}|{}]", self.0, f.width(), f.alternate()) }
    }
    macro_rules! same {
        ($($spec:literal),*) => {{
            for x in ["", "ab", "Nat.rec"] {
                $(
                    assert_eq!(format!($spec, Arc::new(Padded(x))), format!($spec, Padded(x)));
                    assert_eq!(format!($spec, &Padded(x)), format!($spec, Padded(x)));
                    cases += 2;
                )*
            }
            for n in [0i64, -7, 42] {
                $(
                    assert_eq!(format!($spec, Arc::new(n)), format!($spec, n));
                    assert_eq!(format!($spec, &n), format!($spec, n));
                    cases += 2;
                )*
            }
        }};
    }
    same!("{}", "{:>6}", "{:*<6}", "{:^7}", "{:?}", "{:#?}", "{:8?}");

    // `BigUint`'s `Display` and `Debug` pad the canonical decimal digits as an unsigned integer.
    struct Decimal(String, bool);
    impl Display for Decimal {
        fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
            if self.1 { f.pad_integral(true, "", &self.0) } else { f.pad(&self.0) }
        }
    }
    let mut control_differs = false;
    for big in [BigUint::zero(), BigUint::one(), BigUint::from(1234567u32), BigUint::from(u128::MAX) * BigUint::from(97u32)] {
        let digits = big.to_str_radix(10);
        macro_rules! padded {
            ($($spec:literal),*) => {{
                $(
                    let display = format!($spec, big);
                    assert_eq!(display, format!($spec, Decimal(digits.clone(), true)));
                    control_differs |= display != format!($spec, Decimal(digits.clone(), false));
                    cases += 1;
                )*
            }};
        }
        padded!("{}", "{:12}", "{:<12}", "{:^12}", "{:*>12}", "{:012}", "{:+}", "{:#}", "{:+012}", "{:#012}", "{:+^14}");
        for (debug, display) in [
            (format!("{big:?}"), format!("{}", Decimal(digits.clone(), true))),
            (format!("{big:12?}"), format!("{:12}", Decimal(digits.clone(), true))),
            (format!("{big:012?}"), format!("{:012}", Decimal(digits.clone(), true))),
            (format!("{big:+?}"), format!("{:+}", Decimal(digits.clone(), true))),
            (format!("{big:#?}"), format!("{:#}", Decimal(digits.clone(), true))),
        ] {
            assert_eq!(debug, display);
            cases += 1;
        }
    }
    // Control: padding with `pad` instead of `pad_integral` is distinguished by the flags above.
    assert!(control_differs);

    // `ParseBigIntError`'s `Debug` is the derived one on its kind's variant name.
    mod mirror {
        #[derive(Debug)]
        pub enum BigIntErrorKind { Empty, InvalidDigit }
        #[derive(Debug)]
        pub struct ParseBigIntError { pub kind: BigIntErrorKind }
    }
    for (text, kind) in [("", mirror::BigIntErrorKind::Empty), ("12x", mirror::BigIntErrorKind::InvalidDigit)] {
        let err = text.parse::<BigUint>().unwrap_err();
        let expected = mirror::ParseBigIntError { kind };
        assert_eq!(format!("{err:?}"), format!("{expected:?}"));
        assert_eq!(format!("{err:#?}"), format!("{expected:#?}"));
        cases += 2;
    }

    // Contract rows: iteration yields each entry exactly once, and the capacity is at least the length.
    fn contract<S: BuildHasher + Default>(cases: &mut usize) {
        for n in [0u32, 1, 3, 17, 100, 1000] {
            let mut map: HashMap<u32, u32, S> = HashMap::default();
            let mut set: HashSet<u32, S> = HashSet::default();
            assert!(map.capacity() >= map.len());
            for k in 0..n {
                map.insert(k.wrapping_mul(2654435761), k);
                set.insert(k.wrapping_mul(40503));
                assert!(map.capacity() >= map.len() && set.capacity() >= set.len());
            }
            for k in (0..n).step_by(3) {
                map.remove(&k.wrapping_mul(2654435761));
                assert!(map.capacity() >= map.len());
            }
            map.shrink_to_fit();
            assert!(map.capacity() >= map.len());
            let mut expected: Vec<(u32, u32)> = (0..n).filter(|k| k % 3 != 0).map(|k| (k.wrapping_mul(2654435761), k)).collect();
            expected.sort();
            let mut by_iter: Vec<(u32, u32)> = map.iter().map(|(k, v)| (*k, *v)).collect();
            let mut by_ref: Vec<(u32, u32)> = (&map).into_iter().map(|(k, v)| (*k, *v)).collect();
            assert_eq!((by_iter.len(), by_ref.len()), (map.len(), map.len()));
            by_iter.sort();
            by_ref.sort();
            assert_eq!(by_iter, expected);
            assert_eq!(by_ref, expected);
            let len = set.len();
            let mut members: Vec<u32> = set.into_iter().collect();
            assert_eq!(members.len(), len);
            members.sort();
            let mut want: Vec<u32> = (0..n).map(|k| k.wrapping_mul(40503)).collect();
            want.sort();
            assert_eq!(members, want);
            let with = HashMap::<u32, u32, S>::with_capacity_and_hasher(n as usize, S::default());
            assert!(with.capacity() >= n as usize);
            *cases += 1;
        }
    }
    contract::<FxBuildHasher>(&mut cases);
    contract::<std::hash::RandomState>(&mut cases);

    // `BufWriter::into_inner().unwrap_err().into_error()` returns the flushing error.
    #[derive(Debug)]
    struct FailWrite;
    impl std::io::Write for FailWrite {
        fn write(&mut self, _: &[u8]) -> std::io::Result<usize> {
            Err(std::io::Error::new(std::io::ErrorKind::BrokenPipe, "probe flush fail"))
        }
        fn flush(&mut self) -> std::io::Result<()> { Ok(()) }
    }
    let mut bw = std::io::BufWriter::new(FailWrite);
    std::io::Write::write_all(&mut bw, b"abc").unwrap();
    let io_err = bw.into_inner().unwrap_err().into_error();
    assert_eq!(io_err.kind(), std::io::ErrorKind::BrokenPipe);
    assert_eq!(io_err.to_string(), "probe flush fail");
    cases += 1;

    // `bool::then` runs the closure exactly on `true`.
    for b in [false, true] {
        let mut runs = 0;
        let out = b.then(|| { runs += 1; (runs, "lit") });
        assert_eq!(out, if b { Some((1, "lit")) } else { None });
        assert_eq!(runs, usize::from(b));
        cases += 1;
    }
    eprintln!("classed properties: {cases} Rust-side cases asserted");
}



/// `Some(x)` as Lean, for u32 payloads.
fn opt32(x: Option<u32>) -> String {
    match x {
        Some(v) => format!("(some {v}#u32)"),
        None => "(none : Option U32)".into(),
    }
}

/// Whether `f` panics, without printing the panic.
fn panicked<R>(f: impl FnOnce() -> R) -> Option<R> {
    let hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).ok();
    std::panic::set_hook(hook);
    r
}

fn ordering(o: std::cmp::Ordering) -> &'static str {
    match o {
        std::cmp::Ordering::Less => ".lt",
        std::cmp::Ordering::Equal => ".eq",
        std::cmp::Ordering::Greater => ".gt",
    }
}

/// A Lean check of a callback-taking model: with the Rust callback when Rust called it, the reply must match; with
/// `refused` it must panic exactly when Rust called the callback.
fn with_callback(name: &str, model: &str, callback: &str, types: (&str, &str), called: bool, test: &str) {
    guard(name, format!("returns ({}) ({test})", model.replacen("CALLBACK", callback, 1)));
    let (arg, out) = types;
    let refused = model.replacen("CALLBACK", &format!("(refused : core.ops.function.FnOnce Unit {arg} ({out}))"), 1);
    if called {
        guard(name, format!("panics ({refused})"));
    } else {
        guard(name, format!("returns ({refused}) ({test})"));
    }
}

fn options() {
    let inputs = [None, Some(0u32), Some(3), Some(7)];
    for o in inputs {
        let lo = opt32(o);
        let name = "core.option.Option.as_ref";
        guard(name, format!("returns ({name} {lo}) (· == {})", opt32(o.as_ref().copied())));
        let name = "core.option.OptionShared0T.copied";
        guard(name, format!("returns ({name} core.marker.CopyU32 {lo}) (· == {})", opt32(o.as_ref().copied())));
        let name = "core.option.OptionShared0T.cloned";
        guard(name, format!("returns ({name} core.clone.CloneU32 {lo}) (· == {})", opt32(o.as_ref().cloned())));
        let name = "core.option.Option.Insts.CoreCloneClone.clone";
        guard(name, format!("returns ({name} core.clone.CloneU32 {lo}) (· == {})", opt32(o.clone())));
        let name = "core.option.Option.is_some0Mut1T0";
        guard(name, format!("{name} {lo} == {}", o.is_some()));
        let name = "core.option.Option.unwrapMut0T0";
        match panicked(|| o.unwrap()) {
            Some(x) => guard(name, format!("returns ({name} {lo}) (·.1 == {x}#u32)")),
            None => guard(name, format!("panics ({name} {lo})")),
        }
        let name = "core.option.Option.expect0Mut1T0";
        match panicked(|| o.expect("present")) {
            Some(x) => guard(name, format!("returns ({name} {lo} (toStr \"present\")) (·.1 == {x}#u32)")),
            None => guard(name, format!("panics ({name} {lo} (toStr \"present\"))")),
        }
        // as_mut: the borrowed value, and the option after writing 9 through the borrow.
        let name = "core.option.Option.as_mut";
        let mut o2 = o;
        let seen = o2.as_mut().map(|r| *r);
        if let Some(r) = o2.as_mut() {
            *r = 9;
        }
        guard(name, format!("returns ({name} {lo}) (fun (v, back) => v == {} && back (some 9#u32) == {})", opt32(seen), opt32(o2)));
        // replace: the old value and the option after it.
        let name = "core.option.Option.replace";
        let mut o3 = o;
        let old = o3.replace(8);
        guard(name, format!("returns ({name} {lo} 8#u32) (fun (old, now) => old == {} && now == {})", opt32(old), opt32(o3)));
        // Callback-taking members: the Rust closure, and whether Rust called it.
        let mut called = false;
        let r = o.and_then(|x| { called = true; if x > 2 { Some(x + 1) } else { None } });
        with_callback("core.option.Option.and_then", &format!("core.option.Option.and_then CALLBACK {lo} ()"),
            "(callOnce fun (x : U32) => (if x.val > 2 then (do let y ← x + 1#u32; ok (some y)) else ok none : Result (Option U32)))", ("U32", "Option U32"), called, &format!("· == {}", opt32(r)));
        let mut called = false;
        let r = o.map_or(5u32, |x| { called = true; x * 2 });
        with_callback("core.option.Option.map_or", &format!("core.option.Option.map_or CALLBACK {lo} 5#u32 ()"),
            "(callOnce fun (x : U32) => x * 2#u32)", ("U32", "U32"), called, &format!("· == {r}#u32"));
        let mut called = false;
        let r = o.filter(|x| { called = true; x % 2 == 1 });
        with_callback("core.option.Option.filter", &format!("core.option.Option.filter CALLBACK {lo} ()"),
            "(callOnce fun (x : U32) => ok (decide (x.val % 2 = 1)))", ("U32", "Bool"), called, &format!("· == {}", opt32(r)));
        let mut called = false;
        let r = o.is_none_or(|x| { called = true; x > 2 });
        with_callback("core.option.Option.is_none_or", &format!("core.option.Option.is_none_or CALLBACK {lo} ()"),
            "(callOnce fun (x : U32) => ok (decide (x.val > 2)))", ("U32", "Bool"), called, &format!("· == {r}"));
        let mut called = false;
        let r = o.unwrap_or_else(|| { called = true; 99 });
        with_callback("core.option.Option.unwrap_or_else", &format!("core.option.Option.unwrap_or_else CALLBACK {lo} ()"),
            "(callOnce fun (_ : Unit) => ok 99#u32)", ("Unit", "U32"), called, &format!("· == {r}#u32"));
        let mut called = false;
        let r = o.or_else(|| { called = true; Some(42) });
        with_callback("core.option.Option.or_else", &format!("core.option.Option.or_else CALLBACK {lo} ()"),
            "(callOnce fun (_ : Unit) => ok (some 42#u32))", ("Unit", "Option U32"), called, &format!("· == {}", opt32(r)));
        let mut called = false;
        let r: Result<u32, u32> = o.ok_or_else(|| { called = true; 99 });
        let test = match r {
            Ok(v) => format!("fun (r : core.result.Result U32 U32) => match r with | .Ok v => v == {v}#u32 | .Err _ => false"),
            Err(e) => format!("fun (r : core.result.Result U32 U32) => match r with | .Err e => e == {e}#u32 | .Ok _ => false"),
        };
        with_callback("core.option.Option.ok_or_else", &format!("core.option.Option.ok_or_else CALLBACK {lo} ()"),
            "(callOnce fun (_ : Unit) => ok 99#u32)", ("Unit", "U32"), called, &test);
        // get_or_insert_with: the value the borrow sees, whether the constructor ran, and the slot after writing 9
        // through the borrow.
        let mut slot = o;
        let mut called = false;
        let seen = *slot.get_or_insert_with(|| { called = true; 42 });
        let mut written = o;
        *written.get_or_insert_with(|| 42) = 9;
        with_callback("core.option.Option.get_or_insert_with",
            &format!("core.option.Option.get_or_insert_with CALLBACK {lo} ()"),
            "(callOnce fun (_ : Unit) => ok 42#u32)", ("Unit", "U32"), called,
            &format!("fun (v, back) => v == {seen}#u32 && back 9#u32 == {}", opt32(written)));
        // as_deref through Arc, as the kernel uses it.
        let arc = o.map(std::sync::Arc::new);
        let name = "core.option.Option.as_deref";
        let la = match o { Some(v) => format!("(some (alloc.sync.Arc.new {v}#u32))"), None => "(none : Option (alloc.sync.Arc U32))".into() };
        guard(name, format!("returns ({name} (core.ops.deref.DerefArc U32) {la}) (· == {})", opt32(arc.as_deref().copied())));
        for p in inputs {
            let lp = opt32(p);
            let name = "core.option.Option.Insts.CoreCmpPartialEqOption.eq";
            guard(name, format!("returns ({name} core.cmp.PartialEqU32 {lo} {lp}) (· == {})", o == p));
            let name = "core.option.Option.Insts.CoreCmpPartialOrdOption.partial_cmp";
            guard(name, format!("returns ({name} core.cmp.PartialOrdU32 {lo} {lp}) (· == some {})", ordering(o.partial_cmp(&p).unwrap())));
            let name = "core.option.Option.Insts.CoreCmpOrd.cmp";
            guard(name, format!("returns ({name} core.cmp.OrdU32 {lo} {lp}) (· == {})", ordering(o.cmp(&p))));
        }
    }
    let name = "core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption.call_once";
    // The function item `Some` through its own `FnOnce` instance, as a generic bound dispatches it.
    fn call_once<F: FnOnce(u32) -> Option<u32>>(f: F, x: u32) -> Option<u32> {
        f(x)
    }
    guard(name, format!("returns ({name} () 3#u32) (· == {})", opt32(call_once(Some, 3))));
}

/// A source that replays a script of `next` results: not fused.
struct Script(std::collections::VecDeque<Option<u32>>);
impl Iterator for Script {
    type Item = u32;
    fn next(&mut self) -> Option<u32> {
        self.0.pop_front().unwrap_or(None)
    }
}

fn script_lean(xs: &[Option<u32>]) -> String {
    format!("[{}]", xs.iter().map(|x| match x { Some(v) => format!("some {v}#u32"), None => "none".into() }).collect::<Vec<_>>().join(", "))
}

fn opts32(xs: &[Option<u32>]) -> String {
    format!("({} : List (Option U32))", script_lean(xs))
}

/// `k` calls of `next` on `it`: the results before a panic, the callback trace (`snap`) after each successful
/// call, and whether a call panicked.
fn pull_rust<I: Iterator<Item = u32>>(mut it: I, k: usize, snap: impl Fn() -> Vec<u32>) -> (Vec<Option<u32>>, Vec<u32>, bool) {
    let mut out = Vec::new();
    let mut trace = snap();
    for _ in 0..k {
        match panicked(|| it.next()) {
            Some(x) => {
                out.push(x);
                trace = snap();
            }
            None => return (out, trace, true),
        }
    }
    (out, trace, false)
}

/// The consumption check of a lazy adapter, credited to its `next` and to the `.default` that builds it: `got`
/// results and the callback `trace` after them, then (when Rust panicked on the next call) the panic.
fn consumed(next_name: &str, default_name: &str, build: &str, next: &str, got: &[Option<u32>], trace: &[u32], field: &str, died: bool) {
    for name in [next_name, default_name] {
        guard(name, format!("returns (do let it ← {build}; pull ({next}) {} it) (fun (xs, it) => xs == {} && it.{field} == ({} : List U32))",
            got.len(), opts32(got), words(trace)));
        if died {
            guard(name, format!("panics (do let it ← {build}; pull ({next}) {} it)", got.len() + 1));
        }
    }
}

/// The lazy adapters through consumption: the sequence of `next` results, the callback's operands in order, a failing
/// callback (the call at which consumption panics), and sources that are not fused.
fn lazy_adapters() {
    let scripts: [&[Option<u32>]; 5] = [
        &[],
        &[Some(1), Some(2), Some(3)],
        &[Some(1), None, Some(3), Some(9), Some(2)],
        &[None, Some(4), None, None, Some(1)],
        &[Some(6), None, Some(2)],
    ];
    for script in scripts {
        let k = script.len() + 2;
        let src = opts32(script);
        let q = |xs: &[Option<u32>]| Script(xs.iter().copied().collect());
        // take_while (x < 5), filter (x < 5) and map (x + 100): results, callback trace, and a callback failing at
        // each position, through the `.default` that builds the adapter.
        for bad in [None, Some(3u32), Some(9)] {
            let b = bad.unwrap_or(u32::MAX);
            let seen = std::cell::RefCell::new(Vec::new());
            let (got, trace, died) = pull_rust(q(script).take_while(|x| { if Some(*x) == bad { panic!() } seen.borrow_mut().push(*x); *x < 5 }), k, || seen.borrow().clone());
            consumed("core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.next",
                "core.iter.traits.iterator.Iterator.take_while.default",
                &format!("core.iter.traits.iterator.Iterator.take_while.default scripted (tracedLess 5#u32 {b}#u32) {src} []"),
                &format!("core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.next scripted (tracedLess 5#u32 {b}#u32)"),
                &got, &trace, "predicate", died);
            let seen = std::cell::RefCell::new(Vec::new());
            let (got, trace, died) = pull_rust(q(script).filter(|x| { if Some(*x) == bad { panic!() } seen.borrow_mut().push(*x); *x < 5 }), k, || seen.borrow().clone());
            consumed("core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next",
                "core.iter.traits.iterator.Iterator.filter.default",
                &format!("core.iter.traits.iterator.Iterator.filter.default scripted (tracedLess 5#u32 {b}#u32) {src} []"),
                &format!("core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next scripted (tracedLess 5#u32 {b}#u32)"),
                &got, &trace, "predicate", died);
            let seen = std::cell::RefCell::new(Vec::new());
            let (got, trace, died) = pull_rust(q(script).map(|x| { if Some(x) == bad { panic!() } seen.borrow_mut().push(x); x + 100 }), k, || seen.borrow().clone());
            consumed("core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next",
                "core.iter.traits.iterator.Iterator.map.default",
                &format!("core.iter.traits.iterator.Iterator.map.default scripted (tracedShift {b}#u32) {src} []"),
                &format!("core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next scripted (tracedShift {b}#u32)"),
                &got, &trace, "f", died);
        }
        // chain with each script as the second part: eager into_iter, then lazy consumption across both parts.
        for second in scripts {
            let k = script.len() + second.len() + 2;
            let (got, _, _) = pull_rust(q(script).chain(q(second)), k, Vec::new);
            let name = "core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next";
            let build = format!("core.iter.traits.iterator.Iterator.chain.default scripted scriptInto {src} {}", opts32(second));
            for credited in [name, "core.iter.traits.iterator.Iterator.chain.default"] {
                guard(credited, format!("returns (do let it ← {build}; pull ({name} scripted scripted) {k} it) (fun (xs, _) => xs == {})", opts32(&got)));
            }
        }
        // chain converts its argument when it is built, before any `next`.
        struct Converting(Vec<Option<u32>>);
        impl IntoIterator for Converting {
            type Item = u32;
            type IntoIter = Script;
            fn into_iter(self) -> Script {
                panic!("converted")
            }
        }
        let converted_eagerly = panicked(|| { let _ = q(script).chain(Converting(vec![])); }).is_none();
        let build = format!("core.iter.traits.iterator.Iterator.chain.default scripted scriptIntoRefused {src} ([] : List (Option U32))");
        if converted_eagerly {
            guard("core.iter.traits.iterator.Iterator.chain.default", format!("panics ({build})"));
        } else {
            guard("core.iter.traits.iterator.Iterator.chain.default", format!("returns ({build}) (fun _ => true)"));
        }
    }
}

/// A Lean `HashMap U32 U32 Unit Unit` with these entries, in this order.
fn map32(entries: &[(u32, u32)]) -> String {
    format!("(⟨⟨[{}], by decide⟩, by scalar_tac⟩ : std.collections.hash.map.HashMap U32 U32 Unit Unit)",
        entries.iter().map(|(k, v)| format!("({k}#u32, {v}#u32)")).collect::<Vec<_>>().join(", "))
}

fn set32(keys: &[u32]) -> String {
    format!("(⟨⟨⟨[{}], by decide⟩, by scalar_tac⟩⟩ : std.collections.hash.set.HashSet U32 Unit Unit)",
        keys.iter().map(|k| format!("({k}#u32, ())")).collect::<Vec<_>>().join(", "))
}

/// The Lean test that map `m` holds exactly the Rust map's entries.
fn same_entries(m: &str, rust: &HashMap<u32, u32, FxBuildHasher>) -> String {
    let mut kv: Vec<_> = rust.iter().map(|(k, v)| (*k, *v)).collect();
    kv.sort();
    let each = kv.iter().map(|(k, v)| format!("{m}.contents.entries.lookup {k}#u32 == some {v}#u32")).collect::<Vec<_>>();
    format!("{m}.contents.entries.length == {} && {}", kv.len(), if each.is_empty() { "true".into() } else { each.join(" && ") })
}

/// An equation over every hash and hasher-builder instance: the models never consult them.
fn over_hashes(name: &str, k: &str, claim: String, unfold: &str) {
    let predicate = claim.split_once(' ').unwrap().0;
    println!("{name}\texample (hash : core.hash.Hash {k}) (builder : core.hash.BuildHasher Unit Unit) : {claim} = true := by simp +decide [{name}, {unfold}KernelModel.FiniteMap.search, bind_ok, {predicate}]");
}

fn hash_maps() {
    let entries = [(2u32, 4u32), (7, 14), (11, 22)];
    let m0: HashMap<u32, u32, FxBuildHasher> = entries.iter().copied().collect();
    let lm = map32(&entries);
    let empty: HashMap<u32, u32, FxBuildHasher> = HashMap::default();
    for (m, l) in [(&m0, lm.clone()), (&empty, map32(&[]))] {
        let name = "std.collections.hash.map.HashMap.len";
        guard(name, format!("returns ({name} {l}) (· == {}#usize)", m.len()));
        let name = "std.collections.hash.map.HashMap.is_empty";
        guard(name, format!("returns ({name} {l}) (· == {})", m.is_empty()));
    }
    for k in [2u32, 7, 9] {
        let name = "std.collections.hash.map.HashMap.get";
        over_hashes(name, "U32", format!("returns ({name} core.cmp.EqU32 hash builder borrowSelf hash core.cmp.EqU32 {lm} {k}#u32) (· == {})",
            opt32(m0.get(&k).copied())), "");
        let name = "std.collections.hash.map.HashMap.contains_key";
        over_hashes(name, "U32", format!("returns ({name} core.cmp.EqU32 hash builder borrowSelf hash core.cmp.EqU32 {lm} {k}#u32) (· == {})",
            m0.contains_key(&k)), "");
        let name = "std.collections.hash.map.HashMap.Insts.CoreOpsIndexIndexShared0QV.index";
        let indexed = panicked(|| m0[&k]);
        let call = format!("{name} core.cmp.EqU32 hash borrowSelf core.cmp.EqU32 hash builder {lm} {k}#u32");
        match indexed {
            Some(v) => over_hashes(name, "U32", format!("returns ({call}) (· == {v}#u32)"), "std.collections.hash.map.HashMap.get, "),
            None => over_hashes(name, "U32", format!("panics ({call})"), "std.collections.hash.map.HashMap.get, "),
        }
        let mut removed = m0.clone();
        let old = removed.remove(&k);
        let name = "std.collections.hash.map.HashMap.remove";
        over_hashes(name, "U32", format!("returns ({name} core.cmp.EqU32 hash builder borrowSelf hash core.cmp.EqU32 {lm} {k}#u32) (fun (old, m) => old == {} && {})",
            opt32(old), same_entries("m", &removed)), "KernelModel.FiniteMap.erase, ");
        let mut inserted = m0.clone();
        let old = inserted.insert(k, 99);
        let name = "std.collections.hash.map.HashMap.insert";
        over_hashes(name, "U32", format!("returns ({name} core.cmp.EqU32 hash builder {lm} {k}#u32 99#u32) (fun (old, m) => old == {} && {})",
            opt32(old), same_entries("m", &inserted)), "KernelModel.FiniteMap.put, KernelModel.FiniteMap.erase, KernelModel.withContents, ");
        // Entry: or_insert's value; an occupied entry's value; a vacant entry's key and inserted value.
        let mut copy = m0.clone();
        let slot = copy.entry(k).or_insert(5);
        let v = *slot;
        *slot = 9;
        let name = "std.collections.hash.map.Entry.or_insert";
        over_hashes(name, "U32", format!("returns (do let (e, toMap) ← std.collections.hash.map.HashMap.entry core.cmp.EqU32 hash builder {lm} {k}#u32; let (v, back) ← {name} e 5#u32; ok (v, toMap (back 9#u32))) (fun (v, m) => v == {v}#u32 && {})", same_entries("m", &copy)),
            "std.collections.hash.map.HashMap.entry, KernelModel.updateValue, KernelModel.FiniteMap.put, KernelModel.FiniteMap.erase, ");
        let mut copy = m0.clone();
        match copy.entry(k) {
            std::collections::hash_map::Entry::Occupied(o) => {
                let name = "std.collections.hash.map.OccupiedEntry.get";
                over_hashes(name, "U32", format!("returns (do let (e, _) ← std.collections.hash.map.HashMap.entry core.cmp.EqU32 hash builder {lm} {k}#u32; match e with | .Occupied o => {name} o | .Vacant _ => fail .panic) (· == {}#u32)", o.get()),
                    "std.collections.hash.map.HashMap.entry, ");
            }
            std::collections::hash_map::Entry::Vacant(e) => {
                let key = *e.key();
                let name = "std.collections.hash.map.VacantEntry.key";
                over_hashes(name, "U32", format!("returns (do let (e, _) ← std.collections.hash.map.HashMap.entry core.cmp.EqU32 hash builder {lm} {k}#u32; match e with | .Vacant o => {name} o | .Occupied _ => fail .panic) (· == {key}#u32)"),
                    "std.collections.hash.map.HashMap.entry, ");
                let slot = e.insert(31);
                let v = *slot;
                *slot = 32;
                let name = "std.collections.hash.map.VacantEntry.insert";
                over_hashes(name, "U32", format!("returns (do let (e, toMap) ← std.collections.hash.map.HashMap.entry core.cmp.EqU32 hash builder {lm} {k}#u32; match e with | .Vacant o => (do let (v, back) ← {name} o 31#u32; ok (v, toMap (.Vacant (back 32#u32)))) | .Occupied _ => fail .panic) (fun (v, m) => v == {v}#u32 && {})", same_entries("m", &copy)),
                    "std.collections.hash.map.HashMap.entry, KernelModel.FiniteMap.put, KernelModel.FiniteMap.erase, ");
            }
        }
    }
    // insert keeps the stored key: `Tagged` keys equal by `id` alone.
    #[derive(Clone, Copy, Debug, Eq)]
    struct Tagged(u32, u32);
    impl PartialEq for Tagged {
        fn eq(&self, o: &Self) -> bool { self.0 == o.0 }
    }
    impl std::hash::Hash for Tagged {
        fn hash<H: Hasher>(&self, h: &mut H) { self.0.hash(h) }
    }
    let tagged = [(Tagged(2, 0), 4u32), (Tagged(7, 0), 14), (Tagged(11, 0), 22)];
    let lt = format!("(⟨⟨[{}], by decide⟩, by scalar_tac⟩ : std.collections.hash.map.HashMap (U32 × U32) U32 Unit Unit)",
        tagged.iter().map(|(k, v)| format!("(({}#u32, {}#u32), {v}#u32)", k.0, k.1)).collect::<Vec<_>>().join(", "));
    for k in [Tagged(7, 1), Tagged(9, 1)] {
        let mut m: HashMap<Tagged, u32, FxBuildHasher> = tagged.iter().copied().collect();
        let old = m.insert(k, 99);
        let mut stored: Vec<_> = m.iter().map(|(k, v)| (k.0, k.1, *v)).collect();
        stored.sort();
        let name = "std.collections.hash.map.HashMap.insert";
        let checks = stored.iter().map(|(i, t, v)| format!("m.contents.entries.lookup ({i}#u32, {t}#u32) == some {v}#u32")).collect::<Vec<_>>().join(" && ");
        over_hashes(name, "(U32 × U32)", format!("returns ({name} eqById hash builder {lt} ({}#u32, {}#u32) 99#u32) (fun (old, m) => old == {} && m.contents.entries.length == {} && {checks})",
            k.0, k.1, opt32(old), stored.len()), "KernelModel.FiniteMap.put, KernelModel.FiniteMap.erase, KernelModel.withContents, ");
    }
    // HashSet
    let keys = [2u32, 7, 11];
    let s0: HashSet<u32, FxBuildHasher> = keys.iter().copied().collect();
    let ls = set32(&keys);
    let name = "std.collections.hash.set.HashSet.len";
    guard(name, format!("returns ({name} {ls}) (· == {}#usize)", s0.len()));
    let name = "std.collections.hash.set.HashSet.Insts.CoreCloneClone.clone";
    let cloned = s0.clone();
    let mut ck: Vec<_> = cloned.iter().copied().collect();
    ck.sort();
    // The set clone runs the map clone model, which is noncomputable: prove the reply from its spec.
    println!("{name}\texample : returns ({name} core.clone.CloneU32 cloneUnit cloneUnit {ls}) (fun s => s.map.contents.entries.length == {} && {}) = true := by obtain ⟨out, step, eq, _⟩ := Leap.Refinement.Models.hashMap_clone_spec core.clone.CloneU32 {{ clone := fun x => ok x, clone_from := fun _ source => ok source }} cloneUnit cloneUnit (fun _ => rfl) (fun _ => rfl) ({ls}).map; simp [{name}, step, returns, bind_ok]; simp +decide [eq]",
        ck.len(), ck.iter().map(|k| format!("(s.map.contents.entries.lookup {k}#u32).isSome")).collect::<Vec<_>>().join(" && "));
    for k in [2u32, 7, 9] {
        let name = "std.collections.hash.set.HashSet.contains";
        over_hashes(name, "U32", format!("returns ({name} core.cmp.EqU32 hash builder borrowSelf hash core.cmp.EqU32 {ls} {k}#u32) (· == {})", s0.contains(&k)), "");
        let mut s = s0.clone();
        let fresh = s.insert(k);
        let mut sk: Vec<_> = s.iter().copied().collect();
        sk.sort();
        let name = "std.collections.hash.set.HashSet.insert";
        over_hashes(name, "U32", format!("returns ({name} core.cmp.EqU32 hash builder {ls} {k}#u32) (fun (fresh, s) => fresh == {fresh} && s.map.contents.entries.length == {} && {})",
            sk.len(), sk.iter().map(|k| format!("(s.map.contents.entries.lookup {k}#u32).isSome")).collect::<Vec<_>>().join(" && ")),
            "std.collections.hash.map.HashMap.insert, KernelModel.FiniteMap.put, KernelModel.FiniteMap.erase, KernelModel.withContents, ");
        let mut s = s0.clone();
        let had = s.remove(&k);
        let mut sk: Vec<_> = s.iter().copied().collect();
        sk.sort();
        let name = "std.collections.hash.set.HashSet.remove";
        over_hashes(name, "U32", format!("returns ({name} core.cmp.EqU32 hash builder borrowSelf hash core.cmp.EqU32 {ls} {k}#u32) (fun (had, s) => had == {had} && s.map.contents.entries.length == {} && {})",
            sk.len(), sk.iter().map(|k| format!("(s.map.contents.entries.lookup {k}#u32).isSome")).collect::<Vec<_>>().join(" && ")),
            "std.collections.hash.map.HashMap.remove, KernelModel.FiniteMap.erase, ");
    }
}

/// The recording hasher: each `write` is one record; `finish` is the number of records.
#[derive(Default)]
struct Rec(Vec<Vec<u8>>);
impl Hasher for Rec {
    fn write(&mut self, bytes: &[u8]) {
        self.0.push(bytes.to_vec());
    }
    fn finish(&self) -> u64 {
        self.0.len() as u64
    }
}
#[derive(Clone, Copy)]
struct TagA(u8);
impl std::hash::Hash for TagA {
    fn hash<H: Hasher>(&self, h: &mut H) {
        h.write(&[self.0]);
    }
}
#[derive(Clone, Copy)]
struct TagB(u8);
impl std::hash::Hash for TagB {
    fn hash<H: Hasher>(&self, h: &mut H) {
        h.write(&[self.0, 170]);
    }
}

fn records(r: &Rec) -> String {
    format!("([{}] : List (List U8))", r.0.iter().map(|w| bytes(w)).collect::<Vec<_>>().join(", "))
}

/// The composite `Hash::hash` delegations through the recording hasher, with component impls that differ, so a
/// swapped, dropped or repeated component shows; the hasher state starts with one earlier record.
fn composite_hashes() {
    use std::hash::Hash;
    let start = || { let mut r = Rec::default(); r.write(&[9]); r };
    let lstart = "([[9#u8]] : List (List U8))";
    for (a, b, c, d) in [(1u8, 2u8, 3u8, 4u8), (0, 255, 7, 7)] {
        let mut r = start();
        (TagA(a), TagB(b)).hash(&mut r);
        let name = "Pair.Insts.CoreHashHash.hash";
        guard(name, format!("returns ({name} tagA tagB recHasher ({a}#u8, {b}#u8) {lstart}) (· == {})", records(&r)));
        let mut r = start();
        (TagA(a), TagB(b), TagA(c)).hash(&mut r);
        let name = "TupleTBC.Insts.CoreHashHash.hash";
        guard(name, format!("returns ({name} tagA tagB tagA recHasher ({a}#u8, {b}#u8, {c}#u8) {lstart}) (· == {})", records(&r)));
        let mut r = start();
        (TagB(a), TagA(b), TagB(c), TagA(d)).hash(&mut r);
        let name = "TupleTBCD.Insts.CoreHashHash.hash";
        guard(name, format!("returns ({name} tagB tagA tagB tagA recHasher ({a}#u8, {b}#u8, {c}#u8, {d}#u8) {lstart}) (· == {})", records(&r)));
        let mut r = start();
        Box::new(TagB(a)).hash(&mut r);
        let name = "Box.Insts.CoreHashHash.hash";
        guard(name, format!("returns ({name} Unit tagB recHasher {a}#u8 {lstart}) (· == {})", records(&r)));
        let mut r = start();
        std::sync::Arc::new(TagB(a)).hash(&mut r);
        let name = "alloc.sync.Arc.Insts.CoreHashHash.hash";
        guard(name, format!("returns ({name} Unit tagB recHasher (alloc.sync.Arc.new {a}#u8) {lstart}) (· == {})", records(&r)));
    }
    let name = "rustc_hash.FxBuildHasher.Insts.CoreCloneClone.clone";
    let FxBuildHasher = FxBuildHasher.clone();
    guard(name, format!("returns ({name} ()) (· == ())"));
}

fn res32(r: Result<u32, u32>) -> String {
    match r {
        Ok(v) => format!("(core.result.Result.Ok {v}#u32 : core.result.Result U32 U32)"),
        Err(e) => format!("(core.result.Result.Err {e}#u32 : core.result.Result U32 U32)"),
    }
}

/// The Rust element whose `PartialEq` panics on the operand `bad`, mirrored by `eqFailingAt`.
#[derive(Clone, Copy, Debug)]
struct Probe(u32, u32);
impl PartialEq for Probe {
    fn eq(&self, o: &Self) -> bool {
        if self.0 == self.1 || o.0 == o.1 { panic!("bad") }
        self.0 == o.0
    }
}
impl PartialOrd for Probe {
    fn partial_cmp(&self, o: &Self) -> Option<std::cmp::Ordering> {
        if self.0 == self.1 || o.0 == o.1 { panic!("bad") }
        self.0.partial_cmp(&o.0)
    }
}

fn basics() {
    // Result
    for r in [Ok(3u32), Err(8u32)] {
        let lr = res32(r);
        let name = "core.result.Result.ok";
        guard(name, format!("returns ({name} {lr}) (· == {})", opt32(r.ok())));
        let name = "core.result.Result.err";
        guard(name, format!("returns ({name} {lr}) (· == {})", opt32(r.err())));
        let name = "core.result.Result.is_err";
        guard(name, format!("returns ({name} {lr}) (· == {})", r.is_err()));
        let name = "core.result.Result.as_ref";
        let back = match r.as_ref() { Ok(v) => Ok(*v), Err(e) => Err(*e) };
        guard(name, format!("returns ({name} {lr}) (fun r => match r, {} with | .Ok a, .Ok b => a == b | .Err a, .Err b => a == b | _, _ => false)", res32(back)));
        let mut called = false;
        let got = r.is_ok_and(|x| { called = true; x > 2 });
        with_callback("core.result.Result.is_ok_and", &format!("core.result.Result.is_ok_and CALLBACK {lr} ()"),
            "(callOnce fun (x : U32) => ok (decide (x.val > 2)))", ("U32", "Bool"), called, &format!("· == {got}"));
        let mut called = false;
        let got = r.is_err_and(|e| { called = true; e > 2 });
        with_callback("core.result.Result.is_err_and", &format!("core.result.Result.is_err_and CALLBACK {lr} ()"),
            "(callOnce fun (e : U32) => ok (decide (e.val > 2)))", ("U32", "Bool"), called, &format!("· == {got}"));
        let mut called = false;
        let got = r.map(|x| { called = true; x + 1 });
        with_callback("core.result.Result.map", &format!("core.result.Result.map CALLBACK {lr} ()"),
            "(callOnce fun (x : U32) => x + 1#u32)", ("U32", "U32"), called,
            &format!("fun r => match r, {} with | .Ok a, .Ok b => a == b | .Err a, .Err b => a == b | _, _ => false", res32(got)));
    }
    for b in [true, false] {
        let name = "core.bool.Bool.then_some";
        guard(name, format!("returns ({name} {b} 4#u32) (· == {})", opt32(b.then_some(4))));
    }
    let name = "core.borrow.Borrow.Blanket.borrow'";
    let x = 7u32;
    let borrowed: &u32 = std::borrow::Borrow::<u32>::borrow(&x);
    guard(name, format!("returns ({name} 7#u32) (· == {}#u32)", borrowed));
    let name = "core.hint.must_use";
    guard(name, format!("returns ({name} 5#u32) (· == {}#u32)", core::hint::must_use(5u32)));
    // u64 << &u32 with overflow checks off: the amount is masked to 0..64.
    for (x, n) in [(1u64, 0u32), (1, 1), (3, 31), (1, 63), (5, 64), (1, 65), (1, 100), (u64::MAX, 4)] {
        let name = "core.num.U64.checked_shl";
        guard(name, format!("returns ({name} {x}#u64 {n}#u32) (· == {})", option(x.checked_shl(n), |v| format!("{v}#u64"))));
        let name = "U64.Insts.CoreOpsBitShlShared0U32U64.shl";
        guard(name, format!("returns ({name} {x}#u64 {n}#u32) (· == {}#u64)", x << &n));
    }
    // mem::take with u32's Default; mem::drop
    let mut slot = 9u32;
    let taken = std::mem::take(&mut slot);
    let name = "core.mem.take";
    guard(name, format!("returns ({name} defaultU32 9#u32) (fun (old, now) => old == {taken}#u32 && now == {slot}#u32)"));
    fn check_drop<T>(value: T, term: &str) {
        let name = "core.mem.drop";
        let () = std::mem::drop(value);
        guard(name, format!("returns ({name} {term}) (· == ())"));
    }
    check_drop(4u32, "4#u32");
    // slices
    for xs in [&[][..], &[5u32][..], &[2, 9, 4][..]] {
        let ls = format!("(Slice.from {} (by scalar_tac))", words(xs));
        let name = "core.slice.Slice.first";
        guard(name, format!("returns ({name} {ls}) (· == {})", opt32(xs.first().copied())));
        let name = "core.slice.Slice.last";
        guard(name, format!("returns ({name} {ls}) (· == {})", opt32(xs.last().copied())));
    }
    // starts_with over an element whose `eq` panics on one operand: the comparisons Rust makes, in order.
    let hay = [3u32, 8, 1, 6];
    for pre in [&[][..], &[3u32][..], &[3, 8][..], &[3, 9][..], &[3, 8, 1, 6, 2][..], &[4, 8][..]] {
        for bad in [u32::MAX, 8, 1] {
            let h: Vec<Probe> = hay.iter().map(|x| Probe(*x, bad)).collect();
            let p: Vec<Probe> = pre.iter().map(|x| Probe(*x, bad)).collect();
            let name = "core.slice.Slice.starts_with";
            let call = format!("{name} (eqFailingAt {bad}#u32) (Slice.from {} (by scalar_tac)) (Slice.from {} (by scalar_tac))", words(&hay), words(pre));
            match panicked(|| h.starts_with(&p)) {
                Some(v) => guard(name, format!("returns ({call}) (· == {v})")),
                None => guard(name, format!("panics ({call})")),
            }
        }
    }
}

fn lstr(x: &str) -> String {
    assert!(!x.contains('"') && !x.contains('\\'));
    format!("(toStr \"{x}\")")
}

fn ostr(x: Option<&str>) -> String {
    match x {
        Some(v) => format!("(some {})", lstr(v)),
        None => "(none : Option Str)".into(),
    }
}

fn vec32(xs: &[u32]) -> String {
    format!("(alloc.vec.Vec.from ({} : List U32) (by scalar_tac))", words(xs))
}

fn texts_and_vecs() {
    // str: bytes, length, equality, order, and range indexing at every boundary, char boundaries included.
    let texts = ["", "ab", "héllo", "z€y", "abc"];
    for a in texts {
        let la = lstr(a);
        let name = "core.str.Str.as_bytes";
        guard(name, format!("returns ({name} {la}) (fun b => b.val == {})", bytes(a.as_bytes())));
        let name = "core.str.Str.len";
        guard(name, format!("returns ({name} {la}) (· == {}#usize)", a.len()));
        let name = "Str.Insts.AllocBorrowToOwnedString.to_owned";
        guard(name, format!("returns ({name} {la}) (· == \"{}\")", a.to_owned()));
        let name = "alloc.string.String.Insts.CoreConvertFromShared0Str.from";
        guard(name, format!("returns ({name} {la}) (· == \"{}\")", String::from(a)));
        let name = "alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from";
        let arc: std::sync::Arc<str> = std::sync::Arc::from(a);
        guard(name, format!("returns ({name} {la}) (· == {})", lstr(&arc)));
        let owned = a.to_string();
        let lo = format!("\"{a}\"");
        for (name, v) in [
            ("alloc.string.String.as_str", owned.as_str()),
            ("alloc.string.String.Insts.CoreOpsDerefDerefStr.deref", std::ops::Deref::deref(&owned)),
            ("alloc.string.String.Insts.CoreBorrowBorrowStr.borrow", std::borrow::Borrow::<str>::borrow(&owned)),
        ] {
            guard(name, format!("returns ({name} {lo}) (· == {})", lstr(v)));
        }
        let name = "alloc.string.String.is_empty";
        guard(name, format!("returns ({name} {lo}) (· == {})", owned.is_empty()));
        let name = "alloc.string.String.Insts.CoreCloneClone.clone";
        guard(name, format!("returns ({name} {lo}) (· == \"{}\")", owned.clone()));
        let mut pushed = owned.clone();
        pushed.push('é');
        let name = "alloc.string.String.push";
        guard(name, format!("returns ({name} {lo} 'é') (· == \"{pushed}\")"));
        for b in texts {
            let lb = lstr(b);
            let name = "Str.Insts.CoreCmpPartialEqStr.eq";
            guard(name, format!("returns ({name} {la} {lb}) (· == {})", <str as PartialEq>::eq(a, b)));
            let name = "Str.Insts.CoreCmpPartialOrdStr.partial_cmp";
            guard(name, format!("returns ({name} {la} {lb}) (· == some {})", ordering(<str as PartialOrd>::partial_cmp(a, b).unwrap())));
            let other = b.to_string();
            let name = "alloc.string.String.Insts.CoreCmpPartialEqString.eq";
            guard(name, format!("returns ({name} {lo} \"{b}\") (· == {})", owned == other));
            let name = "alloc.string.String.Insts.CoreCmpPartialEqStr.eq";
            guard(name, format!("returns ({name} {lo} {lb}) (· == {})", <String as PartialEq<str>>::eq(&owned, b)));
            let name = "alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq";
            guard(name, format!("returns ({name} {lo} {lb}) (· == {})", <String as PartialEq<&str>>::eq(&owned, &b)));
            let name = "Shared0Str.Insts.CoreCmpPartialEqString.eq";
            guard(name, format!("returns ({name} {lb} {lo}) (· == {})", <&str as PartialEq<String>>::eq(&b, &owned)));
            let mut joined = owned.clone();
            joined.push_str(b);
            let name = "alloc.string.String.push_str";
            guard(name, format!("returns ({name} {lo} {lb}) (· == \"{joined}\")"));
        }
        for start in 0..=a.len() + 1 {
            let name = "core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get";
            guard(name, format!("returns ({name} {{ start := {start}#usize }} {la}) (· == {})", ostr(std::slice::SliceIndex::<str>::get(start.., a))));
            let name = "core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index";
            match panicked(|| std::slice::SliceIndex::<str>::index(start.., a)) {
                Some(v) => guard(name, format!("returns ({name} {{ start := {start}#usize }} {la}) (· == {})", lstr(v))),
                None => guard(name, format!("panics ({name} {{ start := {start}#usize }} {la})")),
            }
            let mut m = a.to_string();
            let got = std::slice::SliceIndex::<str>::get_mut(start.., m.as_mut_str()).map(|x| { let seen = x.to_string(); x.make_ascii_uppercase(); (seen, x.to_string()) });
            let name = "core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_mut";
            let (seen, written) = match &got { Some((s, w)) => (Some(s.as_str()), ostr(Some(w))), None => (None, "none".into()) };
            guard(name, format!("returns ({name} {{ start := {start}#usize }} {la}) (fun (v, back) => v == {} && back {written} == {})", ostr(seen), lstr(&m)));
            let name = "core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index_mut";
            let mut m = a.to_string();
            match panicked(move || { let x = std::slice::SliceIndex::<str>::index_mut(start.., m.as_mut_str()); let seen = x.to_string(); x.make_ascii_uppercase(); let w = x.to_string(); (seen, w, m) }) {
                Some((v, w, whole)) => guard(name, format!("returns ({name} {{ start := {start}#usize }} {la}) (fun (v, back) => v == {} && back {} == {})", lstr(&v), lstr(&w), lstr(&whole))),
                None => guard(name, format!("panics ({name} {{ start := {start}#usize }} {la})")),
            }
            for end in 0..=a.len() + 1 {
                let r = format!("{{ start := {start}#usize, «end» := {end}#usize }}");
                let name = "core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get";
                guard(name, format!("returns ({name} {r} {la}) (· == {})", ostr(std::slice::SliceIndex::<str>::get(start..end, a))));
                let name = "core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index";
                match panicked(|| std::slice::SliceIndex::<str>::index(start..end, a)) {
                    Some(v) => guard(name, format!("returns ({name} {r} {la}) (· == {})", lstr(v))),
                    None => guard(name, format!("panics ({name} {r} {la})")),
                }
                let mut m = a.to_string();
                let got = std::slice::SliceIndex::<str>::get_mut(start..end, m.as_mut_str()).map(|x| { let seen = x.to_string(); x.make_ascii_uppercase(); (seen, x.to_string()) });
                let name = "core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_mut";
                let (seen, written) = match &got { Some((s, w)) => (Some(s.as_str()), ostr(Some(w))), None => (None, "none".into()) };
                guard(name, format!("returns ({name} {r} {la}) (fun (v, back) => v == {} && back {written} == {})", ostr(seen), lstr(&m)));
                let name = "core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index_mut";
                let mut m = a.to_string();
                match panicked(move || { let x = std::slice::SliceIndex::<str>::index_mut(start..end, m.as_mut_str()); let seen = x.to_string(); x.make_ascii_uppercase(); let w = x.to_string(); (seen, w, m) }) {
                    Some((v, w, whole)) => guard(name, format!("returns ({name} {r} {la}) (fun (v, back) => v == {} && back {} == {})", lstr(&v), lstr(&w), lstr(&whole))),
                    None => guard(name, format!("panics ({name} {r} {la})")),
                }
            }
        }
    }
    // Vec
    for xs in [&[][..], &[4u32][..], &[2, 9, 4, 7][..]] {
        let v = xs.to_vec();
        let lv = vec32(xs);
        let name = "alloc.vec.Vec.as_slice";
        guard(name, format!("returns ({name} Unit {lv}) (fun s => s.val == {})", words(v.as_slice())));
        let name = "alloc.vec.Vec.Insts.CoreBorrowBorrowSlice.borrow";
        let borrowed: &[u32] = std::borrow::Borrow::borrow(&v);
        guard(name, format!("returns ({name} Unit {lv}) (fun s => s.val == {})", words(borrowed)));
        let name = "alloc.vec.Vec.is_empty";
        guard(name, format!("returns ({name} Unit {lv}) (· == {})", v.is_empty()));
        let mut c = v.clone();
        c.clear();
        let name = "alloc.vec.Vec.clear";
        guard(name, format!("returns ({name} Unit {lv}) (fun v => v.val == {})", words(&c)));
        let mut m = v.clone();
        let seen = m.as_mut_slice().to_vec();
        if let Some(x) = m.as_mut_slice().first_mut() { *x = 99; }
        let name = "alloc.vec.Vec.as_mut_slice";
        let written = format!("(Slice.from {} (by scalar_tac))", words(&{ let mut w = seen.clone(); if let Some(x) = w.first_mut() { *x = 99; } w }));
        guard(name, format!("returns ({name} Unit {lv}) (fun (s, back) => s.val == {} && (back {written}).val == {})", words(&seen), words(&m)));
        for n in 0..=xs.len() + 1 {
            let mut t = v.clone();
            t.truncate(n);
            let name = "alloc.vec.Vec.truncate";
            guard(name, format!("returns ({name} Unit {lv} {n}#usize) (fun v => v.val == {})", words(&t)));
            let name = "alloc.vec.Vec.split_off";
            let mut head = v.clone();
            match panicked(move || { let tail = head.split_off(n); (tail, head) }) {
                Some((tail, head)) => guard(name, format!("returns ({name} cloneUnit {lv} {n}#usize) (fun (tail, head) => tail.val == {} && head.val == {})", words(&tail), words(&head))),
                None => guard(name, format!("panics ({name} cloneUnit {lv} {n}#usize)")),
            }
        }
        for ys in [&[][..], &[5u32, 6][..]] {
            let mut a = v.clone();
            let mut b = ys.to_vec();
            a.append(&mut b);
            let name = "alloc.vec.Vec.append";
            guard(name, format!("returns ({name} Unit {lv} {}) (fun (a, b) => a.val == {} && b.val == {})", vec32(ys), words(&a), words(&b)));
        }
        // extend from a source that is not fused: Rust stops at the first `None`.
        for script in [&[][..], &[Some(1u32), Some(2)][..], &[Some(1), None, Some(3)][..]] {
            let mut e = v.clone();
            e.extend(Script(script.iter().copied().collect()));
            let name = "alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend";
            guard(name, format!("returns ({name} Unit scriptInto {lv} {}) (fun v => v.val == {})", opts32(script), words(&e)));
        }
    }
    // Separate runs of equal elements survive. A singleton never calls the comparison.
    for xs in [&[][..], &[8u32][..], &[8, 8, 8][..], &[1, 1, 8, 8, 1, 1, 3][..]] {
        let name = "alloc.vec.Vec.dedup";
        let mut v = xs.to_vec();
        v.dedup();
        guard(name, format!("returns ({name} Unit core.cmp.PartialEqU32 {}) (fun out => out.val == {})", vec32(xs), words(&v)));
        let call = format!("{name} Unit (eqFailingAt 8#u32) {}", vec32(xs));
        let mut probes: Vec<_> = xs.iter().map(|&x| Probe(x, 8)).collect();
        match panicked(|| probes.dedup()) {
            Some(()) => guard(name, format!("returns ({call}) (fun out => out.val == {})", words(&v))),
            None => guard(name, format!("panics ({call})")),
        }
    }
    // Vec != slice, through an element whose eq panics on one operand.
    let base = [3u32, 8, 1];
    for other in [&[3u32, 8, 1][..], &[3, 8][..], &[3, 9, 1][..], &[4, 8, 1][..]] {
        for bad in [u32::MAX, 8, 1] {
            let v: Vec<Probe> = base.iter().map(|x| Probe(*x, bad)).collect();
            let o: Vec<Probe> = other.iter().map(|x| Probe(*x, bad)).collect();
            let name = "alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.ne";
            let call = format!("{name} Unit (eqFailingAt {bad}#u32) {} (Slice.from {} (by scalar_tac))", vec32(&base), words(other));
            match panicked(|| <Vec<Probe> as PartialEq<&[Probe]>>::ne(&v, &o.as_slice())) {
                Some(r) => guard(name, format!("returns ({call}) (· == {r})")),
                None => guard(name, format!("panics ({call})")),
            }
        }
    }
}

fn bound32(b: std::ops::Bound<&u32>) -> &'static str {
    match b {
        std::ops::Bound::Included(_) => "Included",
        std::ops::Bound::Excluded(_) => "Excluded",
        std::ops::Bound::Unbounded => "Unbounded",
    }
}

fn tuples_and_numbers() {
    let p = |x: u32, bad: u32| Probe(x, bad);
    // Pairs, triples, quadruples and quintuples through components that panic on one operand: the component
    // comparisons Rust makes, in order, and their short-circuits.
    let vals = [[1u32, 2, 3, 4, 5], [1, 2, 3, 4, 6], [1, 9, 3, 4, 5], [7, 2, 3, 4, 5]];
    for a in vals {
        for b in vals {
            for bad in [u32::MAX, 1, 2, 3, 9] {
                let q = |v: [u32; 5]| v.map(|x| p(x, bad));
                let (x, y) = (q(a), q(b));
                let eqs = |n: usize| (0..n).map(|_| format!("(eqFailingAt {bad}#u32)")).collect::<Vec<_>>().join(" ");
                let ords = |n: usize| (0..n).map(|_| format!("(ordFailingAt {bad}#u32)")).collect::<Vec<_>>().join(" ");
                let tup = |v: [u32; 5], n: usize| format!("({})", v[..n].iter().map(|x| format!("{x}#u32")).collect::<Vec<_>>().join(", "));
                let emit = |name: &str, insts: String, n: usize, r: Option<bool>| {
                    let call = format!("{name} {insts} {} {}", tup(a, n), tup(b, n));
                    match r {
                        Some(v) => guard(name, format!("returns ({call}) (· == {v})")),
                        None => guard(name, format!("panics ({call})")),
                    }
                };
                emit("Pair.Insts.CoreCmpPartialEqPair.eq", eqs(2), 2, panicked(|| (x[0], x[1]) == (y[0], y[1])));
                emit("Pair.Insts.CoreCmpPartialEqPair.ne", eqs(2), 2, panicked(|| (x[0], x[1]) != (y[0], y[1])));
                emit("Pair.Insts.CoreCmpPartialOrdPair.gt", ords(2), 2, panicked(|| (x[0], x[1]) > (y[0], y[1])));
                emit("TupleVUT.Insts.CoreCmpPartialEqTupleVUT.eq", eqs(3), 3, panicked(|| (x[0], x[1], x[2]) == (y[0], y[1], y[2])));
                emit("TupleVUT.Insts.CoreCmpPartialEqTupleVUT.ne", eqs(3), 3, panicked(|| (x[0], x[1], x[2]) != (y[0], y[1], y[2])));
                emit("TupleWVUT.Insts.CoreCmpPartialEqTupleWVUT.eq", eqs(4), 4, panicked(|| (x[0], x[1], x[2], x[3]) == (y[0], y[1], y[2], y[3])));
                emit("TupleWVUT.Insts.CoreCmpPartialEqTupleWVUT.ne", eqs(4), 4, panicked(|| (x[0], x[1], x[2], x[3]) != (y[0], y[1], y[2], y[3])));
                emit("TupleXWVUT.Insts.CoreCmpPartialEqTupleXWVUT.ne", eqs(5), 5, panicked(|| (x[0], x[1], x[2], x[3], x[4]) != (y[0], y[1], y[2], y[3], y[4])));
            }
        }
    }
    // Ord for references delegates to the referent's.
    for (a, b) in [(1u32, 2u32), (2, 2), (3, 2)] {
        let name = "Shared0A.Insts.CoreCmpOrd.cmp";
        guard(name, format!("returns ({name} core.cmp.OrdU32 {a}#u32 {b}#u32) (· == {})", ordering(Ord::cmp(&&a, &&b))));
    }
    // Range bounds
    let r = 2u32..5;
    let name = "core.ops.range.Range.Insts.CoreOpsRangeRangeBounds.start_bound";
    let sb = std::ops::RangeBounds::start_bound(&r);
    guard(name, format!("returns ({name} {{ start := 2#u32, «end» := 5#u32 }}) (fun b => match b with | .{} v => v == 2#u32 | _ => false)", bound32(sb)));
    let name = "core.ops.range.Range.Insts.CoreOpsRangeRangeBounds.end_bound";
    let eb = std::ops::RangeBounds::end_bound(&r);
    guard(name, format!("returns ({name} {{ start := 2#u32, «end» := 5#u32 }}) (fun b => match b with | .{} v => v == 5#u32 | _ => false)", bound32(eb)));
    let rf = 2u32..;
    let name = "core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.start_bound";
    guard(name, format!("returns ({name} {{ start := 2#u32 }}) (fun b => match b with | .{} v => v == 2#u32 | _ => false)", bound32(std::ops::RangeBounds::start_bound(&rf))));
    let name = "core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.end_bound";
    guard(name, format!("returns ({name} {{ start := 2#u32 }}) (fun | .{} => true | _ => false)", bound32(std::ops::RangeBounds::end_bound(&rf))));
    let full = ..;
    let name = "core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds.start_bound";
    guard(name, format!("returns ({name} U32 ()) (fun | .{} => true | _ => false)", bound32(<std::ops::RangeFull as std::ops::RangeBounds<u32>>::start_bound(&full))));
    let name = "core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds.end_bound";
    guard(name, format!("returns ({name} U32 ()) (fun | .{} => true | _ => false)", bound32(<std::ops::RangeFull as std::ops::RangeBounds<u32>>::end_bound(&full))));
    // NonZero<usize>
    for n in [1usize, 7, 1 << 31] {
        let nz = std::num::NonZeroUsize::new(n).unwrap();
        let name = "core.num.nonzero.NonZero.get";
        guard(name, format!("returns ({name} Usize.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroUsizeInner (.mkUsize ⟨{n}#usize, by decide⟩)) (· == {}#usize)", nz.get()));
    }
    // usize + &usize and &usize + &usize, wrapping with overflow checks off; u64 -> usize; &u64 & u64
    for (a, b) in [(0usize, 0usize), (3, 4), (usize::MAX, 0), (usize::MAX, 1), (usize::MAX / 2 + 1, usize::MAX / 2 + 1), (usize::MAX, usize::MAX)] {
        let name = "Usize.Insts.CoreOpsArithAddShared0UsizeUsize.add";
        guard(name, format!("returns ({name} {} {}) (· == {})", usz(a), usz(b), usz(a + &b)));
        let name = "Shared1Usize.Insts.CoreOpsArithAddShared0UsizeUsize.add";
        guard(name, format!("returns ({name} {} {}) (· == {})", usz(a), usz(b), usz(&a + &b)));
    }
    for x in [0u64, 5, u64::MAX] {
        let name = "Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from";
        let got = <usize as TryFrom<u64>>::try_from(x);
        let test = match got {
            Ok(v) => format!("fun r => match r with | .Ok v => v == {} | .Err _ => false", usz(v)),
            Err(_) => "fun r => match r with | .Err _ => true | .Ok _ => false".into(),
        };
        guard(name, format!("returns ({name} {x}#u64) ({test})"));
        for y in [0u64, 0xff00, u64::MAX] {
            let name = "Shared0U64.Insts.CoreOpsBitBitAndU64U64.bitand";
            guard(name, format!("returns ({name} {x}#u64 {y}#u64) (· == {}#u64)", &x & y));
        }
    }
    // AsRef::as_ref of Arc and Into::into, each as the function item's FnOnce instance.
    fn call_once<A, R, F: FnOnce(A) -> R>(f: F, a: A) -> R {
        f(a)
    }
    let arc = std::sync::Arc::new(42u32);
    let name = "alloc.sync.AsRefArcT.as_ref.Insts.CoreOpsFunctionFnOnceTupleShared0ArcShared0T.call_once";
    guard(name, format!("returns ({name} Unit () (alloc.sync.Arc.new 42#u32)) (· == {}#u32)",
        call_once(<std::sync::Arc<u32> as AsRef<u32>>::as_ref, &arc)));
    // &[T] != [U; N] through the failing element
    let base = [3u32, 8, 1];
    for other in [[3u32, 8, 1], [3, 9, 1], [4, 8, 1]] {
        for bad in [u32::MAX, 8, 1] {
            let s: Vec<Probe> = base.iter().map(|x| Probe(*x, bad)).collect();
            let o: [Probe; 3] = other.map(|x| Probe(x, bad));
            let name = "Shared0Slice.Insts.CoreCmpPartialEqArray.ne";
            let call = format!("{name} (eqFailingAt {bad}#u32) (Slice.from {} (by scalar_tac)) (Array.from {} (by decide) : Array U32 3#usize)", words(&base), words(&other));
            match panicked(|| <&[Probe] as PartialEq<[Probe; 3]>>::ne(&s.as_slice(), &o)) {
                Some(r) => guard(name, format!("returns ({call}) (· == {r})")),
                None => guard(name, format!("panics ({call})")),
            }
        }
    }
}

/// A `usize` literal; values of 2^32 and above are given at the pinned 64-bit width, as the gate does.
fn usz(n: usize) -> String {
    if n < 1 << 32 { format!("{n}#usize") } else { format!("(UScalar.mk (BitVec.ofNat _ {n}) : Usize)") }
}

fn iterators() {
    let lists: [&[u32]; 4] = [&[], &[1, 2], &[1, 6, 2, 9], &[7, 8]];
    for xs in lists {
        let ls = format!("(Slice.from ({} : List U32) (by scalar_tac))", words(xs));
        for (n, bad) in [(5u32, u32::MAX), (5, 6), (8, 2)] {
            let name = "core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any";
            let mut it = xs.iter();
            let r = panicked(|| { let v = it.any(|x| { if *x == bad { panic!() } *x < n }); (v, it.as_slice().to_vec()) });
            let call = format!("do let it ← core.slice.Slice.iter {ls}; {name} (tracedLess {n}#u32 {bad}#u32) it []");
            match r {
                Some((v, rest)) => guard(name, format!("returns ({call}) (fun (v, it) => v == {v} && it.slice.val.drop it.i == {})", words(&rest))),
                None => guard(name, format!("panics ({call})")),
            }
            let mut it = xs.iter();
            let r = panicked(|| { let v = it.all(|x| { if *x == bad { panic!() } *x < n }); (v, it.as_slice().to_vec()) });
            let name = "core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all";
            let call = format!("do let it ← core.slice.Slice.iter {ls}; {name} (tracedLess {n}#u32 {bad}#u32) it []");
            match r {
                Some((v, rest)) => guard(name, format!("returns ({call}) (fun (v, it) => v == {v} && it.slice.val.drop it.i == {})", words(&rest))),
                None => guard(name, format!("panics ({call})")),
            }
            let mut it = xs.iter();
            let r = panicked(|| { let v = it.find(|x| { if **x == bad { panic!() } **x < n }).copied(); (v, it.as_slice().to_vec()) });
            let name = "core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.find";
            let call = format!("do let it ← core.slice.Slice.iter {ls}; {name} (tracedLess {n}#u32 {bad}#u32) it []");
            match r {
                Some((v, rest)) => guard(name, format!("returns ({call}) (fun (v, it) => v == {} && it.slice.val.drop it.i == {})", opt32(v), words(&rest))),
                None => guard(name, format!("panics ({call})")),
            }
            let mut it = xs.iter();
            let r = panicked(|| { let v = it.position(|x| { if *x == bad { panic!() } *x < n }); (v, it.as_slice().to_vec()) });
            let name = "core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position";
            let call = format!("do let it ← core.slice.Slice.iter {ls}; {name} (tracedLess {n}#u32 {bad}#u32) it []");
            match r {
                Some((v, rest)) => guard(name, format!("returns ({call}) (fun (v, it) => v == {} && it.slice.val.drop it.i == {})",
                    option(v, |p| format!("{p}#usize")).replace("none", "(none : Option Usize)"), words(&rest))),
                None => guard(name, format!("panics ({call})")),
            }
        }
        // &Vec and &mut Vec into_iter
        let v = xs.to_vec();
        let name = "SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter";
        let it = (&v).into_iter();
        guard(name, format!("returns ({name} Unit {}) (fun it => it.slice.val.drop it.i == {})", vec32(xs), words(it.as_slice())));
        let name = "MutAVec.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter";
        // The borrow's write-back, with nothing written through it, gives back the vector.
        let mut w = v.clone();
        let _ = (&mut w).into_iter();
        guard(name, format!("returns (do let (it, back) ← {name} Unit {}; ok (back it)) (fun v => v.val == {})", vec32(xs), words(&w)));
    }
    // arrays: into_iter, then all and next
    for a in [[1u32, 2, 3], [4, 9, 1]] {
        let la = format!("(Array.from {} (by decide) : Array U32 3#usize)", words(&a));
        let name = "Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter";
        let it = a.into_iter();
        guard(name, format!("returns ({name} {la}) (fun it => it.remaining == {})", words(it.as_slice())));
        for (n, bad) in [(5u32, u32::MAX), (5, 9), (2, 3)] {
            let mut it = a.into_iter();
            let r = panicked(|| { let v = it.all(|x| { if x == bad { panic!() } x < n }); (v, it.as_slice().to_vec()) });
            let name = "core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.all";
            let call = format!("do let it ← Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter {la}; {name} (tracedLess {n}#u32 {bad}#u32) it []");
            match r {
                Some((v, rest)) => guard(name, format!("returns ({call}) (fun (v, it) => v == {v} && it.remaining == {})", words(&rest))),
                None => guard(name, format!("panics ({call})")),
            }
        }
        let mut it = a.into_iter();
        let got: Vec<Option<u32>> = (0..5).map(|_| it.next()).collect();
        let name = "core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next";
        guard(name, format!("returns (do let it ← Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter {la}; pull ({name}) 5 it) (fun (xs, _) => xs == {})", opts32(&got)));
    }
    // Drain
    for (lo, hi) in [(0usize, 0usize), (1, 3), (0, 4)] {
        let mut v = vec![5u32, 6, 7, 8];
        let mut d = v.drain(lo..hi);
        let got: Vec<Option<u32>> = (0..6).map(|_| d.next()).collect();
        let drained: Vec<u32> = vec![5u32, 6, 7, 8][lo..hi].to_vec();
        let name = "alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.next";
        guard(name, format!("returns (pull ({name} (A := Unit)) 6 ⟨{}⟩) (fun (xs, _) => xs == {})", words(&drained), opts32(&got)));
    }
    // Adapter methods, credited through consumption: Map::sum/chain/filter, Chain::chain/map, Filter::count,
    // TakeWhile::map, over scripted sources (not fused) with callbacks failing at a position.
    let scripts: [&[Option<u32>]; 3] = [&[], &[Some(1), Some(2), Some(3)], &[Some(1), None, Some(3), Some(9)]];
    let q = |xs: &[Option<u32>]| Script(xs.iter().copied().collect());
    for script in scripts {
        let src = opts32(script);
        for bad in [u32::MAX, 3] {
            // Map::sum
            let r = panicked(|| q(script).map(|x| { if x == bad { panic!() } x as usize + 1 }).sum::<usize>());
            let name = "core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.sum";
            let call = format!("{name} scripted (tracedWiden {bad}#u32) Usize.Insts.CoreIterTraitsAccumSumUsize ⟨{src}, []⟩");
            match r {
                Some(v) => guard(name, format!("returns ({call}) (· == {v}#usize)")),
                None => guard(name, format!("panics ({call})")),
            }
            // Filter::count
            let seen = std::cell::RefCell::new(Vec::new());
            let r = panicked(|| q(script).filter(|x| { if *x == bad { panic!() } seen.borrow_mut().push(*x); *x < 5 }).count());
            let name = "core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.count";
            let call = format!("{name} scripted (tracedLess 5#u32 {bad}#u32) ⟨{src}, []⟩");
            match r {
                Some(v) => guard(name, format!("returns ({call}) (· == {v}#usize)")),
                None => guard(name, format!("panics ({call})")),
            }
            // TakeWhile::map, consumed
            let (got, _, died) = pull_rust(q(script).take_while(|x| { if *x == bad { panic!() } *x < 5 }).map(|x| x + 100), 6, Vec::new);
            let name = "core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.map";
            let build = format!("do let tw ← core.iter.traits.iterator.Iterator.take_while.default scripted (tracedLess 5#u32 {bad}#u32) {src} []; {name} scripted (tracedLess 5#u32 {bad}#u32) (tracedShift {bad}#u32) tw []");
            let next = format!("core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next (core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator scripted (tracedLess 5#u32 {bad}#u32)) (tracedShift {bad}#u32)");
            guard(name, format!("returns (do let it ← ({build}); pull ({next}) {} it) (fun (xs, _) => xs == {})", got.len(), opts32(&got)));
            if died { guard(name, format!("panics (do let it ← ({build}); pull ({next}) {} it)", got.len() + 1)); }
            for second in scripts {
                let k = script.len() + second.len() + 2;
                // Map::chain, consumed
                let (got, _, died) = pull_rust(q(script).map(|x| { if x == bad { panic!() } x + 100 }).chain(q(second)), k, Vec::new);
                let name = "core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.chain";
                let mapsh = format!("(core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator scripted (tracedShift {bad}#u32))");
                let build = format!("{name} scripted (tracedShift {bad}#u32) scriptInto ⟨{src}, []⟩ {}", opts32(second));
                let next = format!("core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next {mapsh} scripted");
                guard(name, format!("returns (do let it ← {build}; pull ({next}) {} it) (fun (xs, _) => xs == {})", got.len(), opts32(&got)));
                if died { guard(name, format!("panics (do let it ← {build}; pull ({next}) {} it)", got.len() + 1)); }
                // Chain::chain, consumed
                let (got, _, _) = pull_rust(q(script).chain(q(second)).chain(q(script)), k + script.len(), Vec::new);
                let name = "core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.chain'";
                let chain1 = "(core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator scripted scripted)";
                let build = format!("do let c ← core.iter.traits.iterator.Iterator.chain.default scripted scriptInto {src} {}; {name} scripted scripted scriptInto c {src}", opts32(second));
                let next = format!("core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next {chain1} scripted");
                guard(name, format!("returns (do let it ← ({build}); pull ({next}) {} it) (fun (xs, _) => xs == {})", got.len(), opts32(&got)));
                // Chain::map, consumed
                let (got, _, died) = pull_rust(q(script).chain(q(second)).map(|x| { if x == bad { panic!() } x + 100 }), k, Vec::new);
                let name = "core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.map";
                let build = format!("do let c ← core.iter.traits.iterator.Iterator.chain.default scripted scriptInto {src} {}; {name} scripted scripted (tracedShift {bad}#u32) c []", opts32(second));
                let next = format!("core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next {chain1} (tracedShift {bad}#u32)");
                guard(name, format!("returns (do let it ← ({build}); pull ({next}) {} it) (fun (xs, _) => xs == {})", got.len(), opts32(&got)));
                if died { guard(name, format!("panics (do let it ← ({build}); pull ({next}) {} it)", got.len() + 1)); }
            }
            // Map::filter, consumed
            let (got, _, died) = pull_rust(q(script).map(|x| { if x == bad { panic!() } x + 100 }).filter(|y| *y < 105), 6, Vec::new);
            let name = "core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.filter";
            let mapsh = format!("(core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator scripted (tracedShift {bad}#u32))");
            let build = format!("{name} scripted (tracedShift {bad}#u32) (tracedLess 105#u32 {}#u32) ⟨{src}, []⟩ []", u32::MAX);
            let next = format!("core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next {mapsh} (tracedLess 105#u32 {}#u32)", u32::MAX);
            guard(name, format!("returns (do let it ← {build}; pull ({next}) {} it) (fun (xs, _) => xs == {})", got.len(), opts32(&got)));
            if died { guard(name, format!("panics (do let it ← {build}; pull ({next}) {} it)", got.len() + 1)); }
        }
    }
}

fn sv32(xs: &[u32]) -> String {
    format!("(⟨{}⟩ : smallvec.SmallVec (Array U32 4#usize) U32)", vec32(xs))
}

/// SmallVec<[u32; 4]> (smallvec 1.16.4, locked), inline and spilled.
fn small_vecs() {
    for xs in [&[][..], &[3u32][..], &[1, 2, 3, 4][..], &[1, 2, 3, 4, 5, 6][..]] {
        let v: SmallVec<[u32; 4]> = SmallVec::from_slice(xs);
        let lv = sv32(xs);
        let name = "smallvec.SmallVec.from_slice";
        guard(name, format!("returns ({name} smallArray core.marker.CopyU32 (Slice.from ({} : List U32) (by scalar_tac))) (fun v => v.data.val == {})", words(xs), words(&v)));
        let name = "smallvec.SmallVec.len";
        guard(name, format!("returns ({name} smallArray {lv}) (· == {}#usize)", v.len()));
        let name = "smallvec.SmallVec.is_empty";
        guard(name, format!("returns ({name} smallArray {lv}) (· == {})", v.is_empty()));
        let name = "smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref";
        guard(name, format!("returns ({name} smallArray {lv}) (fun s => s.val == {})", words(std::ops::Deref::deref(&v))));
        let mut pushed = v.clone();
        pushed.push(77);
        let name = "smallvec.SmallVec.push";
        guard(name, format!("returns ({name} smallArray {lv} 77#u32) (fun v => v.data.val == {})", words(&pushed)));
        for ys in [&[][..], &[8u32, 9][..], &[1, 1, 1, 1, 1][..]] {
            let mut e = v.clone();
            e.extend_from_slice(ys);
            let name = "smallvec.SmallVec.extend_from_slice";
            guard(name, format!("returns ({name} smallArray core.marker.CopyU32 {lv} (Slice.from ({} : List U32) (by scalar_tac))) (fun v => v.data.val == {})", words(ys), words(&e)));
        }
        let name = "smallvec.SmallVec.Insts.CoreIterTraitsCollectIntoIteratorClause0_ItemIntoIter.into_iter";
        let it = v.clone().into_iter();
        guard(name, format!("returns ({name} smallArray {lv}) (fun it => it.remaining == {})", words(it.as_slice())));
        let name = "SharedASmallVec.Insts.CoreIterTraitsCollectIntoIteratorSharedAClause0_ItemIter.into_iter";
        let it = (&v).into_iter();
        guard(name, format!("returns ({name} smallArray {lv}) (fun it => it.slice.val.drop it.i == {})", words(it.as_slice())));
    }
}

fn remaining_items() {
    // Box<T>: Borrow<T>
    let b = Box::new(7u32);
    let name = "Box.Insts.CoreBorrowBorrow.borrow";
    guard(name, format!("returns ({name} Unit 7#u32) (· == {}#u32)", *std::borrow::Borrow::<u32>::borrow(&b)));
    // str: Index through SliceIndex<str> for Range and RangeFrom, at every boundary.
    for a in ["", "héllo", "z€y"] {
        let la = sbytes(a);
        for start in 0..=a.len() + 1 {
            let name = "Str.Insts.CoreOpsIndexIndex.index";
            let call = format!("{name} core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr {la} {{ start := {start}#usize }}");
            match panicked(|| <str as std::ops::Index<std::ops::RangeFrom<usize>>>::index(a, start..)) {
                Some(v) => decided(name, "RangeFromUsize", "returns", format!("({call}) (· == {})", sbytes(v))),
                None => decided(name, "RangeFromUsize", "panics", format!("({call})")),
            }
            for end in 0..=a.len() + 1 {
                let call = format!("{name} core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr {la} {{ start := {start}#usize, «end» := {end}#usize }}");
                match panicked(|| <str as std::ops::Index<std::ops::Range<usize>>>::index(a, start..end)) {
                    Some(v) => decided(name, "RangeUsize", "returns", format!("({call}) (· == {})", sbytes(v))),
                    None => decided(name, "RangeUsize", "panics", format!("({call})")),
                }
            }
        }
    }
    // Arc::make_mut: the value it lends, and the Arc after writing through it, shared or not.
    for shared in [false, true] {
        let mut a = std::sync::Arc::new(5u32);
        let other = a.clone();
        if !shared { drop(other); }
        let seen = *std::sync::Arc::make_mut(&mut a);
        *std::sync::Arc::make_mut(&mut a) = 9;
        let name = "alloc.sync.Arc.make_mut";
        // The CloneToUninit dictionary is noncomputable and the model never calls it: prove the reply.
        println!("{name}\texample : returns ({name} (core.clone.CloneToUninit.Blanket core.clone.CloneU32) alloc.alloc'.Global.Insts.CoreAllocAllocatorClone (alloc.sync.Arc.new 5#u32)) (fun (v, back) => v == {seen}#u32 && back 9#u32 == alloc.sync.Arc.new {}#u32) = true := by decide", *a);
    }
}

/// A check of a model whose dictionary is noncomputable: decided by kernel reduction instead of compiled code.
fn decided(name: &str, range: &str, predicate: &str, args: String) {
    println!("{name}\texample : ({predicate} {args}) = true := by simp +decide [{name}, core.ops.range.{range}.Insts.CoreSliceIndexSliceIndexStrStr.index, StdModel.strGet, {predicate}]");
}

/// A `str` as its explicit UTF-8 bytes, for checks proved by `simp`, which cannot evaluate a string literal's bytes.
fn sbytes(x: &str) -> String {
    format!("(Slice.from ({} : List U8) (by scalar_tac) : Str)", bytes(x.as_bytes()))
}

/// The relations of the capacity and order contract rows, asserted of the stamped std over map histories
/// (insertions, removals, clears, reserves, shrinks, clones): `capacity() >= len()`, and every traversal yields
/// each entry exactly once. They credit no direct row; a violation stops the gate.
fn contract_relations() {
    let check = |m: &HashMap<u32, u32, FxBuildHasher>, contents: &std::collections::BTreeMap<u32, u32>| {
        assert!(m.capacity() >= m.len(), "capacity below length");
        let mut seen: Vec<(u32, u32)> = m.iter().map(|(k, v)| (*k, *v)).collect();
        assert_eq!(seen.len(), m.len(), "traversal length");
        seen.sort();
        assert_eq!(seen, contents.iter().map(|(k, v)| (*k, *v)).collect::<Vec<_>>(), "traversal is not a permutation");
        let mut by_ref: Vec<(u32, u32)> = m.into_iter().map(|(k, v)| (*k, *v)).collect();
        by_ref.sort();
        assert_eq!(by_ref, seen, "&HashMap into_iter is not a permutation");
        let set: HashSet<u32, FxBuildHasher> = m.keys().copied().collect();
        assert!(set.capacity() >= set.len());
        let mut keys: Vec<u32> = set.clone().into_iter().collect();
        keys.sort();
        assert_eq!(keys, contents.keys().copied().collect::<Vec<_>>(), "HashSet into_iter is not a permutation");
    };
    let mut m: HashMap<u32, u32, FxBuildHasher> = HashMap::default();
    let mut contents = std::collections::BTreeMap::new();
    check(&m, &contents);
    let mut x = 7u32;
    for step in 0..4000u32 {
        x = x.wrapping_mul(1103515245).wrapping_add(12345);
        let k = x % 600;
        match step % 11 {
            0..=5 => { m.insert(k, step); contents.insert(k, step); }
            6..=8 => { m.remove(&k); contents.remove(&k); }
            9 => if step % 3 == 0 { m.reserve((x % 300) as usize) } else { m.shrink_to_fit() },
            _ => if step % 400 == 10 { m.clear(); contents.clear(); } else { m = m.clone(); },
        }
        check(&m, &contents);
    }
}

/// A usize source replaying a script of `next` results: not fused.
struct ScriptU(std::collections::VecDeque<Option<usize>>);
impl Iterator for ScriptU {
    type Item = usize;
    fn next(&mut self) -> Option<usize> {
        self.0.pop_front().unwrap_or(None)
    }
}

fn optsu(xs: &[Option<usize>]) -> String {
    format!("([{}] : List (Option Usize))", xs.iter().map(|x| match x { Some(v) => format!("some {v}#usize"), None => "none".into() }).collect::<Vec<_>>().join(", "))
}

/// all/any/find/position/count of one adapter: the member's result, then the rest of the adapter pulled `k`
/// times; with the member's callback `x < n` panicking on the operand `bad`.
macro_rules! members {
    ($label:expr, $make:expr, $prefix:expr, $insts:expr, $build:expr, $next:expr, $n:expr, $bad:expr, $k:expr) => {{
        let (n, bad, k): (u32, u32, usize) = ($n, $bad, $k);
        let cb = format!("(tracedLess {n}#u32 {bad}#u32)");
        // The rest of the adapter, pulled up to `k` times, stopping at a panic of its own callbacks.
        let tail = |it: &mut dyn Iterator<Item = u32>| {
            let mut out = Vec::new();
            for _ in 0..k {
                match panicked(|| it.next()) { Some(x) => out.push(x), None => return (out, true) }
            }
            (out, false)
        };
        for member in ["all", "any", "find", "position"] {
            let name = format!("{}.{member}{}", $prefix, if $label == "default" { ".default" } else { "" });
            let mut it = $make;
            let r = panicked(|| match member {
                "all" => it.all(|x| { if x == bad { panic!() } x < n }).to_string(),
                "any" => it.any(|x| { if x == bad { panic!() } x < n }).to_string(),
                "find" => opt32(it.find(|x| { if *x == bad { panic!() } *x < n })),
                _ => option(it.position(|x| { if x == bad { panic!() } x < n }), |p| format!("{p}#usize")).replace("none", "(none : Option Usize)"),
            });
            let call = format!("do let it ← {}; {name} {} {cb} it []", $build, $insts);
            match r {
                Some(v) => {
                    let (rest, died) = tail(&mut it);
                    guard(&name, format!("returns (do let (r, it) ← ({call}); let (xs, _) ← pull ({}) {} it; ok (r, xs)) (fun (r, xs) => r == {v} && xs == {})", $next, rest.len(), opts32(&rest)));
                    if died {
                        guard(&name, format!("panics (do let (_, it) ← ({call}); pull ({}) {} it)", $next, rest.len() + 1));
                    }
                }
                None => guard(&name, format!("panics ({call})")),
            }
        }
        let name = format!("{}.count{}", $prefix, if $label == "default" { ".default" } else { "" });
        let it = $make;
        match panicked(move || it.count()) {
            Some(v) => guard(&name, format!("returns (do let it ← {}; {name} {} it) (· == {v}#usize)", $build, $insts)),
            None => guard(&name, format!("panics (do let it ← {}; {name} {} it)", $build, $insts)),
        }
    }};
}

fn iterator_members() {
    let scripts: [&[Option<u32>]; 4] = [&[], &[Some(1), Some(2), Some(3)], &[Some(1), None, Some(3), Some(9)], &[Some(7), Some(4), None, Some(1)]];
    let q = |xs: &[Option<u32>]| Script(xs.iter().copied().collect());
    for script in scripts {
        let src = opts32(script);
        let k = script.len() + 2;
        for (n, bad) in [(5u32, u32::MAX), (5, 3), (104, 103)] {
            // The trait's default members, on a source that keeps them.
            members!("default", q(script), "core.iter.traits.iterator.Iterator", "scripted", format!("ok {src}"), "scripted.next", n, bad, k);
            for fbad in [u32::MAX, 3] {
                members!("map", q(script).map(move |x| { if x == fbad { panic!() } x + 100 }),
                    "core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator", format!("scripted (tracedShift {fbad}#u32)"),
                    format!("ok ⟨{src}, []⟩"), format!("core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next scripted (tracedShift {fbad}#u32)"), n, bad, k);
                members!("filter", q(script).filter(move |x| { if *x == fbad { panic!() } *x < 8 }),
                    "core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator", format!("scripted (tracedLess 8#u32 {fbad}#u32)"),
                    format!("ok ⟨{src}, []⟩"), format!("core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next scripted (tracedLess 8#u32 {fbad}#u32)"), n, bad, k);
                members!("take_while", q(script).take_while(move |x| { if *x == fbad { panic!() } *x < 8 }),
                    "core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator", format!("scripted (tracedLess 8#u32 {fbad}#u32)"),
                    format!("ok ⟨{src}, false, []⟩"), format!("core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.next scripted (tracedLess 8#u32 {fbad}#u32)"), n, bad, k);
            }
            for second in scripts {
                members!("chain", q(script).chain(q(second)),
                    "core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator", "scripted scripted",
                    format!("core.iter.traits.iterator.Iterator.chain.default scripted scriptInto {src} {}", opts32(second)),
                    "core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next scripted scripted", n, bad, k + second.len());
            }
        }
    }
    // sum over usize sources: Filter, Chain (Map::sum is in lazy_adapters).
    let qu = |xs: &[Option<usize>]| ScriptU(xs.iter().copied().collect());
    let uscripts: [&[Option<usize>]; 3] = [&[], &[Some(1), Some(2), Some(3)], &[Some(4), None, Some(9)]];
    for script in uscripts {
        for bad in [usize::MAX, 2] {
            let r = panicked(|| qu(script).filter(|x| { if *x == bad { panic!() } *x < 5 }).sum::<usize>());
            let name = "core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.sum";
            let call = format!("{name} scriptedU (tracedLessU 5#usize {}) Usize.Insts.CoreIterTraitsAccumSumUsize ⟨{}, []⟩", usz(bad), optsu(script));
            match r { Some(v) => guard(name, format!("returns ({call}) (· == {v}#usize)")), None => guard(name, format!("panics ({call})")) }
            let r = panicked(|| qu(script).take_while(|x| { if *x == bad { panic!() } *x < 4 }).sum::<usize>());
            let name = "core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.sum";
            let call = format!("{name} scriptedU (tracedLessU 4#usize {}) Usize.Insts.CoreIterTraitsAccumSumUsize ⟨{}, false, []⟩", usz(bad), optsu(script));
            match r { Some(v) => guard(name, format!("returns ({call}) (· == {v}#usize)")), None => guard(name, format!("panics ({call})")) }
        }
        for second in uscripts {
            let v = qu(script).chain(qu(second)).sum::<usize>();
            let name = "core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.sum";
            guard(name, format!("returns ({name} scriptedU scriptedU Usize.Insts.CoreIterTraitsAccumSumUsize ⟨some {}, {}⟩) (· == {v}#usize)", optsu(script), optsu(second)));
        }
    }
}

/// Probe-local `Sum` targets: `Collected` keeps the pairs in order, `Counted` counts JSON values. Both consume the
/// iterator with a `for` loop, that is with `next` alone.
struct Collected(Vec<(u32, u32)>);
impl std::iter::Sum<(u32, u32)> for Collected {
    fn sum<I: Iterator<Item = (u32, u32)>>(it: I) -> Self {
        let mut v = Vec::new();
        for x in it {
            v.push(x);
        }
        Collected(v)
    }
}
struct Counted(usize);
impl<'a> std::iter::Sum<json::Value<'a>> for Counted {
    fn sum<I: Iterator<Item = json::Value<'a>>>(it: I) -> Self {
        let mut n = 0;
        for _ in it {
            n += 1;
        }
        Counted(n)
    }
}

fn pairs32(xs: &[Option<(u32, u32)>]) -> String {
    format!("([{}] : List (Option (U32 × U32)))", xs.iter().map(|x| match x { Some((a, b)) => format!("some ({a}#u32, {b}#u32)"), None => "none".into() }).collect::<Vec<_>>().join(", "))
}

fn iterator_members_b() {
    let lists: [&[u32]; 4] = [&[], &[1, 2, 3], &[7, 3, 9], &[4, 4, 1]];
    for xs in lists {
        let k = xs.len() + 2;
        let lw = format!("({} : List U32)", words(xs));
        for (n, bad) in [(5u32, u32::MAX), (5, 3), (8, 9)] {
            // Drain (over a leaked vector, so the drain outlives the vector's borrow)
            members!("drain", Box::leak(Box::new(xs.to_vec())).drain(..),
                "alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator", "",
                format!("ok (⟨{lw}⟩ : alloc.vec.drain.Drain U32 Unit)"), "alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.next (A := Unit)", n, bad, k);
            if xs.len() == 3 {
                let a: [u32; 3] = xs.try_into().unwrap();
                members!("array", a.into_iter(),
                    "core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator", "",
                    format!("Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter (Array.from {} (by decide) : Array U32 3#usize)", words(xs)),
                    "core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next", n, bad, k);
            }
        }
        // counts
        let name = "alloc.vec.into_iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.count";
        guard(name, format!("returns (@{name} U32 Unit ({} : alloc.vec.into_iter.IntoIter U32)) (· == {}#usize)", vec32(xs), xs.to_vec().into_iter().count()));
        let name = "core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.count";
        guard(name, format!("returns (do let it ← core.slice.Slice.iter (Slice.from {lw} (by scalar_tac)); {name} it) (· == {}#usize)", xs.iter().count()));
        let name = "core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item.count";
        let script: Vec<Option<u32>> = xs.iter().map(|x| Some(*x)).chain([None, Some(5)]).collect();
        guard(name, format!("returns (do let it ← core.iter.traits.iterator.Iterator.enumerate.default {}; {name} scripted it) (· == {}#usize)",
            opts32(&script), Script(script.iter().copied().collect()).enumerate().count()));
        for c in [1usize, 2, 4] {
            let name = "core.slice.iter.ChunksExact.Insts.CoreIterTraitsIteratorIteratorSharedASlice.count";
            guard(name, format!("returns (do let it ← core.slice.Slice.chunks_exact (Slice.from {lw} (by scalar_tac)) {c}#usize; {name} it) (· == {}#usize)", xs.chunks_exact(c).count()));
        }
        let name = "core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.sum";
        if xs.len() == 3 {
            let a: [usize; 3] = [xs[0] as usize, xs[1] as usize, xs[2] as usize];
            guard(name, format!("returns (do let it ← Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter (Array.from {} (by decide) : Array Usize 3#usize); {name} Usize.Insts.CoreIterTraitsAccumSumUsize it) (· == {}#usize)",
                format!("[{}]", a.iter().map(|x| format!("{x}#usize")).collect::<Vec<_>>().join(", ")), a.into_iter().sum::<usize>()));
        }
        // Drain::sum over usize
        let name = "alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.sum";
        let us: Vec<usize> = xs.iter().map(|x| *x as usize).collect();
        guard(name, format!("returns ({name} Usize.Insts.CoreIterTraitsAccumSumUsize (⟨[{}]⟩ : alloc.vec.drain.Drain Usize Unit)) (· == {}#usize)",
            us.iter().map(|x| format!("{x}#usize")).collect::<Vec<_>>().join(", "), us.clone().drain(..).sum::<usize>()));
        // Vec: Extend<&T>, and Box<[T]>: FromIterator
        let mut e = vec![9u32];
        e.extend(xs.iter());
        let name = "alloc.vec.Vec.Insts.CoreIterTraitsCollectExtendSharedAT.extend";
        let script: Vec<Option<u32>> = xs.iter().map(|x| Some(*x)).collect();
        guard(name, format!("returns ({name} Unit core.marker.CopyU32 scriptInto {} {}) (fun v => v.val == {})", vec32(&[9]), opts32(&script), words(&e)));
        let name = "BoxSlice.Insts.CoreIterTraitsCollectFromIterator.from_iter";
        let mut with_gap = script.clone();
        with_gap.push(None);
        with_gap.push(Some(77));
        let b: Box<[u32]> = Script(with_gap.iter().copied().collect()).collect();
        guard(name, format!("returns ({name} scriptInto {}) (fun s => s.val == {})", opts32(&with_gap), words(&b)));
    }
    // Range<u32>::count
    for (a, b) in [(0u32, 0u32), (2, 7), (7, 2), (u32::MAX - 1, u32::MAX)] {
        let name = "core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.count";
        guard(name, format!("returns ({name} core.iter.range.StepU32 {{ start := {a}#u32, «end» := {b}#u32 }}) (· == {}#usize)", (a..b).count()));
    }
    // str: Bytes::all, Chars::count
    for t in ["", "ab", "héllo", "z€y"] {
        for (n, bad) in [(128u8, 0u8), (200, 0xc3)] {
            let r = panicked(|| t.bytes().all(|b| { if b == bad && bad != 0 { panic!() } b < n }));
            let name = "core.str.iter.Bytes.Insts.CoreIterTraitsIteratorIteratorU8.all";
            let cb = format!("(⟨⟨fun _ b => if b == {bad}#u8 && {bad}#u8 != 0#u8 then fail .panic else ok (decide (b.val < {n}))⟩, fun u b => if b == {bad}#u8 && {bad}#u8 != 0#u8 then fail .panic else ok (decide (b.val < {n}), u)⟩ : core.ops.function.FnMut Unit U8 Bool)");
            let call = format!("do let it ← core.str.Str.bytes {}; let (r, _) ← {name} {cb} it (); ok r", lstr(t));
            match r { Some(v) => guard(name, format!("returns ({call}) (· == {v})")), None => guard(name, format!("panics ({call})")) }
        }
        // String: From<Box<str>>, From<Cow<str>> (borrowed and owned)
        let name = "alloc.string.String.Insts.CoreConvertFromBoxStr.from";
        guard(name, format!("returns ({name} {}) (· == \"{}\")", lstr(t), String::from(Box::<str>::from(t))));
        let name = "alloc.string.String.Insts.CoreConvertFromCowAStrString.from";
        guard(name, format!("returns ({name} (.Borrowed {})) (· == \"{}\")", lstr(t), String::from(std::borrow::Cow::Borrowed(t))));
        guard(name, format!("returns ({name} (.Owned \"{t}\")) (· == \"{}\")", String::from(std::borrow::Cow::<str>::Owned(t.to_string()))));
    }
    // Zip over non-fused sources: all/any/find/position/count, with a pair predicate failing at a position.
    let scripts: [&[Option<u32>]; 3] = [&[], &[Some(1), Some(2), Some(3)], &[Some(4), None, Some(6)]];
    let q = |xs: &[Option<u32>]| Script(xs.iter().copied().collect());
    for a in scripts {
        for b in scripts {
            let build = format!("core.iter.traits.iterator.Iterator.zip.trait_default scripted scriptInto {} {}", opts32(a), opts32(b));
            let next = "core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next scripted scripted";
            let k = a.len().max(b.len()) + 2;
            for (n, bad) in [(6u32, u32::MAX), (6, 2)] {
                for member in ["all", "any", "find", "position"] {
                    let name = format!("core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.{member}");
                    let mut it = q(a).zip(q(b));
                    let r = panicked(|| match member {
                        "all" => it.all(|(x, y)| { if x == bad { panic!() } x + y < n }).to_string(),
                        "any" => it.any(|(x, y)| { if x == bad { panic!() } x + y < n }).to_string(),
                        "find" => match it.find(|(x, y)| { if *x == bad { panic!() } x + y < n }) { Some((x, y)) => format!("(some ({x}#u32, {y}#u32))"), None => "(none : Option (U32 × U32))".into() },
                        _ => option(it.position(|(x, y)| { if x == bad { panic!() } x + y < n }), |p| format!("{p}#usize")).replace("none", "(none : Option Usize)"),
                    });
                    let call = format!("do let it ← {build}; {name} scripted scripted (pairLess {n}#u32 {bad}#u32) it []");
                    match r {
                        Some(v) => {
                            let rest: Vec<Option<(u32, u32)>> = (0..k).map(|_| it.next()).collect();
                            guard(&name, format!("returns (do let (r, it) ← ({call}); let (xs, _) ← pull ({next}) {k} it; ok (r, xs)) (fun (r, xs) => r == {v} && xs == {})", pairs32(&rest)));
                        }
                        None => guard(&name, format!("panics ({call})")),
                    }
                }
            }
            let name = "core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.sum";
            let Collected(pairs) = q(a).zip(q(b)).sum();
            let pairs: Vec<Option<(u32, u32)>> = pairs.into_iter().map(Some).collect();
            guard(name, format!("returns (do let it ← {build}; {name} scripted scripted collectedSum it) (fun xs => xs.map some == {})", pairs32(&pairs)));
            let name = "core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.count";
            guard(name, format!("returns (do let it ← {build}; {name} scripted scripted it) (· == {}#usize)", q(a).zip(q(b)).count()));
        }
    }
}

/// `json::Elements` all/any/find/position against the fixture of the `count` row: an array of `n` elements whose
/// links are `0..n`. The callback ignores its value and answers by its own call count (Rust's `Value` has no public
/// identity), so both sides run the same callback. A found element is identified by position: in Rust its number,
/// which is its position plus one (asserted outside the operation), and in Lean its link, which is its position.
fn json_members() {
    for n in [0u32, 1, 3] {
        let text = format!("[{}]", (1..=n).map(|i| i.to_string()).collect::<Vec<_>>().join(","));
        let links = (0..n).map(|i| format!("{i}#u32")).collect::<Vec<_>>().join(", ");
        let fixture = format!("(⟨⟨toStr \"{text}\", ⟨alloc.vec.Vec.new _, alloc.vec.Vec.from [{links}] (by scalar_tac), alloc.vec.Vec.new _⟩, {n}#u32⟩, 0#usize, {n}#usize⟩ : json.Elements)");
        let count = "json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.count";
        let name = "json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.sum";
        let mut doc = json::Document::default();
        let Counted(total) = doc.parse(&text).unwrap().elements().unwrap().sum();
        guard(name, format!("returns ({name} countedSum {fixture}) (· == {total}#usize)"));
        for (k, bad) in [(0usize, usize::MAX), (1, usize::MAX), (5, usize::MAX), (1, 0), (2, 1)] {
            for member in ["all", "any", "find", "position"] {
                let name = format!("json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.{member}");
                let mut doc = json::Document::default();
                let mut it = doc.parse(&text).unwrap().elements().unwrap();
                let mut calls = 0usize;
                // The found element's number, checked outside the operation so that a fixture failure stops the probe.
                let mut found = None;
                let mut hit = |negate: bool| {
                    if calls == bad {
                        panic!()
                    }
                    let h = (calls == k) != negate;
                    calls += 1;
                    h
                };
                let r = panicked(|| match member {
                    "all" => it.all(|_| hit(true)).to_string(),
                    "any" => it.any(|_| hit(false)).to_string(),
                    "find" => match it.find(|_| hit(false)) {
                        Some(v) => {
                            found = Some(v.as_u64().ok());
                            format!("some {k}#u32")
                        }
                        None => "none".into(),
                    },
                    _ => option(it.position(|_| hit(false)), |p| format!("{p}#usize")).replace("none", "(none : Option Usize)"),
                });
                if let Some(number) = found {
                    assert_eq!(number, Some(k as u64 + 1));
                }
                let negate = member == "all";
                let call = format!("{name} (callHit {} {} {negate}) {fixture} 0#usize", usz(k), usz(bad));
                match r {
                    Some(v) => {
                        let rest = it.count();
                        let test = if member == "find" { format!("r.map (·.index) == {}", if v == "none" { "(none : Option U32)".into() } else { format!("({v})") }) } else { format!("r == {v}") };
                        guard(&name, format!("returns (do let (r, it) ← {call}; let n ← {count} it; ok (r, n)) (fun (r, n) => {test} && n == {rest}#usize)"));
                    }
                    None => guard(&name, format!("panics ({call})")),
                }
            }
        }
    }
}

/// The values the delegating models hand to their boundaries: `NonZeroUsizeInner::clone` (called through its impl),
/// and the canonical decimal digits BigUint's `Display` passes to `Formatter::pad_integral` (`to_str_radix(10)`).
fn boundary_inputs() {
    for n in [1usize, 7, 1 << 31, u32::MAX as usize] {
        let x = core::num::niche_types::NonZeroUsizeInner::new(n).unwrap();
        let y = <core::num::niche_types::NonZeroUsizeInner as Clone>::clone(&x);
        let name = "core.num.niche_types.NonZeroUsizeInner.Insts.CoreCloneClone.clone";
        guard(name, format!("returns ({name} ⟨{}, by decide⟩) (·.val == {})", usz(n), usz(y.as_inner())));
    }
    for digits in ["0", "7", "18446744073709551616", "340282366920938463463374607431768211457"] {
        let a: BigUint = digits.parse().unwrap();
        let name = "num_bigint.biguint.BigUint.decimal";
        guard(name, format!("num_bigint.biguint.BigUint.decimal ⟨{digits}⟩ == \"{}\"", a.to_str_radix(10)));
    }
}

/// The Rust source `ScriptPairs`: a non-fused script of pairs.
struct ScriptPairs(std::collections::VecDeque<Option<(u32, u32)>>);
impl Iterator for ScriptPairs {
    type Item = (u32, u32);
    fn next(&mut self) -> Option<(u32, u32)> {
        self.0.pop_front().unwrap_or(None)
    }
}

fn pair_list(xs: &[(u32, u32)]) -> String {
    format!("([{}] : List (U32 × U32))", xs.iter().map(|(a, b)| format!("({a}#u32, {b}#u32)")).collect::<Vec<_>>().join(", "))
}

/// The results of `k` pulls of `it` (stopping at a panic), the callback's operands after them, and whether a pull
/// panicked.
fn pull_any<T, I: Iterator<Item = T>>(mut it: I, k: usize, snap: impl Fn() -> Vec<(u32, u32)>) -> (Vec<Option<T>>, Vec<(u32, u32)>, bool) {
    let mut out = Vec::new();
    let mut trace = snap();
    for _ in 0..k {
        match panicked(|| it.next()) {
            Some(x) => {
                out.push(x);
                trace = snap();
            }
            None => return (out, trace, true),
        }
    }
    (out, trace, false)
}

/// Zip's `map`, `filter`, `take_while` and `chain` builders through consumption: the adapter each builds, pulled
/// with its `next` over the zip, with the callback's operands in order and a callback failing at a position.
fn zip_builders() {
    let scripts: [&[Option<u32>]; 3] = [&[], &[Some(1), Some(2), Some(3)], &[Some(4), None, Some(6), Some(1)]];
    let q = |xs: &[Option<u32>]| Script(xs.iter().copied().collect());
    let zip = "core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair";
    let zi = "(StdModel.zipIterator scripted scripted)";
    for a in scripts {
        for b in scripts {
            let build = format!("core.iter.traits.iterator.Iterator.zip.trait_default scripted scriptInto {} {}", opts32(a), opts32(b));
            let k = a.len().max(b.len()) + 2;
            for (n, bad) in [(6u32, u32::MAX), (6, 2), (6, 4)] {
                let seen = std::cell::RefCell::new(Vec::new());
                let (got, trace, died) = pull_any(q(a).zip(q(b)).map(|(x, y)| { if x == bad { panic!() } seen.borrow_mut().push((x, y)); x + y }), k, || seen.borrow().clone());
                let name = format!("{zip}.map");
                let built = format!("do let z ← {build}; let it ← {name} scripted scripted (pairAdd {bad}#u32) z []");
                let next = format!("core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next {zi} (pairAdd {bad}#u32)");
                guard(&name, format!("returns ({built}; pull ({next}) {} it) (fun (xs, it) => xs == {} && it.f == {})", got.len(), opts32(&got), pair_list(&trace)));
                if died { guard(&name, format!("panics ({built}; pull ({next}) {} it)", got.len() + 1)); }
                for member in ["filter", "take_while"] {
                    let seen = std::cell::RefCell::new(Vec::new());
                    let pred = |p: &(u32, u32)| { if p.0 == bad { panic!() } seen.borrow_mut().push(*p); p.0 + p.1 < n };
                    let (got, trace, died) = if member == "filter" {
                        pull_any(q(a).zip(q(b)).filter(pred), k, || seen.borrow().clone())
                    } else {
                        pull_any(q(a).zip(q(b)).take_while(pred), k, || seen.borrow().clone())
                    };
                    let name = format!("{zip}.{member}");
                    let adapter = if member == "filter" { "core.iter.adapters.filter.Filter" } else { "core.iter.adapters.take_while.TakeWhile" };
                    let built = format!("do let z ← {build}; let it ← {name} scripted scripted (pairLess {n}#u32 {bad}#u32) z []");
                    let next = format!("{adapter}.Insts.CoreIterTraitsIteratorIterator.next {zi} (pairLess {n}#u32 {bad}#u32)");
                    guard(&name, format!("returns ({built}; pull ({next}) {} it) (fun (xs, it) => xs == {} && it.predicate == {})", got.len(), pairs32(&got), pair_list(&trace)));
                    if died { guard(&name, format!("panics ({built}; pull ({next}) {} it)", got.len() + 1)); }
                }
            }
            for other in [&[][..], &[Some((7u32, 8u32)), None, Some((9, 10))][..]] {
                let (got, _, _) = pull_any(q(a).zip(q(b)).chain(ScriptPairs(other.iter().copied().collect())), k + other.len(), Vec::new);
                let name = format!("{zip}.chain");
                let lother = format!("([{}] : List (Option (U32 × U32)))", other.iter().map(|x| match x { Some((c, d)) => format!("some ({c}#u32, {d}#u32)"), None => "none".into() }).collect::<Vec<_>>().join(", "));
                let built = format!("do let z ← {build}; let it ← {name} scripted scripted scriptPairsInto z {lother}");
                let next = format!("core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next {zi} scriptedPairs");
                guard(&name, format!("returns ({built}; pull ({next}) {} it) (fun (xs, _) => xs == {})", got.len(), pairs32(&got)));
            }
        }
    }
}

/// The Rust source `Pair2(a, b)`: `AsRef<u32>` gives the second component.
struct Pair2(u32, u32);
impl AsRef<u32> for Pair2 {
    fn as_ref(&self) -> &u32 {
        &self.1
    }
}

/// The Rust source `Len`: `FromStr` gives the string's byte length, and fails on the string `x`.
struct Len(usize);
impl std::str::FromStr for Len {
    type Err = ();
    fn from_str(s: &str) -> Result<Self, ()> {
        if s == "x" { Err(()) } else { Ok(Len(s.len())) }
    }
}

/// Small items without a comparison yet: comparisons, conversions, `Option`/`Result` helpers, ranges and `str`.
fn small_items() {
    for (a, b) in [(false, false), (false, true), (true, true)] {
        let name = "Bool.Insts.CoreCmpPartialEqBool.ne";
        guard(name, format!("returns ({name} {a} {b}) (· == {})", <bool as PartialEq>::ne(&a, &b)));
    }
    for (a, b, bad) in [(1u32, 1u32, 9u32), (1, 2, 9), (9, 1, 9)] {
        let name = "Box.Insts.CoreCmpPartialEqBox.ne";
        let r = panicked(|| <Box<Probe> as PartialEq>::ne(&Box::new(Probe(a, bad)), &Box::new(Probe(b, bad))));
        let call = format!("{name} Unit (eqFailingAt {bad}#u32) {a}#u32 {b}#u32");
        match r { Some(v) => guard(name, format!("returns ({call}) (· == {v})")), None => guard(name, format!("panics ({call})")) }
    }
    for t in ["", "ab", "z€y"] {
        let name = "BoxStr.Insts.CoreConvertFromCow0StrString.from";
        let x: Box<str> = Box::from(std::borrow::Cow::Borrowed(t));
        guard(name, format!("returns ({name} (.Borrowed {})) (fun s => s.val == {})", lstr(t), bytes(x.as_bytes())));
        let x: Box<str> = Box::from(std::borrow::Cow::<str>::Owned(t.to_string()));
        guard(name, format!("returns ({name} (.Owned \"{t}\")) (fun s => s.val == {})", bytes(x.as_bytes())));
        let name = "Str.Insts.CoreConvertAsRefOsStr.as_ref";
        let o: &std::ffi::OsStr = <str as AsRef<std::ffi::OsStr>>::as_ref(t);
        guard(name, format!("returns ({name} {}) (fun o => o.bytes == {})", lstr(t), bytes(o.as_encoded_bytes())));
        let name = "core.str.Str.is_empty";
        guard(name, format!("returns ({name} {}) (· == {})", lstr(t), t.is_empty()));
        for u in ["", "ab", "abc"] {
            let cow = std::borrow::Cow::Borrowed(t);
            let name = "alloc.borrow.Cow0StrString.Insts.CoreCmpPartialEqStr.eq";
            guard(name, format!("returns ({name} (.Borrowed {}) {}) (· == {})", lstr(t), lstr(u), <std::borrow::Cow<str> as PartialEq<str>>::eq(&cow, u)));
            let owned: std::borrow::Cow<str> = std::borrow::Cow::Owned(t.to_string());
            let name = "alloc.borrow.Cow0StrString.Insts.CoreCmpPartialEqStr.ne";
            guard(name, format!("returns ({name} (.Owned \"{t}\") {}) (· == {})", lstr(u), <std::borrow::Cow<str> as PartialEq<str>>::ne(&owned, u)));
            let s = t.to_string();
            let name = "alloc.string.String.Insts.CoreCmpPartialEqStr.ne";
            guard(name, format!("returns ({name} \"{t}\" {}) (· == {})", lstr(u), <String as PartialEq<str>>::ne(&s, u)));
            let name = "alloc.string.String.Insts.CoreCmpPartialEqShared0Str.ne";
            guard(name, format!("returns ({name} \"{t}\" {}) (· == {})", lstr(u), <String as PartialEq<&str>>::ne(&s, &u)));
        }
    }
    for t in ["", "x", "abc"] {
        let name = "core.str.Str.parse";
        let r = t.parse::<Len>();
        let v = match r { Ok(Len(n)) => format!("| .Ok n => n == {n}#usize | .Err _ => false"), Err(()) => "| .Ok _ => false | .Err _ => true".into() };
        guard(name, format!("returns ({name} lenFromStr {}) (fun r => match r with {v})", lstr(t)));
    }
    for b in [0u8, 65, 127, 128, 255] {
        let name = "Char.Insts.CoreConvertFromU8.from";
        guard(name, format!("returns ({name} {b}#u8) (fun c => c.toNat == {})", char::from(b) as u32));
    }
    for n in [0u64, 7, u32::MAX as u64, u32::MAX as u64 + 1, u64::MAX] {
        let name = "U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from";
        let v = match <u32 as TryFrom<u64>>::try_from(n) { Ok(x) => format!("| .Ok v => v == {x}#u32 | .Err _ => false"), Err(_) => "| .Ok _ => false | .Err _ => true".into() };
        guard(name, format!("returns ({name} {n}#u64) (fun r => match r with {v})"));
    }
    for v in [0usize, 1, 5, 1 << 40, usize::MAX] {
        let name = "core.num.Usize.checked_next_power_of_two.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize.call_once";
        let r = FnOnce::call_once(usize::checked_next_power_of_two, (v,));
        guard(name, format!("returns ({name} () {}) (· == {})", usz(v), option(r, usz).replace("none", "(none : Option Usize)")));
    }
    for (lo, hi) in [(2u32, 5u32), (5, 2), (0, 0)] {
        for x in [0u32, 2, 4, 5, 9] {
            let name = "core.ops.range.Range.contains";
            guard(name, format!("returns ({name} core.cmp.PartialOrdU32 core.cmp.PartialOrdU32 core.cmp.PartialOrdU32 {{ start := {lo}#u32, «end» := {hi}#u32 }} {x}#u32) (· == {})", (lo..hi).contains(&x)));
        }
    }
    for x in [None, Some(3u32)] {
        for y in [None, Some(8u32)] {
            let name = "core.option.Option.or";
            guard(name, format!("returns ({name} {} {}) (· == {})", opt32(x), opt32(y), opt32(x.or(y))));
            let name = "core.option.Option.Insts.CoreCloneClone.clone_from";
            let mut d = x;
            <Option<u32> as Clone>::clone_from(&mut d, &y);
            guard(name, format!("returns ({name} core.clone.CloneU32 {} {}) (· == {})", opt32(x), opt32(y), opt32(d)));
        }
        let name = "core.option.Option.unwrap_or_default";
        guard(name, format!("returns ({name} defaultU32 {}) (· == {}#u32)", opt32(x), x.unwrap_or_default()));
        let name = "core.option.Option.is_none0Mut1T0";
        guard(name, format!("{name} {} == {}", opt32(x), x.is_none()));
        let name = "core.option.Option.map_or_else";
        let r = x.map_or_else(|| 100u32, |v| v + 1);
        guard(name, format!("returns ({name} (callOnce fun (_ : Unit) => ok 100#u32) (callOnce fun (v : U32) => v + 1#u32) {} () ()) (· == {r}#u32)", opt32(x)));
        let name = "core.option.Option.Some.constructor";
        if let Some(v) = x {
            let r = FnOnce::call_once(Some::<u32>, (v,));
            guard(name, format!("returns ({name} {v}#u32) (· == {})", opt32(r)));
        }
    }
    for r in [Ok(4u32), Err(())] {
        let name = "core.result.Result.unwrap_or_default";
        let lr = match r { Ok(v) => format!("(.Ok {v}#u32 : core.result.Result U32 Unit)"), Err(()) => "(.Err () : core.result.Result U32 Unit)".into() };
        guard(name, format!("returns ({name} defaultU32 {lr}) (· == {}#u32)", r.unwrap_or_default()));
    }
    for (a, b) in [(1u32, 2u32), (7, 7)] {
        let name = "Shared0T.Insts.CoreConvertAsRef.as_ref";
        let p = Pair2(a, b);
        let rp = &p;
        let r: &u32 = <&Pair2 as AsRef<u32>>::as_ref(&rp);
        guard(name, format!("returns ({name} secondAsRef ({a}#u32, {b}#u32)) (· == {r}#u32)"));
    }
    let uscripts: [&[Option<usize>]; 3] = [&[], &[Some(1), Some(2), Some(3)], &[Some(4), None, Some(9)]];
    for script in uscripts {
        let name = "core.iter.traits.iterator.Iterator.sum.default";
        let v = ScriptU(script.iter().copied().collect()).sum::<usize>();
        guard(name, format!("returns ({name} scriptedU Usize.Insts.CoreIterTraitsAccumSumUsize {}) (· == {v}#usize)", optsu(script)));
    }
    for (xs, ys, bad) in [([1u32, 2, 3, 4, 5], [1u32, 2, 3, 4, 5], 9u32), ([1, 2, 3, 4, 5], [1, 2, 0, 4, 5], 9), ([1, 9, 3, 4, 5], [2, 9, 3, 4, 5], 9)] {
        let name = "TupleXWVUT.Insts.CoreCmpPartialEqTupleXWVUT.eq";
        let p = |v: [u32; 5]| (Probe(v[0], bad), Probe(v[1], bad), Probe(v[2], bad), Probe(v[3], bad), Probe(v[4], bad));
        let r = panicked(|| p(xs) == p(ys));
        let tup = |v: [u32; 5]| format!("({}#u32, {}#u32, {}#u32, {}#u32, {}#u32)", v[0], v[1], v[2], v[3], v[4]);
        let call = format!("{name} (eqFailingAt {bad}#u32) (eqFailingAt {bad}#u32) (eqFailingAt {bad}#u32) (eqFailingAt {bad}#u32) (eqFailingAt {bad}#u32) {} {}", tup(xs), tup(ys));
        match r { Some(v) => guard(name, format!("returns ({call}) (· == {v})")), None => guard(name, format!("panics ({call})")) }
    }
}

// Aeneas disambiguates the method when its name matches the adapter module.
fn builder_name(prefix: &str, member: &str) -> String {
    let suffix = if prefix.starts_with(&format!("core.iter.adapters.{member}.")) { "'" } else { "" };
    format!("{prefix}.{member}{suffix}")
}

/// A source's `map`, `filter`, `take_while` and `chain` builders through consumption: the adapter each builds, pulled
/// with its own `next` over the source (`$iter`, the source's Lean iterator), with the callback's operands in order and
/// a callback failing at an operand.
macro_rules! builders {
    ($make:expr, $prefix:expr, $insts:expr, $build:expr, $iter:expr, $k:expr, $other:expr) => {
        builders!($make, $prefix, $insts, $build, $iter, $k, $other, ["filter", "take_while"])
    };
    ($make:expr, $prefix:expr, $insts:expr, $build:expr, $iter:expr, $k:expr, $other:expr, $preds:expr) => {{
        let (k, other): (usize, &[Option<u32>]) = ($k, $other);
        let lother = opts32(other);
        for bad in [u32::MAX, 3, 104] {
            let seen = std::cell::RefCell::new(Vec::new());
            let (got, trace, died) = pull_rust($make.map(|x| { if x == bad { panic!() } seen.borrow_mut().push(x); x + 100 }), k, || seen.borrow().clone());
            let name = builder_name($prefix, "map");
            let built = format!("do let it ← {}; let it ← {name} {} (tracedShift {bad}#u32) it []", $build, $insts);
            let next = format!("core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next {} (tracedShift {bad}#u32)", $iter);
            guard(&name, format!("returns ({built}; pull ({next}) {} it) (fun (xs, it) => xs == {} && it.f == ({} : List U32))", got.len(), opts32(&got), words(&trace)));
            if died { guard(&name, format!("panics ({built}; pull ({next}) {} it)", got.len() + 1)); }
            for member in $preds {
                let seen = std::cell::RefCell::new(Vec::new());
                let pred = |x: &u32| { if *x == bad { panic!() } seen.borrow_mut().push(*x); *x < 5 };
                let (got, trace, died) = if member == "filter" {
                    pull_rust($make.filter(pred), k, || seen.borrow().clone())
                } else {
                    pull_rust($make.take_while(pred), k, || seen.borrow().clone())
                };
                let name = builder_name($prefix, member);
                let adapter = if member == "filter" { "core.iter.adapters.filter.Filter" } else { "core.iter.adapters.take_while.TakeWhile" };
                let built = format!("do let it ← {}; let it ← {name} {} (tracedLess 5#u32 {bad}#u32) it []", $build, $insts);
                let next = format!("{adapter}.Insts.CoreIterTraitsIteratorIterator.next {} (tracedLess 5#u32 {bad}#u32)", $iter);
                guard(&name, format!("returns ({built}; pull ({next}) {} it) (fun (xs, it) => xs == {} && it.predicate == ({} : List U32))", got.len(), opts32(&got), words(&trace)));
                if died { guard(&name, format!("panics ({built}; pull ({next}) {} it)", got.len() + 1)); }
            }
        }
        let (got, _, _) = pull_rust($make.chain(Script(other.iter().copied().collect())), k + other.len(), Vec::new);
        let name = builder_name($prefix, "chain");
        let built = format!("do let it ← {}; let it ← {name} {} scriptInto it {lother}", $build, $insts);
        let next = format!("core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next {} scripted", $iter);
        guard(&name, format!("returns ({built}; pull ({next}) {} it) (fun (xs, _) => xs == {})", got.len(), opts32(&got)));
    }};
}

fn adapter_builders() {
    let lists: [&[u32]; 3] = [&[], &[1, 2, 3], &[4, 103, 1]];
    let scripts: [&[Option<u32>]; 3] = [&[], &[Some(1), Some(2), Some(3)], &[Some(4), None, Some(103), Some(1)]];
    let q = |xs: &[Option<u32>]| Script(xs.iter().copied().collect());
    let other: &[Option<u32>] = &[Some(6), None, Some(2)];
    let max = u32::MAX;
    for xs in lists {
        let k = xs.len() + 2;
        let lw = format!("({} : List U32)", words(xs));
        builders!(Box::leak(Box::new(xs.to_vec())).drain(..), "alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator", "",
            format!("ok (⟨{lw}⟩ : alloc.vec.drain.Drain U32 Unit)"), "(StdModel.drainIterator U32 Unit)", k, other);
        if xs.len() == 3 {
            let a: [u32; 3] = xs.try_into().unwrap();
            builders!(a.into_iter(), "core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator", "",
                format!("Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter (Array.from {} (by decide) : Array U32 3#usize)", words(xs)),
                "(StdModel.arrayIterator U32 3#usize)", k, other);
        }
        let mut sv: smallvec::SmallVec<[u32; 4]> = smallvec::SmallVec::new();
        sv.extend(xs.iter().copied());
        let name = "smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.sum";
        let us: Vec<usize> = xs.iter().map(|x| *x as usize).collect();
        let mut svu: smallvec::SmallVec<[usize; 4]> = smallvec::SmallVec::new();
        svu.extend(us.iter().copied());
        guard(name, format!("returns ({name} smallArrayU Usize.Insts.CoreIterTraitsAccumSumUsize (⟨[{}]⟩ : smallvec.IntoIter _ Usize)) (· == {}#usize)",
            us.iter().map(|x| format!("{x}#usize")).collect::<Vec<_>>().join(", "), svu.into_iter().sum::<usize>()));
        for bad in [max, 3] {
            let seen = std::cell::RefCell::new(Vec::new());
            let (got, trace, died) = pull_rust(sv.clone().into_iter().map(|x| { if x == bad { panic!() } seen.borrow_mut().push(x); x + 100 }), k, || seen.borrow().clone());
            let name = "smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.map";
            let built = format!("do let it ← {name} smallArray (tracedShift {bad}#u32) (⟨{lw}⟩ : smallvec.IntoIter _ U32) []");
            let next = format!("core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next {{ next := smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.next smallArray }} (tracedShift {bad}#u32)");
            guard(name, format!("returns ({built}; pull ({next}) {} it) (fun (xs, it) => xs == {} && it.f == ({} : List U32))", got.len(), opts32(&got), words(&trace)));
            if died { guard(name, format!("panics ({built}; pull ({next}) {} it)", got.len() + 1)); }
        }
    }
    for script in scripts {
        let k = script.len() + 2;
        let src = opts32(script);
        builders!(q(script).chain(q(&[Some(9)])), "core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator", "scripted scripted",
            format!("ok (⟨some {src}, [some 9#u32]⟩ : core.iter.adapters.chain.Chain (List (Option U32)) (List (Option U32)))"),
            "(StdModel.chainIterator scripted scripted)", k + 1, other);
        builders!(q(script).filter(|x| { if *x == max { panic!() } *x < 100 }), "core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator",
            format!("scripted (tracedLess 100#u32 {max}#u32)"), format!("ok (⟨{src}, []⟩ : core.iter.adapters.filter.Filter (List (Option U32)) (List U32))"),
            format!("(StdModel.filterIterator scripted (tracedLess 100#u32 {max}#u32))"), k, other, ["filter"]);
        builders!(q(script).map(|x| { if x == max { panic!() } x + 100 }), "core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator",
            format!("scripted (tracedShift {max}#u32)"), format!("ok (⟨{src}, []⟩ : core.iter.adapters.map.Map (List (Option U32)) (List U32))"),
            format!("(StdModel.mapIterator scripted (tracedShift {max}#u32))"), k, other);
        builders!(q(script).take_while(|x| { if *x == max { panic!() } *x < 100 }), "core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator",
            format!("scripted (tracedLess 100#u32 {max}#u32)"), format!("ok (⟨{src}, false, []⟩ : core.iter.adapters.take_while.TakeWhile (List (Option U32)) (List U32))"),
            format!("(StdModel.takeWhileIterator scripted (tracedLess 100#u32 {max}#u32))"), k, other);
    }
    json_builders();
}

/// `json::Elements`' builders on the fixture of its `count` row. The callbacks ignore their values and answer by their
/// own call count; an element is identified by its document and position.
fn json_builders() {
    let fixture = |text: &str, n: u32| {
        let links = (0..n).map(|i| format!("{i}#u32")).collect::<Vec<_>>().join(", ");
        format!("(⟨⟨toStr \"{text}\", ⟨alloc.vec.Vec.new _, alloc.vec.Vec.from [{links}] (by scalar_tac), alloc.vec.Vec.new _⟩, {n}#u32⟩, 0#usize, {n}#usize⟩ : json.Elements)")
    };
    let el = "json.Elements.Insts.CoreIterTraitsIteratorIteratorValue";
    let jnext = "StdModel.jsonIterator";
    for n in [0u32, 1, 3] {
        let text = format!("[{}]", (1..=n).map(|i| i.to_string()).collect::<Vec<_>>().join(","));
        let fx = fixture(&text, n);
        let k = n as usize + 2;
        for bad in [usize::MAX, 0, 1] {
            let mut doc = json::Document::default();
            let it = doc.parse(&text).unwrap().elements().unwrap();
            let mut calls = 0usize;
            let mut out = Vec::new();
            let mut it = it.map(|_| { if calls == bad { panic!() } let r = calls; calls += 1; r });
            let mut died = false;
            for _ in 0..k {
                match panicked(|| it.next()) { Some(x) => out.push(x), None => { died = true; break } }
            }
            let name = format!("{el}.map");
            let built = format!("do let it ← {name} (callCount {}) {fx} 0#usize", usz(bad));
            let next = format!("core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next {jnext} (callCount {})", usz(bad));
            let lout = format!("([{}] : List (Option Usize))", out.iter().map(|x| match x { Some(v) => format!("some {}", usz(*v)), None => "none".into() }).collect::<Vec<_>>().join(", "));
            guard(&name, format!("returns ({built}; pull ({next}) {} it) (fun (xs, _) => xs == {lout})", out.len()));
            if died { guard(&name, format!("panics ({built}; pull ({next}) {} it)", out.len() + 1)); }
            for (member, kk) in [("filter", 1usize), ("take_while", 1)] {
                let mut doc = json::Document::default();
                let it = doc.parse(&text).unwrap().elements().unwrap();
                let mut calls = 0usize;
                let mut hit = |_: &json::Value| { if calls == bad { panic!() } let h = calls != kk; calls += 1; h };
                let mut raw = Vec::new();
                let mut died = false;
                {
                    let mut adapter: Box<dyn Iterator<Item = json::Value>> = if member == "filter" { Box::new(it.filter(&mut hit)) } else { Box::new(it.take_while(&mut hit)) };
                    for _ in 0..k {
                        match panicked(|| adapter.next().map(|v| v.as_u64().ok())) {
                            Some(x) => raw.push(x),
                            None => { died = true; break }
                        }
                    }
                }
                // The element's number, checked outside the operation: its position plus one.
                let pos: Vec<Option<u64>> = raw.into_iter().map(|x| x.map(|n| n.unwrap() - 1)).collect();
                let name = format!("{el}.{member}");
                let adapterl = if member == "filter" { "core.iter.adapters.filter.Filter" } else { "core.iter.adapters.take_while.TakeWhile" };
                let built = format!("do let it ← {name} (callHit {kk}#usize {} true) {fx} 0#usize", usz(bad));
                let next = format!("{adapterl}.Insts.CoreIterTraitsIteratorIterator.next {jnext} (callHit {kk}#usize {} true)", usz(bad));
                let lpos = format!("([{}] : List (Option U32))", pos.iter().map(|x| match x { Some(p) => format!("some {p}#u32"), None => "none".into() }).collect::<Vec<_>>().join(", "));
                guard(&name, format!("returns ({built}; pull ({next}) {} it) (fun (xs, _) => xs.map (·.map (·.index)) == {lpos})", pos.len()));
                if died { guard(&name, format!("panics ({built}; pull ({next}) {} it)", pos.len() + 1)); }
            }
        }
        let other_text = "[7,8]";
        let mut doc = json::Document::default();
        let mut doc2 = json::Document::default();
        let it = doc.parse(&text).unwrap().elements().unwrap().chain(doc2.parse(other_text).unwrap().elements().unwrap());
        let got: Vec<(bool, u64)> = it.map(|v| { let x = v.as_u64().unwrap(); if x >= 7 { (true, x - 7) } else { (false, x - 1) } }).collect();
        let name = format!("{el}.chain");
        let built = format!("do let it ← {name} elementsInto {fx} {}", fixture(other_text, 2));
        let next = format!("core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next {jnext} {jnext}");
        let expect = format!("([{}] : List (Option (List U8 × U32)))", got.iter().map(|(second, p)| format!("some ({}, {p}#u32)", bytes(if *second { other_text.as_bytes() } else { text.as_bytes() }))).collect::<Vec<_>>().join(", "));
        guard(&name, format!("returns ({built}; pull ({next}) {} it) (fun (xs, _) => xs.map (·.map fun v => (v.text.val, v.index)) == {expect})", got.len()));
    }
}

/// `Cow<str>`'s `Deref` and `PartialEq<Cow<str>>`, and `RangeInclusive<u32>::contains`.
fn cow_and_ranges() {
    use std::borrow::Cow;
    let cow = |t: &str, owned: bool| -> (Cow<'static, str>, String) {
        let t: &'static str = Box::leak(t.to_string().into_boxed_str());
        if owned { (Cow::Owned(t.to_string()), format!("(.Owned \"{t}\" : alloc.borrow.Cow Str String)")) } else { (Cow::Borrowed(t), format!("(.Borrowed {} : alloc.borrow.Cow Str String)", lstr(t))) }
    };
    for t in ["", "ab", "z€y"] {
        for owned in [false, true] {
            let (c, lc) = cow(t, owned);
            let name = "alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref";
            let d: &str = <Cow<str> as std::ops::Deref>::deref(&c);
            guard(name, format!("returns ({name} strToOwned {lc}) (fun s => s.val == {})", bytes(d.as_bytes())));
            for u in ["", "ab", "abc"] {
                for owned2 in [false, true] {
                    let (c2, lc2) = cow(u, owned2);
                    let name = "alloc.borrow.Cow.Insts.CoreCmpPartialEqCow.eq";
                    let r = <Cow<str> as PartialEq<Cow<str>>>::eq(&c, &c2);
                    guard(name, format!("returns ({name} Str.Insts.CoreCmpPartialEqStr strToOwned strToOwned {lc} {lc2}) (· == {r})"));
                }
            }
        }
    }
    for (lo, hi) in [(2u32, 5u32), (5, 2), (3, 3)] {
        for x in [0u32, 2, 3, 5, 9] {
            let name = "core.ops.range.RangeInclusive.contains";
            guard(name, format!("returns ({name} core.cmp.PartialOrdU32 core.cmp.PartialOrdU32 core.cmp.PartialOrdU32 {{ start := {lo}#u32, «end» := {hi}#u32, exhausted := false }} {x}#u32) (· == {})", (lo..=hi).contains(&x)));
        }
    }
}

/// SmallVec's `clear`, `FromIterator`, `DerefMut` (with the write-back through the slice) and `Index<usize>`, and
/// `&Box<[u32]>`'s `IntoIterator`.
fn small_vec_and_boxed() {
    let lists: [&[u32]; 3] = [&[], &[1, 2, 3], &[4, 5, 6, 7, 8]];
    for xs in lists {
        let mut v: SmallVec<[u32; 4]> = xs.iter().copied().collect();
        let name = "smallvec.SmallVec.clear";
        v.clear();
        guard(name, format!("returns ({name} smallArray {}) (fun v => v.data.val == {})", sv32(xs), vec32(&v)));
        let script: Vec<Option<u32>> = xs.iter().map(|x| Some(*x)).chain([None, Some(9)]).collect();
        let name = "smallvec.SmallVec.Insts.CoreIterTraitsCollectFromIterator.from_iter";
        let v: SmallVec<[u32; 4]> = Script(script.iter().copied().collect()).collect();
        guard(name, format!("returns ({name} smallArray scriptInto {}) (fun v => v.data.val == {})", opts32(&script), words(&v)));
        if !xs.is_empty() {
            let mut v: SmallVec<[u32; 4]> = xs.iter().copied().collect();
            let name = "smallvec.SmallVec.Insts.CoreOpsDerefDerefMutSlice.deref_mut";
            let s: &mut [u32] = <SmallVec<[u32; 4]> as std::ops::DerefMut>::deref_mut(&mut v);
            let read = s.to_vec();
            s[0] = 77;
            guard(name, format!("returns (do let (s, back) ← {name} smallArray {}; let s' ← Slice.update s 0#usize 77#u32; ok (s.val, (back s').data.val)) (fun (r, w) => r == {} && w == {})",
                sv32(xs), words(&read), words(&v)));
            for i in [0usize, xs.len() - 1, xs.len()] {
                let v: SmallVec<[u32; 4]> = xs.iter().copied().collect();
                let name = "smallvec.SmallVec.Insts.CoreOpsIndexIndex.index";
                let call = format!("{name} smallArray (core.slice.index.SliceIndexUsizeSlice U32) {} {i}#usize", sv32(xs));
                match panicked(|| <SmallVec<[u32; 4]> as std::ops::Index<usize>>::index(&v, i).clone()) {
                    Some(x) => guard(name, format!("returns ({call}) (· == {x}#u32)")),
                    None => guard(name, format!("boundsPanic ({call})")),
                }
            }
        }
        let boxed: Box<[u32]> = xs.into();
        let got: Vec<Option<u32>> = {
            let mut it = <&Box<[u32]> as IntoIterator>::into_iter(&boxed);
            (0..xs.len() + 1).map(|_| it.next().copied()).collect()
        };
        let name = "SharedABoxSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter";
        guard(name, format!("returns (do let it ← {name} Unit (Slice.from ({} : List U32) (by scalar_tac)); pull (core.iter.traits.iterator.IteratorSliceIter U32).next {} it) (fun (xs, _) => xs == {})",
            words(xs), xs.len() + 1, opts32(&got)));
    }
}

/// The std models the 05c7c2efeb image added: queues, tuple orders, slice patterns, OS strings, sorting and the
/// mutex guard's view.
fn image_additions() {
    use std::collections::{HashMap, HashSet, VecDeque};
    let name = "alloc.collections.vec_deque.VecDequeTGlobal.new";
    let q: VecDeque<u32> = VecDeque::new();
    guard(name, format!("returns ({name} U32) (fun q => q.items == {})", words(&q.into_iter().collect::<Vec<_>>())));
    for xs in [&[][..], &[1u32, 2][..], &[7, 7, 3][..]] {
        let lq = format!("(⟨{}⟩ : alloc.collections.vec_deque.VecDeque U32 alloc.alloc.Global)", words(xs));
        for x in [0u32, 9] {
            let mut q: VecDeque<u32> = xs.iter().copied().collect();
            q.push_back(x);
            let name = "alloc.collections.vec_deque.VecDeque.push_back";
            guard(name, format!("returns ({name} {lq} {x}#u32) (fun q => q.items == {})", words(&q.into_iter().collect::<Vec<_>>())));
        }
        let mut q: VecDeque<u32> = xs.iter().copied().collect();
        let got = q.pop_front();
        let name = "alloc.collections.vec_deque.VecDeque.pop_front";
        guard(name, format!("returns ({name} {lq}) (fun (got, q) => got == {} && q.items == {})", opt32(got), words(&q.into_iter().collect::<Vec<_>>())));
    }
    for t in ["", "abc", "héllo"] {
        let mut s = t.to_string();
        s.clear();
        let name = "alloc.string.String.clear";
        guard(name, format!("returns ({name} \"{t}\") (· == \"{s}\")"));
        let name = "alloc.string.String.Insts.CoreConvertAsRefOsStr.as_ref";
        let owned = t.to_string();
        let o: &std::ffi::OsStr = owned.as_ref();
        guard(name, format!("returns ({name} \"{t}\") (fun o => o.bytes == {})", bytes(o.as_encoded_bytes())));
        let name = "std.ffi.os_str.OsStr.to_os_string";
        guard(name, format!("returns ({name} ⟨{}⟩) (fun o => o.bytes == {})", bytes(o.as_encoded_bytes()), bytes(o.to_os_string().as_encoded_bytes())));
        for u in ["", ".tmp"] {
            let mut pushed = o.to_os_string();
            pushed.push(u);
            let name = "std.ffi.os_str.OsString.push";
            guard(name, format!("returns ({name} Str.Insts.CoreConvertAsRefOsStr ⟨{}⟩ {}) (fun o => o.bytes == {})",
                bytes(o.as_encoded_bytes()), lstr(u), bytes(pushed.as_encoded_bytes())));
        }
    }
    for n in [0usize, 1, 2, 3, 5, 1 << 40, (1 << 63) + 1, usize::MAX] {
        let name = "core.num.Usize.next_power_of_two";
        guard(name, format!("returns ({name} {}) (· == {})", usz(n), usz(std::hint::black_box(n).next_power_of_two())));
    }
    for (a, b) in [(0usize, 5usize), (3, 4), (usize::MAX, 2), (1 << 40, 1 << 30)] {
        let name = "core.num.Usize.saturating_mul";
        guard(name, format!("returns ({name} {} {}) (· == {})", usz(a), usz(b), usz(a.saturating_mul(b))));
    }
    for (a, b) in [(0usize, 0usize), (2, 7), (7, 2), (0, usize::MAX)] {
        let name = "core.ops.range.RangeUsize.Insts.CoreIterTraitsExact_sizeExactSizeIteratorUsize.len";
        guard(name, format!("returns ({name} {{ start := {}, «end» := {} }}) (· == {})", usz(a), usz(b), usz((a..b).len())));
    }
    for (s, p) in [(&[1u32, 2, 3][..], &[1u32][..]), (&[1, 2, 3], &[1, 2, 3]), (&[1, 2], &[2]), (&[1], &[1, 2]), (&[], &[])] {
        let name = "core.slice.Slice.strip_prefix";
        let got = match s.strip_prefix(p) { Some(r) => format!("some {}", words(r)), None => "none".into() };
        guard(name, format!("returns ({name} (Slice.Insts.CoreSliceSlicePattern U32) core.cmp.PartialEqU32 (Slice.from {} (by scalar_tac)) (Slice.from {} (by scalar_tac))) (fun o => o.map (·.val) == {got})", words(s), words(p)));
    }
    let a = [4u32, 1, 9];
    let name = "Slice.Insts.CoreSliceSlicePattern.as_slice";
    guard(name, format!("returns ({name} (Slice.from {} (by scalar_tac))) (fun s => s.val == {})", words(&a), words(a.as_slice())));
    let name = "Array.Insts.CoreSliceSlicePattern.as_slice";
    guard(name, format!("returns ({name} (Array.from {} (by decide) : Array U32 3#usize)) (fun s => s.val == {})", words(&a), words(a.as_slice())));
    let name = "alloc.vec.Vec.into_boxed_slice";
    let b: Box<[u32]> = a.to_vec().into_boxed_slice();
    guard(name, format!("returns ({name} Unit (alloc.vec.Vec.from {} (by scalar_tac))) (fun s => s.val == {})", words(&a), words(&b)));
    let name = "core.marker.PhantomData.Insts.CoreCloneClone.clone";
    let _ = std::marker::PhantomData::<u32>.clone();
    guard(name, format!("returns ({name} (T := U32) ()) (fun p => p == ())"));
    for r in [Ok(3u32), Err(7u32), Err(0u32)] {
        let name = "core.result.Result.unwrap_or_else";
        let got = panicked(|| r.unwrap_or_else(|e| e.checked_add(1).expect("overflow")));
        let call = format!("{name} (callOnce fun (e : U32) => e + 1#u32) ({} : core.result.Result U32 U32) ()", res32(r));
        match got { Some(v) => guard(name, format!("returns ({call}) (· == {v}#u32)")), None => guard(name, format!("panics ({call})")) }
    }
    let mut sorted = [3u32, 9, 3, 1, 7];
    let src = sorted;
    sorted.sort_by(|x, y| y.cmp(x));
    let name = "alloc.slice.Slice.sort_by";
    guard(name, format!("returns ({name} descending (Slice.from {} (by scalar_tac)) ()) (fun s => s.val == {})", words(&src), words(&sorted)));
    let triples = [(1u32, 2u32, 3u32), (1, 2, 4), (1, 3, 0), (0, 9, 9), (1, 2, 3)];
    for x in triples {
        for y in triples {
            let lx = format!("({}#u32, {}#u32, {}#u32)", x.0, x.1, x.2);
            let ly = format!("({}#u32, {}#u32, {}#u32)", y.0, y.1, y.2);
            let ord = "core.cmp.OrdU32 core.cmp.OrdU32 core.cmp.OrdU32";
            let pord = "core.cmp.PartialOrdU32 core.cmp.PartialOrdU32 core.cmp.PartialOrdU32";
            let name = "TupleVUT.Insts.CoreCmpOrd.cmp";
            guard(name, format!("returns ({name} {ord} {lx} {ly}) (· == {})", ordering(x.cmp(&y))));
            let name = "TupleVUT.Insts.CoreCmpPartialOrdTupleVUT.partial_cmp";
            guard(name, format!("returns ({name} {pord} {lx} {ly}) (· == some {})", ordering(x.partial_cmp(&y).unwrap())));
            for (member, v) in [("lt", x < y), ("le", x <= y), ("gt", x > y), ("ge", x >= y)] {
                let name = format!("TupleVUT.Insts.CoreCmpPartialOrdTupleVUT.{member}");
                guard(&name, format!("returns ({name} {pord} {lx} {ly}) (· == {v})"));
            }
        }
    }
    let quads = [(1u32, 2u32, 3u32, 4u32), (1, 2, 3, 5), (1, 2, 4, 0), (1, 3, 0, 0), (0, 9, 9, 9), (1, 2, 3, 4)];
    for x in quads {
        for y in quads {
            let lx = format!("({}#u32, {}#u32, {}#u32, {}#u32)", x.0, x.1, x.2, x.3);
            let ly = format!("({}#u32, {}#u32, {}#u32, {}#u32)", y.0, y.1, y.2, y.3);
            let ord = "core.cmp.OrdU32 core.cmp.OrdU32 core.cmp.OrdU32 core.cmp.OrdU32";
            let pord = "core.cmp.PartialOrdU32 core.cmp.PartialOrdU32 core.cmp.PartialOrdU32 core.cmp.PartialOrdU32";
            let name = "TupleWVUT.Insts.CoreCmpOrd.cmp";
            guard(name, format!("returns ({name} {ord} {lx} {ly}) (· == {})", ordering(x.cmp(&y))));
            let name = "TupleWVUT.Insts.CoreCmpPartialOrdTupleWVUT.partial_cmp";
            guard(name, format!("returns ({name} {pord} {lx} {ly}) (· == some {})", ordering(x.partial_cmp(&y).unwrap())));
            for (member, v) in [("lt", x < y), ("le", x <= y), ("gt", x > y), ("ge", x >= y)] {
                let name = format!("TupleWVUT.Insts.CoreCmpPartialOrdTupleWVUT.{member}");
                guard(&name, format!("returns ({name} {pord} {lx} {ly}) (· == {v})"));
            }
        }
    }
    for x in [1u32, 2, 3] {
        for y in [1u32, 2, 3] {
            let (rx, ry) = (std::cmp::Reverse(x), std::cmp::Reverse(y));
            let (lx, ly) = (format!("({x}#u32 : core.cmp.Reverse U32)"), format!("({y}#u32 : core.cmp.Reverse U32)"));
            let name = "core.cmp.Reverse.Insts.CoreCmpOrd.cmp'";
            guard(name, format!("returns ({name} core.cmp.OrdU32 {lx} {ly}) (· == {})", ordering(rx.cmp(&ry))));
            let name = "core.cmp.Reverse.Insts.CoreCmpPartialOrdReverse.partial_cmp";
            guard(name, format!("returns ({name} core.cmp.PartialOrdU32 {lx} {ly}) (· == some {})", ordering(rx.partial_cmp(&ry).unwrap())));
            for (member, v) in [("lt", rx < ry), ("le", rx <= ry), ("gt", rx > ry), ("ge", rx >= ry)] {
                let name = format!("core.cmp.Reverse.Insts.CoreCmpPartialOrdReverse.{member}");
                guard(&name, format!("returns ({name} core.cmp.PartialOrdU32 {lx} {ly}) (· == {v})"));
            }
        }
    }
    for xs in [&[][..], &[3u32][..], &[1, 2, 3, 4, 5, 6][..]] {
        let v: SmallVec<[u32; 4]> = SmallVec::from_slice(xs);
        let name = "smallvec.SmallVec.as_slice";
        guard(name, format!("returns ({name} smallArray {}) (fun s => s.val == {})", sv32(xs), words(v.as_slice())));
        let name = "smallvec.SmallVec.into_vec";
        guard(name, format!("returns ({name} smallArray {}) (fun v => v.val == {})", sv32(xs), words(&v.clone().into_vec())));
    }
    let m: HashMap<u32, u32> = [(2u32, 4u32), (7, 14), (11, 22)].into_iter().collect();
    let keys = m.keys().copied().collect::<Vec<_>>();
    for j in 0..=keys.len() {
        let name = "std.collections.hash.map.Keys.Insts.CoreIterTraitsIteratorIteratorSharedAK.next";
        let mut it = m.keys().skip(j);
        let got = opt32(it.next().copied());
        let rest = it.copied().collect::<Vec<_>>();
        guard(name, format!("returns ({name} (⟨{}⟩ : std.collections.hash.map.Keys U32 U32)) (fun (got, it) => got == {got} && it.remaining == {})", words(&keys[j..]), words(&rest)));
    }
    let set: HashSet<u32> = [2u32, 7, 11].into_iter().collect();
    let members = set.iter().copied().collect::<Vec<_>>();
    for j in 0..=members.len() {
        let name = "std.collections.hash.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAK.next";
        let mut it = set.iter().skip(j);
        let got = opt32(it.next().copied());
        let rest = it.copied().collect::<Vec<_>>();
        guard(name, format!("returns ({name} (⟨{}⟩ : std.collections.hash.set.Iter U32)) (fun (got, it) => got == {got} && it.remaining == {})", words(&members[j..]), words(&rest)));
    }
    let mut cleared = set.clone();
    cleared.clear();
    let name = "std.collections.hash.set.HashSet.clear";
    guard(name, format!("returns ({name} (⟨⟨⟨[(2#u32, ()), (7#u32, ()), (11#u32, ())], by decide⟩, by scalar_tac⟩⟩ : std.collections.hash.set.HashSet U32 Unit Unit)) (fun s => s.map.contents.entries.length == {})", cleared.len()));
    for (v, w) in [(0u32, 5u32), (7, 7), (u32::MAX, 1)] {
        let m = std::sync::Mutex::new(v);
        let mut g = m.lock().unwrap();
        let read = *g;
        *g = w;
        let written = *g;
        drop(g);
        let guard_value = format!("(⟨0, {v}#u32⟩ : std.sync.poison.mutex.MutexGuard U32)");
        let name = "std.sync.poison.mutex.MutexGuard.Insts.CoreOpsDerefDeref.deref";
        guard(name, format!("returns ({name} {guard_value}) (· == {read}#u32)"));
        let name = "std.sync.poison.mutex.MutexGuard.Insts.CoreOpsDerefDerefMut.deref_mut";
        guard(name, format!("returns (do let (x, back) ← {name} {guard_value}; let y ← std.sync.poison.mutex.MutexGuard.Insts.CoreOpsDerefDeref.deref (back {w}#u32); ok (x, y)) (· == ({read}#u32, {written}#u32))"));
    }
    for t in ["", "a/b.base", "héllo.tmp"] {
        let p = std::path::Path::new(t);
        let name = "std.path.Path.as_os_str";
        guard(name, format!("returns ({name} ⟨{}⟩) (fun o => o.bytes == {})",
            bytes(p.as_os_str().as_encoded_bytes()), bytes(p.as_os_str().as_encoded_bytes())));
        let pb = std::path::PathBuf::from(std::ffi::OsString::from(t));
        let name = "std.path.PathBuf.Insts.CoreConvertFromOsString.from";
        guard(name, format!("returns ({name} ⟨{}⟩) (fun o => o.bytes == {})",
            bytes(t.as_bytes()), bytes(pb.as_os_str().as_encoded_bytes())));
        let p_ref: &std::path::Path = pb.as_ref();
        let name = "std.path.PathBuf.Insts.CoreConvertAsRefPath.as_ref";
        guard(name, format!("returns ({name} ⟨{}⟩) (fun o => o.bytes == {})",
            bytes(pb.as_os_str().as_encoded_bytes()), bytes(p_ref.as_os_str().as_encoded_bytes())));
    }
    {
        let f: fn(u32) = std::mem::drop;
        let out: () = std::ops::FnOnce::call_once(f, (7u32,));
        assert_eq!(out, ());
        let name = "core.mem.drop.Insts.CoreOpsFunctionFnOnceTupleTTuple.call_once";
        guard(name, format!("returns ({name} () 7#u32) (· == ())"));
    }
    {
        let err_val: Result<u32, u32> = Err(9u32);
        let got = err_val.unwrap_err();
        let name = "core.result.Result.unwrap_err";
        guard(name, format!("returns ({name} core.fmt.DebugU32 (.Err 9#u32)) (· == {got}#u32)"));
        assert!(std::panic::catch_unwind(|| { let ok_val: Result<u32, u32> = Ok(3u32); let _ = ok_val.unwrap_err(); }).is_err());
        guard(name, format!("panics ({name} (E := U32) core.fmt.DebugU32 (.Ok 3#u32))"));
    }
    for v in [0u32, 7, u32::MAX] {
        let pe = std::sync::PoisonError::new(v);
        let got = pe.into_inner();
        let name = "std.sync.poison.PoisonError.into_inner";
        guard(name, format!("returns ({name} ⟨{v}#u32⟩) (· == {got}#u32)"));
        let pe2 = std::sync::PoisonError::new(v);
        let got2 = std::ops::FnOnce::call_once(std::sync::PoisonError::into_inner, (pe2,));
        let name = "std.sync.poison.PoisonError.into_inner.Insts.CoreOpsFunctionFnOnceTuplePoisonErrorT.call_once";
        guard(name, format!("returns ({name} () ⟨{v}#u32⟩) (· == {got2}#u32)"));
    }
    for (src, buf_init) in [
        (&[][..], vec![]),
        (&[10u8, 20, 30][..], vec![0u8, 0]),
        (&[10u8, 20, 30][..], vec![0u8, 0, 0]),
        (&[10u8, 20][..], vec![9u8, 8, 7]),
        (&[][..], vec![5u8]),
    ] {
        let mut s: &[u8] = src;
        let mut buf = buf_init.clone();
        let res = std::io::Read::read_exact(&mut s, &mut buf);
        let name = "Shared0SliceU8.Insts.AllocIoReadRead.read_exact";
        let lhs = format!("{name} (Slice.from {} (by scalar_tac)) (Slice.from {} (by scalar_tac))", bytes(src), bytes(&buf_init));
        match res {
            Ok(()) => {
                println!("{name}\texample : {lhs} = ok (.Ok (), Slice.from {} (by scalar_tac), Slice.from {} (by scalar_tac)) := by simp [{name}]",
                    bytes(s), bytes(&buf));
            }
            Err(e) => {
                assert_eq!(e.kind(), std::io::ErrorKind::UnexpectedEof);
                println!("{name}\texample : {lhs} = ok (.Err alloc.io.read.readExactEof, Slice.from {} (by scalar_tac), Slice.from {} (by scalar_tac)) := by simp [{name}]",
                    bytes(s), bytes(&buf_init));
            }
        }
    }
}

fn linked_list() {
    use std::collections::LinkedList;
    let name = "alloc.collections.linked_list.LinkedListTGlobal.Insts.CoreDefaultDefault.default";
    let empty = LinkedList::<u32>::default();
    guard(name, format!("returns ({name} U32) (fun q => q.fromBack == {})", words(&empty.into_iter().collect::<Vec<_>>())));
    for xs in [&[][..], &[1u32][..], &[7, 7, 3][..]] {
        let q = xs.iter().copied().collect::<LinkedList<_>>();
        let reversed = |q: &LinkedList<u32>| words(&q.iter().copied().rev().collect::<Vec<_>>());
        let lq = format!("(⟨{}⟩ : alloc.collections.linked_list.LinkedList U32 alloc.alloc.Global)", reversed(&q));
        let name = "alloc.collections.linked_list.LinkedList.back";
        guard(name, format!("returns ({name} {lq}) (· == {})", opt32(q.back().copied())));
        let mut edited = q.clone();
        let mut last = edited.back_mut();
        let seen = opt32(last.as_deref().copied());
        if let Some(x) = last.as_deref_mut() {
            *x = 11;
        }
        let name = "alloc.collections.linked_list.LinkedList.back_mut";
        guard(name, format!("returns ({name} {lq}) (fun (x,back) => x == {seen} && (back (some 11#u32)).fromBack == {})", reversed(&edited)));
        let name = "alloc.collections.linked_list.LinkedList.push_back";
        let mut pushed = q.clone();
        pushed.push_back(4);
        guard(name, format!("returns ({name} {lq} 4#u32) (fun q => q.fromBack == {})", reversed(&pushed)));
        let name = "alloc.collections.linked_list.LinkedList.pop_back";
        let mut popped = q.clone();
        let got = popped.pop_back();
        guard(name, format!("returns ({name} {lq}) (fun (got,q) => got == {} && q.fromBack == {})", opt32(got), reversed(&popped)));
        let mut it = q.into_iter();
        let name = "alloc.collections.linked_list.LinkedList.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter";
        guard(name, format!("returns ({name} {lq}) (fun it => it.remaining == {})", words(&it.clone().collect::<Vec<_>>())));
        let name = "alloc.collections.linked_list.IntoIter.Insts.CoreIterTraitsIteratorIterator.next";
        let lit = format!("(⟨{}⟩ : alloc.collections.linked_list.IntoIter U32 alloc.alloc.Global)", words(xs));
        let next = it.next();
        guard(name, format!("returns ({name} {lit}) (fun (x,it) => x == {} && it.remaining == {})", opt32(next), words(&it.collect::<Vec<_>>())));
    }
}
