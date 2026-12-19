use std::cmp::Reverse;
use std::hint::black_box;
use std::io::{self, Seek, SeekFrom};
use std::panic::catch_unwind;

const BYTES: &str = "num_bigint.biguint.BigUint.to_bytes_le";
const UTF8: &str = "alloc.string.String.as_bytes";
const SHIFT: &str = "Shared0U128.Insts.CoreOpsBitShrI32U128.shr";
const DIV: &str = "core.num.Usize.div_ceil";
const LE: &str = "Pair.Insts.CoreCmpPartialOrdPair.le";
const REVERSE_LE: &str = "core.cmp.Reverse.Insts.CoreCmpPartialOrdReverse.le";
const MAP_OR_ELSE: &str = "core.option.Option.map_or_else";
const VEC: &str = "alloc.vec.Vec.new.Insts.CoreOpsFunctionFnOnceTupleVec.call_once";
const POSITION: &str = "core.io.seek.Seek.stream_position.default";

fn compare(target: &str, expression: String) {
    println!("writer\t{target}\t#guard {expression}");
}

struct PositionProbe(u32);

impl Seek for PositionProbe {
    fn seek(&mut self, from: SeekFrom) -> io::Result<u64> {
        assert_eq!(from, SeekFrom::Current(0));
        self.0 += 1;
        if self.0 == 1 { Ok(23) } else { Err(io::ErrorKind::UnexpectedEof.into()) }
    }
}

pub fn observations() {
    for value in [0, 1, 255, 256, 0x0102_0300, u128::MAX] {
        let bytes = num_bigint::BigUint::from(value).to_bytes_le();
        compare(BYTES, format!("match ({BYTES} ⟨{value}⟩).match with | .ok b => b.val.map (·.val) == {bytes:?} | _ => false"));
    }
    for text in ["", "Aéλ"] {
        let string = String::from(text);
        compare(UTF8, format!("match ({UTF8} {text:?}).match with | .ok b => b.val.map (·.val) == {:?} | _ => false", string.as_bytes()));
    }
    let value = 0xfe01_2345_6789_abcd_edcb_a987_6543_210fu128;
    for amount in [0, 32, 64, 96, 127, 128, 161, -1i32, -128] {
        let answer = &value >> black_box(amount);
        let rhs = if amount < 0 { format!("(IScalar.mk (BitVec.ofInt 32 ({amount})))") } else { format!("{amount}#i32") };
        compare(SHIFT, format!("match ({SHIFT} {value}#u128 {rhs}).match with | .ok n => n.val == {answer} | _ => false"));
    }
    for (a, b) in [(0usize, 1usize), (9, 3), (10, 3), (usize::MAX, 1), (usize::MAX, 2), (7, 0)] {
        let output = catch_unwind(|| a.div_ceil(black_box(b)));
        let arm = match output {
            Ok(n) => format!("| .ok v => v.val == {n}"),
            Err(_) => "| .vis (.fail .divisionByZero) _ => true".to_owned(),
        };
        compare(DIV, format!("match ({DIV} (UScalar.mk (BitVec.ofNat _ {a})) {b}#usize).match with {arm} | _ => false"));
    }
    for ((a, b), (c, d)) in [((1u64, 2u32), (1u64, 1u32)), ((1, 1), (1, 2)), ((3, 5), (3, 5)),
                              ((1, 0), (2, u32::MAX)), ((2, u32::MAX), (1, 0))] {
        let answer = (a, Reverse(b)) <= (c, Reverse(d));
        println!("writer\t{LE}\texample : {LE} core.cmp.PartialOrdU64 (core.cmp.Reverse.Insts.CoreCmpPartialOrdReverse core.cmp.PartialOrdU32) ({a}#u64, {b}#u32) ({c}#u64, {d}#u32) = ok {answer} := by writer_pair_le");
    }
    for (a, b) in [(0u32, 1u32), (1, 0), (1, 1)] {
        let answer = Reverse(a) <= Reverse(b);
        println!("writer\t{REVERSE_LE}\texample : {REVERSE_LE} core.cmp.PartialOrdU32 {a}#u32 {b}#u32 = ok {answer} := by rfl");
    }
    for value in [None, Some(41u32)] {
        let result = black_box(value).map_or_else(|| 7, |n| n + 1);
        let option = value.map_or("none".to_owned(), |n| format!("(some {n})"));
        compare(MAP_OR_ELSE, format!("match ({MAP_OR_ELSE} writerDefault writerSuccessor {option} () ()).match with | .ok n => n == {result} | _ => false"));
    }
    let empty = black_box(None).unwrap_or_else(Vec::<u32>::new);
    compare(VEC, format!("match ({VEC} U32 () ()).match with | .ok v => v.val.length == {} | _ => false", empty.len()));
    let mut sink = PositionProbe(0);
    let pos = sink.stream_position().unwrap();
    println!("writer\t{POSITION}\texample : {POSITION} writerSeekProbe 0 = ok (.Ok {pos}#u64, {}) := by rfl", sink.0);
    let error = sink.stream_position().unwrap_err();
    assert_eq!(error.kind(), io::ErrorKind::UnexpectedEof);
    println!("writer\t{POSITION}\texample : {POSITION} writerSeekProbe 1 = ok (.Err alloc.io.read.readExactEof, {}) := by rfl", sink.0);
}
