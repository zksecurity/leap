#![feature(variant_count)]
#![allow(dead_code)]
include!("modules.rs");
mod library;
mod decoder;
mod writer;

use std::fmt::Debug;
use std::panic::{catch_unwind, RefUnwindSafe};

fn probe<A, B>(src: &str, dst: &str, input: &[A])
where
    A: bytemuck::NoUninit + RefUnwindSafe + Debug,
    B: bytemuck::AnyBitPattern + Debug,
{
    assert_eq!(input.as_ptr() as usize % align_of::<B>(), 0);
    let output = catch_unwind(|| bytemuck::cast_slice::<A, B>(input));
    match output {
        Ok(words) => println!("{src}\t{dst}\t{input:?}\t{words:?}"),
        Err(_) => {
            assert_eq!(bytemuck::try_cast_slice::<A, B>(input).unwrap_err(),
                       bytemuck::PodCastError::OutputSliceWouldHaveSlop);
            println!("{src}\t{dst}\t{input:?}\tnull")
        }
    }
}


fn check_host_constructors() {
    use std::sync::atomic::{AtomicU64, Ordering};
    let mut tok = limits::CancelToken::never();
    assert!(!tok.poll());
    assert!(!tok.clone().poll());
    println!("host-row\tlimits.NEVER");
    println!("host-row\tlimits.CancelToken.never");

    let lim = limits::Limits::declaring();
    assert_eq!(lim.max_rec_depth(), 0);
    let mut budget = limits::Budget::from(lim);
    assert!(budget.beat().is_ok());
    println!("host-row\tlimits.DECLARING");
    println!("host-row\tlimits.Limits.declaring");

    let a = AtomicU64::new(0);
    assert_eq!(a.load(Ordering::Relaxed), 0);
    let a2 = AtomicU64::new(42);
    assert_eq!(a2.load(Ordering::Relaxed), 42);
    println!("host-row\tcore.sync.atomic.AtomicU64Align8U64.new");

    let tmp = std::env::temp_dir().join(format!("leap-host-row-probe-{}.tmp", std::process::id()));
    let _ = std::fs::remove_file(&tmp);
    let f = std::fs::OpenOptions::new().write(true).create_new(true).open(&tmp).expect("create_new fresh");
    drop(f);
    let err = std::fs::OpenOptions::new().write(true).create_new(true).open(&tmp).unwrap_err();
    assert_eq!(err.kind(), std::io::ErrorKind::AlreadyExists);
    let _ = std::fs::remove_file(&tmp);
    println!("host-row\tstd.fs.OpenOptions.new");
    println!("host-row\tstd.fs.OpenOptions.write");
    println!("host-row\tstd.fs.OpenOptions.create_new");

    let name = std::thread::Builder::new()
        .name("leap-probe".to_string())
        .stack_size(1 << 20)
        .spawn(|| std::thread::current().name().unwrap().to_string())
        .expect("spawn")
        .join()
        .expect("join");
    assert_eq!(name, "leap-probe");
    println!("host-row\tstd.thread.builder.Builder.new");
    println!("host-row\tstd.thread.builder.Builder.name");
    println!("host-row\tstd.thread.builder.Builder.stack_size");
}

fn main() {
    assert!(!cfg!(debug_assertions));
    assert_eq!(std::hint::black_box(usize::MAX) + std::hint::black_box(1), 0);
    assert!(cfg!(target_endian = "little") && usize::BITS == 64);
    // The loader replays stored values, which no rule of either preset changes.
    limits::configure(limits::Rules::LEAN_4_37).unwrap();
    println!("KERNEL_BASE_ABI\t{}", env!("KERNEL_BASE_ABI"));
    flat::check_rejection_values();
    flat::check_stable_backing();
    parse::artifact::check_section_hash();
    snapshot::compare_refusals();
    check_host_constructors();
    library::compare();
    decoder::compare();
    writer::observations();
    storage::packed::compare_dense_ranges();
    let words = [0x8070_6050_4030_2010u64, 0xff00_3000_2200_0011];
    let bytes = bytemuck::cast_slice::<u64, u8>(&words);
    probe::<u32, u8>("U32", "U8", &[0x8765_4321, 0xff00_1100]);
    probe::<u64, u8>("U64", "U8", &words);
    probe::<u8, u32>("U8", "U32", bytes);
    probe::<u8, u64>("U8", "U64", bytes);
    probe::<u8, u32>("U8", "U32", &bytes[..7]);
    probe::<u8, u64>("U8", "U64", &bytes[..15]);
}
