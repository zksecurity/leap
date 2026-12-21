#![feature(try_reserve_kind)]
#![allow(dead_code, unused_imports)]
include!("../src/modules.rs");
#[path = "../src/prefetch.rs"]
mod prefetch;
use std::collections::TryReserveErrorKind;
use std::mem::{align_of, size_of};
use std::sync::Arc;
fn main() {
    // The shipped kernel's arithmetic: debug assertions and overflow checks off.
    assert!(!cfg!(debug_assertions));
    assert_eq!(std::hint::black_box(usize::MAX) + std::hint::black_box(1), 0);
    fn layout<T>(label: &str) {
        println!("{label} size={} align={}", size_of::<T>(), align_of::<T>());
    }
    layout::<(env::NameKey, u32)>("name_intern");
    layout::<(Arc<str>, u32)>("name_map");
    layout::<(u32, Arc<env::Decl>)>("decls");
    let mut ev = env::Environment::new();
    println!(
        "fresh counts {} {} {}",
        ev.name_intern.len(),
        ev.name_map().len(),
        ev.decls().len()
    );
    ev.reserve_for_export(0, true);
    println!(
        "reserve(0 nodes) actual return counts {} {} {}",
        ev.name_intern.len(),
        ev.name_map().len(),
        ev.decls().len()
    );
    fn site<K: std::hash::Hash + Eq, V>(
        label: &str,
        map: &mut rustc_hash::FxHashMap<K, V>,
        additional: usize,
    ) {
        let before = map.len();
        let reply = match map.try_reserve(additional) {
            Ok(()) => "Ok",
            Err(e) => match e.kind() {
                TryReserveErrorKind::CapacityOverflow => "CapacityOverflow",
                TryReserveErrorKind::AllocError { .. } => "AllocError",
            },
        };
        println!(
            "site\t{label}\t{before}\t{additional}\t{}\t{reply}",
            size_of::<(K, V)>()
        );
        assert_eq!(map.len(), before);
    }
    let mut fresh = env::Environment::new();
    let nodes = usize::try_from(u64::MAX / 54).unwrap();
    site(
        "name_intern",
        fresh.name_intern.local_for_capacity_probe(),
        nodes / 24,
    );
    site(
        "name_map",
        fresh.name_map_mut().local_for_capacity_probe(),
        nodes / 24,
    );
    site(
        "decls",
        fresh.decls_mut().local_for_capacity_probe(),
        nodes / 128,
    );
    let inp = parse::Input::new(std::num::NonZeroUsize::MIN);
    let text = &b"{\"meta\":{\"format\":{\"version\":\"3.2.0\"}}}\n"[..];
    let output = std::thread::scope(|scope| {
        let (source, producer) = prefetch::channel();
        let reader = scope.spawn(move || producer.run(text));
        let result = inp.read_and_check(source, Some(text.len() as u64));
        reader.join().unwrap();
        result
    });
    assert!(output.0.is_ok());
    println!(
        "reader result {:?} count {}",
        output.0.map_err(|e| e.to_string()),
        output.1
    );
    assert!(matches!(
        String::new()
            .try_reserve_exact(usize::MAX)
            .unwrap_err()
            .kind(),
        TryReserveErrorKind::CapacityOverflow
    ));
    assert!(std::panic::catch_unwind(|| String::with_capacity(usize::MAX)).is_err());
    let mut v = vec![5u32];
    assert!(matches!(
        v.try_reserve(usize::MAX).unwrap_err().kind(),
        TryReserveErrorKind::CapacityOverflow
    ));
    assert!(
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| v.reserve(usize::MAX))).is_err()
    );
    let mut sv = smallvec::SmallVec::<[u32; 4]>::new();
    assert!(matches!(
        sv.try_reserve_exact(usize::MAX),
        Err(smallvec::CollectionAllocErr::CapacityOverflow)
    ));
    assert!(
        std::panic::catch_unwind(|| smallvec::SmallVec::<[u32; 4]>::with_capacity(usize::MAX))
            .is_err()
    );
    for additional in [0, 8, usize::MAX, 1usize << 59] {
        let mut map = std::collections::HashMap::<u32, u32, rustc_hash::FxBuildHasher>::default();
        let reply = match map.try_reserve(additional) {
            Ok(()) => {
                let mut empty =
                    std::collections::HashMap::<u32, u32, rustc_hash::FxBuildHasher>::default();
                empty.reserve(additional);
                assert!(empty.is_empty());
                "Ok"
            }
            Err(e) => match e.kind() {
                TryReserveErrorKind::CapacityOverflow => "CapacityOverflow",
                TryReserveErrorKind::AllocError { .. } => "AllocError",
            },
        };
        println!("class\t{additional}\t{reply}");
    }
    println!(
        "Vec.reserve / SmallVec.with_capacity / String.with_capacity: classified CapacityOverflow; infallible calls unwound"
    );
}
