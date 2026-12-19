pub(crate) fn check_rejection_values() {
    use Rejection::*;
    let variants = [
        Eof, Format, HashOrAbi, Identity, DeclarationCount, Size, SectionSize, Directory,
        SectionOffset, SectionBounds, SectionCount, Counts, HintIndex, TableCapacity,
    ];
    assert_eq!(variants.len(), std::mem::variant_count::<Rejection>());
    for variant in variants {
        let error = variant.into_io();
        let kind = error.kind();
        if variant == Eof {
            let short_read = (&[][..]).read_exact(&mut [0]).unwrap_err();
            assert_eq!(kind, io::ErrorKind::UnexpectedEof);
            assert_eq!(error.to_string(), short_read.to_string());
        } else {
            assert_eq!(kind, io::ErrorKind::InvalidData);
        }
        println!("rejection\t{variant:?}\t{kind:?}\t{error}");
    }
}

pub(crate) fn loaded_probe_section(backing: Backing, range: std::ops::Range<usize>) -> Data {
    Data::Loaded(Mapped::new(backing), range)
}

pub(crate) fn check_stable_backing() {
    let source = vec![3u8, 0, 0xff, 9];
    let shared: Backing = Arc::new(source.clone());
    let backing = Mapped::new(shared.clone());
    assert_eq!(backing.read().as_ptr(), (*shared).as_ref().as_ptr());
    let (observed, _) = observe(&backing);
    let cloned = backing.clone();
    assert_eq!(backing.read().as_ptr(), cloned.read().as_ptr());
    assert_eq!(observed, source.as_slice());
    for carrier in [&backing, &cloned] {
        assert_eq!(mapped_bytes(carrier), observed);
        assert_eq!(observe(carrier).0, source.as_slice());
    }
}
