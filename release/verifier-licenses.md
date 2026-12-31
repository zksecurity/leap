# Licenses of the claim verifier's crates

These 227 Rust crates are the normal dependencies of `leap-claim-verifier`, direct or not, that Cargo takes on x86-64 or aarch64. All that is linked into it is among them, and so are procedural macros and crates that nothing uses. A release has their texts in `third-party/crates/`, which [`licenses.py`](licenses.py) collects. `verifier-licenses.py` writes this file, to be written again when `leap/claim-verifier/Cargo.lock` changes.

A text is from the crate's package, from the root of the repository that has the crate, or from [`crate-licenses/`](crate-licenses) when the package leaves it out.

## Open cases

A release is not built while one of these 10 is open. [`crate-licenses/`](crate-licenses) says what their repositories have.

- struct-reflection 0.1.0 has no license text.
- struct-reflection-derive 0.1.0 has no license text.
- tracing-forest 0.1.6 has no license text.
- vlean-cert 0.0.0 names no license.
- vlean-circuit 0.0.0 names no license.
- vlean-export 0.0.0 names no license.
- vlean-hash 0.0.0 names no license.
- vlean-join 0.0.0 names no license.
- vlean-link 0.0.0 names no license.
- vlean-verify 0.0.0 names no license.

## All crates

| Crate | Version | License | Text | Source |
|---|---|---|---|---|
| abi_stable | 0.11.3 | MIT/Apache-2.0 | [`abi_stable_crates-9966b8f0084fc768e3fb557bf81affea0b5868d8`](crate-licenses/abi_stable_crates-9966b8f0084fc768e3fb557bf81affea0b5868d8) | https://crates.io/crates/abi_stable/0.11.3 |
| abi_stable_derive | 0.11.3 | MIT/Apache-2.0 | [`abi_stable_crates-9966b8f0084fc768e3fb557bf81affea0b5868d8`](crate-licenses/abi_stable_crates-9966b8f0084fc768e3fb557bf81affea0b5868d8) | https://crates.io/crates/abi_stable_derive/0.11.3 |
| abi_stable_shared | 0.11.0 | MIT/Apache-2.0 | [`abi_stable_crates-5661b01d8706dcdd7d8b83b94ac48e277d9ae286`](crate-licenses/abi_stable_crates-5661b01d8706dcdd7d8b83b94ac48e277d9ae286) | https://crates.io/crates/abi_stable_shared/0.11.0 |
| addr2line | 0.27.1 | Apache-2.0 OR MIT | package | https://crates.io/crates/addr2line/0.27.1 |
| adler2 | 2.0.1 | 0BSD OR MIT OR Apache-2.0 | package | https://crates.io/crates/adler2/2.0.1 |
| ahash | 0.8.17 | MIT OR Apache-2.0 | package | https://crates.io/crates/ahash/0.8.17 |
| aho-corasick | 1.1.5 | Unlicense OR MIT | package | https://crates.io/crates/aho-corasick/1.1.5 |
| ansi_term | 0.12.1 | MIT | package | https://crates.io/crates/ansi_term/0.12.1 |
| ark-ff | 0.4.2 | MIT/Apache-2.0 | package | https://crates.io/crates/ark-ff/0.4.2 |
| ark-ff-asm | 0.4.2 | MIT/Apache-2.0 | package | https://crates.io/crates/ark-ff-asm/0.4.2 |
| ark-ff-macros | 0.4.2 | MIT/Apache-2.0 | package | https://crates.io/crates/ark-ff-macros/0.4.2 |
| ark-serialize | 0.4.2 | MIT/Apache-2.0 | package | https://crates.io/crates/ark-serialize/0.4.2 |
| ark-std | 0.4.0 | MIT/Apache-2.0 | package | https://crates.io/crates/ark-std/0.4.0 |
| arrayvec | 0.7.9 | MIT OR Apache-2.0 | package | https://crates.io/crates/arrayvec/0.7.9 |
| as_derive_utils | 0.11.0 | MIT/Apache-2.0 | [`abi_stable_crates-5661b01d8706dcdd7d8b83b94ac48e277d9ae286`](crate-licenses/abi_stable_crates-5661b01d8706dcdd7d8b83b94ac48e277d9ae286) | https://crates.io/crates/as_derive_utils/0.11.0 |
| backtrace | 0.3.77 | MIT OR Apache-2.0 | package | https://crates.io/crates/backtrace/0.3.77 |
| base64 | 0.22.1 | MIT OR Apache-2.0 | package | https://crates.io/crates/base64/0.22.1 |
| bincode | 1.3.3 | MIT | package | https://crates.io/crates/bincode/1.3.3 |
| bitcode | 0.6.9 | MIT OR Apache-2.0 | package | https://crates.io/crates/bitcode/0.6.9 |
| bitflags | 2.13.3 | MIT OR Apache-2.0 | package | https://crates.io/crates/bitflags/2.13.3 |
| bitvec | 1.1.1 | MIT | package | https://crates.io/crates/bitvec/1.1.1 |
| blake2 | 0.10.6 | MIT OR Apache-2.0 | package | https://crates.io/crates/blake2/0.10.6 |
| blake2b_simd | 1.0.5 | MIT | [`blake2_simd-47714dc3c424e82213d7f2eb4a833e3843017be5`](crate-licenses/blake2_simd-47714dc3c424e82213d7f2eb4a833e3843017be5) | https://crates.io/crates/blake2b_simd/1.0.5 |
| block-buffer | 0.10.4 | MIT OR Apache-2.0 | package | https://crates.io/crates/block-buffer/0.10.4 |
| bls12_381 | 0.7.1 | MIT/Apache-2.0 | package | https://crates.io/crates/bls12_381/0.7.1 |
| bytemuck | 1.25.2 | Zlib OR Apache-2.0 OR MIT | package | https://crates.io/crates/bytemuck/1.25.2 |
| byteorder | 1.5.1 | Unlicense OR MIT | package | https://crates.io/crates/byteorder/1.5.1 |
| bytesize | 2.9.0 | Apache-2.0 | package | https://crates.io/crates/bytesize/2.9.0 |
| cfg-if | 1.0.5 | MIT OR Apache-2.0 | package | https://crates.io/crates/cfg-if/1.0.5 |
| cobs | 0.3.0 | MIT OR Apache-2.0 | package | https://crates.io/crates/cobs/0.3.0 |
| const_panic | 0.2.17 | Zlib | package | https://crates.io/crates/const_panic/0.2.17 |
| constant_time_eq | 0.4.2 | CC0-1.0 OR MIT-0 OR Apache-2.0 | package | https://crates.io/crates/constant_time_eq/0.4.2 |
| core_extensions | 1.5.4 | MIT/Apache-2.0 | [`core_extensions-8ce89b2932c35cc21c406b2093798aeeeafaa99f`](crate-licenses/core_extensions-8ce89b2932c35cc21c406b2093798aeeeafaa99f) | https://crates.io/crates/core_extensions/1.5.4 |
| core_extensions_proc_macros | 1.5.4 | MIT/Apache-2.0 | [`core_extensions-8ce89b2932c35cc21c406b2093798aeeeafaa99f`](crate-licenses/core_extensions-8ce89b2932c35cc21c406b2093798aeeeafaa99f) | https://crates.io/crates/core_extensions_proc_macros/1.5.4 |
| cpufeatures | 0.2.17 | MIT OR Apache-2.0 | package | https://crates.io/crates/cpufeatures/0.2.17 |
| crossbeam-channel | 0.5.17 | MIT OR Apache-2.0 | package | https://crates.io/crates/crossbeam-channel/0.5.17 |
| crossbeam-deque | 0.8.8 | MIT OR Apache-2.0 | package | https://crates.io/crates/crossbeam-deque/0.8.8 |
| crossbeam-epoch | 0.9.21 | MIT OR Apache-2.0 | package | https://crates.io/crates/crossbeam-epoch/0.9.21 |
| crossbeam-utils | 0.8.23 | MIT OR Apache-2.0 | package | https://crates.io/crates/crossbeam-utils/0.8.23 |
| crypto-common | 0.1.7 | MIT OR Apache-2.0 | package | https://crates.io/crates/crypto-common/0.1.7 |
| dashmap | 6.2.1 | MIT | package | https://crates.io/crates/dashmap/6.2.1 |
| derivative | 2.2.0 | MIT/Apache-2.0 | package | https://crates.io/crates/derivative/2.2.0 |
| derive-new | 0.6.0 | MIT | package | https://crates.io/crates/derive-new/0.6.0 |
| derive-new | 0.7.0 | MIT | package | https://crates.io/crates/derive-new/0.7.0 |
| derive_more | 1.0.0 | MIT | package | https://crates.io/crates/derive_more/1.0.0 |
| derive_more-impl | 1.0.0 | MIT | package | https://crates.io/crates/derive_more-impl/1.0.0 |
| digest | 0.10.7 | MIT OR Apache-2.0 | package | https://crates.io/crates/digest/0.10.7 |
| either | 1.19.0 | MIT OR Apache-2.0 | package | https://crates.io/crates/either/1.19.0 |
| embedded-io | 0.4.0 | MIT OR Apache-2.0 | package | https://crates.io/crates/embedded-io/0.4.0 |
| embedded-io | 0.6.1 | MIT OR Apache-2.0 | package | https://crates.io/crates/embedded-io/0.6.1 |
| endian-type | 0.1.2 | MIT | package | https://crates.io/crates/endian-type/0.1.2 |
| enumflags2 | 0.7.12 | MIT OR Apache-2.0 | package | https://crates.io/crates/enumflags2/0.7.12 |
| enumflags2_derive | 0.7.12 | MIT OR Apache-2.0 | package | https://crates.io/crates/enumflags2_derive/0.7.12 |
| equivalent | 1.0.3 | Apache-2.0 OR MIT | package | https://crates.io/crates/equivalent/1.0.3 |
| eyre | 0.6.14 | MIT OR Apache-2.0 | package | https://crates.io/crates/eyre/0.6.14 |
| ff | 0.12.1 | MIT/Apache-2.0 | package | https://crates.io/crates/ff/0.12.1 |
| ff | 0.13.1 | MIT/Apache-2.0 | package | https://crates.io/crates/ff/0.13.1 |
| funty | 2.0.0 | MIT | package | https://crates.io/crates/funty/2.0.0 |
| generational-arena | 0.2.9 | MPL-2.0 | package | https://crates.io/crates/generational-arena/0.2.9 |
| generic-array | 0.14.7 | MIT | package | https://crates.io/crates/generic-array/0.14.7 |
| getrandom | 0.2.17 | MIT OR Apache-2.0 | package | https://crates.io/crates/getrandom/0.2.17 |
| getrandom | 0.3.4 | MIT OR Apache-2.0 | package | https://crates.io/crates/getrandom/0.3.4 |
| getset | 0.1.8 | MIT | package | https://crates.io/crates/getset/0.1.8 |
| gimli | 0.34.1 | MIT OR Apache-2.0 | package | https://crates.io/crates/gimli/0.34.1 |
| group | 0.12.1 | MIT/Apache-2.0 | package | https://crates.io/crates/group/0.12.1 |
| group | 0.13.0 | MIT/Apache-2.0 | package | https://crates.io/crates/group/0.13.0 |
| halo2 | 0.1.0-beta.2 | MIT OR Apache-2.0 | repository | https://github.com/zcash/halo2/tree/bf459804f66b322317f0cddb2d727a26378765df |
| halo2_proofs | 0.1.0 | MIT OR Apache-2.0 | repository | https://github.com/zcash/halo2/tree/bf459804f66b322317f0cddb2d727a26378765df |
| hashbrown | 0.14.5 | MIT OR Apache-2.0 | package | https://crates.io/crates/hashbrown/0.14.5 |
| hashbrown | 0.17.2 | MIT OR Apache-2.0 | package | https://crates.io/crates/hashbrown/0.17.2 |
| heck | 0.5.0 | MIT OR Apache-2.0 | package | https://crates.io/crates/heck/0.5.0 |
| hex | 0.4.3 | MIT OR Apache-2.0 | package | https://crates.io/crates/hex/0.4.3 |
| hex-literal | 1.1.0 | MIT OR Apache-2.0 | package | https://crates.io/crates/hex-literal/1.1.0 |
| indenter | 0.3.4 | MIT OR Apache-2.0 | package | https://crates.io/crates/indenter/0.3.4 |
| indexmap | 2.15.0 | Apache-2.0 OR MIT | package | https://crates.io/crates/indexmap/2.15.0 |
| itertools | 0.10.5 | MIT/Apache-2.0 | package | https://crates.io/crates/itertools/0.10.5 |
| itertools | 0.14.0 | MIT OR Apache-2.0 | package | https://crates.io/crates/itertools/0.14.0 |
| itoa | 1.0.19 | MIT OR Apache-2.0 | package | https://crates.io/crates/itoa/1.0.19 |
| jubjub | 0.9.0 | MIT/Apache-2.0 | package | https://crates.io/crates/jubjub/0.9.0 |
| keccak | 0.1.6 | Apache-2.0 OR MIT | package | https://crates.io/crates/keccak/0.1.6 |
| landlock | 0.4.8 | MIT OR Apache-2.0 | package | https://crates.io/crates/landlock/0.4.8 |
| lazy_static | 1.5.1 | MIT OR Apache-2.0 | package | https://crates.io/crates/lazy_static/1.5.1 |
| libc | 0.2.192 | MIT OR Apache-2.0 | package | https://crates.io/crates/libc/0.2.192 |
| libloading | 0.7.4 | ISC | package | https://crates.io/crates/libloading/0.7.4 |
| lock_api | 0.4.14 | MIT OR Apache-2.0 | package | https://crates.io/crates/lock_api/0.4.14 |
| lockfree-object-pool | 0.1.7 | BSL-1.0 | package | https://crates.io/crates/lockfree-object-pool/0.1.7 |
| log | 0.4.35 | MIT OR Apache-2.0 | package | https://crates.io/crates/log/0.4.35 |
| matchers | 0.2.0 | MIT | package | https://crates.io/crates/matchers/0.2.0 |
| memchr | 2.8.4 | Unlicense OR MIT | package | https://crates.io/crates/memchr/2.8.4 |
| memmap2 | 0.9.12 | MIT OR Apache-2.0 | package | https://crates.io/crates/memmap2/0.9.12 |
| memuse | 0.2.2 | MIT/Apache-2.0 | package | https://crates.io/crates/memuse/0.2.2 |
| metrics | 0.23.1 | MIT | package | https://crates.io/crates/metrics/0.23.1 |
| metrics-tracing-context | 0.16.0 | MIT | package | https://crates.io/crates/metrics-tracing-context/0.16.0 |
| metrics-util | 0.17.0 | MIT | package | https://crates.io/crates/metrics-util/0.17.0 |
| miniz_oxide | 0.9.1 | MIT OR Zlib OR Apache-2.0 | package | https://crates.io/crates/miniz_oxide/0.9.1 |
| nibble_vec | 0.1.0 | MIT | package | https://crates.io/crates/nibble_vec/0.1.0 |
| nix | 0.29.0 | MIT | package | https://crates.io/crates/nix/0.29.0 |
| nu-ansi-term | 0.50.3 | MIT | package | https://crates.io/crates/nu-ansi-term/0.50.3 |
| num-bigint | 0.4.8 | MIT OR Apache-2.0 | package | https://crates.io/crates/num-bigint/0.4.8 |
| num-integer | 0.1.47 | MIT OR Apache-2.0 | package | https://crates.io/crates/num-integer/0.1.47 |
| num-traits | 0.2.19 | MIT OR Apache-2.0 | package | https://crates.io/crates/num-traits/0.2.19 |
| num_cpus | 1.17.0 | MIT OR Apache-2.0 | package | https://crates.io/crates/num_cpus/1.17.0 |
| object | 0.40.0 | Apache-2.0 OR MIT | package | https://crates.io/crates/object/0.40.0 |
| once_cell | 1.21.4 | MIT OR Apache-2.0 | package | https://crates.io/crates/once_cell/1.21.4 |
| openvm-circuit | 2.1.0 | MIT OR Apache-2.0 | repository | https://github.com/openvm-org/openvm/tree/df4e8c5cce33b31e103be78856a6cc66ed08e410 |
| openvm-circuit-derive | 2.1.0 | MIT OR Apache-2.0 | repository | https://github.com/openvm-org/openvm/tree/df4e8c5cce33b31e103be78856a6cc66ed08e410 |
| openvm-circuit-primitives | 2.1.0 | MIT OR Apache-2.0 | repository | https://github.com/openvm-org/openvm/tree/df4e8c5cce33b31e103be78856a6cc66ed08e410 |
| openvm-circuit-primitives-derive | 2.1.0 | MIT OR Apache-2.0 | repository | https://github.com/openvm-org/openvm/tree/df4e8c5cce33b31e103be78856a6cc66ed08e410 |
| openvm-codec-derive | 2.1.0 | MIT OR Apache-2.0 | repository | https://github.com/openvm-org/stark-backend/tree/a6b4761ad9a098f3a166740d22ad60b96400cd65 |
| openvm-continuations | 2.1.0 | MIT OR Apache-2.0 | repository | https://github.com/openvm-org/openvm/tree/df4e8c5cce33b31e103be78856a6cc66ed08e410 |
| openvm-cpu-backend | 2.1.0 | MIT OR Apache-2.0 | package | https://github.com/zksecurity/vlean/tree/97551a0868fd79f1857ad223a0b2801717907556 |
| openvm-instructions | 2.1.0 | MIT OR Apache-2.0 | repository | https://github.com/openvm-org/openvm/tree/df4e8c5cce33b31e103be78856a6cc66ed08e410 |
| openvm-instructions-derive | 2.1.0 | MIT OR Apache-2.0 | repository | https://github.com/openvm-org/openvm/tree/df4e8c5cce33b31e103be78856a6cc66ed08e410 |
| openvm-poseidon2-air | 2.1.0 | MIT OR Apache-2.0 | repository | https://github.com/openvm-org/openvm/tree/df4e8c5cce33b31e103be78856a6cc66ed08e410 |
| openvm-recursion-circuit | 2.1.0 | MIT OR Apache-2.0 | repository | https://github.com/openvm-org/openvm/tree/df4e8c5cce33b31e103be78856a6cc66ed08e410 |
| openvm-recursion-circuit-derive | 2.1.0 | MIT OR Apache-2.0 | repository | https://github.com/openvm-org/openvm/tree/df4e8c5cce33b31e103be78856a6cc66ed08e410 |
| openvm-stark-backend | 2.1.0 | MIT OR Apache-2.0 | repository | https://github.com/openvm-org/stark-backend/tree/a6b4761ad9a098f3a166740d22ad60b96400cd65 |
| openvm-stark-sdk | 2.1.0 | MIT OR Apache-2.0 | repository | https://github.com/openvm-org/stark-backend/tree/a6b4761ad9a098f3a166740d22ad60b96400cd65 |
| openvm-verify-stark-host | 2.1.0 | MIT OR Apache-2.0 | repository | https://github.com/openvm-org/openvm/tree/df4e8c5cce33b31e103be78856a6cc66ed08e410 |
| ordered-float | 4.6.0 | MIT | package | https://crates.io/crates/ordered-float/4.6.0 |
| p3-air | 0.4.3 | MIT OR Apache-2.0 | [`Plonky3-36829360ee8a04ab0a76f84f60710fc5bd66567c`](crate-licenses/Plonky3-36829360ee8a04ab0a76f84f60710fc5bd66567c) | https://crates.io/crates/p3-air/0.4.3 |
| p3-baby-bear | 0.4.3 | MIT OR Apache-2.0 | [`Plonky3-36829360ee8a04ab0a76f84f60710fc5bd66567c`](crate-licenses/Plonky3-36829360ee8a04ab0a76f84f60710fc5bd66567c) | https://crates.io/crates/p3-baby-bear/0.4.3 |
| p3-challenger | 0.4.3 | MIT OR Apache-2.0 | [`Plonky3-36829360ee8a04ab0a76f84f60710fc5bd66567c`](crate-licenses/Plonky3-36829360ee8a04ab0a76f84f60710fc5bd66567c) | https://crates.io/crates/p3-challenger/0.4.3 |
| p3-dft | 0.4.3 | MIT OR Apache-2.0 | [`Plonky3-36829360ee8a04ab0a76f84f60710fc5bd66567c`](crate-licenses/Plonky3-36829360ee8a04ab0a76f84f60710fc5bd66567c) | https://crates.io/crates/p3-dft/0.4.3 |
| p3-field | 0.4.3 | MIT OR Apache-2.0 | [`Plonky3-36829360ee8a04ab0a76f84f60710fc5bd66567c`](crate-licenses/Plonky3-36829360ee8a04ab0a76f84f60710fc5bd66567c) | https://crates.io/crates/p3-field/0.4.3 |
| p3-interpolation | 0.4.3 | MIT OR Apache-2.0 | [`Plonky3-36829360ee8a04ab0a76f84f60710fc5bd66567c`](crate-licenses/Plonky3-36829360ee8a04ab0a76f84f60710fc5bd66567c) | https://crates.io/crates/p3-interpolation/0.4.3 |
| p3-matrix | 0.4.3 | MIT OR Apache-2.0 | [`Plonky3-36829360ee8a04ab0a76f84f60710fc5bd66567c`](crate-licenses/Plonky3-36829360ee8a04ab0a76f84f60710fc5bd66567c) | https://crates.io/crates/p3-matrix/0.4.3 |
| p3-maybe-rayon | 0.4.3 | MIT OR Apache-2.0 | [`Plonky3-d6f40380dcb98558c82c89564222f0307f3485cb`](crate-licenses/Plonky3-d6f40380dcb98558c82c89564222f0307f3485cb) | https://crates.io/crates/p3-maybe-rayon/0.4.3 |
| p3-mds | 0.4.3 | MIT OR Apache-2.0 | [`Plonky3-36829360ee8a04ab0a76f84f60710fc5bd66567c`](crate-licenses/Plonky3-36829360ee8a04ab0a76f84f60710fc5bd66567c) | https://crates.io/crates/p3-mds/0.4.3 |
| p3-monty-31 | 0.4.3 | MIT OR Apache-2.0 | [`Plonky3-36829360ee8a04ab0a76f84f60710fc5bd66567c`](crate-licenses/Plonky3-36829360ee8a04ab0a76f84f60710fc5bd66567c) | https://crates.io/crates/p3-monty-31/0.4.3 |
| p3-poseidon2 | 0.4.3 | MIT OR Apache-2.0 | [`Plonky3-36829360ee8a04ab0a76f84f60710fc5bd66567c`](crate-licenses/Plonky3-36829360ee8a04ab0a76f84f60710fc5bd66567c) | https://crates.io/crates/p3-poseidon2/0.4.3 |
| p3-poseidon2-air | 0.4.3 | MIT OR Apache-2.0 | [`Plonky3-36829360ee8a04ab0a76f84f60710fc5bd66567c`](crate-licenses/Plonky3-36829360ee8a04ab0a76f84f60710fc5bd66567c) | https://crates.io/crates/p3-poseidon2-air/0.4.3 |
| p3-symmetric | 0.4.3 | MIT OR Apache-2.0 | [`Plonky3-36829360ee8a04ab0a76f84f60710fc5bd66567c`](crate-licenses/Plonky3-36829360ee8a04ab0a76f84f60710fc5bd66567c) | https://crates.io/crates/p3-symmetric/0.4.3 |
| p3-util | 0.4.3 | MIT OR Apache-2.0 | [`Plonky3-36829360ee8a04ab0a76f84f60710fc5bd66567c`](crate-licenses/Plonky3-36829360ee8a04ab0a76f84f60710fc5bd66567c) | https://crates.io/crates/p3-util/0.4.3 |
| pairing | 0.22.0 | MIT/Apache-2.0 | package | https://crates.io/crates/pairing/0.22.0 |
| parking_lot | 0.12.5 | MIT OR Apache-2.0 | package | https://crates.io/crates/parking_lot/0.12.5 |
| parking_lot_core | 0.9.12 | MIT OR Apache-2.0 | package | https://crates.io/crates/parking_lot_core/0.9.12 |
| pasta_curves | 0.4.1 | MIT OR Apache-2.0 | package | https://crates.io/crates/pasta_curves/0.4.1 |
| pasta_curves | 0.5.2 | MIT OR Apache-2.0 | package | https://crates.io/crates/pasta_curves/0.5.2 |
| paste | 1.0.15 | MIT OR Apache-2.0 | package | https://crates.io/crates/paste/1.0.15 |
| pin-project-lite | 0.2.19 | Apache-2.0 OR MIT | package | https://crates.io/crates/pin-project-lite/0.2.19 |
| postcard | 1.2.0 | MIT OR Apache-2.0 | package | https://crates.io/crates/postcard/1.2.0 |
| ppv-lite86 | 0.2.21 | MIT OR Apache-2.0 | package | https://crates.io/crates/ppv-lite86/0.2.21 |
| proc-macro-crate | 1.3.1 | MIT OR Apache-2.0 | package | https://crates.io/crates/proc-macro-crate/1.3.1 |
| proc-macro2 | 1.0.113 | MIT OR Apache-2.0 | package | https://crates.io/crates/proc-macro2/1.0.113 |
| quanta | 0.12.6 | MIT | package | https://crates.io/crates/quanta/0.12.6 |
| quote | 1.0.47 | MIT OR Apache-2.0 | package | https://crates.io/crates/quote/1.0.47 |
| radium | 0.7.0 | MIT | package | https://crates.io/crates/radium/0.7.0 |
| radix_trie | 0.2.1 | MIT | package | https://crates.io/crates/radix_trie/0.2.1 |
| rand | 0.8.8 | MIT OR Apache-2.0 | package | https://crates.io/crates/rand/0.8.8 |
| rand | 0.9.5 | MIT OR Apache-2.0 | package | https://crates.io/crates/rand/0.9.5 |
| rand_chacha | 0.3.1 | MIT OR Apache-2.0 | package | https://crates.io/crates/rand_chacha/0.3.1 |
| rand_chacha | 0.9.0 | MIT OR Apache-2.0 | package | https://crates.io/crates/rand_chacha/0.9.0 |
| rand_core | 0.6.4 | MIT OR Apache-2.0 | package | https://crates.io/crates/rand_core/0.6.4 |
| rand_core | 0.9.5 | MIT OR Apache-2.0 | package | https://crates.io/crates/rand_core/0.9.5 |
| raw-cpuid | 11.6.0 | MIT | package | https://crates.io/crates/raw-cpuid/11.6.0 |
| rayon | 1.12.0 | MIT OR Apache-2.0 | package | https://crates.io/crates/rayon/1.12.0 |
| rayon-core | 1.13.0 | MIT OR Apache-2.0 | package | https://crates.io/crates/rayon-core/1.13.0 |
| regex-automata | 0.4.19 | MIT OR Apache-2.0 | package | https://crates.io/crates/regex-automata/0.4.19 |
| regex-syntax | 0.8.12 | MIT OR Apache-2.0 | package | https://crates.io/crates/regex-syntax/0.8.12 |
| repr_offset | 0.2.2 | Zlib | [`repr_offset_crates-27c7c9a627787fc95e7a4975aedc90a3c9d7d84f`](crate-licenses/repr_offset_crates-27c7c9a627787fc95e7a4975aedc90a3c9d7d84f) | https://crates.io/crates/repr_offset/0.2.2 |
| rustc-demangle | 0.1.28 | MIT/Apache-2.0 | package | https://crates.io/crates/rustc-demangle/0.1.28 |
| rustc-hash | 2.1.5 | Apache-2.0 OR MIT | package | https://crates.io/crates/rustc-hash/2.1.5 |
| rustversion | 1.0.23 | MIT OR Apache-2.0 | package | https://crates.io/crates/rustversion/1.0.23 |
| scopeguard | 1.2.0 | MIT OR Apache-2.0 | package | https://crates.io/crates/scopeguard/1.2.0 |
| seccompiler | 0.5.0 | Apache-2.0 OR BSD-3-Clause | package | https://crates.io/crates/seccompiler/0.5.0 |
| serde | 1.0.230 | MIT OR Apache-2.0 | package | https://crates.io/crates/serde/1.0.230 |
| serde-big-array | 0.5.1 | MIT OR Apache-2.0 | package | https://crates.io/crates/serde-big-array/0.5.1 |
| serde_core | 1.0.230 | MIT OR Apache-2.0 | package | https://crates.io/crates/serde_core/1.0.230 |
| serde_derive | 1.0.230 | MIT OR Apache-2.0 | package | https://crates.io/crates/serde_derive/1.0.230 |
| serde_json | 1.0.157 | MIT OR Apache-2.0 | package | https://crates.io/crates/serde_json/1.0.157 |
| sha2 | 0.10.9 | MIT OR Apache-2.0 | package | https://crates.io/crates/sha2/0.10.9 |
| sha3 | 0.10.9 | MIT OR Apache-2.0 | package | https://crates.io/crates/sha3/0.10.9 |
| sharded-slab | 0.1.7 | MIT | package | https://crates.io/crates/sharded-slab/0.1.7 |
| sketches-ddsketch | 0.2.2 | Apache-2.0 | package | https://crates.io/crates/sketches-ddsketch/0.2.2 |
| smallvec | 1.16.7 | MIT OR Apache-2.0 | package | https://crates.io/crates/smallvec/1.16.7 |
| spin | 0.10.1 | MIT | package | https://crates.io/crates/spin/0.10.1 |
| spin | 0.9.9 | MIT | package | https://crates.io/crates/spin/0.9.9 |
| static_assertions | 1.1.0 | MIT OR Apache-2.0 | package | https://crates.io/crates/static_assertions/1.1.0 |
| strength_reduce | 0.2.4 | MIT OR Apache-2.0 | package | https://crates.io/crates/strength_reduce/0.2.4 |
| struct-reflection | 0.1.0 | MIT | **none** | https://crates.io/crates/struct-reflection/0.1.0 |
| struct-reflection-derive | 0.1.0 | MIT | **none** | https://crates.io/crates/struct-reflection-derive/0.1.0 |
| strum | 0.26.3 | MIT | package | https://crates.io/crates/strum/0.26.3 |
| strum_macros | 0.26.4 | MIT | package | https://crates.io/crates/strum_macros/0.26.4 |
| subtle | 2.6.1 | BSD-3-Clause | package | https://crates.io/crates/subtle/2.6.1 |
| syn | 1.0.109 | MIT OR Apache-2.0 | package | https://crates.io/crates/syn/1.0.109 |
| syn | 2.0.119 | MIT OR Apache-2.0 | package | https://crates.io/crates/syn/2.0.119 |
| syn | 3.0.12 | MIT OR Apache-2.0 | package | https://crates.io/crates/syn/3.0.12 |
| tap | 1.0.1 | MIT | package | https://crates.io/crates/tap/1.0.1 |
| thiserror | 1.0.69 | MIT OR Apache-2.0 | package | https://crates.io/crates/thiserror/1.0.69 |
| thiserror | 2.0.27 | MIT OR Apache-2.0 | package | https://crates.io/crates/thiserror/2.0.27 |
| thiserror-impl | 1.0.69 | MIT OR Apache-2.0 | package | https://crates.io/crates/thiserror-impl/1.0.69 |
| thiserror-impl | 2.0.27 | MIT OR Apache-2.0 | package | https://crates.io/crates/thiserror-impl/2.0.27 |
| thread_local | 1.1.10 | MIT OR Apache-2.0 | package | https://crates.io/crates/thread_local/1.1.10 |
| toml_datetime | 0.6.11 | MIT OR Apache-2.0 | package | https://crates.io/crates/toml_datetime/0.6.11 |
| toml_edit | 0.19.15 | MIT OR Apache-2.0 | package | https://crates.io/crates/toml_edit/0.19.15 |
| tracing | 0.1.45 | MIT | package | https://crates.io/crates/tracing/0.1.45 |
| tracing-attributes | 0.1.32 | MIT | package | https://crates.io/crates/tracing-attributes/0.1.32 |
| tracing-core | 0.1.37 | MIT | package | https://crates.io/crates/tracing-core/0.1.37 |
| tracing-forest | 0.1.6 | MIT | **none** | https://crates.io/crates/tracing-forest/0.1.6 |
| tracing-log | 0.2.0 | MIT | package | https://crates.io/crates/tracing-log/0.2.0 |
| tracing-subscriber | 0.3.24 | MIT | package | https://crates.io/crates/tracing-subscriber/0.3.24 |
| transpose | 0.2.3 | MIT OR Apache-2.0 | package | https://crates.io/crates/transpose/0.2.3 |
| tstr | 0.2.4 | Zlib | package | https://crates.io/crates/tstr/0.2.4 |
| tstr_proc_macros | 0.2.2 | Zlib | package | https://crates.io/crates/tstr_proc_macros/0.2.2 |
| typed-arena | 2.0.2 | MIT | package | https://crates.io/crates/typed-arena/2.0.2 |
| typenum | 1.20.1 | MIT OR Apache-2.0 | package | https://crates.io/crates/typenum/1.20.1 |
| typewit | 1.15.2 | Zlib | package | https://crates.io/crates/typewit/1.15.2 |
| unicode-ident | 1.0.27 | (MIT OR Apache-2.0) AND Unicode-3.0 | package | https://crates.io/crates/unicode-ident/1.0.27 |
| unicode-xid | 0.2.6 | MIT OR Apache-2.0 | package | https://crates.io/crates/unicode-xid/0.2.6 |
| vlean-cert | 0.0.0 | **none** | **none** | https://github.com/zksecurity/vlean/tree/97551a0868fd79f1857ad223a0b2801717907556 |
| vlean-circuit | 0.0.0 | **none** | **none** | https://github.com/zksecurity/vlean/tree/97551a0868fd79f1857ad223a0b2801717907556 |
| vlean-export | 0.0.0 | **none** | **none** | https://github.com/zksecurity/vlean/tree/97551a0868fd79f1857ad223a0b2801717907556 |
| vlean-hash | 0.0.0 | **none** | **none** | https://github.com/zksecurity/vlean/tree/97551a0868fd79f1857ad223a0b2801717907556 |
| vlean-join | 0.0.0 | **none** | **none** | https://github.com/zksecurity/vlean/tree/97551a0868fd79f1857ad223a0b2801717907556 |
| vlean-link | 0.0.0 | **none** | **none** | https://github.com/zksecurity/vlean/tree/97551a0868fd79f1857ad223a0b2801717907556 |
| vlean-verify | 0.0.0 | **none** | **none** | https://github.com/zksecurity/vlean/tree/97551a0868fd79f1857ad223a0b2801717907556 |
| winnow | 0.5.40 | MIT | package | https://crates.io/crates/winnow/0.5.40 |
| wyz | 0.5.1 | MIT | package | https://crates.io/crates/wyz/0.5.1 |
| zerocopy | 0.8.66 | BSD-2-Clause OR Apache-2.0 OR MIT | package | https://crates.io/crates/zerocopy/0.8.66 |
| zeroize | 1.9.2 | Apache-2.0 OR MIT | package | https://crates.io/crates/zeroize/1.9.2 |
| zeroize_derive | 1.5.0 | Apache-2.0 OR MIT | package | https://crates.io/crates/zeroize_derive/1.5.0 |
| zkhash-axiom | 0.2.0 | MIT OR Apache-2.0 | [`poseidon2-1b660fc371df8b5e007fc83f9b9a902133e020c0`](crate-licenses/poseidon2-1b660fc371df8b5e007fc83f9b9a902133e020c0) | https://crates.io/crates/zkhash-axiom/0.2.0 |
| zmij | 1.0.23 | MIT | package | https://crates.io/crates/zmij/1.0.23 |
| zstd | 0.14.6 | BSD-3-Clause | package | https://crates.io/crates/zstd/0.14.6 |
| zstd-safe | 8.5.0 | BSD-3-Clause | package | https://crates.io/crates/zstd-safe/8.5.0 |
| zstd-sys | 2.2.1+zstd.1.6.0 | BSD-3-Clause AND BSD-2-Clause | package | https://crates.io/crates/zstd-sys/2.2.1+zstd.1.6.0 |
