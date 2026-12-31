# License texts that crates leave out

Some crates name a license but have no text of it in their package on crates.io. The text is here as the crate's repository has it at the commit that the package was made of, which the package says in `.cargo_vcs_info.json`. Each directory is named `REPOSITORY-COMMIT`. [`licenses.py`](../licenses.py) takes a crate's text from the directory of its commit, so another version of the crate needs its own.

| Directory | Repository | Crates |
|---|---|---|
| `Plonky3-36829360…` | https://github.com/Plonky3/Plonky3 | the other `p3-*` crates 0.4.3 |
| `Plonky3-d6f40380…` | https://github.com/Plonky3/Plonky3 | `p3-maybe-rayon` 0.4.3 |
| `abi_stable_crates-5661b01d…` | https://github.com/rodrimati1992/abi_stable_crates | `abi_stable_shared` 0.11.0, `as_derive_utils` 0.11.0 |
| `abi_stable_crates-9966b8f0…` | https://github.com/rodrimati1992/abi_stable_crates | `abi_stable` 0.11.3, `abi_stable_derive` 0.11.3 |
| `blake2_simd-47714dc3…` | https://github.com/oconnor663/blake2_simd | `blake2b_simd` 1.0.5 |
| `core_extensions-8ce89b29…` | https://github.com/rodrimati1992/core_extensions | `core_extensions` 1.5.4, `core_extensions_proc_macros` 1.5.4 |
| `poseidon2-1b660fc3…` | https://github.com/axiom-crypto/poseidon2 | `zkhash-axiom` 0.2.0 |
| `repr_offset_crates-27c7c9a6…` | https://github.com/rodrimati1992/repr_offset_crates | `repr_offset` 0.2.2 |

## What has no license, or no text

These crates of the claim verifier are open: the owners of leap and vlean decide on them, and `licenses.py` refuses a release until then.

- **`struct-reflection` and `struct-reflection-derive` 0.1.0** name the MIT license. Neither their packages nor their repository have its text or a copyright line. The repository that they name does not exist. Their commit is in https://github.com/gzanitti/struct-reflection-rs, by the author whom the packages name.
- **`tracing-forest` 0.1.6** names the MIT license, in its README too. Neither its package nor its repository, https://github.com/QnnOkabayashi/tracing-forest, has the text or a copyright line.
- **`vlean-cert`, `vlean-circuit`, `vlean-export`, `vlean-hash`, `vlean-join`, `vlean-link`, `vlean-verify`** name no license, and https://github.com/zksecurity/vlean has none for them. It is zkSecurity's own repository.
