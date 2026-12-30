# Third-party software in this kit

The kit has the C compiler, linker, headers and libraries with which leap builds native executables. They are stock Lean's, byte for byte, from its toolchain of the same version, but for `bin/llvm-nm`, which is Rust's.

| What | Files | License | License text |
|---|---|---|---|
| Lean, CaDiCaL | `include/lean`, `lib/lean` | Apache-2.0; MIT | `../LICENSE`, `../LICENSES` |
| LLVM, Clang, LLD, libc++, libunwind | `bin`, `include/clang`, `lib/clang`, `lib/libLLVM*`, `lib/libclang-cpp*`, `lib/libc++*`, `lib/libc/libc++.dylib`, `lib/libunwind*` | Apache-2.0 with LLVM exceptions | `../LICENSES` |
| GNU MP 6.3.0, up to Lean 4.37 | `lib/libgmp.a` | LGPL-3.0-or-later (or GPL-2.0-or-later) | `../LICENSES` (LGPL 3), `GPL-3.0.txt` |
| The GNU C Library, 2.26 on x86-64 and 2.27 on aarch64 | `lib/glibc`, `lib/*crt*.o` | LGPL-2.1-or-later and others | `../LICENSES` |
| GCC's libgcc_s and libatomic, 7.3.0 on x86-64 and 7.4.0 on aarch64 | `lib/libgcc_s*`, `lib/libatomic*` | GPL-3.0-or-later with the GCC Runtime Library Exception 3.1 | `GPL-3.0.txt`, `GCC-RUNTIME-LIBRARY-EXCEPTION.txt` |
| OpenSSL | `lib/libssl.a`, `lib/libcrypto.a` | Apache-2.0 | `OpenSSL.txt` |
| libuv | `lib/libuv.a` | MIT and others | `libuv/` |
| zlib 1.2.11 | `lib/libz*` | Zlib | `zlib.txt` |

An executable built with the kit contains parts of some of these libraries, or loads them, and each keeps its own license there. For the runtime libraries of GCC, the GCC Runtime Library Exception says when code compiled with them can be under a license of one's choice. For GNU MP and the GNU C Library, see the LGPL's conditions on distributing a linked executable, including how recipients can use a modified library. The kit links GNU MP statically up to Lean 4.37, and the GNU C Library as a shared library with its small startup and `nonshared` objects.

## Source code of the GNU libraries

leap changes none of them. Their complete source is beside the kit, in the same release on <https://github.com/zksecurity/leap/releases>, as `leap-kit-sources-TAG-PLATFORM.tar`: the original source archives, the patches, and the recipes and scripts with which Lean's own release built and installed them. Its `README.md` says which is for what.
