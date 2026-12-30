# Source code of the GNU libraries in leap's kits for native executables

The kits `leap-kit-TAG-PATCH-PLATFORM.tar.zst` of the release `TAG` contain GNU libraries that stock Lean's toolchain brings: the GNU C Library, GCC's libgcc_s and libatomic, and, up to Lean 4.37, GNU MP. leap changes none of them. This archive has their complete source for one platform: the original source archives, the patches, and the recipes and scripts Lean's own release built and installed them with. All files but this one and the two tables are unmodified downloads. `sources.tsv` has the address and the SHA-256 of each one, and `libraries.tsv` the SHA-256 of each library file these are the source of, the links to them, and the last Lean version whose kits carry them (`-` when still carried).

| Library | Version | Files in the kit | Source | Recipe and patches in Nixpkgs |
|---|---|---|---|---|
| The GNU C Library | 2.26 on x86-64, 2.27 on aarch64 | `lib/glibc/`, `lib/*crt*.o` | `glibc-*.tar.xz` | `pkgs/development/libraries/glibc/` |
| GCC's libgcc_s and libatomic | 7.3.0 on x86-64, 7.4.0 on aarch64 | `lib/libgcc_s*`, `lib/libatomic*` | `gcc-*.tar.xz` | `pkgs/development/compilers/gcc/7/` |
| GNU MP | 6.3.0, up to Lean 4.37 | `lib/libgmp.a` | `gmp-6.3.0.tar.bz2` | `pkgs/development/libraries/gmp/6.x.nix` + Lean's `flake.nix` (`gmpForDist`) on Linux; Homebrew `homebrew/gmp.rb` on macOS |

- `nixpkgs-*/nixexprs.tar.xz` is the release of Nixpkgs with which Lean builds these libraries: 18.03 on x86-64 (`nixpkgs-older` in `flake.nix`) and 19.03 on aarch64 (`nixpkgs-old`). It has the build recipes, those of the compiler that builds the libraries among them, and the patches. What the builds on aarch64 download besides the sources is next to it: `locale-C.diff`, a patch for the GNU C Library, and GNU's `config.guess` and `config.sub`, which replace those in a source archive before it is configured. Theirs are the bytes that `pkgs/development/libraries/gnu-config/` asks for, from a mirror of GNU's repository.
- `lean-X.Y.Z/` has files of Lean's repository, at the tag of each Lean version the release has a kit for. `flake.nix` has the choice of versions and Lean's changes, and `flake.lock` the exact Nixpkgs releases. `script/prepare-llvm-linux.sh` (on Linux) and `script/prepare-llvm-macos.sh` (on macOS, where `lib/libgmp.a` is the only GNU library in kits up to Lean 4.37) copy the libraries into Lean's toolchain and strip GCC's. `.github/workflows/ci.yml` and `.github/workflows/build-template.yml` are the release's builds, which choose the platform's shell of `flake.nix` and run that script, and `src/CMakeLists.txt` installs the result, from which the kit takes the libraries.

Each library's license texts are in its source archive, and in the kit.
