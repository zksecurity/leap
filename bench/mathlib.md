# Mathlib benchmarks

The figures in the main README, in full. leap 4.37-0.20 as released (efe90b3e36), against stock Lean 4.37.0, with Mathlib at b19a33db3379. The machine is an AMD Ryzen 9 7950X3D (16 cores, 128 GB RAM), Linux 7.0.0, with nothing else running. leap and stock run on the same cores: one hardware thread on each of all 16, or on the 8 that share 32 MB of L3 cache, as on most processors; the other 8 share 96 MB. The README has the figures for 8 cores. A ratio is stock divided by leap, so above 1 means leap is faster or uses less memory.

leap was measured on 2026-12-31 and the new project, both by leap and by stock, on 2026-12-31. Stock's other figures were measured on 2026-12-31, with the same Lean, Mathlib, machine and scripts: they are kept for as long as none of those changes and a repeated build of stock's agrees.

## 8 cores

| Time | Stock Lean | leap | Ratio |
| --- | ---: | ---: | ---: |
| Mathlib from source, as the workspace | 30m 41s | 13m 35s | 2.26× |
| Mathlib from source, as a project's dependency | 30m 19s | 13m 40s | 2.22× |
| Rebuild after an edit in a single file over Mathlib | 5.1s | 0.9s | 5.77× |
| Rebuild after an edit inside a real project | 15.9s | 7.1s | 2.23× |
| New project importing Mathlib, cache download + build | 23.7s | 19.0s | 1.24× |

| Peak memory | Stock Lean | leap | Ratio |
| --- | ---: | ---: | ---: |
| Mathlib from source, as the workspace | 3.43 GiB | 1.87 GiB | 1.83× |
| Mathlib from source, as a project's dependency | 2.39 GiB | 1.92 GiB | 1.25× |
| New project importing Mathlib, cache download + build | 0.55 GiB | 0.44 GiB | 1.23× |

Stock's peak memory for Mathlib as the workspace is one build's, and it varies: another build with the same Lean, Mathlib and machine peaked at 2.80 GiB, 1.50× leap's.

## 16 cores

| Time | Stock Lean | leap | Ratio |
| --- | ---: | ---: | ---: |
| Mathlib from source, as the workspace | 15m 25s | 7m 05s | 2.18× |
| Mathlib from source, as a project's dependency | 15m 46s | 7m 07s | 2.22× |
| Rebuild after an edit in a single file over Mathlib | 5.1s | 0.9s | 5.94× |
| Rebuild after an edit inside a real project | 15.5s | 6.9s | 2.24× |
| New project importing Mathlib, cache download + build | 24.6s | 17.8s | 1.39× |

| Peak memory | Stock Lean | leap | Ratio |
| --- | ---: | ---: | ---: |
| Mathlib from source, as the workspace | 3.33 GiB | 2.84 GiB | 1.17× |
| Mathlib from source, as a project's dependency | 4.62 GiB | 3.01 GiB | 1.53× |
| New project importing Mathlib, cache download + build | 0.53 GiB | 0.44 GiB | 1.21× |

## Method

Each from-source figure is one build, from empty build outputs and caches and a dropped page cache: `lake --old --no-cache build` against `leap build --no-cache`. With `--old`, Lake can reuse a module whose source is unchanged even if its dependencies changed; these builds start with none to reuse. leap's cache is an empty directory, so that leap builds Mathlib too.

The rebuild rows are the middle of three, by `lake --no-cache build` against the same leap command. The first changes a theorem in a project whose one module imports all of Mathlib. The second adds a theorem to a module in the middle of CompPoly, a library of about 500 modules over Mathlib, then builds it and all that depends on it again.

The new project row builds a project that imports Mathlib with each tool's own cache, from an empty home: `lake exe cache get` then `lake --old --no-cache build` against `leap cache get` then `leap build`. It is the middle of three, as the download's time varies.

Peak memory is the build's peak anonymous memory: what its processes allocate, which has to fit in RAM. It leaves out mapped files such as `.olean`s, which the OS can drop and reread.
