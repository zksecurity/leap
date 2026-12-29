# Mathlib benchmarks

The figures in the main README, in full. leap 4.37-0.16 as released (0268ff4d28), against stock Lean 4.37.0, with Mathlib at b19a33db3379. The machine is an AMD Ryzen 9 7950X3D (16 cores, 128 GB RAM), Linux 7.0.0, with nothing else running. leap and stock run on the same cores: one hardware thread on each of all 16, or on the 8 that share 32 MB of L3 cache, as on most processors; the other 8 share 96 MB. The README has the figures for 8 cores. A ratio is stock divided by leap, so above 1 means leap is faster or uses less memory.

leap was measured on 2026-12-28 and the new project, both by leap and by stock, on 2026-12-29. Stock's other figures were measured on 2026-12-28, with the same Lean, Mathlib, machine and scripts: they are kept for as long as none of those changes and a repeated build of stock's agrees.

## 8 cores

| Time | Stock Lean | leap | Ratio |
| --- | ---: | ---: | ---: |
| Mathlib from source, as the workspace | 30m 07s | 13m 38s | 2.21× |
| Mathlib from source, as a project's dependency | 29m 48s | 13m 32s | 2.20× |
| Rebuild after an edit in a single file over Mathlib | 5.0s | 0.9s | 5.76× |
| Rebuild after an edit inside a real project | 15.4s | 7.4s | 2.07× |
| New project importing Mathlib, cache download + build | 23.2s | 18.7s | 1.24× |

| Peak memory | Stock Lean | leap | Ratio |
| --- | ---: | ---: | ---: |
| Mathlib from source, as the workspace | 3.76 GiB | 1.87 GiB | 2.01× |
| Mathlib from source, as a project's dependency | 2.45 GiB | 1.89 GiB | 1.30× |
| New project importing Mathlib, cache download + build | 0.54 GiB | 0.61 GiB | 0.88× |

Stock's peak memory for Mathlib as the workspace is one build's, and it varies: another build with the same Lean, Mathlib and machine peaked at 2.80 GiB, 1.50× leap's.

## 16 cores

| Time | Stock Lean | leap | Ratio |
| --- | ---: | ---: | ---: |
| Mathlib from source, as the workspace | 15m 16s | 7m 07s | 2.15× |
| Mathlib from source, as a project's dependency | 15m 45s | 7m 11s | 2.19× |
| Rebuild after an edit in a single file over Mathlib | 5.1s | 0.9s | 5.95× |
| Rebuild after an edit inside a real project | 15.3s | 7.3s | 2.09× |
| New project importing Mathlib, cache download + build | 24.3s | 17.8s | 1.37× |

| Peak memory | Stock Lean | leap | Ratio |
| --- | ---: | ---: | ---: |
| Mathlib from source, as the workspace | 4.35 GiB | 2.86 GiB | 1.52× |
| Mathlib from source, as a project's dependency | 4.69 GiB | 2.95 GiB | 1.59× |
| New project importing Mathlib, cache download + build | 0.53 GiB | 0.63 GiB | 0.84× |

## Method

Each from-source figure is one build, from empty build outputs and caches and a dropped page cache: `lake --old --no-cache build` against `leap build --no-cache`. With `--old`, Lake can reuse a module whose source is unchanged even if its dependencies changed; these builds start with none to reuse. leap's cache is an empty directory, so that leap builds Mathlib too.

The rebuild rows are the middle of three, by `lake --no-cache build` against the same leap command. The first changes a theorem in a project whose one module imports all of Mathlib. The second adds a theorem to a module in the middle of CompPoly, a library of about 500 modules over Mathlib, then builds it and all that depends on it again.

The new project row builds a project that imports Mathlib with each tool's own cache, from an empty home: `lake exe cache get` then `lake --old --no-cache build` against `leap cache get` then `leap build`. It is the middle of three, as the download's time varies.

Peak memory is the build's peak anonymous memory: what its processes allocate, which has to fit in RAM. It leaves out mapped files such as `.olean`s, which the OS can drop and reread.
