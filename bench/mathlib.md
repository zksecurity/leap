# Mathlib benchmarks

The figures in the main README, in full. leap 4.37-0.14 as released (00e12e3f0e), against stock Lean 4.37.0, with Mathlib at b19a33db3379. The machine is an AMD Ryzen 9 7950X3D (16 cores, 128 GB RAM; Linux 7.0.0), measured on 2026-12-23 and 24. A ratio is stock divided by leap, so above 1 means leap is faster or uses less memory.

| Time | Stock Lean | leap | Ratio |
| --- | ---: | ---: | ---: |
| Mathlib from source, 8 cores | 27m 17s | 11m 55s | 2.29× |
| New project importing Mathlib, cache download + build, 8 cores | 23.9s | 22.2s | 1.08× |
| New project importing Mathlib, cache download + build, 16 cores | 23.5s | 21.0s | 1.12× |

| Peak memory | Stock Lean | leap | Ratio |
| --- | ---: | ---: | ---: |
| Mathlib from source, 8 cores | 2.89 GiB | 1.95 GiB | 1.48× |
| New project importing Mathlib, cache download + build, 8 cores | 0.53 GiB | 0.59 GiB | 0.89× |
| New project importing Mathlib, cache download + build, 16 cores | 0.55 GiB | 0.63 GiB | 0.87× |

The from-source figures are one build each, from empty build outputs and caches, with leap's cache pointed at an empty directory so that leap builds Mathlib too. Stock builds Mathlib as the workspace, leap as a project's dependency.

The cache rows build a new project that imports Mathlib with each tool's own cache, from an empty home: `lake exe cache get` then `lake build` against `leap cache get` then `leap build`. They are the median of three rounds that alternate the two tools, and include the download from each tool's public cache.

Peak memory is the build's peak anonymous memory: what its processes allocate, which has to fit in RAM. It leaves out mapped files such as `.olean`s, which the OS can drop and reread.
