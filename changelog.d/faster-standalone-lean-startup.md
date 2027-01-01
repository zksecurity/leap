Standalone `leap lean` and `lean` invocations start faster by forking the cache-eviction supervisor and single-file worker instead of re-executing `leap-elab` three times.
