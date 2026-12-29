//! Independent file-system work of a build's command line and its sets, spread over threads: a workspace with Mathlib
//! has thousands of artifacts and sources, each a few system calls apart from the others.

/// How many threads take a share of the items.
const THREADS: usize = 16;

/// Cached `available_parallelism()` capped at [`THREADS`], avoiding repeated Linux cgroup file scans per `par::map` call.
pub(crate) fn threads() -> usize {
    static CACHED: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *CACHED.get_or_init(|| {
        std::thread::available_parallelism()
            .map_or(THREADS, std::num::NonZeroUsize::get)
            .min(THREADS)
    })
}

/// `f` of each of `items`, in order, on up to [`THREADS`] threads, each taking a contiguous share.
pub(crate) fn map<T: Sync, U: Send>(items: &[T], f: impl Fn(&T) -> U + Sync) -> Vec<U> {
    map_with_threads(items, threads(), f)
}

/// Cache checks on local files. Give each worker a batch of paths to amortize
/// starting a thread and its allocator. Small batches stay on the caller.
pub(crate) fn map_paths<T: Sync, U: Send>(items: &[T], f: impl Fn(&T) -> U + Sync) -> Vec<U> {
    const PATHS_PER_THREAD: usize = 16;
    let batches = items.len().div_ceil(PATHS_PER_THREAD);
    if batches <= 1 {
        return items.iter().map(f).collect();
    }
    map_with_threads(items, threads().min(batches), f)
}

/// `f` of each of `items`, changes to local files, on threads as [`map_paths`] has them, each of which ends at its share's first error:
/// the error of the first share that has one.
pub(crate) fn try_paths<T: Sync, E: Send>(items: &[T], f: impl Fn(&T) -> Result<(), E> + Sync) -> Result<(), E> {
    let share = items.len().div_ceil(threads()).max(16);
    map(&items.chunks(share).collect::<Vec<_>>(), |part| part.iter().try_for_each(&f)).into_iter().collect()
}

/// Like [`map`], capped at `max_threads` worker threads.
pub(crate) fn map_with_threads<T: Sync, U: Send>(items: &[T], max_threads: usize, f: impl Fn(&T) -> U + Sync) -> Vec<U> {
    if items.len() <= 1 || max_threads <= 1 {
        return items.iter().map(f).collect();
    }
    let share = items.len().div_ceil(max_threads).max(1);
    std::thread::scope(|s| {
        let mut chunks = items.chunks(share);
        let first = chunks.next().unwrap_or(&[]);
        let parts: Vec<_> = chunks.map(|part| s.spawn(|| part.iter().map(&f).collect::<Vec<U>>())).collect();
        let mut out: Vec<U> = first.iter().map(&f).collect();
        for part in parts {
            out.extend(part.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic)));
        }
        out
    })
}

/// `f` of each index of `needs`, in order, on up to [`THREADS`] threads: of an index once those that `needs` has for it, each before it, are
/// done, whose results `f` finds in its second argument, where others may be missing.
pub(crate) fn after<U: Send + Sync>(needs: &[Vec<usize>], f: impl Fn(usize, &[std::sync::OnceLock<U>]) -> U + Sync) -> Vec<U> {
    use std::sync::{Condvar, Mutex, OnceLock, atomic::{AtomicUsize, Ordering}};
    const PER_THREAD: usize = 16;
    let done: Vec<OnceLock<U>> = needs.iter().map(|_| OnceLock::new()).collect();
    let set = |i: usize| assert!(done[i].set(f(i, &done)).is_ok(), "an index done twice");
    let workers = threads().min(needs.len().div_ceil(PER_THREAD));
    if workers <= 1 {
        (0..needs.len()).for_each(set);
    } else {
        let waits: Vec<AtomicUsize> = needs.iter().map(|n| AtomicUsize::new(n.len())).collect();
        let mut dependents: Vec<Vec<usize>> = vec![Vec::new(); needs.len()];
        for (i, n) in needs.iter().enumerate() {
            for &j in n {
                assert!(j < i, "an index that needs a later one");
                dependents[j].push(i);
            }
        }
        // The indices to take, the first last, and how many are not done.
        let state = Mutex::new(((0..needs.len()).rev().filter(|&i| needs[i].is_empty()).collect::<Vec<_>>(), needs.len()));
        let changed = Condvar::new();
        // A worker that panics ends the others, which would wait for its index.
        struct EndOnPanic<'a>(&'a Mutex<(Vec<usize>, usize)>, &'a Condvar);
        impl Drop for EndOnPanic<'_> {
            fn drop(&mut self) {
                if std::thread::panicking() {
                    self.0.lock().unwrap_or_else(|e| e.into_inner()).1 = 0;
                    self.1.notify_all();
                }
            }
        }
        let work = || {
            let _end = EndOnPanic(&state, &changed);
            let mut next = None;
            loop {
                let i = match next.take() {
                    Some(i) => i,
                    None => {
                        let mut now = state.lock().unwrap();
                        loop {
                            if now.1 == 0 { return; }
                            if let Some(i) = now.0.pop() { break i; }
                            now = changed.wait(now).unwrap();
                        }
                    }
                };
                set(i);
                let mut free = dependents[i].iter().copied().filter(|&d| waits[d].fetch_sub(1, Ordering::AcqRel) == 1).collect::<Vec<_>>();
                next = free.pop();
                let mut now = state.lock().unwrap();
                // None are left after a panic.
                now.1 = now.1.saturating_sub(1);
                if now.1 == 0 { changed.notify_all(); }
                for _ in &free { changed.notify_one(); }
                now.0.extend(free);
            }
        };
        std::thread::scope(|s| {
            let others: Vec<_> = (1..workers).map(|_| s.spawn(work)).collect();
            work();
            for other in others { other.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic)); }
        });
    }
    done.into_iter().map(|r| r.into_inner().expect("every index done")).collect()
}

/// Whether `f(i)` returns `true` for every `i` in `0..len`, checked in parallel with early exit on `false`
/// or when `abort` is set externally. Sets `abort` to `true` when any item returns `false`.
pub(crate) fn all_indexed_abort(
    len: usize,
    abort: &std::sync::atomic::AtomicBool,
    f: impl Fn(usize) -> bool + Sync,
) -> bool {
    use std::sync::atomic::Ordering;
    if len == 0 {
        return !abort.load(Ordering::Relaxed);
    }
    let cpus = threads();
    if len <= 1 || cpus <= 1 {
        for i in 0..len {
            if abort.load(Ordering::Relaxed) {
                return false;
            }
            if !f(i) {
                abort.store(true, Ordering::Relaxed);
                return false;
            }
        }
        return !abort.load(Ordering::Relaxed);
    }
    let share = len.div_ceil(cpus).max(1);
    std::thread::scope(|s| {
        let mut ranges = (0..len).step_by(share).map(|start| start..(start + share).min(len));
        let first = ranges.next().unwrap_or(0..0);
        let parts: Vec<_> = ranges
            .map(|range| {
                let f = &f;
                s.spawn(move || {
                    for i in range {
                        if abort.load(Ordering::Relaxed) {
                            return;
                        }
                        if !f(i) {
                            abort.store(true, Ordering::Relaxed);
                            return;
                        }
                    }
                })
            })
            .collect();
        for i in first {
            if abort.load(Ordering::Relaxed) {
                break;
            }
            if !f(i) {
                abort.store(true, Ordering::Relaxed);
                break;
            }
        }
        for part in parts {
            part.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic));
        }
    });
    !abort.load(Ordering::Relaxed)
}

/// Whether `f(i)` returns `true` for every `i` in `0..len`, checked in parallel with early exit on `false`.
pub(crate) fn all_indexed(len: usize, f: impl Fn(usize) -> bool + Sync) -> bool {
    let abort = std::sync::atomic::AtomicBool::new(false);
    all_indexed_abort(len, &abort, f)
}

/// Remove the directory `dir` and what it holds, its files' entries removed in parallel ([`map`]): a set's directory
/// holds a link to each of its artifacts, or is a part of another set and links to that one's directory of them, which stays.
pub(crate) fn remove_dir_all(dir: &std::path::Path) -> std::io::Result<()> {
    let is_directory = |path: &std::path::Path| std::fs::symlink_metadata(path).is_ok_and(|m| m.is_dir());
    let artifacts = dir.join("artifacts");
    if is_directory(dir) && is_directory(&artifacts) {
        let files = std::fs::read_dir(&artifacts)?.map(|e| Ok(e?.path())).collect::<std::io::Result<Vec<_>>>()?;
        for r in map(&files, |f| std::fs::remove_file(f)) {
            r?;
        }
    }
    std::fs::remove_dir_all(dir)
}

#[cfg(test)]
mod tests {
    #[test]
    fn path_checks_keep_order_and_small_batches_on_the_caller() {
        let caller = std::thread::current().id();
        let workers = super::threads();
        for n in [0usize, 1, 16, 17, 32, 33, 256, 511] {
            let paths: Vec<_> = (0..n).collect();
            let checked = super::map_paths(&paths, |&i| (std::thread::current().id(), i));
            let threads: std::collections::HashSet<_> = checked.iter().map(|&(id, _)| id).collect();
            assert!(threads.len() <= workers.min(n.div_ceil(16)));
            if n > 0 {
                assert!(threads.contains(&caller));
            }
            if n > 16 && workers > 1 {
                assert!(threads.len() >= 2);
            }
            assert!(checked.into_iter().map(|(_, i)| i).eq(paths));
        }
    }

    #[test]
    fn a_removed_directory_leaves_what_it_links_to() {
        let dir = std::env::temp_dir().join(format!("leap-par-remove-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        for d in ["whole/artifacts", "part"] { std::fs::create_dir_all(dir.join(d)).unwrap(); }
        std::fs::write(dir.join("whole/artifacts/a"), "a").unwrap();
        std::os::unix::fs::symlink(dir.join("whole/artifacts"), dir.join("part/artifacts")).unwrap();
        super::remove_dir_all(&dir.join("part")).unwrap();
        assert!(!dir.join("part").exists() && dir.join("whole/artifacts/a").is_file());
        std::os::unix::fs::symlink(dir.join("whole"), dir.join("link")).unwrap();
        let _ = super::remove_dir_all(&dir.join("link"));
        assert!(dir.join("whole/artifacts/a").is_file());
        let _ = std::fs::remove_file(dir.join("link"));
        super::remove_dir_all(&dir.join("whole")).unwrap();
        assert!(!dir.join("whole").exists());
        std::fs::remove_dir(&dir).unwrap();
    }

    #[test]
    fn map_keeps_the_order() {
        let items: Vec<u32> = (0..1000).collect();
        assert_eq!(super::map(&items, |x| x * 2), items.iter().map(|x| x * 2).collect::<Vec<_>>());
        assert!(super::map(&[] as &[u32], |x| *x).is_empty());
    }

    #[test]
    fn all_indexed_matches_all_and_respects_abort() {
        assert!(super::all_indexed(0, |_| false));
        assert!(super::all_indexed(1, |i| i == 0));
        assert!(!super::all_indexed(1, |_| false));
        assert!(super::all_indexed(500, |i| i < 500));
        assert!(!super::all_indexed(500, |i| i != 317));

        let pre_aborted = std::sync::atomic::AtomicBool::new(true);
        assert!(!super::all_indexed_abort(0, &pre_aborted, |_| true));
        assert!(!super::all_indexed_abort(64, &pre_aborted, |_| true));

        let abort = std::sync::atomic::AtomicBool::new(false);
        assert!(!super::all_indexed_abort(256, &abort, |i| i != 123));
        assert!(abort.load(std::sync::atomic::Ordering::Relaxed));
    }

    /// Each index is done once, after those it needs, whose results it finds, whatever their graph: none, a chain, a random one.
    #[test]
    fn after_does_each_index_once_its_needs_are_done() {
        let n = 3000;
        let mut seed = 7u64;
        let mut random = |below: usize| { seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); (seed >> 33) as usize % below };
        let graphs: [Vec<Vec<usize>>; 4] = [
            vec![Vec::new(); n],
            (0..n).map(|i| i.checked_sub(1).into_iter().collect()).collect(),
            (0..n).map(|i| (0..if i == 0 { 0 } else { random(5) }).map(|_| random(i)).collect()).collect(),
            vec![Vec::new(), vec![0, 0]],
        ];
        for needs in graphs {
            // The length of the longest chain an index ends.
            let depth = super::after(&needs, |i, done| needs[i].iter().map(|&j| done[j].get().expect("a need done") + 1).max().unwrap_or(0));
            let mut expected: Vec<usize> = Vec::new();
            for need in &needs { expected.push(need.iter().map(|&j| expected[j] + 1).max().unwrap_or(0)); }
            assert_eq!(depth, expected);
        }
    }

    /// A panic of one index ends the whole, not leaving those that wait for it waiting.
    #[test]
    #[should_panic(expected = "index 40")]
    fn a_panic_ends_the_work_after() {
        let needs: Vec<Vec<usize>> = (0..3000usize).map(|i| i.checked_sub(1).into_iter().collect()).collect();
        super::after(&needs, |i, _| if i == 40 { panic!("index 40") });
    }

    /// Each item is done unless one before it in its share fails; a small batch is one share.
    #[test]
    fn try_paths_ends_a_share_at_its_error() {
        let done = std::sync::Mutex::new(Vec::new());
        let run = |n: usize, bad: usize| super::try_paths(&(0..n).collect::<Vec<_>>(), |&i| if i == bad { Err(i) } else { done.lock().unwrap().push(i); Ok(()) });
        assert_eq!(run(500, 500), Ok(()));
        let mut all = std::mem::take(&mut *done.lock().unwrap());
        all.sort();
        assert_eq!(all, (0..500).collect::<Vec<_>>());
        assert_eq!(run(16, 3), Err(3));
        assert_eq!(std::mem::take(&mut *done.lock().unwrap()), [0, 1, 2]);
        assert_eq!(run(500, 317), Err(317));
        assert!(!done.lock().unwrap().contains(&318));
    }
}
