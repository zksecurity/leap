//! Persistent no-kernel worker pool for prefix-verifying conditional user-cache entries at a new checkout path.
//!
//! Instead of initializing the build kernel and forking a fresh lane process for every path-dependent module whose
//! cache entry only needs a `FileNameVerdict::Prefix` check, the zygote discovers the speculatively prefix-verifiable
//! subgraph, forks up to `W` persistent no-kernel workers once, dispatches modules in name-clustered order (so each
//! worker reuses its installed workspace imports across related modules), and only records verified cache entries once
//! every workspace import of a module has been confirmed in topological order.
#![forbid(unsafe_code)]

use std::collections::VecDeque;
use std::io::{Read, Write};
use std::os::fd::AsRawFd;
use std::path::Path;

use rustc_hash::FxHashSet;

use super::checkpoint::restore_for_verify_prefix;
use super::driver::{Cx, Settings, Stages, verify_prefix_checked};
use super::layout::Layout;
use crate::artifact::Hash;

/// A single module queued for prefix verification in [`run_verify_pool`].
pub(super) struct VerifyItem {
    pub(super) k: usize,
    pub(super) last: usize,
    pub(super) digest: Hash,
}

/// Partition `items` across `workers` contiguous queues sorted by module name so each worker verifies related
/// subsystems together and reuses already-installed workspace imports.
pub(super) fn build_worker_queues(items: &[VerifyItem], names: &[String], workers: usize) -> Vec<VecDeque<usize>> {
    if items.is_empty() || workers == 0 {
        return Vec::new();
    }
    let mut order: Vec<usize> = (0..items.len()).collect();
    order.sort_by(|&a, &b| names[items[a].k].cmp(&names[items[b].k]).then_with(|| items[a].k.cmp(&items[b].k)));
    let w = workers.min(order.len());
    let mut queues = Vec::with_capacity(w);
    let base = order.len() / w;
    let rem = order.len() % w;
    let mut start = 0;
    for i in 0..w {
        let len = base + usize::from(i < rem);
        queues.push(order[start..start + len].iter().copied().collect());
        start += len;
    }
    queues
}

/// Given speculative verification verdicts (`raw_verdicts[i]` for `items[i]`) and speculative portable direct hits
/// (`direct_hits`, module indices whose own cache entries were portable given speculative import hashes), confirm
/// entries in topological order: a module is confirmed only when every workspace import (`j >= deps`) is either
/// already published (`published[j]`) or itself confirmed, and (for `items`) its own prefix verification returned
/// `true`. Returns a boolean vector aligned with `items`.
pub(super) fn confirm_topologically(
    items: &[VerifyItem],
    direct_hits: &[usize],
    published: &[bool],
    imports: &[Vec<(usize, &str)>],
    deps: usize,
    raw_verdicts: &[bool],
) -> Vec<bool> {
    assert_eq!(items.len(), raw_verdicts.len());
    let mut item_slot: Vec<Option<usize>> = vec![None; published.len()];
    for (idx, item) in items.iter().enumerate() {
        item_slot[item.k] = Some(idx);
    }
    let mut direct_set = vec![false; published.len()];
    for &k in direct_hits {
        direct_set[k] = true;
    }
    let mut order: Vec<usize> = items.iter().map(|it| it.k).chain(direct_hits.iter().copied()).collect();
    order.sort_unstable();
    order.dedup();

    let mut confirmed_mod = published.to_vec();
    let mut confirmed_items = vec![false; items.len()];
    for k in order {
        let deps_ok = imports[k].iter().all(|&(j, _)| j < deps || confirmed_mod[j]);
        if !deps_ok {
            continue;
        }
        if let Some(idx) = item_slot[k] {
            if raw_verdicts[idx] {
                confirmed_mod[k] = true;
                confirmed_items[idx] = true;
            }
        } else if direct_set[k] {
            confirmed_mod[k] = true;
        }
    }
    confirmed_items
}

struct WorkerProc {
    pid: libc::pid_t,
    to_child: std::io::PipeWriter,
    from_child: std::io::PipeReader,
    in_flight: Option<usize>,
}

/// Install any missing transitive workspace imports of `k` into this persistent verifier worker (no kernel, no zygote
/// warmup) in ascending topological order. Returns `false` if any required artifact could not be installed.
fn ensure_workspace_imports(
    cx: &mut Cx,
    layout: &Layout,
    installed: &mut [bool],
    cache_store: &Path,
    stripe_store: &Path,
    spec_artifacts: &[Option<Hash>],
    k: usize,
) -> bool {
    let mut needed = Vec::new();
    let mut seen: FxHashSet<usize> = Default::default();
    let mut stack: Vec<usize> = layout.imports[k]
        .iter()
        .map(|&(j, _)| j)
        .filter(|&j| j >= layout.deps && !installed[j])
        .collect();
    while let Some(j) = stack.pop() {
        if installed[j] || !seen.insert(j) {
            continue;
        }
        needed.push(j);
        for &(imp, _) in &layout.imports[j] {
            if imp >= layout.deps && !installed[imp] && !seen.contains(&imp) {
                stack.push(imp);
            }
        }
    }
    if needed.is_empty() {
        return true;
    }
    needed.sort_unstable();
    for j in needed {
        let Some(hash) = spec_artifacts[j] else {
            return false;
        };
        let store = if crate::artifact::path(cache_store, &hash).is_file() {
            cache_store
        } else {
            stripe_store
        };
        if !restore_for_verify_prefix(cx, store, j, &layout.names[j], &hash) {
            return false;
        }
        installed[j] = true;
    }
    true
}

const SHUTDOWN_SENTINEL: u32 = u32::MAX;

#[allow(clippy::too_many_arguments)]
fn worker_main(
    cx: &mut Cx,
    layout: &Layout,
    held_present: &[bool],
    settings: &Settings,
    cache_store: &Path,
    stripe_store: &Path,
    spec_artifacts: &[Option<Hash>],
    items: &[VerifyItem],
    mut from_parent: std::io::PipeReader,
    mut to_parent: std::io::PipeWriter,
    parent_pid: libc::pid_t,
) -> ! {
    let _ = leap_sys::process::set_pdeathsig_kill(parent_pid);
    // Never touch or drop the parent's kernel worker pipe.
    std::mem::forget(cx.e.m.kernel.take());
    crate::instr::after_fork();
    crate::elab::lean_meta::restart_profile_in_lane::<crate::meta::Meta>();
    lean_rt::obj::after_fork();
    crate::elab::allocator_after_fork();
    cx.e.m.info.layer_for_lane();
    cx.e.m.xcache.freeze_for_lane();
    cx.e.m.env.layer_for_lane();
    if let Some(m) = cx.e.m.modules.as_mut() {
        m.layer_for_lane();
    }
    cx.ps.layer_for_lane();
    crate::elab::lean_meta::layer_for_lane(&mut cx.e);

    let mut installed = held_present.to_vec();
    let mut stages = Stages::default();
    let mut req = [0u8; 4];
    while from_parent.read_exact(&mut req).is_ok() {
        let raw = u32::from_le_bytes(req);
        if raw == SHUTDOWN_SENTINEL {
            break;
        }
        let idx = raw as usize;
        let item = &items[idx];
        let k = item.k;
        let m = &layout.names[k];
        let (same, clean) = if ensure_workspace_imports(cx, layout, &mut installed, cache_store, stripe_store, spec_artifacts, k) {
            let start = cx.e.m.env.len();
            let mod_settings = settings.get(m).map(|raw| raw.get());
            let r = verify_prefix_checked(cx, &layout.files[k], m, k, layout.stock[k], start, mod_settings, &mut stages, item.last, item.digest);
            cx.e.m.st.ex.release_unused_pages();
            cx.e.m.st.ex.release_file_pages();
            r
        } else {
            (false, false)
        };
        let mut resp = [0u8; 6];
        resp[..4].copy_from_slice(&(idx as u32).to_le_bytes());
        resp[4] = u8::from(same);
        resp[5] = u8::from(clean);
        if to_parent.write_all(&resp).is_err() || !clean {
            break;
        }
    }
    leap_sys::process::exit_now(0)
}

#[allow(clippy::too_many_arguments)]
fn spawn_worker(
    cx: &mut Cx,
    layout: &Layout,
    held_present: &[bool],
    settings: &Settings,
    cache_store: &Path,
    stripe_store: &Path,
    spec_artifacts: &[Option<Hash>],
    items: &[VerifyItem],
    existing: &mut [Option<WorkerProc>],
) -> Option<WorkerProc> {
    let _ = (std::io::stdout().flush(), std::io::stderr().flush());
    let (p2c_read, p2c_write) = std::io::pipe().ok()?;
    let (c2p_read, c2p_write) = std::io::pipe().ok()?;
    let parent_pid = std::process::id() as libc::pid_t;
    match leap_sys::process::fork_process() {
        Ok(None) => {
            // Child: close parent pipe ends and every sibling worker's inherited pipes so EOF propagates cleanly.
            drop(p2c_write);
            drop(c2p_read);
            for slot in existing.iter_mut() {
                drop(slot.take());
            }
            worker_main(cx, layout, held_present, settings, cache_store, stripe_store, spec_artifacts, items, p2c_read, c2p_write, parent_pid)
        }
        Ok(Some(pid)) => {
            drop(p2c_read);
            drop(c2p_write);
            Some(WorkerProc { pid, to_child: p2c_write, from_child: c2p_read, in_flight: None })
        }
        Err(_) => None,
    }
}

fn pop_next(queues: &mut [VecDeque<usize>], slot: usize) -> Option<usize> {
    if let Some(idx) = queues[slot].pop_front() {
        return Some(idx);
    }
    // Steal from the back of the longest non-empty sibling queue to preserve each worker's front locality.
    let donor = queues
        .iter()
        .enumerate()
        .filter(|&(i, q)| i != slot && !q.is_empty())
        .max_by_key(|&(_, q)| q.len())
        .map(|(i, _)| i)?;
    queues[donor].pop_back()
}

/// Run up to `max_workers` persistent no-kernel verifier workers for `items` and return each item's `same` verdict.
#[allow(clippy::too_many_arguments)]
pub(super) fn run_verify_pool(
    cx: &mut Cx,
    layout: &Layout,
    held_present: &[bool],
    settings: &Settings,
    cache_store: &Path,
    stripe_store: &Path,
    spec_artifacts: &[Option<Hash>],
    items: &[VerifyItem],
    max_workers: usize,
) -> Vec<bool> {
    if items.is_empty() || max_workers == 0 {
        return vec![false; items.len()];
    }
    let mut queues = build_worker_queues(items, &layout.names, max_workers);
    let n_workers = queues.len();
    let mut workers: Vec<Option<WorkerProc>> = (0..n_workers).map(|_| None).collect();
    for slot in 0..n_workers {
        workers[slot] = spawn_worker(cx, layout, held_present, settings, cache_store, stripe_store, spec_artifacts, items, &mut workers);
    }
    let mut verdicts = vec![false; items.len()];
    let mut respawns_left = n_workers.saturating_mul(4);

    // Seed each spawned worker with its first module.
    for slot in 0..n_workers {
        if let Some(w) = workers[slot].as_mut()
            && let Some(idx) = pop_next(&mut queues, slot)
        {
            if w.to_child.write_all(&(idx as u32).to_le_bytes()).is_ok() {
                w.in_flight = Some(idx);
            } else {
                let dead = workers[slot].take().unwrap();
                drop(dead.to_child);
                drop(dead.from_child);
                let _ = leap_sys::process::wait(dead.pid);
            }
        }
    }

    loop {
        let active_slots: Vec<usize> = workers
            .iter()
            .enumerate()
            .filter_map(|(i, w)| w.as_ref().and_then(|p| p.in_flight.map(|_| i)))
            .collect();
        if active_slots.is_empty() {
            break;
        }
        let mut fds: Vec<libc::pollfd> = active_slots
            .iter()
            .map(|&slot| libc::pollfd {
                fd: workers[slot].as_ref().unwrap().from_child.as_raw_fd(),
                events: libc::POLLIN,
                revents: 0,
            })
            .collect();
        if leap_sys::process::poll_fds(&mut fds, -1).is_err() {
            continue;
        }
        for (pfd, &slot) in fds.iter().zip(&active_slots) {
            if pfd.revents == 0 {
                continue;
            }
            let mut resp = [0u8; 6];
            let read_ok = workers[slot].as_mut().unwrap().from_child.read_exact(&mut resp).is_ok();
            let expected = workers[slot].as_mut().unwrap().in_flight.take();
            let mut retire = !read_ok;
            if read_ok {
                let idx = u32::from_le_bytes([resp[0], resp[1], resp[2], resp[3]]) as usize;
                let same = resp[4] != 0;
                let clean = resp[5] != 0;
                if Some(idx) == expected {
                    verdicts[idx] = same;
                }
                if !clean {
                    retire = true;
                }
            }
            if retire {
                let dead = workers[slot].take().unwrap();
                drop(dead.to_child);
                drop(dead.from_child);
                let _ = leap_sys::process::wait(dead.pid);
                let any_left = queues.iter().any(|q| !q.is_empty());
                if any_left && respawns_left > 0 {
                    respawns_left -= 1;
                    workers[slot] = spawn_worker(cx, layout, held_present, settings, cache_store, stripe_store, spec_artifacts, items, &mut workers);
                }
            }
            if let Some(w) = workers[slot].as_mut()
                && let Some(idx) = pop_next(&mut queues, slot)
            {
                if w.to_child.write_all(&(idx as u32).to_le_bytes()).is_ok() {
                    w.in_flight = Some(idx);
                } else {
                    let dead = workers[slot].take().unwrap();
                    drop(dead.to_child);
                    drop(dead.from_child);
                    let _ = leap_sys::process::wait(dead.pid);
                }
            }
        }
    }

    // Signal shutdown and close all pipes before reaping so workers exit concurrently.
    let mut pids = Vec::new();
    for slot in &mut workers {
        if let Some(mut w) = slot.take() {
            let _ = w.to_child.write_all(&SHUTDOWN_SENTINEL.to_le_bytes());
            drop(w.to_child);
            drop(w.from_child);
            pids.push(w.pid);
        }
    }
    for pid in pids {
        let _ = leap_sys::process::wait(pid);
    }
    verdicts
}

#[cfg(test)]
mod tests {
    use super::*;

    fn mk_item(k: usize) -> VerifyItem {
        VerifyItem { k, last: 2, digest: [k as u8; 32] }
    }

    #[test]
    fn build_worker_queues_clusters_by_module_name_and_covers_all_items() {
        let names: Vec<String> = vec![
            "Dep.Core".into(),
            "Pkg.Z.One".into(),
            "Pkg.A.Two".into(),
            "Pkg.A.One".into(),
            "Pkg.B.One".into(),
            "Pkg.Z.Two".into(),
        ];
        let items = vec![mk_item(1), mk_item(2), mk_item(3), mk_item(4), mk_item(5)];
        let queues = build_worker_queues(&items, &names, 2);
        assert_eq!(queues.len(), 2);
        let q0: Vec<&str> = queues[0].iter().map(|&i| names[items[i].k].as_str()).collect();
        let q1: Vec<&str> = queues[1].iter().map(|&i| names[items[i].k].as_str()).collect();
        assert_eq!(q0, vec!["Pkg.A.One", "Pkg.A.Two", "Pkg.B.One"]);
        assert_eq!(q1, vec!["Pkg.Z.One", "Pkg.Z.Two"]);

        // Fewer items than workers caps the queue count to items.len().
        let small = build_worker_queues(&items[..2], &names, 8);
        assert_eq!(small.len(), 2);
        assert_eq!(small.iter().map(VecDeque::len).sum::<usize>(), 2);
    }

    #[test]
    fn confirm_topologically_propagates_failures_through_direct_hits_and_keeps_siblings() {
        // Layout: 0 = dep, 1 = A (verify), 2 = B (portable direct hit importing A), 3 = C (verify importing B),
        // 4 = Sib (verify importing dep only).
        let deps = 1;
        let published = vec![true, false, false, false, false];
        let imports = vec![
            vec![],
            vec![(0, "p")],
            vec![(1, "p")],
            vec![(2, "p")],
            vec![(0, "p")],
        ];
        let items = vec![mk_item(1), mk_item(3), mk_item(4)];
        let direct_hits = vec![2];

        // All succeed -> A, C, Sib all confirmed (through portable B).
        assert_eq!(
            confirm_topologically(&items, &direct_hits, &published, &imports, deps, &[true, true, true]),
            vec![true, true, true],
        );

        // A fails -> B is not confirmed -> C is NOT confirmed even though C speculatively returned true;
        // independent sibling Sib remains confirmed.
        assert_eq!(
            confirm_topologically(&items, &direct_hits, &published, &imports, deps, &[false, true, true]),
            vec![false, false, true],
        );
    }
}
