//! Pipelined direct-LLVM object compilation overlapped with elaboration on Linux.
//!
//! As the elaboration driver publishes each module's `.oleap` artifact to `progress.jsonl`,
//! `DirectLlvmPipeline` finalizes its `.o.world` delta in topological order and compiles its
//! dirty LLVM CGUs into the shared object cache using only spare cores the driver explicitly
//! reports it could run work on (not held back by memory, concurrent builds, or borrowed proof
//! slots) but has no ready elaboration work for, and up to `jobs` once elaboration ends.
//! Every cache key, `.o.world` record, CGU `.o` file, and `.o.meta` file is identical to
//! `try_direct_llvm_program`, so the final link step reuses all pipelined outputs directly
//! and finishes any remaining modules.
#![forbid(unsafe_code)]

use super::{
    BuildCfg, FileStamp, ObjectMeta, Plan, Workspace, compute_import_world_hash,
    compute_obj_inputs_hash, file_stamp, inspect_object_file, llvm, meta_objects_match,
    module_cgu_o_path, module_llvm_o_path, objects_dir, program_dir, remove_stale_module_objects,
};
use crate::artifact::{DirectImport, Hash};
use crate::build::plan::{Exe, ExeLinkSpec};
use lean_native::exe::CguSplitConfig;
use lean_native::exe_build::{CancelGroup, ExeCompileFlags};
use lean_native::exe_meta::{ExeName, ExeWorld, ModSet, ModuleWorldDelta};
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex, RwLock, mpsc};

struct PipeTask {
    name: String,
    exe_name: ExeName,
    runtime_only_mask: Option<u8>,
    o_path: PathBuf,
    meta_path: PathBuf,
    world_path: PathBuf,
    flags: ExeCompileFlags,
}

struct ReadyCompileInput {
    art_hash: Hash,
    art_path: PathBuf,
    direct: Vec<DirectImport>,
    closure: ModSet,
    uses_lean: bool,
    o_inputs_hash: Hash,
    prev_meta: Option<ObjectMeta>,
}

struct PipeCguItem {
    idx: usize,
    cgu_idx: usize,
    ll_ir: String,
    is_cold: bool,
}

struct PipeModState {
    total_cgus: usize,
    completed_cgus: usize,
    ll_hash: Hash,
    refused: Option<String>,
    failed: bool,
    cgu_stamps: Vec<Option<FileStamp>>,
}

struct PipeQueue {
    pending_modules: Vec<(u64, usize)>,
    pending_cgus: Vec<PipeCguItem>,
    running_workers: usize,
    emitting: usize,
    coord_done: bool,
    coord_stop: bool,
}

struct PipeWorld {
    world: ExeWorld,
    applied_art_hashes: Vec<Option<Hash>>,
}

/// Loaded `ExeWorld` and applied-module mask handed off from `DirectLlvmPipeline` to
/// `try_direct_llvm_program_inner` so a single build never loads the base world or already-applied
/// `.o.world` deltas twice.
pub(crate) struct PipelineHandoff {
    pub(crate) root: String,
    pub(crate) world: ExeWorld,
    pub(crate) applied_art_hashes: Vec<Option<Hash>>,
}

struct PipeShared {
    root: String,
    tasks: Vec<PipeTask>,
    needed_names: FxHashSet<String>,
    kit: PathBuf,
    symbols: BTreeMap<String, String>,
    compiler_id: [u8; 32],
    abi_sha256: String,
    jobs: usize,
    spare_cores: AtomicUsize,
    coord_stop: AtomicBool,
    cancel: CancelGroup,
    world: RwLock<Option<PipeWorld>>,
    compile_inputs: Vec<Mutex<Option<ReadyCompileInput>>>,
    mod_states: Vec<Mutex<Option<PipeModState>>>,
    queue: Mutex<PipeQueue>,
    cv: Condvar,
}

enum PipeEvent {
    Built {
        module: String,
        hash: Hash,
        path: PathBuf,
    },
    Wake,
}

pub(crate) struct DirectLlvmPipeline {
    tx: Option<mpsc::Sender<PipeEvent>>,
    shared: Arc<PipeShared>,
    coord: Option<std::thread::JoinHandle<()>>,
    workers: Vec<std::thread::JoinHandle<()>>,
    finished: bool,
}

impl DirectLlvmPipeline {
    /// Start a background direct-LLVM pipeline for the first eligible pure-Lean executable target
    /// in `plan.targets` when at least two modules in the build are uncached so object compilation
    /// can overlap with elaboration on spare cores.
    pub(super) fn start(
        programs: &super::Programs,
        ws: &Workspace,
        plan: &Plan,
        cfg: BuildCfg,
        uncached_names: &FxHashSet<&str>,
    ) -> Option<Self> {
        if uncached_names.len() < 2 {
            return None;
        }
        let jobs = cfg
            .jobs
            .unwrap_or_else(|| std::thread::available_parallelism().map_or(1, usize::from))
            .max(1);
        let kit = programs.kit.as_ref()?.clone();
        let mut chosen: Option<(&Exe, Vec<String>, Vec<ExeCompileFlags>)> = None;
        for target in &plan.targets {
            let Some(exe) = target.exe.as_ref() else {
                continue;
            };
            if programs.refused.contains_key(&exe.root) {
                continue;
            }
            let Some(needed) = programs.closures.get(&exe.root) else {
                continue;
            };
            if needed.len() < 2
                || !needed.iter().any(|m| uncached_names.contains(m.as_str()))
            {
                continue;
            }
            let Some(link): Option<&ExeLinkSpec> = exe.link.as_ref() else {
                continue;
            };
            if link.support_interpreter || link.shared_lean || link.has_extern_libs {
                continue;
            }
            let mut flags = Vec::with_capacity(needed.len());
            let mut ok = true;
            for name in needed {
                let Some(spec) = (if name == &exe.root {
                    Some(&link.root_native)
                } else {
                    programs.native_specs.get(name).and_then(|s| s.as_ref())
                }) else {
                    ok = false;
                    break;
                };
                if spec.backend_llvm
                    || spec.custom_native_facet.is_some()
                    || spec.has_link_inputs
                    || spec.pkg_bootstrap
                {
                    ok = false;
                    break;
                }
                flags.push(ExeCompileFlags::from_leanc_args(
                    spec.weak_leanc_args
                        .iter()
                        .chain(&spec.leanc_args)
                        .map(String::as_str),
                ));
            }
            if ok {
                chosen = Some((exe, needed.clone(), flags));
                break;
            }
        }
        let (exe, needed, mod_flags) = chosen?;

        let file = ws.exe_path(exe);
        let dir = program_dir(ws, &file);
        let ir_dir = dir.join("ir");
        let obj_dir = objects_dir(ws, false);
        let rt_obj_dir = objects_dir(ws, true);
        let rt_masks = programs.runtime_only_masks.get(&exe.root);
        let _ = std::fs::create_dir_all(&ir_dir);
        let _ = std::fs::create_dir_all(&obj_dir);
        if rt_masks.is_some_and(|m| !m.is_empty()) {
            let _ = std::fs::create_dir_all(&rt_obj_dir);
        }

        let compiler_id = lean_native::exe_build::exe_compiler_id();

        let mut tasks = Vec::with_capacity(needed.len());
        let mut idx_by_name: FxHashMap<String, usize> = FxHashMap::default();
        idx_by_name.reserve(needed.len());
        for (i, (name, flags)) in needed.into_iter().zip(mod_flags).enumerate() {
            let runtime_only_mask = rt_masks.and_then(|m| m.get(&name).copied());
            let use_obj_dir = if runtime_only_mask.is_some() { &rt_obj_dir } else { &obj_dir };
            let o_path = module_llvm_o_path(&ir_dir, use_obj_dir, &exe.root, &name);
            let meta_path = o_path.with_extension("o.meta");
            let world_path = o_path.with_extension("o.world");
            idx_by_name.insert(name.clone(), i);
            let exe_name = llvm::parse_module_name(&name);
            tasks.push(PipeTask {
                name,
                exe_name,
                runtime_only_mask,
                o_path,
                meta_path,
                world_path,
                flags,
            });
        }
        let n = tasks.len();
        let needed_names: FxHashSet<String> = idx_by_name.keys().cloned().collect();
        let shared = Arc::new(PipeShared {
            root: exe.root.clone(),
            tasks,
            needed_names,
            kit,
            symbols: programs.symbols.clone(),
            compiler_id,
            abi_sha256: programs.abi_sha256.clone(),
            jobs,
            spare_cores: AtomicUsize::new(0),
            coord_stop: AtomicBool::new(false),
            cancel: CancelGroup::new(),
            world: RwLock::new(None),
            compile_inputs: (0..n).map(|_| Mutex::new(None)).collect(),
            mod_states: (0..n).map(|_| Mutex::new(None)).collect(),
            queue: Mutex::new(PipeQueue {
                pending_modules: Vec::new(),
                pending_cgus: Vec::new(),
                running_workers: 0,
                emitting: 0,
                coord_done: false,
                coord_stop: false,
            }),
            cv: Condvar::new(),
        });

        let (tx, rx) = mpsc::channel::<PipeEvent>();
        let ws_base = ws.base.clone();
        let base_key = programs.base_key;
        let coord_shared = Arc::clone(&shared);
        let coord = std::thread::Builder::new()
            .name("leap-exe-coord".into())
            .spawn(move || {
                run_coordinator(coord_shared, idx_by_name, ws_base, base_key, rx);
            })
            .ok()?;

        let mut workers = Vec::with_capacity(jobs);
        for w in 0..jobs {
            let ws_shared = Arc::clone(&shared);
            if let Ok(h) = std::thread::Builder::new()
                .name(format!("leap-exe-w{w}"))
                .spawn(move || run_worker(ws_shared))
            {
                workers.push(h);
            }
        }
        if workers.is_empty() {
            shared.cancel.cancel();
            drop(tx);
            shared.cv.notify_all();
            let _ = coord.join();
            return None;
        }

        Some(Self {
            tx: Some(tx),
            shared,
            coord: Some(coord),
            workers,
            finished: false,
        })
    }

    /// Whether `module` belongs to this pipeline's executable closure.
    pub(crate) fn needs_module(&self, module: &str) -> bool {
        self.shared.needed_names.contains(module)
    }

    /// Seed modules already present in a base set or `UserCache` before the child build starts.
    pub(crate) fn seed_artifact(&self, module: &str, hash: Hash, path: PathBuf) {
        if !self.needs_module(module) {
            return;
        }
        if let Some(tx) = &self.tx {
            let _ = tx.send(PipeEvent::Built {
                module: module.to_owned(),
                hash,
                path,
            });
        }
    }

    /// Notify the pipeline that elaboration built `module` with artifact `hex_hash`.
    pub(crate) fn on_module_built_hex(
        &self,
        module: &str,
        hex_hash: &str,
        run_artifacts: &Path,
        user_store: &Path,
    ) {
        if !self.needs_module(module) {
            return;
        }
        let Some(hash) = parse_hex_hash(hex_hash) else {
            return;
        };
        let p_run = crate::artifact::path(run_artifacts, &hash);
        let path = if p_run.is_file() {
            p_run
        } else {
            let p_user = crate::artifact::path(user_store, &hash);
            if p_user.is_file() {
                p_user
            } else {
                return;
            }
        };
        self.seed_artifact(module, hash, path);
    }

    /// Update the live count of spare cores the elaboration driver can lend to LLVM CGU workers.
    pub(crate) fn set_spare_cores(&self, spare: usize) {
        let prev = self.shared.spare_cores.swap(spare, Ordering::AcqRel);
        if prev != spare {
            if prev == 0
                && spare > 0
                && let Some(tx) = &self.tx
            {
                let _ = tx.send(PipeEvent::Wake);
            }
            let _g = self.shared.queue.lock().unwrap();
            self.shared.cv.notify_all();
        }
    }

    /// Abort any remaining background compilation (killing in-flight `opt`/`llc` subprocesses)
    /// and join all pipeline threads.
    pub(crate) fn cancel(&mut self) {
        if self.finished {
            return;
        }
        self.finished = true;
        self.shared.coord_stop.store(true, Ordering::Release);
        self.shared.cancel.cancel();
        self.tx.take();
        {
            let mut q = self.shared.queue.lock().unwrap();
            q.coord_stop = true;
            q.pending_modules.clear();
            q.pending_cgus.clear();
            self.shared.cv.notify_all();
        }
        self.join_all();
    }

    /// Stop queueing new modules, let any already-emitted in-flight CGUs finish at full
    /// concurrency so their `.o.meta` files land cleanly, join all threads, and hand off the
    /// loaded `ExeWorld` (if any) to the final link path.
    pub(crate) fn stop_for_link(mut self) -> Option<PipelineHandoff> {
        if self.finished {
            return None;
        }
        self.finished = true;
        self.shared.coord_stop.store(true, Ordering::Release);
        self.tx.take();
        {
            let mut q = self.shared.queue.lock().unwrap();
            q.coord_stop = true;
            q.pending_modules.clear();
            self.shared
                .spare_cores
                .store(self.shared.jobs, Ordering::Release);
            self.shared.cv.notify_all();
        }
        self.join_all();
        let pw = self.shared.world.write().unwrap().take()?;
        Some(PipelineHandoff {
            root: self.shared.root.clone(),
            world: pw.world,
            applied_art_hashes: pw.applied_art_hashes,
        })
    }

    fn join_all(&mut self) {
        if let Some(h) = self.coord.take() {
            let _ = h.join();
        }
        for h in self.workers.drain(..) {
            let _ = h.join();
        }
    }
}

impl Drop for DirectLlvmPipeline {
    fn drop(&mut self) {
        if !self.finished {
            self.cancel();
        }
    }
}

fn parse_hex_hash(s: &str) -> Option<Hash> {
    if s.len() != 64 {
        return None;
    }
    let mut out = [0u8; 32];
    let bytes = s.as_bytes();
    let hex_val = |b: u8| -> Option<u8> {
        match b {
            b'0'..=b'9' => Some(b - b'0'),
            b'a'..=b'f' => Some(b - b'a' + 10),
            b'A'..=b'F' => Some(b - b'A' + 10),
            _ => None,
        }
    };
    for i in 0..32 {
        out[i] = (hex_val(bytes[2 * i])? << 4) | hex_val(bytes[2 * i + 1])?;
    }
    Some(out)
}

fn run_coordinator(
    shared: Arc<PipeShared>,
    idx_by_name: FxHashMap<String, usize>,
    ws_base: PathBuf,
    base_key: Hash,
    rx: mpsc::Receiver<PipeEvent>,
) {
    let base_manifest = crate::build::deps::SetManifest::load(&ws_base);
    let base_modules: FxHashSet<&str> = base_manifest
        .modules
        .iter()
        .map(|(n, _)| n.as_str())
        .collect();
    let n = shared.tasks.len();

    struct Arrived {
        hash: Hash,
        path: PathBuf,
        probed: llvm::ProbedModule,
    }

    let mut arrived: Vec<Option<Arrived>> = (0..n).map(|_| None).collect();
    let mut finalized: Vec<bool> = vec![false; n];
    let mut finalized_order: Vec<usize> = Vec::with_capacity(n);
    let mut direct_imports: Vec<Vec<DirectImport>> = vec![Vec::new(); n];
    let mut import_closures: Vec<ModSet> = vec![ModSet::default(); n];
    let mut mod_world_hash: FxHashMap<&str, Hash> = FxHashMap::default();
    let mut cached_world_info: Vec<Option<(u64, Hash)>> = vec![None; n];
    let mut applied_to_world: Vec<bool> = vec![false; n];
    let mut mod_uses_lean: Vec<Option<bool>> = vec![None; n];
    let mut waiting: Vec<usize> = Vec::new();
    let mut world_loaded = false;

    let ensure_world_ready = |world_loaded: &mut bool,
                              applied_to_world: &mut [bool],
                              mod_uses_lean: &mut [Option<bool>],
                              finalized_order: &[usize],
                              direct_imports: &[Vec<DirectImport>],
                              cached_world_info: &[Option<(u64, Hash)>],
                              arrived_paths: &[Option<(Hash, PathBuf)>],
                              import_closures: &[ModSet]|
     -> bool {
        if shared.cancel.is_cancelled() || shared.coord_stop.load(Ordering::Acquire) {
            return false;
        }
        if !*world_loaded {
            let Ok(mut w) = llvm::load_base_world(&ws_base, &base_key, shared.jobs) else {
                return false;
            };
            for (i, t) in shared.tasks.iter().enumerate() {
                let id = w.intern_module(&t.exe_name);
                debug_assert_eq!(id, i as u32);
            }
            *shared.world.write().unwrap() = Some(PipeWorld {
                world: w,
                applied_art_hashes: vec![None; n],
            });
            *world_loaded = true;
        }
        if shared.cancel.is_cancelled() || shared.coord_stop.load(Ordering::Acquire) {
            return false;
        }
        let to_load: Vec<usize> = finalized_order
            .iter()
            .copied()
            .filter(|&prev_idx| !applied_to_world[prev_idx] && cached_world_info[prev_idx].is_some())
            .collect();
        let mut loaded_deltas: FxHashMap<usize, ModuleWorldDelta> = FxHashMap::default();
        let max_workers = shared.spare_cores.load(Ordering::Acquire).clamp(1, 4);
        if to_load.len() > 1 && max_workers > 1 {
            let next = AtomicUsize::new(0);
            let worker_count = max_workers.min(to_load.len());
            let results = Mutex::new(Vec::with_capacity(to_load.len()));
            leap_sys::process::scope(|s| {
                for _ in 0..worker_count {
                    s.spawn(|| {
                        let mut local = Vec::new();
                        loop {
                            let p = next.fetch_add(1, Ordering::Relaxed);
                            if p >= to_load.len()
                                || shared.cancel.is_cancelled()
                                || shared.coord_stop.load(Ordering::Acquire)
                            {
                                break;
                            }
                            let idx = to_load[p];
                            let (off, dh) = cached_world_info[idx].expect("cached");
                            let t = &shared.tasks[idx];
                            if let Some(d) = llvm::load_cached_module_delta(&t.world_path, off, &dh) {
                                local.push((idx, d));
                            }
                        }
                        results.lock().unwrap().extend(local);
                    });
                }
            });
            for (idx, d) in results.into_inner().unwrap() {
                loaded_deltas.insert(idx, d);
            }
        }
        if !loaded_deltas.is_empty() {
            let additional: usize = loaded_deltas.values().map(|d| d.ir_decls.len()).sum();
            let mut guard = shared.world.write().unwrap();
            if let Some(pw) = guard.as_mut() {
                pw.world.reserve_decls(additional);
            }
        }
        for &prev_idx in finalized_order {
            if shared.cancel.is_cancelled() || shared.coord_stop.load(Ordering::Acquire) {
                return false;
            }
            if !applied_to_world[prev_idx]
                && let Some((off, dh)) = cached_world_info[prev_idx]
            {
                let t = &shared.tasks[prev_idx];
                let delta = loaded_deltas
                    .remove(&prev_idx)
                    .or_else(|| llvm::load_cached_module_delta(&t.world_path, off, &dh))
                    .or_else(|| {
                        let (h, p) = arrived_paths[prev_idx].as_ref()?;
                        let guard = shared.world.read().unwrap();
                        let pw = guard.as_ref()?;
                        llvm::extract_delta_for_world(
                            p,
                            h,
                            &t.name,
                            &pw.world,
                            &import_closures[prev_idx],
                        )
                        .ok()
                    });
                let Some(d) = delta else {
                    return false;
                };
                let mut guard = shared.world.write().unwrap();
                if let Some(pw) = guard.as_mut() {
                    pw.world.apply_delta_owned(d, false);
                    pw.applied_art_hashes[prev_idx] =
                        arrived_paths[prev_idx].as_ref().map(|(h, _)| *h);
                    applied_to_world[prev_idx] = true;
                }
            }
            if mod_uses_lean[prev_idx].is_none() {
                let guard = shared.world.read().unwrap();
                let pw = guard.as_ref().expect("world loaded");
                let ul = direct_imports[prev_idx].iter().any(|imp| {
                    if imp.meta {
                        return false;
                    }
                    let im = llvm::parse_module_name(&imp.module);
                    im.is_in_namespace("Lean")
                        || idx_by_name.get(imp.module.as_str()).map_or_else(
                            || pw.world.base_uses_lean(&im),
                            |&dep| mod_uses_lean[dep].unwrap_or(false),
                        )
                });
                mod_uses_lean[prev_idx] = Some(ul);
            }
        }
        true
    };

    struct DirtyPending {
        idx: usize,
        art_hash: Hash,
        art_path: PathBuf,
        closure: ModSet,
        o_inputs_hash: Hash,
        prev_meta: Option<ObjectMeta>,
    }

    let mut arrived_paths: Vec<Option<(Hash, PathBuf)>> = vec![None; n];
    let mut dirty_waiting: Vec<DirtyPending> = Vec::new();

    for ev in rx {
        if shared.cancel.is_cancelled() || shared.coord_stop.load(Ordering::Acquire) {
            break;
        }
        if let PipeEvent::Built { module, hash, path } = ev
            && let Some(&idx) = idx_by_name.get(&module)
            && !finalized[idx]
            && arrived[idx].is_none()
        {
            let t = &shared.tasks[idx];
            if let Ok(probed) = llvm::probe_module_delta_and_imports(
                &path,
                &hash,
                &shared.compiler_id,
                &t.world_path,
            ) {
                arrived_paths[idx] = Some((hash, path.clone()));
                arrived[idx] = Some(Arrived { hash, path, probed });
                waiting.push(idx);
            }
        }

        // Drain all arrived modules whose non-base direct imports have finalized. Cached
        // `.o.world` hits advance without loading `ExeWorld`; `.o.world` misses wait until
        // `spare_cores > 0` so memory-constrained builds never load `ExeWorld` during elaboration.
        loop {
            let mut progressed = false;
            let mut i = 0;
            while i < waiting.len() {
                if shared.cancel.is_cancelled() || shared.coord_stop.load(Ordering::Acquire) {
                    break;
                }
                let cand = waiting[i];
                let t = &shared.tasks[cand];
                let skip_meta = t.runtime_only_mask.is_some();
                let ready = arrived[cand].as_ref().is_some_and(|a| {
                    a.probed.direct.iter().all(|imp| {
                        (skip_meta && imp.meta)
                            || base_modules.contains(imp.module.as_str())
                            || idx_by_name
                                .get(imp.module.as_str())
                                .is_some_and(|&dep| finalized[dep])
                    })
                });
                if !ready {
                    i += 1;
                    continue;
                }
                let Ok(iwh) = compute_import_world_hash(
                    &base_key,
                    &t.name,
                    &arrived[cand].as_ref().expect("arrived").probed.direct,
                    &mod_world_hash,
                    &base_modules,
                    skip_meta,
                ) else {
                    waiting.swap_remove(i);
                    arrived[cand] = None;
                    continue;
                };
                let is_world_hit = arrived[cand]
                    .as_ref()
                    .and_then(|a| a.probed.cached.as_ref())
                    .is_some_and(|c| c.import_world_hash == iwh);
                if !is_world_hit && shared.spare_cores.load(Ordering::Acquire) == 0 {
                    i += 1;
                    continue;
                }
                waiting.swap_remove(i);
                let arr = arrived[cand].take().expect("arrived");

                let mut closure = ModSet::default();
                for imp in &arr.probed.direct {
                    if skip_meta && imp.meta {
                        continue;
                    }
                    if let Some(&dep) = idx_by_name.get(imp.module.as_str()) {
                        closure.insert(dep as u32);
                        closure.union_with(&import_closures[dep]);
                    }
                }

                let (delta_hash, content_hash, fresh_delta): (Hash, Hash, Option<ModuleWorldDelta>) =
                    if let Some(cached) = arr.probed.cached
                        && cached.import_world_hash == iwh
                    {
                        cached_world_info[cand] = Some((arr.probed.delta_offset, cached.delta_hash));
                        (cached.delta_hash, cached.content_hash, None)
                    } else {
                        if !ensure_world_ready(
                            &mut world_loaded,
                            &mut applied_to_world,
                            &mut mod_uses_lean,
                            &finalized_order,
                            &direct_imports,
                            &cached_world_info,
                            &arrived_paths,
                            &import_closures,
                        ) {
                            continue;
                        }
                        let res = {
                            let guard = shared.world.read().unwrap();
                            let Some(pw) = guard.as_ref() else {
                                continue;
                            };
                            llvm::finalize_and_cache_module_delta(
                                &arr.path,
                                &arr.hash,
                                arr.probed.content_hash,
                                &t.name,
                                &shared.compiler_id,
                                iwh,
                                &pw.world,
                                &closure,
                                &t.world_path,
                            )
                        };
                        let Ok((delta, dh, ch)) = res else {
                            continue;
                        };
                        (dh, ch, Some(delta))
                    };

                if let Some(delta) = fresh_delta {
                    let mut guard = shared.world.write().unwrap();
                    if let Some(pw) = guard.as_mut() {
                        pw.world.apply_delta_owned(delta, false);
                        pw.applied_art_hashes[cand] = Some(arr.hash);
                        applied_to_world[cand] = true;
                    }
                }

                let mut mh = blake3::Hasher::new();
                mh.update(&delta_hash);
                mh.update(&iwh);
                mod_world_hash.insert(t.name.as_str(), mh.finalize().into());
                import_closures[cand] = closure.clone();
                direct_imports[cand] = arr.probed.direct;
                finalized[cand] = true;
                finalized_order.push(cand);
                progressed = true;

                let o_inputs_hash = compute_obj_inputs_hash(
                    &shared.compiler_id,
                    &base_key,
                    &shared.abi_sha256,
                    &content_hash,
                    &iwh,
                    false,
                    t.runtime_only_mask,
                    &t.flags,
                );
                let prev_meta = if let Ok(bytes) = std::fs::read(&t.meta_path)
                    && let Ok(meta) = serde_json::from_slice::<ObjectMeta>(&bytes)
                    && meta_objects_match(&t.o_path, &meta)
                {
                    if meta.inputs_hash == o_inputs_hash {
                        continue;
                    }
                    Some(meta)
                } else {
                    None
                };

                dirty_waiting.push(DirtyPending {
                    idx: cand,
                    art_hash: arr.hash,
                    art_path: arr.path,
                    closure,
                    o_inputs_hash,
                    prev_meta,
                });
            }
            if !progressed {
                break;
            }
        }

        if shared.spare_cores.load(Ordering::Acquire) > 0
            && !dirty_waiting.is_empty()
            && !shared.cancel.is_cancelled()
            && !shared.coord_stop.load(Ordering::Acquire)
            && ensure_world_ready(
                &mut world_loaded,
                &mut applied_to_world,
                &mut mod_uses_lean,
                &finalized_order,
                &direct_imports,
                &cached_world_info,
                &arrived_paths,
                &import_closures,
            )
        {
            for dp in dirty_waiting.drain(..) {
                let uses_lean = mod_uses_lean[dp.idx].unwrap_or(false);
                let art_sz = std::fs::metadata(&dp.art_path).map_or(0, |m| m.len());
                *shared.compile_inputs[dp.idx].lock().unwrap() = Some(ReadyCompileInput {
                    art_hash: dp.art_hash,
                    art_path: dp.art_path,
                    direct: direct_imports[dp.idx].clone(),
                    closure: dp.closure,
                    uses_lean,
                    o_inputs_hash: dp.o_inputs_hash,
                    prev_meta: dp.prev_meta,
                });
                let mut q = shared.queue.lock().unwrap();
                if !q.coord_stop && !shared.cancel.is_cancelled() {
                    q.pending_modules.push((art_sz, dp.idx));
                    q.pending_modules.sort_unstable_by_key(|&(sz, _)| sz);
                    shared.cv.notify_all();
                }
            }
        }
    }

    {
        let mut q = shared.queue.lock().unwrap();
        q.coord_done = true;
        shared.cv.notify_all();
    }
}

fn compile_pipe_cgu(shared: &PipeShared, item: PipeCguItem) {
    let t = &shared.tasks[item.idx];
    let total_cgus = match shared.mod_states[item.idx].lock().unwrap().as_ref() {
        Some(st) => st.total_cgus,
        None => return,
    };
    let single_target = total_cgus == 1;
    let final_path = if single_target {
        t.o_path.clone()
    } else {
        module_cgu_o_path(&t.o_path, item.cgu_idx)
    };
    let o_tmp = final_path.with_extension(format!(
        "cgu{}.o.tmp.{}",
        item.cgu_idx,
        leap_sys::fs::unique_name()
    ));

    let compile_res = lean_native::exe_build::compile_cgu_ll_to_obj_cancelable(
        item.ll_ir,
        item.is_cold,
        &o_tmp,
        &t.flags,
        Some(&shared.cancel),
    );

    let mut failed = false;
    let mut cgu_refused: Option<String> = None;
    let mut cgu_stamp = None;
    match compile_res {
        Err(_) => {
            let _ = std::fs::remove_file(&o_tmp);
            failed = true;
        }
        Ok(()) => match inspect_object_file(&shared.kit, &o_tmp, &shared.symbols) {
            Err(_) => {
                let _ = std::fs::remove_file(&o_tmp);
                failed = true;
            }
            Ok(r) => {
                cgu_refused = r;
                if std::fs::rename(&o_tmp, &final_path).is_err() {
                    let _ = std::fs::remove_file(&o_tmp);
                    failed = true;
                } else {
                    cgu_stamp = file_stamp(&final_path);
                }
            }
        },
    }

    let mut st_guard = shared.mod_states[item.idx].lock().unwrap();
    let Some(st) = st_guard.as_mut() else {
        return;
    };
    if failed {
        st.failed = true;
    }
    if st.refused.is_none() && cgu_refused.is_some() {
        st.refused = cgu_refused;
    }
    if let Some(stamp) = cgu_stamp {
        st.cgu_stamps[item.cgu_idx] = Some(stamp);
    }
    st.completed_cgus += 1;
    if st.completed_cgus < st.total_cgus {
        return;
    }
    if st.failed {
        return;
    }
    let Some(input) = shared.compile_inputs[item.idx].lock().unwrap().take() else {
        return;
    };
    let prev_cgu_count = input.prev_meta.as_ref().map_or(0, |m| m.cgu_stamps.len());
    if single_target {
        remove_stale_module_objects(&t.o_path, prev_cgu_count, 0);
        if let Some(o_stamp) = st.cgu_stamps[0]
            && let Ok(meta_bytes) = serde_json::to_vec(&ObjectMeta {
                inputs_hash: input.o_inputs_hash,
                o_stamp,
                cgu_stamps: Vec::new(),
                refused: st.refused.clone(),
                ll_hash: Some(st.ll_hash),
            })
        {
            let _ = crate::cli::write_atomic(&t.meta_path, &meta_bytes);
        }
    } else {
        let new_count = st.total_cgus;
        remove_stale_module_objects(&t.o_path, prev_cgu_count, new_count);
        if st.cgu_stamps.iter().all(Option::is_some) {
            let stamps: Vec<_> = st.cgu_stamps.iter().map(|s| s.unwrap()).collect();
            if let Ok(meta_bytes) = serde_json::to_vec(&ObjectMeta {
                inputs_hash: input.o_inputs_hash,
                o_stamp: stamps[0],
                cgu_stamps: stamps,
                refused: st.refused.clone(),
                ll_hash: Some(st.ll_hash),
            }) {
                let _ = crate::cli::write_atomic(&t.meta_path, &meta_bytes);
            }
        }
    }
}

fn run_worker(shared: Arc<PipeShared>) {
    loop {
        let next_work = {
            let mut q = shared.queue.lock().unwrap();
            loop {
                if shared.cancel.is_cancelled() {
                    break None;
                }
                let allowed = shared.spare_cores.load(Ordering::Acquire).min(shared.jobs);
                if q.running_workers < allowed {
                    if let Some(item) = q.pending_cgus.pop() {
                        q.running_workers += 1;
                        break Some(Err(item));
                    }
                    if !q.coord_stop
                        && let Some((_, idx)) = q.pending_modules.pop()
                    {
                        q.running_workers += 1;
                        q.emitting += 1;
                        break Some(Ok(idx));
                    }
                }
                if (q.coord_done || q.coord_stop)
                    && q.pending_cgus.is_empty()
                    && (q.coord_stop || q.pending_modules.is_empty())
                    && q.emitting == 0
                {
                    break None;
                }
                q = shared.cv.wait(q).unwrap();
            }
        };

        match next_work {
            None => break,
            Some(Err(item)) => {
                compile_pipe_cgu(&shared, item);
                let mut q = shared.queue.lock().unwrap();
                q.running_workers -= 1;
                shared.cv.notify_all();
            }
            Some(Ok(idx)) => {
                let t = &shared.tasks[idx];
                let mut first_item: Option<PipeCguItem> = None;
                let mut rest_items: Vec<PipeCguItem> = Vec::new();
                if let Some(parent) = t.o_path.parent() {
                    let _ = std::fs::create_dir_all(parent);
                }
                let input_opt = shared.compile_inputs[idx].lock().unwrap().as_ref().map(|inp| {
                    (
                        inp.art_hash,
                        inp.art_path.clone(),
                        inp.direct.clone(),
                        inp.closure.clone(),
                        inp.uses_lean,
                        inp.o_inputs_hash,
                        inp.prev_meta.as_ref().and_then(|m| m.ll_hash),
                    )
                });
                if let Some((art_hash, art_path, direct, closure, uses_lean, o_inputs_hash, prev_ll_hash)) =
                    input_opt
                {
                    let split_cfg =
                        CguSplitConfig::for_opt_level(t.flags.opt_level.as_deref());
                    let emit_res = {
                        let guard = shared.world.read().unwrap();
                        guard.as_ref().map(|pw| {
                            llvm::emit_module_from_artifact(
                                &art_path,
                                &art_hash,
                                &t.name,
                                &direct,
                                uses_lean,
                                &closure,
                                t.runtime_only_mask,
                                &pw.world,
                                &shared.compiler_id,
                                &shared.abi_sha256,
                                &t.flags,
                                split_cfg,
                                prev_ll_hash,
                            )
                        })
                    };
                    match emit_res {
                        Some(Ok(llvm::EmitArtifact::Ready {
                            cgus,
                            c_src: None,
                            ir_refs,
                            ll_hash,
                        })) => {
                            let ir_refused = ir_refs.iter().find_map(|sym| {
                                shared
                                    .symbols
                                    .get(sym)
                                    .map(|r| format!("{} references {r}", t.name))
                            });
                            let n = cgus.len();
                            *shared.mod_states[idx].lock().unwrap() = Some(PipeModState {
                                total_cgus: n,
                                completed_cgus: 0,
                                ll_hash,
                                refused: ir_refused,
                                failed: false,
                                cgu_stamps: vec![None; n],
                            });
                            let mut items: Vec<PipeCguItem> = cgus
                                .into_iter()
                                .enumerate()
                                .map(|(cgu_idx, cgu)| PipeCguItem {
                                    idx,
                                    cgu_idx,
                                    ll_ir: cgu.ll_ir,
                                    is_cold: cgu.is_cold,
                                })
                                .collect();
                            items.sort_by_key(|it| it.ll_ir.len());
                            first_item = items.pop();
                            rest_items = items;
                        }
                        Some(Ok(llvm::EmitArtifact::Reused(ll_hash))) => {
                            if let Some(inp) = shared.compile_inputs[idx].lock().unwrap().take()
                                && let Some(prev) = inp.prev_meta
                                && let Ok(meta_bytes) = serde_json::to_vec(&ObjectMeta {
                                    inputs_hash: o_inputs_hash,
                                    o_stamp: prev.o_stamp,
                                    cgu_stamps: prev.cgu_stamps,
                                    refused: prev.refused,
                                    ll_hash: Some(ll_hash),
                                })
                            {
                                let _ = crate::cli::write_atomic(&t.meta_path, &meta_bytes);
                            }
                        }
                        _ => {
                            // Inline C shims, refusals, or transient errors fall back cleanly to
                            // `try_direct_llvm_program` at publish time.
                            let _ = shared.compile_inputs[idx].lock().unwrap().take();
                        }
                    }
                }
                {
                    let mut q = shared.queue.lock().unwrap();
                    q.emitting -= 1;
                    if !rest_items.is_empty() && !shared.cancel.is_cancelled() {
                        q.pending_cgus.extend(rest_items);
                        q.pending_cgus.sort_by_key(|it| it.ll_ir.len());
                    }
                    if first_item.is_none() {
                        q.running_workers -= 1;
                    }
                    shared.cv.notify_all();
                }
                if let Some(item) = first_item {
                    compile_pipe_cgu(&shared, item);
                    let mut q = shared.queue.lock().unwrap();
                    q.running_workers -= 1;
                    shared.cv.notify_all();
                }
            }
        }
    }
}
