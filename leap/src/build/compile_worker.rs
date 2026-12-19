//! A module's compiler worker: a thread in the lane's process with an elaborator and a store of its own, opened on the
//! build's dependency snapshot and the module's imported build modules, which compiles the module's definitions off the
//! command thread. It shares the process's initialized Lean runtime ([`ProofRuntime`]) and nothing of the command
//! thread's native state: what it needs of the module arrives as packets.
#![forbid(unsafe_code)]
use super::artifacts::Artifacts;
use super::driver::Cx;
use crate::elab::lean_meta::ProofRuntime;
use std::path::PathBuf;
use std::sync::Arc;
use std::time::Instant;

thread_local! {
    static PLANNED: std::cell::RefCell<Option<(Seed, bool)>> = const { std::cell::RefCell::new(None) };
    static RUNNING: std::cell::RefCell<Option<(Instant, std::thread::JoinHandle<Result<Report, String>>)>> = const { std::cell::RefCell::new(None) };
}

/// Clears any unconsumed planned [`Seed`] on every exit from `module()` (including load and header errors) so a
/// failed module never leaks its seed to the next module built in the same lane process.
pub(super) struct PlannedGuard;

impl Drop for PlannedGuard {
    fn drop(&mut self) {
        PLANNED.with(|p| *p.borrow_mut() = None);
    }
}

/// A job, with where its result goes.
type Request = (crate::elab::lean_meta::CompileJob, std::sync::mpsc::Sender<Result<crate::elab::lean_meta::CompileDone, String>>);

/// Build-wide immutable data shared across every module's compiler-worker seed via `Arc` (constructed once before
/// forking lanes so per-module planning performs zero deep clones of module names or import lists).
pub(super) struct SharedSeed {
    pub(super) snap: PathBuf,
    pub(super) set_artifacts: PathBuf,
    pub(super) store: PathBuf,
    pub(super) names: Vec<String>,
    pub(super) imports: Vec<Vec<(usize, String)>>,
    pub(super) module_flags: Vec<bool>,
    pub(super) deps: usize,
}

/// What a lane knows of its module when it starts the module's worker.
pub(crate) struct Seed {
    pub(super) shared: Arc<SharedSeed>,
    pub(super) artifacts: Artifacts,
    pub(super) k: usize,
    pub(super) file: PathBuf,
    pub(super) settings: Option<String>,
}

/// The worker's start, phase by phase: wall seconds and this thread's instructions.
pub(super) struct Report {
    pub(super) phases: Vec<(&'static str, f64, u64)>,
    pub(super) restored: usize,
    pub(super) resident: (u64, u64),
    /// The process's resident memory when the worker started.
    pub(super) resident_before: (u64, u64),
    /// The runtime's install: wall seconds and instructions.
    pub(super) runtime: (f64, u64),
    /// Each job's wall seconds on the worker.
    pub(super) jobs: Vec<f64>,
}

impl Seed {
    /// The build modules module `k` imports, directly or not, in build order: those the worker restores.
    pub(super) fn closure(imports: &[Vec<(usize, String)>], deps: usize, k: usize) -> Vec<usize> {
        let mut seen = vec![false; imports.len()];
        let mut todo: Vec<usize> = imports[k].iter().map(|&(j, _)| j).collect();
        while let Some(j) = todo.pop() {
            if j < deps || std::mem::replace(&mut seen[j], true) { continue; }
            todo.extend(imports[j].iter().map(|&(i, _)| i));
        }
        (deps..imports.len()).filter(|&j| seen[j]).collect()
    }

    /// Start the worker's thread, on the command thread's Lean runtime as it is once the module's imports are
    /// initialized, and open its environment: the module's state up to its first command. The worker is kept for
    /// [`Seed::take`].
    pub(super) fn start(self, e: &mut crate::elab::Elab<crate::meta::Meta>) {
        let runtime = ProofRuntime::capture(e).expect("the command thread's Lean runtime");
        let verified_fns = runtime.verified_fn_count() as u32;
        let text = e.file_text.to_string();
        let started = Instant::now();
        let before = super::driver::resident();
        let (jobs, requests) = std::sync::mpsc::channel::<Request>();
        let worker = std::thread::Builder::new().name("Lean compile".into()).stack_size(crate::stack::STACK_BYTES)
            .spawn(move || self.serve(runtime, text, requests).map(|mut report| { report.resident_before = before; report }))
            .expect("start a compiler worker");
        crate::elab::lean_meta::attach_compile_worker(Box::new(move |job| {
            let (result, reply) = std::sync::mpsc::channel();
            // A worker that stopped drops the request: its reply is the receiver's disconnection.
            let _ = jobs.send((job, result));
            reply
        }), verified_fns);
        RUNNING.with(|r| *r.borrow_mut() = Some((started, worker)));
    }

    /// Open the worker's environment, then compile the jobs sent until the module ends.
    fn serve(self, runtime: ProofRuntime, text: String, requests: std::sync::mpsc::Receiver<Request>) -> Result<Report, String> {
        let at = (Instant::now(), crate::instr::raw());
        let installed = runtime.install();
        let install = (at.0.elapsed().as_secs_f64(), crate::instr::raw() - at.1);
        let opened = installed.and_then(|lifetime| self.open(text).map(|opened| (lifetime, opened)));
        let (lifetime, (mut cx, mut report)) = match opened {
            Ok(opened) => opened,
            Err(e) => {
                // The command thread's first job learns why.
                for (_, result) in requests { let _ = result.send(Err(e.clone())); }
                return Err(e);
            }
        };
        report.runtime = install;
        report.phases.insert(0, ("runtime", install.0, install.1));
        let mut transport = crate::elab::lean_meta::CompileWorkerTransport::default();
        for (job, result) in requests {
            let t = Instant::now();
            let done = cx.e.run_compile_job(job, &mut transport);
            report.jobs.push(t.elapsed().as_secs_f64());
            if result.send(done).is_err() { break; }
        }
        report.resident = super::driver::resident();
        drop(transport);
        drop(cx);
        drop(lifetime);
        Ok(report)
    }

    /// Keep the seed of the module the lane builds next. When `eager` is true, [`Seed::start_planned`] spawns the
    /// worker immediately after imports; otherwise it stays parked with zero cost until [`Seed::start_lazy`] fires
    /// mid-module. The returned [`PlannedGuard`] clears any unconsumed seed on every exit path.
    pub(super) fn plan(self, eager: bool) -> PlannedGuard {
        PLANNED.with(|p| *p.borrow_mut() = Some((self, eager)));
        PlannedGuard
    }

    /// Initialize per-module compile-worker tracking after imports and start the worker immediately when `eager`.
    pub(super) fn start_planned(e: &mut crate::elab::Elab<crate::meta::Meta>) {
        let state = PLANNED.with(|p| {
            let mut slot = p.borrow_mut();
            match slot.as_ref() {
                Some((_, true)) => slot.take().map(|(seed, _)| (Some(seed), false)),
                Some((_, false)) => Some((None, true)),
                None => None,
            }
        });
        match state {
            Some((Some(seed), _)) => {
                crate::elab::lean_meta::compile_begin_module(e, false);
                seed.start(e);
            }
            Some((None, true)) => {
                crate::elab::lean_meta::compile_begin_module(e, true);
            }
            _ => {
                crate::elab::lean_meta::compile_begin_module(e, false);
            }
        }
    }

    /// Spawn a parked lazy worker mid-module once the deterministic heavy-compile trigger fires.
    pub(crate) fn start_lazy(e: &mut crate::elab::Elab<crate::meta::Meta>) -> bool {
        if let Some((seed, _)) = PLANNED.with(|p| p.borrow_mut().take()) {
            seed.start(e);
            true
        } else {
            false
        }
    }

    /// The worker the module started, with when it started.
    pub(super) fn take() -> Option<(Instant, std::thread::JoinHandle<Result<Report, String>>)> {
        RUNNING.with(|r| r.borrow_mut().take())
    }

    fn open(self, text: String) -> Result<(Cx, Report), String> {
        let mut phases = Vec::new();
        let mut at = (Instant::now(), crate::instr::raw());
        let mut phase = |name: &'static str, phases: &mut Vec<(&'static str, f64, u64)>| {
            let now = (Instant::now(), crate::instr::raw());
            phases.push((name, (now.0 - at.0).as_secs_f64(), now.1 - at.1));
            at = now;
        };
        let mut m = crate::load_for_compile_worker(self.shared.snap.to_str().ok_or("a snapshot path in UTF-8")?, &self.shared.set_artifacts);
        phase("native environment", &mut phases);
        // The set's renames, interned before the module views as the build interns them: the views' cache names the
        // names that follow them.
        let set_data: Vec<super::deps::SetModuleData> = crate::json::from_slice_deep(
            &std::fs::read(self.shared.snap.join(super::driver::SET_DATA)).map_err(|e| format!("the set's module data: {e}"))?)
            .map_err(|e| format!("the set's module data: {e}"))?;
        let set_renames: rustc_hash::FxHashMap<u32, Vec<(crate::name::Name, crate::name::Name)>> =
            super::deps::renames(&set_data, &mut m.st.names).into_iter().enumerate()
                .filter(|(_, pairs)| !pairs.is_empty()).map(|(k, pairs)| (k as u32, pairs)).collect();
        let set_renamed = super::driver::visible_renames(&set_renames, |_| true);
        let set_renamed_stock = super::driver::renamed_stock(&set_renames);
        let mut modules = crate::modules::Modules::load_cached(&self.shared.snap, &mut m.st.names, &m.env);
        for k in self.shared.deps..self.shared.names.len() {
            let name = crate::meta::discr::parse_name(&mut m.st.names, &self.shared.names[k]);
            let imports: Vec<(u32, bool, bool, bool)> = self.shared.imports[k].iter()
                .map(|(j, f)| (*j as u32, f.contains('p'), f.contains('a'), f.contains('m'))).collect();
            modules.add_module(name, &imports, self.shared.module_flags[k]);
        }
        m.modules = Some(modules);
        m.info.cache_views(&self.shared.snap);
        m.info.plan_views(m.modules.as_ref().expect("the build's modules"), std::iter::once(self.k as u32));
        m.modules.as_mut().expect("the build's modules").clear_closures();
        phase("module views", &mut phases);
        let mut e = crate::elab::Elab::new(m);
        for data in &set_data { e.restore_recursion(&data.recursion); }
        drop(set_data);
        phase("set recursion", &mut phases);
        let mut cx = Cx::compiler(e, self.artifacts, set_renamed, set_renamed_stock);
        let closure = Self::closure(&self.shared.imports, self.shared.deps, self.k);
        for &j in &closure {
            let hash = cx.artifacts.hash(j);
            super::checkpoint::restore_artifact_from(&mut cx, &self.shared.store, j, &self.shared.names[j], &hash, false, true)
                .ok_or_else(|| format!("{}: its artifact is not this build's", self.shared.names[j]))?;
        }
        phase("imports", &mut phases);
        let name = super::driver::enter_module(&mut cx, &self.shared.names[self.k]);
        cx.e.new_file(name, self.shared.module_flags[self.k]);
        cx.e.file_text = std::rc::Rc::from(text.as_str());
        cx.e.file_lines = crate::parse::engine::line_starts(&text);
        let file = self.file.to_string_lossy().into_owned();
        crate::elab::lean_meta::begin_module(&mut cx.e, &file, &text, self.settings.as_deref())?;
        phase("module", &mut phases);
        let resident = super::driver::resident();
        Ok((cx, Report { phases, restored: closure.len(), resident, resident_before: (0, 0), runtime: (0.0, 0), jobs: Vec::new() }))
    }
}
