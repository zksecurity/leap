//! One thread-owned elaborator for declaration bodies in a module.
#![forbid(unsafe_code)]
use super::Elab;
#[cfg(test)]
use super::lean_meta::ProofRuntime;
use crate::meta::Meta;
use std::sync::mpsc::{Receiver, channel};
use std::thread::{Builder, JoinHandle};

#[derive(Default)]
pub(super) struct WorkerCursor {
    pub step: usize,
    /// Only the producing proof's immediate continuation may read this state.
    pub lint_context: Option<super::proof_pool::LocalLintContext>,
    /// One entry per remapped node, in the order the command thread assigned its ID.
    pub remapped_nodes: Vec<lean_rt::obj::Obj>,
}

type Action = Box<dyn FnOnce(&mut Elab<Meta>, &mut WorkerCursor) + Send>;

enum Job {
    Proof(Action, ProofGroup),
    Lint(Action),
}

/// A command's last proof can run its linter without blocking a second
/// worker or moving a worker back to an earlier environment.
#[derive(Clone, Default)]
pub(super) struct ProofGroup(Arc<Mutex<Producers>>);

#[derive(Default)]
struct Producers {
    pending: usize,
    lint: Option<Action>,
}

impl ProofGroup {
    fn complete(self) -> Option<Job> {
        let mut group = self.0.lock().expect("proof group lock");
        group.pending -= 1;
        if group.pending == 0 { group.lint.take().map(Job::Lint) } else { None }
    }
}

/// A single worker for tests of runtime bootstrap and graph transport.
#[cfg(test)]
pub(super) struct ProofWorker(ProofPool);

#[cfg(test)]
impl ProofWorker {
    pub(super) fn start<D: 'static>(
        bootstrap: impl FnOnce() -> Result<(Elab<Meta>, D), String> + Send + 'static,
    ) -> Result<Self, String> {
        let mut pool = ProofPool::new(1);
        let (ready, started) = channel();
        pool.spawn_worker(move || {
            let result = bootstrap();
            let _ = ready.send(result.as_ref().map(|_| ()).map_err(Clone::clone));
            result
        })?;
        started.recv().map_err(|_| "the proof worker stopped during startup".to_string())??;
        Ok(Self(pool))
    }

    pub(super) fn start_native(
        runtime: ProofRuntime,
        bootstrap: impl FnOnce() -> Elab<Meta> + Send + 'static,
    ) -> Result<Self, String> {
        Self::start(move || {
            let lifetime = runtime.install()?;
            Ok((bootstrap(), lifetime))
        })
    }

    pub(super) fn submit<T: Send + 'static>(
        &self,
        work: impl FnOnce(&mut Elab<Meta>) -> T + Send + 'static,
    ) -> Result<Receiver<T>, String> {
        self.0.submit_lint(ProofGroup::default(), move |elab, _| work(elab))
    }
}

use std::collections::VecDeque;
use std::sync::{Arc, Condvar, Mutex};

struct PoolQueue {
    jobs: VecDeque<Job>,
    /// Queued and running jobs. A proof and its immediate continuation
    /// occupy just one worker until both finish.
    outstanding: usize,
    closed: bool,
    failure: Option<String>,
}

/// A queued sender lives in the pool, even when its only worker exits.
/// Disconnect the queue on failure so the command thread can finish
/// collecting the replies and join the workers.
struct WorkerGuard<'a>(&'a (Mutex<PoolQueue>, Condvar));

impl WorkerGuard<'_> {
    fn fail(&self, error: String) {
        let (lock, cv) = self.0;
        let mut q = lock.lock().unwrap_or_else(|e| e.into_inner());
        q.failure.get_or_insert(error);
        q.closed = true;
        let jobs = std::mem::take(&mut q.jobs);
        cv.notify_all();
        drop(q);
        drop(jobs);
    }
}

impl Drop for WorkerGuard<'_> {
    fn drop(&mut self) {
        if std::thread::panicking() {
            self.fail("proof worker panicked".into());
        }
    }
}

/// Multi-worker pool for intra-module proof bodies and stateless frontend linters.
/// Workers initialize lazily and take jobs from a FIFO so each sees commands in source order.
pub(super) struct ProofPool {
    queue: Arc<(Mutex<PoolQueue>, Condvar)>,
    max_workers: usize,
    threads: Vec<JoinHandle<Result<(lean_rt::prims::io::Observed, bool), String>>>,
    worker_steps: Vec<Arc<std::sync::atomic::AtomicUsize>>,
}

impl ProofPool {
    pub(super) fn new(max_workers: usize) -> Self {
        Self {
            queue: Arc::new((Mutex::new(PoolQueue { jobs: VecDeque::new(), outstanding: 0, closed: false, failure: None }), Condvar::new())),
            max_workers: max_workers.max(1),
            threads: Vec::new(),
            worker_steps: Vec::new(),
        }
    }

    pub(super) fn needs_worker(&self) -> bool {
        if self.threads.len() >= self.max_workers {
            return false;
        }
        let q = self.queue.0.lock().expect("proof pool lock");
        q.outstanding >= self.threads.len()
    }

    pub(super) fn spawn_worker<D: 'static>(
        &mut self,
        bootstrap: impl FnOnce() -> Result<(Elab<Meta>, D), String> + Send + 'static,
    ) -> Result<(), String> {
        let queue = Arc::clone(&self.queue);
        let idx = self.threads.len();
        let step_progress = Arc::new(std::sync::atomic::AtomicUsize::new(0));
        let worker_step = Arc::clone(&step_progress);
        let returns = lean_rt::obj::cell_returns();
        let handle = Builder::new()
            .name(format!("Lean proof-{idx}"))
            .stack_size(crate::stack::STACK_BYTES)
            .spawn(move || {
                let guard = WorkerGuard(&queue);
                lean_rt::obj::return_cells_to(returns);
                let (mut elab, lifetime) = match bootstrap() {
                    Ok(started) => started,
                    Err(error) => {
                        guard.fail(error.clone());
                        return Err(error);
                    }
                };
                super::lean_meta::record_file_reads(&mut elab);
                let mut cursor = WorkerCursor::default();
                let (lock, cv) = &*queue;
                let mut next = None;
                loop {
                    let job = next.take().or_else(|| {
                        let mut q = lock.lock().expect("proof pool lock");
                        loop {
                            if let Some(job) = q.jobs.pop_front() {
                                break Some(job);
                            }
                            if q.closed {
                                break None;
                            }
                            q = cv.wait(q).expect("proof pool condvar");
                        }
                    });
                    let Some(job) = job else { break };
                    match job {
                        Job::Proof(run, group) => {
                            run(&mut elab, &mut cursor);
                            next = group.complete();
                        }
                        Job::Lint(run) => run(&mut elab, &mut cursor),
                    }
                    worker_step.store(cursor.step, std::sync::atomic::Ordering::Release);
                    // reset releases scratch pages and sweeps the free lists
                    // at geometric intervals as the small-object heap grows.
                    elab.reset();
                    crate::elab::lean_meta::trim_worker_caches(&mut elab);
                    if next.is_none() {
                        lock.lock().expect("proof pool lock").outstanding -= 1;
                    }
                }
                let observed = super::lean_meta::with_proof_runtime(&mut elab, |rt| {
                    rt.io.take_observed().map(|o| (o, rt.file_name_observed()))
                }).flatten().ok_or_else(|| "missing proof runtime observations".to_string());
                // Once the worker exits, no thread can reclaim its chunks.
                // Release the local roots before the last free-list sweep.
                drop(cursor);
                drop(elab);
                drop(lifetime);
                lean_rt::obj::reclaim_unused_small_objects_now();
                observed
            })
            .map_err(|e| format!("spawning proof pool worker: {e}"))?;
        self.threads.push(handle);
        self.worker_steps.push(step_progress);
        Ok(())
    }

    pub(super) fn submit_proof(
        &self,
        group: ProofGroup,
        work: impl FnOnce(&mut Elab<Meta>, &mut WorkerCursor) + Send + 'static,
    ) -> Result<(), String> {
        let (lock, cv) = &*self.queue;
        let mut q = lock.lock().expect("proof pool lock");
        if let Some(error) = &q.failure {
            return Err(error.clone());
        }
        group.0.lock().expect("proof group lock").pending += 1;
        q.outstanding += 1;
        q.jobs.push_back(Job::Proof(Box::new(work), group));
        cv.notify_one();
        Ok(())
    }

    pub(super) fn submit_lint<T: Send + 'static>(
        &self,
        group: ProofGroup,
        work: impl FnOnce(&mut Elab<Meta>, &mut WorkerCursor) -> T + Send + 'static,
    ) -> Result<Receiver<T>, String> {
        let (result, reply) = channel();
        let run: Action = Box::new(move |elab, cursor| {
            let _ = result.send(work(elab, cursor));
        });
        let (lock, cv) = &*self.queue;
        let mut q = lock.lock().expect("proof pool lock");
        if let Some(error) = &q.failure {
            return Err(error.clone());
        }
        let mut group = group.0.lock().expect("proof group lock");
        if group.pending == 0 {
            q.outstanding += 1;
            q.jobs.push_back(Job::Lint(run));
            cv.notify_one();
        } else {
            // The producer still owns a cursor at or before the linter's
            // step. It runs this continuation after its usual arena reset.
            group.lint = Some(run);
        }
        Ok(reply)
    }

    pub(super) fn min_worker_step(&self) -> Option<usize> {
        if self.threads.len() < self.max_workers || self.worker_steps.is_empty() {
            return None;
        }
        self.worker_steps.iter().map(|s| s.load(std::sync::atomic::Ordering::Acquire)).min()
    }
}

impl ProofPool {
    /// File reads and source path observations affect the cached module even
    /// when they only happened in a proof body or a linter.
    pub(super) fn finish(mut self, e: &mut Elab<Meta>) -> Result<(), String> {
        self.close();
        while let Some(thread) = self.threads.pop() {
            let (reads, path) = thread.join().map_err(|_| "proof worker panicked")??;
            super::lean_meta::with_proof_runtime(e, |rt| {
                rt.io.merge_observations(reads);
                if path { rt.set_file_name_observed(true); }
            }).ok_or("missing command runtime")?;
        }
        Ok(())
    }

    fn close(&self) {
        let (lock, cv) = &*self.queue;
        let mut q = lock.lock().expect("proof pool lock");
        q.closed = true;
        // Drain earlier commands even when a later one failed. Their
        // diagnostics must not depend on which jobs a worker has started.
        cv.notify_all();
    }
}

impl Drop for ProofPool {
    fn drop(&mut self) {
        self.close();
        for thread in self.threads.drain(..) {
            let _ = thread.join();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::branch_terms::{BranchTerms, TermRoots};
    use crate::env::{Const, Env, Kind, Store};
    use crate::expr::E;
    use crate::info::Info;
    use crate::modules::Exported;

    #[test]
    fn a_proofs_linter_uses_the_same_worker_slot() {
        let mut pool = ProofPool::new(3);
        assert!(pool.needs_worker());
        for _ in 0..2 {
            pool.spawn_worker(|| {
                Ok((Elab::new(Meta::new(Store::empty(), Env::new(Vec::new()), Info::default())), ()))
            }).unwrap();
        }
        let group = ProofGroup::default();
        let (release, wait) = channel();
        pool.submit_proof(group.clone(), move |_, _| { let _ = wait.recv(); }).unwrap();
        let lint = pool.submit_lint(group, |_, _| ()).unwrap();
        let free = !pool.needs_worker();
        release.send(()).unwrap();
        lint.recv().unwrap();
        assert!(free);
    }

    #[test]
    fn only_the_last_producer_runs_its_linter() {
        let mut pool = ProofPool::new(2);
        for _ in 0..2 {
            pool.spawn_worker(|| {
                Ok((Elab::new(Meta::new(Store::empty(), Env::new(Vec::new()), Info::default())), ()))
            }).unwrap();
        }
        let group = ProofGroup::default();
        let (release, wait) = channel();
        pool.submit_proof(group.clone(), move |_, cursor| {
            cursor.step = 1;
            wait.recv().unwrap();
        }).unwrap();
        pool.submit_proof(group.clone(), |_, cursor| cursor.step = 2).unwrap();
        let lint = pool.submit_lint(group, |_, cursor| cursor.step).unwrap();
        let later = pool.submit_lint(ProofGroup::default(), |_, cursor| {
            assert_eq!(cursor.step, 2);
            cursor.step = 3;
        }).unwrap();
        let result = later.recv_timeout(std::time::Duration::from_secs(10));
        release.send(()).unwrap();
        result.unwrap();
        assert_eq!(lint.recv().unwrap(), 1);
    }

    #[test]
    fn failed_bootstrap_disconnects_pending_jobs() {
        let mut pool = ProofPool::new(1);
        let (release, gate) = channel();
        pool.spawn_worker::<()>(move || {
            gate.recv().unwrap();
            Err("bootstrap failed".into())
        }).unwrap();
        let reply = pool.submit_lint(ProofGroup::default(), |_, _| ()).unwrap();
        release.send(()).unwrap();
        assert!(reply.recv().is_err());
        assert_eq!(pool.submit_lint(ProofGroup::default(), |_, _| ()).unwrap_err(), "bootstrap failed");
    }

    #[test]
    fn panicking_worker_disconnects_queued_jobs() {
        let mut pool = ProofPool::new(1);
        let (release, gate) = channel();
        pool.spawn_worker(|| {
            Ok((Elab::new(Meta::new(Store::empty(), Env::new(Vec::new()), Info::default())), ()))
        }).unwrap();
        pool.submit_proof(ProofGroup::default(), move |_, _| {
            gate.recv().unwrap();
            panic!("test worker failure");
        }).unwrap();
        let reply = pool.submit_lint(ProofGroup::default(), |_, _| ()).unwrap();
        release.send(()).unwrap();
        assert_eq!(reply.recv_timeout(std::time::Duration::from_secs(10)),
            Err(std::sync::mpsc::RecvTimeoutError::Disconnected));
        assert_eq!(pool.submit_lint(ProofGroup::default(), |_, _| ()).unwrap_err(), "proof worker panicked");
    }

    #[test]
    fn worker_owns_its_store_and_returns_terms() {
        let worker = ProofWorker::start(|| {
            Ok((
                Elab::new(Meta::new(
                    Store::empty(),
                    Env::new(Vec::new()),
                    Info::default(),
                )),
                (),
            ))
        })
        .unwrap();
        let result = worker
            .submit(|elab| {
                let name = elab.m.st.names.of("worker.term");
                let expr = elab.m.st.mk(E::Nat(39));
                BranchTerms::capture(
                    &elab.m.st,
                    &TermRoots {
                        names: vec![name],
                        levels: Vec::new(),
                        exprs: vec![expr],
                    },
                )
            })
            .unwrap();
        let mut main = Store::empty();
        main.names.of("main.term");
        let roots = result.recv().unwrap().replay(&mut main);
        assert_eq!(main.names.display(roots.names[0]), "worker.term");
        assert_eq!(main.get(roots.exprs[0]), E::Nat(39));
    }

    #[test]
    fn discarded_job_leaves_the_next_job_at_its_module_baseline() {
        let worker = ProofWorker::start(|| {
            Ok((Elab::new(Meta::new(Store::empty(), Env::new(Vec::new()), Info::default())), ()))
        }).unwrap();
        worker.submit(|e| {
            e.with_discarded_environment(|e| {
                let name = e.m.st.names.of("Proof.worker.temporary");
                let ty = e.m.st.prop();
                let constant = Const { name, lparams: Vec::new(), ty, kind: Kind::Axiom, unsafe_: false };
                e.m.add_const(constant.clone(), Exported::AsIs);
                e.effects.consts.push(constant);
                assert!(e.m.find(name).is_some());
                Ok(())
            }).unwrap();
        }).unwrap().recv().unwrap();
        worker.submit(|e| {
            let name = e.m.st.names.of("Proof.worker.temporary");
            assert!(e.m.find(name).is_none());
            assert!(e.effects.consts.is_empty());
        }).unwrap().recv().unwrap();
    }
}
