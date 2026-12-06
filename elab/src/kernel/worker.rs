//! The file build's kernel process. Requests carry self-contained declarations, retaining metadata for readback.
//! The kernel environment survives requests; decoded elaborator terms live only for one request. Inductive
//! recursors return to the elaborator for binder-name reconstruction.
use super::Kernel;
use crate::build::write::Writer;
use crate::env::{Const, Env, Hints, Block, Kind, Store};
use crate::expr::Expr;
use crate::name::{Name, Part};
use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};
use std::io::{BufReader, BufWriter, Read, Write};
use std::process::{Child, Command, Stdio};

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub(crate) enum Component { Str(String), Num(u64) }
pub(crate) type WireName = Vec<Component>;

fn name(st: &Store, n: Name) -> WireName {
    wire_name(&st.names, n)
}

pub(crate) fn wire_name(names: &crate::name::Names, n: Name) -> WireName {
    names.parts(n).into_iter().map(|p| match p {
        Part::Str(s) => Component::Str(names.sym_str(s).into()),
        Part::Num(n) => Component::Num(n),
    }).collect()
}

fn intern(st: &mut Store, n: WireName) -> Name {
    n.into_iter().fold(Name::ANON, |p, c| match c {
        Component::Str(s) => st.names.str(p, &s),
        Component::Num(n) => st.names.num(p, n),
    })
}

/// A module as the kernel's artifact sections name it: the build's index of the module and its name, its direct
/// imports in source order, repeats included (each import's index and the BLAKE3 of its kernel section), and the
/// partial definitions of its imports it sees as axioms (each its owner and name, or in a [`BootstrapSections`] its
/// index in the set's list).
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
pub struct NativeModule<A = (u32, WireName)> {
    pub index: u32,
    pub name: String,
    pub imports: Vec<(u32, crate::artifact::Hash)>,
    pub(crate) partial_axioms: Vec<A>,
}

impl NativeModule {
    fn with_kernel<T>(&self, input: &mut leap_kernel::parse::Input,
        f: impl FnOnce(&mut leap_kernel::parse::Input, &leap_kernel::parse::artifact::Module<'_>) -> T,
    ) -> T {
        let partial_axioms: Vec<_> = self.partial_axioms.iter().map(|(owner, name)| (*owner, kernel_name(input, name))).collect();
        self.with_kernel_axioms(input, &partial_axioms, f)
    }
}

impl<A> NativeModule<A> {
    fn with_kernel_axioms<T>(&self, input: &mut leap_kernel::parse::Input, partial_axioms: &[(u32, leap_kernel::term::Name)],
        f: impl FnOnce(&mut leap_kernel::parse::Input, &leap_kernel::parse::artifact::Module<'_>) -> T,
    ) -> T {
        let imports: Vec<leap_kernel::parse::artifact::Import> = self.imports.iter()
            .map(|&(module, hash)| leap_kernel::parse::artifact::Import { module, hash }).collect();
        f(input, &leap_kernel::parse::artifact::Module { index: self.index, name: &self.name, toolchain: crate::artifact::toolchain(),
            imports: &imports, partial_axioms })
    }
}

/// The dependencies' bootstrap sections in replay order ([`BuildKernel::write_bootstrap_image`]), with the partial
/// definitions the set's modules export as axioms listed once: each module names those it sees as axioms by their index
/// in `partial_axioms`.
#[derive(Serialize, Deserialize, Clone, Debug, Default)]
pub struct BootstrapSections {
    pub partial_axioms: Vec<(u32, WireName)>,
    pub sections: Vec<(NativeModule<u32>, SectionAt)>,
}

/// The kernel names of a [`BootstrapSections`]' partial axioms in one kernel input, each interned when a module first
/// sees it.
struct AxiomNames<'a> {
    all: &'a [(u32, WireName)],
    names: Vec<Option<leap_kernel::term::Name>>,
}

impl<'a> AxiomNames<'a> {
    fn new(all: &'a [(u32, WireName)]) -> Self {
        Self { all, names: vec![None; all.len()] }
    }

    fn seen(&mut self, input: &mut leap_kernel::parse::Input, module: &NativeModule<u32>) -> Vec<(u32, leap_kernel::term::Name)> {
        module.partial_axioms.iter().map(|&i| {
            let (owner, name) = &self.all[i as usize];
            (*owner, *self.names[i as usize].get_or_insert_with(|| kernel_name(input, name)))
        }).collect()
    }
}

/// The kernel's handle of wire name `name`.
fn kernel_name(input: &mut leap_kernel::parse::Input, name: &WireName) -> leap_kernel::term::Name {
    name.iter().fold(0, |prefix, part| match part {
        Component::Str(s) => input.str_name(prefix, s),
        Component::Num(n) => input.num_name(prefix, (*n).into()),
    })
}

/// How a module's kernel section came to be.
#[derive(Serialize, Deserialize, Clone, Copy, Debug, PartialEq, Eq)]
pub enum Provenance {
    /// Elaborated from source.
    Source,
    /// Stock's declarations standing in for a module the stack did not build, checked.
    StandIn,
}

impl Provenance {
    fn kernel(self) -> leap_kernel::parse::artifact::Provenance {
        match self {
            Provenance::Source => leap_kernel::parse::artifact::Provenance::Source,
            Provenance::StandIn => leap_kernel::parse::artifact::Provenance::StandIn,
        }
    }
}

/// A kernel section of a module artifact: its file, where it lies, and its BLAKE3.
#[derive(Serialize, Deserialize, Clone, Debug)]
pub struct SectionAt {
    pub path: std::path::PathBuf,
    pub offset: u64,
    pub len: u64,
    pub hash: crate::artifact::Hash,
}

/// What a build's kernel was given besides its modules' checks, which an import root's kernel takes again
/// ([`BuildKernel::open_root`]): the dependencies' image and its sections, the modules named, the sections of the build's
/// modules it installed or committed, in order, and the partial definitions the modules export as axioms.
#[derive(Clone, Default)]
pub struct KernelSources {
    pub image: Option<(std::path::PathBuf, Vec<(u32, crate::artifact::Hash)>)>,
    pub registered: Vec<(u32, String)>,
    /// Each without its partial axioms, which grow with the build: an import root computes those of the sections it
    /// takes (`Core::import_root`).
    pub imported: Vec<(NativeModule, SectionAt)>,
    /// The partial definitions the build's modules export as axioms, by module (`Artifacts::partial_axioms`).
    pub partial_axioms: Vec<(u32, WireName)>,
}

impl KernelSources {
    /// The imported sections in the closure of `imports`, in installation order.
    pub(crate) fn closure(&self, imports: &[u32]) -> Vec<&(NativeModule, SectionAt)> {
        let mut wanted: rustc_hash::FxHashSet<u32> = imports.iter().copied().collect();
        let mut taken = vec![false; self.imported.len()];
        for (i, (module, _)) in self.imported.iter().enumerate().rev() {
            if wanted.contains(&module.index) {
                taken[i] = true;
                wanted.extend(module.imports.iter().map(|&(index, _)| index));
            }
        }
        self.imported.iter().zip(taken).filter_map(|(m, t)| t.then_some(m)).collect()
    }
}

#[derive(Serialize, Deserialize)]
enum Request {
    /// The build's module `index` is `name`, for every section that names it: once per module, outside any module.
    RegisterModule { index: u32, name: String },
    /// Install a module from its kernel section, over its imports already installed.
    ImportSection(NativeModule, SectionAt),
    /// Write the dependencies' kernel image to the path: a fresh kernel's replay of their bootstrap sections, in order,
    /// optionally extending a prefix bootstrap image `(base_path, prefix_len)`.
    WriteBootstrapImage(std::path::PathBuf, BootstrapSections, Option<(std::path::PathBuf, usize)>),
    /// Take the dependencies' kernel image at the path, of their bootstrap sections `(index, hash)` in replay order, as
    /// the kernel: before any other module.
    LoadBootstrapImage(std::path::PathBuf, Vec<(u32, crate::artifact::Hash)>),
    /// Take the dependencies' kernel image at the path, as `LoadBootstrapImage` does, as an import root's kernel
    /// (`snapshot::load_bootstrap_mapped_root`), which publishes nothing.
    LoadRootImage(std::path::PathBuf, Vec<(u32, crate::artifact::Hash)>),
    /// Become the kernel of an import root of no imports: one without declarations (`Input::new_root`).
    NewRoot,
    /// Enter the import root `index` named `name` over its direct imports, which the root's kernel has (from its image
    /// or its imported sections): once, in a root's kernel. Its view lasts as long as the worker.
    EnterRoot { index: u32, name: String, imports: Vec<u32>, partial_axioms: Vec<(u32, WireName)> },
    /// Enter a module over its imports' sections.
    BeginModule(NativeModule),
    /// Commit the entered module and answer its kernel section (BLAKE3, then the bytes).
    CommitModule(Provenance),
    RollbackModule,
    Check(#[serde(with = "bytes")] Vec<u8>, Vec<CheckLimit>),
    Inductive(#[serde(with = "bytes")] Vec<u8>),
    /// Check a batch and keep it installed as a tentative layer: the elaborator publishes it next, or retracts it.
    /// Its last declarations, the candidates, are checked within the heartbeat budget (`Limits`), the others without.
    Tentative(#[serde(with = "bytes")] Vec<u8>, Option<usize>, Budget),
    /// Validate a staged declaration after a recoverable prefix, then discard the entire check.
    Probe(#[serde(with = "bytes")] Vec<u8>, usize, bool),
    /// Roll back the tentative layers from this depth on.
    Retract(u32),
    /// Lean's `Kernel.whnf`, `Kernel.isDefEq` or `Kernel.check`: auxiliary declarations, then the query's terms as
    /// definitions (`Op::arity` of them) closed over the given number of leading local binders.
    KernelQuery(#[serde(with = "bytes")] Vec<u8>, u32, super::Op),
    Declared(WireName),
    /// Open a session of this kernel for another client, which connects to the abstract unix socket of the name: outside
    /// any module. Answers the session's [`EndpointId`].
    Fork(String),
    /// Write this kernel's input as a dependency image at the path, of the sections `(index, hash)` it installed, in
    /// order: outside any module ([`BuildKernel::restage`]).
    WriteImage(std::path::PathBuf, Vec<(u32, crate::artifact::Hash)>),
    /// Answer, then end once every session of this kernel has ended ([`BuildKernel::restage`]).
    Retire,
    Quit,
}

/// How a client tells that the kernel process serving it ended: before its request (no request of its ran) or while
/// its request ran. A lane panics with them, and its zygote builds the lane's module again
/// (`crate::build::recovery::replay_after`).
pub const LOST_IDLE: &str = "kernel lost while idle";
pub const LOST_IN_REQUEST: &str = "kernel lost during a request";

/// The heartbeat budget of a tentative check's last `candidates` declarations, none with 0.
#[derive(Serialize, Deserialize, Clone, Copy, PartialEq, Debug)]
pub(crate) struct Budget { candidates: usize, heartbeats: u64, max_rec_depth: u32 }

/// Per-declaration limits paired with the declarations in transport order.
#[derive(Serialize, Deserialize, Clone, Copy, Default, PartialEq, Eq, Debug)]
struct CheckLimit { heartbeats: u64, max_rec_depth: u32 }

impl Budget {
    #[cfg(test)]
    const NONE: Self = Budget { candidates: 0, heartbeats: 0, max_rec_depth: 0 };
}

/// Lean's limits on an `addDecl` check (`Environment.addDecl`'s `maxHeartbeat` and `cancelTk?`): the kernel's heartbeat
/// budget (`Core.getMaxHeartbeats`, none with 0), and whether the check is cancelled, which the wait for its answer
/// polls. A cancelled check is interrupted in the worker ([`EndpointId::cancel`]).
pub struct Limits<'a> {
    pub heartbeats: u64,
    pub max_rec_depth: u32,
    pub cancelled: &'a dyn Fn() -> bool,
}

impl Limits<'static> {
    /// No budget, never cancelled: checks Lean makes without limits (the pending declarations of a kernel query).
    pub const NONE: Self = Limits { heartbeats: 0, max_rec_depth: 0, cancelled: &|| false };
}

#[derive(Serialize, Deserialize)]
struct Response {
    #[serde(with = "bytes::result")]
    result: Result<Vec<u8>, String>,
    report: Option<super::report::Report>,
    instructions: u64,
    /// The worker's [`crate::instr::cpu_times`].
    cpu: [u64; 2],
    /// The worker's cycles since it started.
    cycles: u64,
}

/// Byte payloads on the wire as one length and the raw bytes (serde's own `Vec<u8>` goes element by element).
mod bytes {
    use serde::{Deserializer, Serializer, de};

    pub fn serialize<S: Serializer>(bytes: &[u8], s: S) -> Result<S::Ok, S::Error> {
        s.serialize_bytes(bytes)
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<Vec<u8>, D::Error> {
        struct Bytes;
        impl de::Visitor<'_> for Bytes {
            type Value = Vec<u8>;
            fn expecting(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
                f.write_str("bytes")
            }
            fn visit_byte_buf<E: de::Error>(self, bytes: Vec<u8>) -> Result<Vec<u8>, E> {
                Ok(bytes)
            }
            fn visit_bytes<E: de::Error>(self, bytes: &[u8]) -> Result<Vec<u8>, E> {
                Ok(bytes.to_vec())
            }
        }
        d.deserialize_byte_buf(Bytes)
    }

    /// A result whose success is a byte payload.
    pub mod result {
        use serde::{Deserialize, Deserializer, Serialize, Serializer};

        #[derive(Serialize)]
        enum Ref<'a> {
            Ok(#[serde(with = "super")] &'a [u8]),
            Err(&'a str),
        }

        #[derive(Deserialize)]
        enum Owned {
            Ok(#[serde(with = "super")] Vec<u8>),
            Err(String),
        }

        pub fn serialize<S: Serializer>(result: &Result<Vec<u8>, String>, s: S) -> Result<S::Ok, S::Error> {
            match result {
                Ok(bytes) => Ref::Ok(bytes),
                Err(error) => Ref::Err(error),
            }.serialize(s)
        }

        pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<Result<Vec<u8>, String>, D::Error> {
            Ok(match Owned::deserialize(d)? {
                Owned::Ok(bytes) => Ok(bytes),
                Owned::Err(error) => Err(error),
            })
        }
    }
}

fn send<T: Serialize>(w: &mut impl Write, value: &T) -> Result<(), String> {
    bincode::serialize_into(&mut *w, value).map_err(|e| format!("kernel worker write: {e}"))?;
    w.flush().map_err(|e| format!("kernel worker flush: {e}"))
}

fn receive<T: serde::de::DeserializeOwned>(r: &mut impl Read) -> Result<T, String> {
    bincode::deserialize_from(r).map_err(|e| format!("kernel worker read: {e}"))
}

/// Read the next framed message from `r`, returning `Ok(None)` on a clean EOF before any byte of the
/// next message (normal shutdown when the client closes the stream without sending `Quit`).
fn receive_next<T: serde::de::DeserializeOwned>(r: &mut impl Read) -> Result<Option<T>, String> {
    let mut first = [0u8; 1];
    loop {
        match r.read(&mut first) {
            Ok(0) => return Ok(None),
            Ok(_) => break,
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(e) => return Err(format!("kernel worker read: {e}")),
        }
    }
    let mut chained = std::io::Read::chain(&first[..], r);
    receive(&mut chained).map(Some)
}

/// Optional stderr fd for spawned kernel workers (`--run-main` redirects fd 2 to the program's output
/// file, so kernel workers inherit this saved build-stderr fd instead of polluting program output).
static WORKER_STDERR_FD: std::sync::atomic::AtomicI32 = std::sync::atomic::AtomicI32::new(-1);

pub(crate) fn set_worker_stderr_fd(fd: std::os::fd::RawFd) {
    WORKER_STDERR_FD.store(fd, std::sync::atomic::Ordering::Relaxed);
}

fn worker_stderr() -> Stdio {
    use std::os::fd::FromRawFd;
    let saved = WORKER_STDERR_FD.load(std::sync::atomic::Ordering::Relaxed);
    if saved >= 0 {
        let dup = unsafe { libc::fcntl(saved, libc::F_DUPFD_CLOEXEC, 3) };
        if dup >= 0 {
            return Stdio::from(unsafe { std::fs::File::from_raw_fd(dup) });
        }
    }
    Stdio::inherit()
}

/// Spawns kernel workers from a dedicated thread that lives as long as its owner (`RootKernels`), so
/// Linux `PR_SET_PDEATHSIG` ties each root worker to the module's lifetime rather than to whatever
/// transient task thread triggered the root's first realization.
pub(crate) struct WorkerSpawner {
    pid: u32,
    tx: Option<std::sync::mpsc::Sender<std::sync::mpsc::Sender<Result<BuildKernel, String>>>>,
    thread: Option<std::thread::JoinHandle<()>>,
}

impl WorkerSpawner {
    pub(crate) fn new() -> Result<Self, String> {
        Self::with_exe(None)
    }

    fn with_exe(exe: Option<std::path::PathBuf>) -> Result<Self, String> {
        let (tx, rx) = std::sync::mpsc::channel::<std::sync::mpsc::Sender<Result<BuildKernel, String>>>();
        let thread = std::thread::Builder::new()
            .name("kernel-spawner".into())
            .spawn(move || {
                while let Ok(reply) = rx.recv() {
                    let started = match &exe {
                        Some(path) => BuildKernel::start_bin(path),
                        None => BuildKernel::start(),
                    };
                    let _ = reply.send(started);
                }
            })
            .map_err(|e| format!("start kernel spawner thread: {e}"))?;
        Ok(Self { pid: std::process::id(), tx: Some(tx), thread: Some(thread) })
    }

    pub(crate) fn start(&mut self) -> Result<BuildKernel, String> {
        if self.pid != std::process::id() {
            // After `fork()`, the parent's spawner thread no longer exists in this process.
            self.tx = None;
            self.thread = None;
            *self = Self::new()?;
        }
        let (reply_tx, reply_rx) = std::sync::mpsc::channel();
        self.tx
            .as_ref()
            .expect("live kernel spawner")
            .send(reply_tx)
            .map_err(|_| "kernel spawner stopped".to_string())?;
        reply_rx.recv().map_err(|_| "kernel spawner closed".to_string())?
    }
}

impl Drop for WorkerSpawner {
    fn drop(&mut self) {
        self.tx = None;
        if self.pid == std::process::id()
            && let Some(thread) = self.thread.take()
        {
            let _ = thread.join();
        }
    }
}

pub enum BuildKernel {
    Background(Worker),
    #[cfg(test)]
    Local(Kernel),
}

impl BuildKernel {
    pub fn start() -> Result<Self, String> {
        // This process's own binary, which a worker started mid-build (a restage's) runs even if the file at its path was
        // replaced since the build began: the worker and the build always agree on the kernel and the format.
        Self::start_bin(std::path::Path::new("/proc/self/exe"))
    }

    pub fn start_bin(exe: &std::path::Path) -> Result<Self, String> {
        use std::os::unix::process::CommandExt;
        let parent = unsafe { libc::getpid() };
        let mut command = Command::new(exe);
        command.arg0(std::fs::canonicalize(exe).map_err(|e| e.to_string())?).arg("kernel-worker").stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(worker_stderr());
        // The child stays in the caller's cgroup and cannot outlive the thread that owns its pipe.
        unsafe { command.pre_exec(move || {
            if libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL) != 0 { return Err(std::io::Error::last_os_error()) }
            if libc::getppid() != parent { libc::_exit(1); }
            Ok(())
        }); }
        let mut child = command.spawn().map_err(|e| format!("start kernel worker: {e}"))?;
        let (input, output) = (child.stdin.take().expect("piped stdin"), child.stdout.take().expect("piped stdout"));
        let fd = std::os::fd::AsRawFd::as_raw_fd(&output);
        Worker::ready(Some(child), Box::new(input), Box::new(output), fd)
    }

    /// Have this kernel's worker open a session for another process, which takes it with [`BuildKernel::connect`] at
    /// the abstract socket `name`: the session's endpoint.
    pub fn fork(&mut self, name: &str) -> Result<EndpointId, String> {
        match self {
            Self::Background(w) => {
                w.finish()?;
                w.request(&Request::Fork(name.to_owned()));
                EndpointId::from_bytes(&w.answer()??)
            }
            #[cfg(test)]
            Self::Local(_) => unreachable!("file builds use the kernel process"),
        }
    }

    /// The kernel session another process opened for this one at the abstract socket `name` ([`BuildKernel::fork`]).
    pub fn connect(name: &str) -> Result<Self, String> {
        use std::os::linux::net::SocketAddrExt;
        let addr = std::os::unix::net::SocketAddr::from_abstract_name(name).map_err(|e| e.to_string())?;
        let stream = std::os::unix::net::UnixStream::connect_addr(&addr).map_err(|e| format!("connect to kernel worker {name}: {e}"))?;
        let reader = stream.try_clone().map_err(|e| e.to_string())?;
        let fd = std::os::fd::AsRawFd::as_raw_fd(&reader);
        Worker::ready(None, Box::new(stream), Box::new(reader), fd)
    }

    pub fn check(&mut self, st: &Store, env: &Env, cs: &[&Const]) -> Result<(), String> {
        match self {
            Self::Background(w) => {
                w.submit(st, env, cs)?;
                w.finish()
            }
            #[cfg(test)]
            Self::Local(k) => k.check(st, cs),
        }
    }

    /// Lean's synchronous `addDecl` check of a batch before the elaborator publishes it: the kernel checks it once,
    /// with the pending declarations it depends on, and keeps it installed as a layer, which `retract` takes back
    /// until the module ends, for an environment restored to before the batch (Lean code may retry with other
    /// declarations of the same names). A refused batch leaves nothing installed.
    pub fn check_tentative(&mut self, st: &Store, env: &Env, pending: &[&Const], candidates: &[&Const], mutual: bool, limits: &Limits) -> Result<(), String> {
        let mutual = mutual.then_some(candidates.len());
        match self {
            Self::Background(w) => {
                w.finish()?;
                if (limits.cancelled)() {
                    w.report = Some(super::report::Report::without_terms(super::report::Exception::Interrupted));
                    return Err("interrupted".into());
                }
                let branch = w.branch.clone();
                let env = Declarations::branch(env, branch.as_ref(), w.own_from);
                w.kept.resolve(env);
                let pending = w.kept.with_parked(st, env, pending);
                let forms = w.kernel_forms(st, env, &pending);
                let pending: Vec<&Const> = pending.iter().zip(&forms).map(|(&c, f)| f.as_ref().unwrap_or(c)).collect();
                let mut batch = w.kept.unchecked(st, &pending, env);
                batch.extend_from_slice(candidates);
                if batch.is_empty() {
                    return Ok(());
                }
                let budget = Budget { candidates: candidates.len(), heartbeats: limits.heartbeats, max_rec_depth: limits.max_rec_depth };
                w.request(&Request::Tentative(Writer::transport_in(st, env.env, &batch), mutual, budget));
                w.done_unless(limits.cancelled)?;
                w.kept.remove_replayed(env, &pending);
                w.kept.add_layer(st, env, &batch);
                Ok(())
            }
            #[cfg(test)]
            Self::Local(k) => {
                let mut batch = pending.to_vec();
                batch.extend_from_slice(candidates);
                static UNCANCELLED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
                leap_kernel::limits::with_limits(limits.heartbeats, limits.max_rec_depth, &UNCANCELLED, || validate(k, st, &batch, mutual))
            }
        }
    }

    /// Check staged declarations within a temporary kernel branch. A predecessor awaiting asynchronous
    /// checking contributes the same kernel form it would publish on success or recovery.
    pub fn probe_declarations(
        &mut self, st: &mut Store, env: &Env, pending: &[&Const], staged: &[&Const],
        candidates: &[&Const], mutual: bool,
    ) -> Result<(), String> {
        match self {
            Self::Background(w) => {
                w.finish()?;
                let env = Declarations::branch(env, w.branch.as_ref(), w.own_from);
                w.kept.resolve(env);
                let pending = w.kept.with_parked(st, env, pending);
                let forms = w.kernel_forms(st, env, &pending);
                let pending: Vec<_> = pending.iter().zip(&forms).map(|(&c, f)| f.as_ref().unwrap_or(c)).collect();
                let mut batch = w.kept.unchecked(st, &pending, env);
                batch.extend_from_slice(staged);
                let prefix = batch.len();
                batch.extend_from_slice(candidates);
                w.request(&Request::Probe(Writer::transport_in(st, env.env, &batch), prefix, mutual));
                w.done().map(|_| ())
            }
            #[cfg(test)]
            Self::Local(k) => {
                let mut batch = pending.to_vec();
                batch.extend_from_slice(staged);
                let prefix = batch.len();
                batch.extend_from_slice(candidates);
                probe_declarations(k, st, &batch, prefix, mutual)
            }
        }
    }

    /// Take back the first layer holding any of `names`, and every later one. The caller can park the
    /// retracted installations for a request in a branch that sees them.
    pub(crate) fn retract(&mut self, env: &Env, names: &[Name]) -> Vec<Installation> {
        match self {
            Self::Background(w) => w.retract(env, names),
            #[cfg(test)]
            Self::Local(_) => Vec::new(),
        }
    }

    /// Select the next request's native installations, parking layers the new branch no longer sees.
    pub fn select_branch(&mut self, env: &Env, branch: Option<&crate::meta::BranchView>) {
        if let Self::Background(w) = self {
            w.select_branch(env, branch);
        }
    }

    /// Bind a checked declaration to the installation its publisher just added.
    pub(crate) fn published(&mut self, env: &Env, index: usize) {
        if let Self::Background(w) = self {
            let name = env.name_at(index);
            if let Some(candidate) = w.kept.unresolved.iter().position(|&(n, _)| n == name) {
                w.kept.unresolved.swap_remove(candidate);
                w.kept.confirm_in_layer(name, Confirmed::At(index));
                w.revision = Some(env.revision());
            }
        }
    }

    pub(crate) fn park(&mut self, installations: impl IntoIterator<Item = Installation>) {
        if let Self::Background(w) = self {
            w.kept.parked.extend(installations);
        }
    }

    pub fn has_parked(&self) -> bool {
        match self {
            Self::Background(w) => !w.kept.parked.is_empty(),
            #[cfg(test)]
            Self::Local(_) => false,
        }
    }

    pub fn discard_parked(&mut self, names: &[Name]) {
        if let Self::Background(w) = self {
            w.kept.parked.retain(|installation| !names.contains(&installation.name));
        }
    }

    /// A declaration the elaborator refuses before the kernel sees it, as the kernel refuses one it checks after its
    /// command (`addDeclCore`'s checking task): its error `message`, and `fallback` with the constant the kernel takes
    /// instead (`replacement`; none when the declaration's own constant, an axiom at its type, is the replacement).
    pub fn refuse(&mut self, n: Name, message: String, fallback: Fallback, replacement: Option<Const>) {
        match self {
            Self::Background(w) => { w.refused_before.insert(n, (message, fallback, replacement)); }
            #[cfg(test)]
            Self::Local(_) => {}
        }
    }

    /// The kernel holds `replacement` (`addAsAxiom`'s axiom) for the constant of name `n` that `env` has, a
    /// declaration the kernel refused that the elaborator keeps as Lean's preliminary constant: that installation is
    /// `replacement` wherever the kernel checks it again.
    pub fn hold(&mut self, env: &Env, n: Name, replacement: Const) {
        match self {
            Self::Background(w) => {
                let i = env.index_of(n).expect("an installed constant");
                w.kept.held.insert(i, replacement);
                if w.kept.confirmed.contains(&Confirmed::At(i)) {
                    w.kept.confirm_in_layer(n, Confirmed::Held(i));
                }
            }
            #[cfg(test)]
            Self::Local(_) => {}
        }
    }

    /// Queue completed declarations while elaboration continues. `finish` is required before accepting the module.
    pub fn submit(&mut self, st: &Store, env: &Env, cs: &[&Const]) -> Result<(), String> {
        match self {
            Self::Background(w) => {
                w.submit(st, env, cs)
            }
            #[cfg(test)]
            Self::Local(_) => unreachable!("file builds use the kernel process"),
        }
    }

    pub fn limit_pending(&mut self, index: usize, heartbeats: u64, max_rec_depth: u32) {
        if let Self::Background(w) = self && (heartbeats != 0 || max_rec_depth != 0) {
            w.limits.insert(index, CheckLimit { heartbeats, max_rec_depth });
        }
    }

    pub fn finish(&mut self) -> Result<(), String> {
        match self {
            Self::Background(w) => w.finish(),
            #[cfg(test)]
            Self::Local(_) => Ok(()),
        }
    }

    /// The declarations the kernel refused in the batches checked so far, with their replacements, once.
    pub fn take_refusals(&mut self) -> Vec<Refusal> {
        match self {
            Self::Background(w) => std::mem::take(&mut w.refused),
            #[cfg(test)]
            Self::Local(_) => Vec::new(),
        }
    }

    /// The refusals of the declarations named `names` among those taken so far, once; the others stay for
    /// `take_refusals`. With `finish` first, those of everything the caller submitted (a command Lean code runs).
    pub fn take_refusals_of(&mut self, st: &Store, names: &[Name]) -> Vec<Refusal> {
        match self {
            Self::Background(w) => take_named(&mut w.refused, &names.iter().map(|&n| name(st, n)).collect::<Vec<_>>()),
            #[cfg(test)]
            Self::Local(_) => Vec::new(),
        }
    }

    /// The checked environment's replacement for a declaration, including when it has no replacement.
    /// The absence of an outer result leaves the ordinary declaration visible.
    pub fn checked_replacement(&mut self, st: &mut Store, env: &Env, n: Name) -> Result<Option<Option<Const>>, String> {
        let Self::Background(w) = self else { return Ok(None) };
        w.finish()?;
        let env = Declarations::branch(env, w.branch.as_ref(), w.own_from);
        w.kept.resolve(env);
        let Some(i) = env.index_of(n) else { return Ok(None) };
        if let Some(fallback) = w.kept.fallbacks.get(&i) {
            let c = env.env.at(st, i).clone();
            return Ok(Some(fallback.replacement(st, &c)));
        }
        Ok(w.kept.held.get(&i).filter(|_| w.kept.confirmed.contains(&Confirmed::Held(i))).cloned().map(Some))
    }

    /// Lean's `Kernel.whnf`, `Kernel.isDefEq` or `Kernel.check` (`Kernel::query`): the auxiliary declarations `aux` in a transaction
    /// rolled back after, then the `queries` closed over `nlocals` leading local binders.
    pub fn query(&mut self, st: &mut Store, params: &[Name], aux: &[Const], queries: &[Expr], nlocals: usize, op: super::Op) -> Result<super::Answer, String> {
        match self {
            Self::Background(w) => {
                w.finish()?;
                // The packet keeps one constant per name: each query has a name of its own, which no constant has.
                let prefix = st.names.of("_leap_kernel_query");
                let qs: Vec<Const> = queries.iter().enumerate().map(|(i, &value)| Const {
                    name: st.names.num(prefix, i as u64), lparams: params.to_vec(), ty: value, kind: Kind::Def { value, hints: Hints::Opaque, all: Block::Alone, partial: false }, unsafe_: false,
                }).collect();
                let mut cs: Vec<&Const> = aux.iter().collect();
                cs.extend(qs.iter());
                w.request(&Request::KernelQuery(Writer::transport(st, &cs), nlocals as u32, op));
                let bytes = w.done()?;
                Ok(match op {
                    super::Op::Whnf => {
                        let old = std::mem::replace(st, Store::empty());
                        let (new, out) = crate::ingest::read_module(old, &bytes);
                        *st = new;
                        super::Answer::Whnf(out[0].ready_value().expect("the reduct's definition"))
                    }
                    super::Op::IsDefEq => super::Answer::IsDefEq(bytes == [1]),
                    super::Op::Check => super::Answer::Checked,
                })
            }
            #[cfg(test)]
            Self::Local(k) => k.query(st, params, aux, queries, nlocals, op),
        }
    }

    /// The structured exception of the last declaration the kernel refused, once.
    pub fn take_report(&mut self) -> Option<super::report::Report> {
        match self {
            Self::Background(w) => w.report.take(),
            #[cfg(test)]
            Self::Local(k) => k.take_report(),
        }
    }

    /// Name the build's module `index` `name` for the kernel's sections: once, before its first section.
    pub fn register_module(&mut self, index: u32, name: &str) -> Result<(), String> {
        match self {
            Self::Background(w) => {
                w.finish()?;
                w.request(&Request::RegisterModule { index, name: name.into() });
                w.answer()??;
                w.registered.push((index, name.into()));
                Ok(())
            }
            #[cfg(test)]
            Self::Local(_) => unreachable!("file builds use the kernel process"),
        }
    }

    /// Install `module` from its kernel section `section`, without checking it again.
    pub fn import_section(&mut self, module: NativeModule, section: SectionAt) -> Result<(), String> {
        match self {
            Self::Background(w) => {
                w.finish()?;
                let (index, hash, len) = (module.index, section.hash, section.len);
                w.request(&Request::ImportSection(module, section));
                w.answer()??;
                w.installed.push((index, hash));
                w.replayed += len;
                Ok(())
            }
            #[cfg(test)]
            Self::Local(_) => unreachable!("file builds use the kernel process"),
        }
    }

    /// Write the dependencies' kernel image to `path` from their bootstrap sections, in replay order,
    /// optionally extending an existing prefix image `(base_path, prefix_len)`.
    pub fn write_bootstrap_image(
        &mut self,
        path: &std::path::Path,
        sections: BootstrapSections,
        base: Option<(std::path::PathBuf, usize)>,
    ) -> Result<(), String> {
        match self {
            Self::Background(w) => {
                w.finish()?;
                w.request(&Request::WriteBootstrapImage(path.to_path_buf(), sections, base));
                w.answer()?.map(|_| ())
            }
            #[cfg(test)]
            Self::Local(_) => unreachable!("file builds use the kernel process"),
        }
    }

    /// Take the dependencies' kernel image at `path`, of their bootstrap sections in replay order, as the kernel.
    pub fn load_bootstrap_image(&mut self, path: &std::path::Path, sections: Vec<(u32, crate::artifact::Hash)>) -> Result<(), String> {
        match self {
            Self::Background(w) => {
                w.finish()?;
                w.request(&Request::LoadBootstrapImage(path.to_path_buf(), sections.clone()));
                w.answer()??;
                w.installed = sections;
                w.replayed = 0;
                Ok(())
            }
            #[cfg(test)]
            Self::Local(_) => unreachable!("file builds use the kernel process"),
        }
    }

    /// The bytes of the kernel sections this kernel replayed since it loaded its image.
    pub fn replayed_since_image(&self) -> u64 {
        match self {
            Self::Background(w) => w.replayed,
            #[cfg(test)]
            Self::Local(_) => unreachable!("file builds use the kernel process"),
        }
    }

    /// Replace this kernel's worker by a new one that maps an image of everything the worker installed, written at
    /// `image`: the worker a build would start with if its dependency set held the modules installed so far, so that
    /// their replayed sections leave the heap. The new worker knows the same modules; the image is unlinked once it is
    /// mapped; the old worker ends once its sessions have. Outside any module, with no check pending; a
    /// failure keeps the old worker.
    pub fn restage(&mut self, image: &std::path::Path) -> Result<(), String> {
        let Self::Background(old) = self else { unreachable!("file builds use the kernel process") };
        old.finish()?;
        assert!(old.pending.is_none() && old.deferred_failure.is_none() && old.refused.is_empty() && old.refused_before.is_empty()
            && old.branch.is_none() && old.revision.is_none(), "restaging a kernel worker that checks declarations");
        old.request(&Request::WriteImage(image.to_path_buf(), old.installed.clone()));
        let replacement = old.answer()?.and_then(|_| {
            let mut new = Self::start()?;
            new.load_bootstrap_image(image, old.installed.clone())?;
            let installed: rustc_hash::FxHashSet<u32> = old.installed.iter().map(|&(k, _)| k).collect();
            for (index, name) in &old.registered {
                if !installed.contains(index) { new.register_module(*index, name)?; }
            }
            Ok(new)
        });
        // The workers map it, and the file goes once they end.
        let _ = std::fs::remove_file(image);
        let Self::Background(mut new) = replacement? else { unreachable!("a started kernel worker") };
        old.request(&Request::Retire);
        old.answer()??;
        old.ended = true;
        new.registered = std::mem::take(&mut old.registered);
        new.retired = std::mem::take(&mut old.retired);
        new.earlier = old.earlier + old.reported;
        new.charge();
        new.retired.extend(old.child.take());
        new.retired.retain_mut(|child| matches!(child.try_wait(), Ok(None)));
        *self = Self::Background(new);
        Ok(())
    }

    /// Whether the kernel process can still be reached.
    pub fn alive(&mut self) -> bool {
        match self {
            Self::Background(w) => w.lost.is_none() && w.child.as_mut().is_none_or(|child| matches!(child.try_wait(), Ok(None))),
            #[cfg(test)]
            Self::Local(_) => true,
        }
    }

    /// A kernel process of its own that holds the dependencies' image of `sources`, the build's modules it lists, and
    /// `imported`, its imported sections with their partial axioms, installed in order.
    pub fn from_sources(sources: &KernelSources, imported: Vec<(NativeModule, SectionAt)>) -> Result<Self, String> {
        let mut kernel = Self::start()?;
        let (path, sections) = sources.image.as_ref().ok_or("a kernel from its sources needs the dependencies' image")?;
        kernel.load_bootstrap_image(path, sections.clone())?;
        let in_image: rustc_hash::FxHashSet<u32> = sections.iter().map(|&(k, _)| k).collect();
        for (index, name) in &sources.registered {
            if !in_image.contains(index) { kernel.register_module(*index, name)?; }
        }
        for (module, at) in imported {
            kernel.import_section(module, at)?;
        }
        Ok(kernel)
    }

    /// Take `new` (a kernel [`Self::from_sources`]) in place of this one, whose process ended: the counters carry on.
    pub fn replace_lost(&mut self, new: Self) {
        let (Self::Background(old), Self::Background(mut new)) = (&mut *self, new) else { unreachable!("file builds use the kernel process") };
        if let Some(child) = &mut old.child { let _ = child.wait(); }
        old.ended = true;
        new.retired = std::mem::take(&mut old.retired);
        new.earlier = old.earlier + old.reported;
        new.charge();
        *self = Self::Background(new);
    }

    /// A kernel of its own for import root `root` (a running Lean program's environment of its own imports,
    /// `Core::import_root`): a new worker over the dependencies' image `sources` has, with the sections of the build's
    /// modules among the root's imports, which enters the root's view. Its declarations reach no module's section.
    /// `imported` are the imported sections of the root's import closure, in installation order, with their partial
    /// axioms. `own_from` is the environment's length when the root was made ([`Worker::own_from`]).
    pub fn open_root(sources: &KernelSources, imported: &[(NativeModule, SectionAt)], root: u32, name: &str, imports: &[u32], partial_axioms: &[(u32, WireName)], own_from: usize) -> Result<Self, String> {
        Self::open_root_with(Self::start, sources, imported, root, name, imports, partial_axioms, own_from)
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn open_root_with(
        start: impl FnOnce() -> Result<Self, String>,
        sources: &KernelSources,
        imported: &[(NativeModule, SectionAt)],
        root: u32,
        name: &str,
        imports: &[u32],
        partial_axioms: &[(u32, WireName)],
        own_from: usize,
    ) -> Result<Self, String> {
        let mut kernel = start()?;
        let Self::Background(w) = &mut kernel else { unreachable!("a started kernel is a worker") };
        w.own_from = own_from;
        if imports.is_empty() {
            // A root of no imports sees nothing of the dependencies: it starts without declarations.
            w.request(&Request::NewRoot);
            w.done()?;
            w.request(&Request::EnterRoot { index: root, name: name.to_owned(), imports: Vec::new(), partial_axioms: Vec::new() });
            w.done()?;
            return Ok(kernel);
        }
        let (path, sections) = sources.image.as_ref().ok_or("an import root's kernel needs the dependencies' image")?;
        w.request(&Request::LoadRootImage(path.clone(), sections.clone()));
        w.done()?;
        for (index, name) in &sources.registered {
            w.request(&Request::RegisterModule { index: *index, name: name.clone() });
            w.done()?;
        }
        for (module, at) in imported {
            w.request(&Request::ImportSection(module.clone(), at.clone()));
            w.done()?;
        }
        w.request(&Request::EnterRoot { index: root, name: name.to_owned(), imports: imports.to_vec(), partial_axioms: partial_axioms.to_vec() });
        w.done()?;
        Ok(kernel)
    }

    pub fn begin_module(&mut self, module: NativeModule) -> Result<(), String> {
        match self {
            Self::Background(w) => {
                w.finish()?;
                w.request(&Request::BeginModule(module));
                w.done()?;
                w.kept.begin_module();
                w.branch = None;
                w.revision = None;
                Ok(())
            }
            #[cfg(test)]
            Self::Local(_) => unreachable!("file builds use the kernel process"),
        }
    }

    /// Commit the entered module: its kernel section's BLAKE3 and bytes.
    pub fn commit_module(&mut self, provenance: Provenance) -> Result<(crate::artifact::Hash, Vec<u8>), String> {
        match self {
            Self::Background(w) => {
                w.finish()?;
                w.request(&Request::CommitModule(provenance));
                let mut bytes = w.done()?;
                w.kept.commit_module();
                w.limits.clear();
                let section = bytes.split_off(32);
                Ok((bytes.try_into().expect("a section hash"), section))
            }
            #[cfg(test)]
            Self::Local(_) => unreachable!("file builds use the kernel process"),
        }
    }

    pub fn rollback_module(&mut self) -> Result<(), String> {
        match self {
            Self::Background(w) => {
                if !w.kept.in_module() { return Ok(()) }
                // A failed asynchronous check is discarded together with this speculative suffix.
                let _ = w.finish();
                w.deferred_failure = None;
                w.request(&Request::RollbackModule);
                w.done()?;
                w.kept.rollback_module();
                w.limits.clear();
                Ok(())
            }
            #[cfg(test)]
            Self::Local(_) => unreachable!("file builds use the kernel process"),
        }
    }

    pub fn declared(&mut self, st: &Store, n: Name) -> bool {
        match self {
            Self::Background(w) => {
                let response = (|| {
                    w.finish()?;
                    w.request(&Request::Declared(name(st, n)));
                    w.done()
                })().expect("kernel process availability");
                response == [1]
            }
            #[cfg(test)]
            Self::Local(k) => k.declared(st, n),
        }
    }

    pub fn inductive(&mut self, st: &mut Store, block: &[Const]) -> Result<Vec<Const>, String> {
        match self {
            Self::Background(w) => {
                w.finish()?;
                w.request(&Request::Inductive(Writer::transport(st, &block.iter().collect::<Vec<_>>())));
                let bytes = w.done()?;
                let old = std::mem::replace(st, Store::empty());
                let (new, mut out) = crate::ingest::read_module(old, &bytes);
                *st = new;
                // The kernel determines inductive flags and recursors. Original signatures retain all metadata.
                for c in &mut out {
                    if let Some(original) = block.iter().find(|o| o.name == c.name) {
                        let kind = c.kind.clone();
                        *c = original.clone();
                        if matches!(kind, Kind::Induct { .. }) { c.kind = kind; }
                    }
                }
                // A layer, confirmed by position once the caller has added them.
                w.kept.tentative.push(Layer { names: out.iter().map(|c| c.name).collect(), keys: Vec::new() });
                w.kept.unresolved.extend(out.iter().map(|c| (c.name, None)));
                Ok(out)
            }
            #[cfg(test)]
            Self::Local(k) => k.inductive(st, block),
        }
    }
}

pub struct Worker {
    /// The worker's process, when this process started it; a session another opened for it ends with its connection.
    child: Option<Child>,
    input: BufWriter<Box<dyn Write + Send>>,
    output: BufReader<Box<dyn Read + Send>>,
    /// `output`'s descriptor, which the wait for a cancellable answer polls.
    fd: std::os::fd::RawFd,
    /// The endpoint of the kernel process serving this client, which a cancelled check is cancelled at.
    endpoint: EndpointId,
    /// The submitted batch awaiting its reply: each declaration's name, key and wire name.
    pending: Option<Vec<(Name, Option<Confirmed>, WireName)>>,
    deferred_failure: Option<String>,
    /// Why the kernel process can no longer be reached, once a request or an answer failed.
    lost: Option<String>,
    kept: Kept,
    branch: Option<crate::meta::BranchView>,
    /// The native constant index selected for the worker's tentative layers.
    revision: Option<usize>,
    /// The first native position the kernel's own declarations can have: 0 for a module's kernel, and for an import
    /// root's the environment's length when the root was made. The positions before it are the build module's, which
    /// a root's kernel has only as far as its imports' sections hold them, and never as installations of its own.
    own_from: usize,
    /// The declarations the kernel refused in submitted batches, with their replacements, for the elaborator.
    refused: Vec<Refusal>,
    /// The structured exception of the last refusal.
    report: Option<super::report::Report>,
    /// Declarations the elaborator refused before the kernel saw them (`BuildKernel::refuse`): their message,
    /// replacement, and the constant the kernel takes instead (none for the declaration's own axiom view).
    refused_before: rustc_hash::FxHashMap<Name, (String, Fallback, Option<Const>)>,
    /// Bounded checks of asynchronously published declarations, by their installation index.
    limits: rustc_hash::FxHashMap<usize, CheckLimit>,
    /// The sections the worker installed, `(index, hash)` in replay order, which an image of it records
    /// ([`BuildKernel::restage`]), and the bytes of those it replayed since it loaded its image.
    installed: Vec<(u32, crate::artifact::Hash)>,
    replayed: u64,
    /// The build's modules the worker knows by index ([`BuildKernel::register_module`]).
    registered: Vec<(u32, String)>,
    /// The workers this one replaced ([`BuildKernel::restage`]), each ending once its sessions have.
    retired: Vec<Child>,
    /// Whether the worker was told to end ([`Request::Retire`]), so that dropping it sends nothing.
    ended: bool,
    /// The worker's latest totals (instructions, cycles, CPU times), and those of the workers it replaced, which the
    /// process's background counters are the sum of.
    reported: Totals,
    earlier: Totals,
}

/// A kernel worker's instructions, cycles and user and system CPU times since it started.
#[derive(Clone, Copy, Default)]
struct Totals {
    instructions: u64,
    cycles: u64,
    cpu: [u64; 2],
}

impl std::ops::Add for Totals {
    type Output = Totals;
    fn add(self, o: Totals) -> Totals {
        Totals { instructions: self.instructions + o.instructions, cycles: self.cycles + o.cycles,
            cpu: [self.cpu[0] + o.cpu[0], self.cpu[1] + o.cpu[1]] }
    }
}

/// A constant the kernel checked: the elaborator's environment's constant at a position, as itself (modules that do
/// not see each other may each declare a constant of one name); the axiom it holds for that position
/// (`BuildKernel::hold`); a constant of a name the environment does not have (a realization's).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Confirmed {
    At(usize),
    Held(usize),
    Named(Name),
}

/// Whether `a` and `b` are one constant: the same name, universe parameters, kind, type and value.
fn same(a: &Const, b: &Const) -> bool {
    a.name == b.name && a.lparams == b.lparams && a.ty == b.ty && a.value_identity() == b.value_identity() && a.unsafe_ == b.unsafe_
        && std::mem::discriminant(&a.kind) == std::mem::discriminant(&b.kind)
}

/// The constant index as the caller's Lean environment sees it, from the kernel's first own position on
/// ([`Worker::own_from`]).
#[derive(Clone, Copy)]
struct Declarations<'a> {
    env: &'a Env,
    branch: Option<&'a crate::meta::BranchView>,
    own_from: usize,
}

#[cfg(test)]
impl<'a> From<&'a Env> for Declarations<'a> {
    fn from(env: &'a Env) -> Self { Self::branch(env, None, 0) }
}

impl<'a> Declarations<'a> {
    fn branch(env: &'a Env, branch: Option<&'a crate::meta::BranchView>, own_from: usize) -> Self {
        Self { env, branch, own_from }
    }

    fn index_of(self, name: Name) -> Option<usize> {
        match self.branch.and_then(|v| v.get(&name)) {
            Some(&i) => i.map(|i| i as usize),
            None => self.env.index_of(name),
        }.filter(|&i| i >= self.own_from)
    }

    fn get_indexed(self, st: &'a Store, name: Name) -> Option<(usize, &'a Const)> {
        self.index_of(name).map(|i| (i, self.env.at(st, i)))
    }
}

/// One declaration as installed in the append-only native environment.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) struct Installation {
    pub(crate) name: Name,
    pub(crate) index: usize,
}

impl Worker {
    fn retract(&mut self, env: &Env, names: &[Name]) -> Vec<Installation> {
        // A failed batch is the module's failure; its layer is not installed.
        let _ = self.finish();
        let Some(depth) = self.kept.layer_holding(names) else { return Vec::new() };
        self.request(&Request::Retract(depth as u32));
        self.done().expect("retract kernel layers");
        self.kept.retract(env, depth)
    }

    fn select_branch(&mut self, env: &Env, branch: Option<&crate::meta::BranchView>) {
        let branch = branch.filter(|v| !v.is_empty());
        let same_overlay = match (&self.branch, branch) {
            (Some(previous), Some(next)) => std::sync::Arc::ptr_eq(previous, next) || previous == next,
            (None, None) => true,
            _ => false,
        };
        if same_overlay && self.revision == Some(env.revision()) {
            return;
        }
        let mut changed = self.revision.map_or_else(Vec::new, |revision| env.unselected_since(revision));
        if !same_overlay {
            let previous = self.branch.as_ref();
            let names = previous.into_iter().flat_map(|v| v.keys()).chain(branch.into_iter().flat_map(|v| v.keys()));
            changed.extend(names.copied().filter(|n| previous.and_then(|v| v.get(n)) != branch.and_then(|v| v.get(n))));
        }
        let selected = Declarations::branch(env, branch, self.own_from);
        changed.retain(|&n| selected.index_of(n).is_none_or(|i| {
            !self.kept.confirmed.contains(&Confirmed::At(i)) && !self.kept.confirmed.contains(&Confirmed::Held(i))
        }));
        if !changed.is_empty() {
            let retracted = self.retract(env, &changed);
            self.kept.parked.extend(retracted);
        }
        self.branch = branch.cloned();
        self.revision = Some(env.revision());
    }

    /// The constants the kernel holds instead of the installations among `cs` (`BuildKernel::hold`).
    fn kernel_forms(&self, st: &Store, env: Declarations<'_>, cs: &[&Const]) -> Vec<Option<Const>> {
        cs.iter().map(|&c| env.get_indexed(st, c.name).filter(|&(_, installed)| std::ptr::eq(installed, c))
            .and_then(|(i, _)| self.kept.held.get(&i)).cloned()).collect()
    }

    fn submit(&mut self, st: &Store, env: &Env, cs: &[&Const]) -> Result<(), String> {
        self.finish()?;
        let env = Declarations::branch(env, self.branch.as_ref(), self.own_from);
        self.kept.resolve(env);
        if let Some(branch) = env.branch {
            self.kept.parked.extend(cs.iter().filter(|c| branch.contains_key(&c.name)).filter_map(|&c| {
                let (index, installed) = env.env.get_indexed(st, c.name)?;
                std::ptr::eq(c, installed).then_some(Installation { name: c.name, index })
            }));
        }
        let cs = self.kept.with_parked(st, env, cs);
        self.kept.remove_replayed(env, &cs);
        let mut forms = self.kernel_forms(st, env, &cs);
        for (&c, form) in cs.iter().zip(&mut forms) {
            if let Some((message, fallback, replacement)) = self.refused_before.remove(&c.name) {
                self.refused.push(Refusal { name: name(st, c.name), message, report: None, fallback });
                if let Some(replacement) = replacement {
                    if let Some(i) = env.index_of(c.name) {
                        self.kept.held.insert(i, replacement.clone());
                    }
                    *form = Some(replacement);
                }
            }
        }
        let cs: Vec<&Const> = cs.iter().zip(&forms).map(|(&c, f)| f.as_ref().unwrap_or(c)).collect();
        let cs = self.kept.unchecked(st, &cs, env);
        if cs.is_empty() { return Ok(()) }
        let (packet, written) = Writer::transport_ordered_in(st, env.env, &cs);
        let batch = written.iter().map(|c| (c.name, self.kept.key(st, env, c), name(st, c.name))).collect();
        let budgets = written.iter().map(|c| match self.kept.key(st, env, c) {
            Some(Confirmed::At(index) | Confirmed::Held(index)) => self.limits.get(&index).copied().unwrap_or_default(),
            _ => CheckLimit::default(),
        }).collect::<Vec<_>>();
        self.request(&Request::Check(packet, budgets));
        self.pending = Some(batch);
        Ok(())
    }
    // A transport failure loses the kernel environment. Panic in the active module or stand-in
    // so the build supervisor replays the checked prefix with a fresh kernel worker.
    /// The worker on these pipes, once it reports that it is ready.
    fn ready(child: Option<Child>, input: Box<dyn Write + Send>, output: Box<dyn Read + Send>, fd: std::os::fd::RawFd) -> Result<BuildKernel, String> {
        let mut worker = Worker {
            output: BufReader::new(output), input: BufWriter::new(input), fd, endpoint: EndpointId { pid: 0, slot: 0, serial: 0 }, child, pending: None, deferred_failure: None, lost: None,
            kept: Kept::default(), branch: None, revision: None, own_from: 0, report: None, refused: Vec::new(), refused_before: Default::default(), limits: Default::default(),
            installed: Vec::new(), replayed: 0, registered: Vec::new(), retired: Vec::new(), ended: false,
            reported: Totals::default(), earlier: Totals::default(),
        };
        worker.endpoint = EndpointId::from_bytes(&worker.read_done()??)?;
        Ok(BuildKernel::Background(worker))
    }

    fn request(&mut self, request: &Request) {
        // Any other request makes the open tentative layers part of the module, as the worker does.
        if settles(request) { self.kept.settle(); }
        // A kernel process that ended is reported by the answer awaited next.
        if let Err(e) = send(&mut self.input, request) { self.lost.get_or_insert(e); }
    }

    /// The answer to the request sent last; a kernel process that ended panics ([`Self::answer`]).
    fn done(&mut self) -> Result<Vec<u8>, String> {
        self.answer().unwrap_or_else(|lost| panic!("{lost}"))
    }

    /// The answer to the request sent last, or why there is none: the kernel process ended before the request
    /// ([`LOST_IDLE`]) or while it ran ([`LOST_IN_REQUEST`]).
    fn answer(&mut self) -> Result<Result<Vec<u8>, String>, String> {
        if let Some(e) = &self.lost {
            return Err(format!("{LOST_IDLE}: {e}"));
        }
        self.read_done().map_err(|e| {
            self.lost = Some(e.clone());
            format!("{LOST_IN_REQUEST}: {e}")
        })
    }

    /// [`Self::done`], interrupting the worker's check once `cancelled` while it waits.
    fn done_unless(&mut self, cancelled: &dyn Fn() -> bool) -> Result<Vec<u8>, String> {
        if cancelled() {
            self.endpoint.cancel();
        }
        if self.output.buffer().is_empty() {
            let mut poll = libc::pollfd { fd: self.fd, events: libc::POLLIN, revents: 0 };
            // Until the answer arrives (or the connection ends, which the read reports), polling every 10 ms.
            while unsafe { libc::poll(&mut poll, 1, 10) } <= 0 {
                if cancelled() {
                    self.endpoint.cancel();
                    break;
                }
            }
        }
        self.done()
    }

    /// The outer result covers the protocol. The inner result is the kernel's check.
    fn read_done(&mut self) -> Result<Result<Vec<u8>, String>, String> {
        let Response { result, report, instructions, cpu, cycles } = receive(&mut self.output)?;
        self.reported = Totals { instructions, cycles, cpu };
        self.charge();
        // The last refusal's exception stays until it is taken: an `addAsAxiom` checked after the refusal does not
        // clear it.
        if report.is_some() { self.report = report; }
        Ok(result)
    }
    /// Set the process's background counters to this worker's totals and its predecessors'.
    fn charge(&self) {
        let total = self.earlier + self.reported;
        crate::instr::set_background(total.instructions);
        crate::instr::set_background_cycles(total.cycles);
        crate::instr::set_background_cpu_times(total.cpu);
    }
    fn finish(&mut self) -> Result<(), String> {
        if let Some(error) = &self.deferred_failure { return Err(error.clone()); }
        let Some(names) = self.pending.take() else { return Ok(()) };
        let bytes = match self.done() {
            Ok(bytes) => bytes,
            Err(error) => {
                // Queries can catch this error, but the module that submitted the batch must still fail.
                if self.kept.in_module() { self.deferred_failure = Some(error.clone()); }
                return Err(error);
            }
        };
        let refused: Vec<Refusal> = if bytes.is_empty() { Vec::new() } else { bincode::deserialize(&bytes).map_err(|e| format!("kernel refusals: {e}"))? };
        // The batch is a layer. A refused declaration without a replacement leaves the kernel nothing of its name.
        let mut layer = Layer { names: Vec::with_capacity(names.len()), keys: Vec::new() };
        for (n, k, wire) in names {
            layer.names.push(n);
            if let Some(k) = k {
                let fallback = refused.iter().find(|r| r.name == wire).map(|r| r.fallback);
                if let Some(fallback) = fallback
                    && let Confirmed::At(i) | Confirmed::Held(i) = k
                {
                    self.kept.fallbacks.insert(i, fallback);
                }
                if fallback == Some(Fallback::None) || self.kept.confirm(k) {
                    layer.keys.push(k);
                }
            }
        }
        self.kept.tentative.push(layer);
        self.refused.extend(refused);
        Ok(())
    }
}

/// The declarations the worker's kernel holds, as the elaborator's side knows them.
#[derive(Default)]
struct Kept {
    confirmed: FxHashSet<Confirmed>,
    /// Constants the kernel has that the elaborator's environment does not have yet: an inductive block's, a
    /// tentative batch's candidates until they are published, with the position the name had when they were checked.
    unresolved: Vec<(Name, Option<usize>)>,
    /// The axioms the kernel holds for installations of the module's environment, by their positions
    /// (`BuildKernel::hold`).
    held: rustc_hash::FxHashMap<usize, Const>,
    /// The fallback actually installed by the worker for a refused declaration, by installation position.
    fallbacks: FxHashMap<usize, Fallback>,
    /// What was confirmed since the module started, which a module rollback discards.
    module: Option<Vec<Confirmed>>,
    /// The open tentative layers, oldest first.
    tentative: Vec<Layer>,
    /// Retracted or deferred declarations, waiting for a view that selects their installation.
    parked: FxHashSet<Installation>,
}

/// A tentative layer: its declarations' names, and what it confirmed (by position as they reach the environment).
struct Layer {
    names: Vec<Name>,
    keys: Vec<Confirmed>,
}

impl Kept {
    /// Whether `k` was not confirmed before.
    fn confirm(&mut self, k: Confirmed) -> bool {
        let new = self.confirmed.insert(k);
        if new && let Some(module) = &mut self.module { module.push(k); }
        new
    }
    /// What a check of `c` confirms: the environment's constant at its name's position, the axiom held for that
    /// position, or the name the environment does not have; nothing for another constant of a name the environment
    /// has.
    fn key<'a>(&self, st: &'a Store, env: impl Into<Declarations<'a>>, c: &Const) -> Option<Confirmed> {
        let Some((i, indexed)) = env.into().get_indexed(st, c.name) else { return Some(Confirmed::Named(c.name)) };
        if same(indexed, c) {
            Some(Confirmed::At(i))
        } else if self.held.get(&i).is_some_and(|h| same(h, c)) {
            Some(Confirmed::Held(i))
        } else {
            None
        }
    }
    /// Confirm `k` as part of the open layer that holds `n`.
    fn confirm_in_layer(&mut self, n: Name, k: Confirmed) {
        if self.confirm(k) && let Some(layer) = self.tentative.iter_mut().find(|l| l.names.contains(&n)) {
            layer.keys.push(k);
        }
    }
    /// Confirm by position what the kernel has that the environment has added since it was checked: the published
    /// constant, or the held axiom when the kernel holds one for that position.
    fn resolve<'a>(&mut self, env: impl Into<Declarations<'a>>) {
        let env = env.into();
        for (n, checked_at) in std::mem::take(&mut self.unresolved) {
            match env.index_of(n) {
                Some(i) if Some(i) != checked_at => {
                    let k = if self.held.contains_key(&i) { Confirmed::Held(i) } else { Confirmed::At(i) };
                    self.confirm_in_layer(n, k);
                }
                _ => self.unresolved.push((n, checked_at)),
            }
        }
    }
    fn unchecked<'a, 'e>(&self, st: &'e Store, cs: &[&'a Const], env: impl Into<Declarations<'e>>) -> Vec<&'a Const> {
        let env = env.into();
        unchecked(cs, |c| self.key(st, env, c).is_some_and(|k| self.confirmed.contains(&k)))
    }

    fn with_parked<'c, 'e>(
        &self, st: &'e Store, env: Declarations<'e>, cs: &'c [&'e Const],
    ) -> std::borrow::Cow<'c, [&'e Const]> {
        if self.parked.is_empty() && env.branch.is_none() {
            return std::borrow::Cow::Borrowed(cs);
        }
        let mut pending: Vec<_> = cs.iter().filter_map(|&c| {
            if env.branch.is_some_and(|v| v.contains_key(&c.name)) {
                env.get_indexed(st, c.name).filter(|&(_, installed)| std::ptr::eq(c, installed)).map(|(_, c)| c)
            } else {
                Some(c)
            }
        }).collect();
        pending.extend(self.parked.iter().filter_map(|&Installation { name, index }| {
            (env.index_of(name) == Some(index)).then(|| env.env.at(st, index))
        }));
        pending.sort_by_key(|c| env.index_of(c.name).unwrap_or(usize::MAX));
        pending.dedup_by_key(|c| c.name);
        std::borrow::Cow::Owned(pending)
    }
    fn remove_replayed(&mut self, env: Declarations<'_>, cs: &[&Const]) {
        if !self.parked.is_empty() {
            for c in cs {
                if let Some(index) = env.index_of(c.name) {
                    self.parked.remove(&Installation { name: c.name, index });
                }
            }
        }
    }
    fn in_module(&self) -> bool {
        self.module.is_some()
    }
    fn begin_module(&mut self) {
        assert!(self.module.is_none());
        self.module = Some(Vec::new());
        self.held.clear();
        self.fallbacks.clear();
        self.parked.clear();
    }
    fn commit_module(&mut self) {
        self.module.take().expect("active module");
    }
    fn rollback_module(&mut self) {
        for k in self.module.take().expect("active module") { self.confirmed.remove(&k); }
        self.unresolved.clear();
        self.fallbacks.clear();
    }
    /// A batch the worker installed as a tentative layer: what the environment has is confirmed by position, the
    /// rest once it is published.
    fn add_layer<'a>(&mut self, st: &'a Store, env: impl Into<Declarations<'a>>, batch: &[&Const]) {
        let env = env.into();
        self.tentative.push(Layer { names: batch.iter().map(|c| c.name).collect(), keys: Vec::new() });
        for &c in batch {
            match self.key(st, env, c) {
                Some(Confirmed::Named(_)) | None => self.unresolved.push((c.name, env.index_of(c.name))),
                Some(k) => self.confirm_in_layer(c.name, k),
            }
        }
    }
    /// The depth of the first open layer holding any of `names`.
    fn layer_holding(&self, names: &[Name]) -> Option<usize> {
        self.tentative.iter().position(|layer| layer.names.iter().any(|n| names.contains(n)))
    }
    /// Roll back the layers from `depth` on and return their published installations.
    fn retract(&mut self, env: &Env, depth: usize) -> Vec<Installation> {
        let mut keys = FxHashSet::default();
        let mut installations = Vec::new();
        let layers = self.tentative.drain(depth..);
        let mut names = FxHashSet::default();
        for layer in layers {
            names.extend(layer.names);
            keys.extend(layer.keys);
        }
        self.unresolved.retain(|(n, _)| !names.contains(n));
        for key in &keys {
            self.confirmed.remove(key);
            if let Confirmed::At(index) | Confirmed::Held(index) = *key {
                self.fallbacks.remove(&index);
                installations.push(Installation { name: env.name_at(index), index });
            }
        }
        if let Some(module) = &mut self.module { module.retain(|k| !keys.contains(k)); }
        installations
    }
    /// The open layers are part of the module now.
    fn settle(&mut self) {
        self.tentative.clear();
    }
}

/// Whether the worker makes its open layers part of the module before `request`: at the module's boundaries.
fn settles(request: &Request) -> bool {
    matches!(request, Request::RegisterModule { .. } | Request::ImportSection(..) | Request::WriteBootstrapImage(..) | Request::LoadBootstrapImage(..)
        | Request::LoadRootImage(..) | Request::NewRoot | Request::EnterRoot { .. } | Request::BeginModule(_) | Request::CommitModule(_) | Request::RollbackModule | Request::Fork(_)
        | Request::WriteImage(..) | Request::Retire | Request::Quit)
}

/// Keep unconfirmed declarations, retaining a whole inductive block when any of its members is needed by the
/// packet's binary encoding. A block already checked at its inductive command needs no second packet.
fn unchecked<'a>(cs: &[&'a Const], confirmed: impl Fn(&Const) -> bool) -> Vec<&'a Const> {
    let pending: Vec<_> = cs.iter().copied().filter(|c| !confirmed(c)).collect();
    if pending.iter().all(|c| !matches!(c.kind, Kind::Induct { .. } | Kind::Ctor { .. } | Kind::Rec { .. })) {
        return pending;
    }
    let by_name: FxHashMap<_, _> = cs.iter().map(|&c| (c.name, c)).collect();
    let block = |c: &Const| match &c.kind {
        Kind::Induct { all, .. } | Kind::Rec { all, .. } => all.first().copied(),
        Kind::Ctor { induct, .. } => match by_name.get(induct).map(|c| &c.kind) {
            Some(Kind::Induct { all, .. }) => all.first().copied(),
            _ => Some(*induct),
        },
        _ => None,
    };
    let needed: FxHashSet<_> = pending.iter().filter_map(|c| block(c)).collect();
    cs.iter().copied().filter(|c| !confirmed(c) || block(c).is_some_and(|b| needed.contains(&b))).collect()
}

fn is_eof_err(err: &str) -> bool {
    err.contains("failed to fill whole buffer") || err.contains("unexpected end of file")
}

impl Drop for Worker {
    fn drop(&mut self) {
        // A panic ends the build: its retired workers end with it rather than wait for their sessions.
        for child in &mut self.retired {
            if std::thread::panicking() { let _ = child.kill(); }
            let _ = child.wait();
        }
        if self.ended { return; }
        if let Some(child) = &mut self.child
            && child.try_wait().ok().flatten().is_some()
        {
            return;
        }
        let mut shutdown = || -> Result<(), String> {
            if self.pending.is_some() {
                match self.read_done() {
                    Ok(Ok(_)) | Ok(Err(_)) => {}
                    Err(e) if is_eof_err(&e) => return Ok(()),
                    Err(e) => return Err(e),
                }
            }
            send(&mut self.input, &Request::Quit)?;
            match self.read_done() {
                Ok(Ok(_)) | Ok(Err(_)) => Ok(()),
                Err(e) if is_eof_err(&e) => Ok(()),
                Err(e) => Err(e),
            }
        };
        let failed = std::thread::panicking() || shutdown().is_err();
        if let Some(child) = &mut self.child {
            if failed && child.try_wait().ok().flatten().is_none() {
                let _ = child.kill();
            }
            let _ = child.wait();
        }
    }
}

fn decode(st: &mut Option<Store>, bytes: &[u8]) -> Vec<Const> {
    let (store, cs) = crate::ingest::read_module(st.take().expect("worker store"), bytes);
    *st = Some(store);
    cs
}

fn run(input: Box<dyn Read>, output: Box<dyn Write>) -> Result<(), String> {
    let (mut input, mut output) = (input, output);
    let base = {
        let mut host = HOST.lock().unwrap();
        new_slot(&mut host, None)
    };
    endpoint_thread(base);
    listen_for_cancels()?;
    let mut endpoint = Endpoint::begin(EndpointId { pid: std::process::id(), slot: base.index, serial: 0 });
    // Every module the build imports arrives as a section, its dependencies' as their bootstrap sections. The process
    // ends with the worker, so the kernel is never dropped: that would only take time.
    let mut kernel = std::mem::ManuallyDrop::new(Kernel::empty(std::num::NonZeroUsize::MIN));
    // Retain declarations and handles beside the elaborator, without bootstrap value caches or freed pages.
    kernel.input.flush().map_err(|e| e.to_string())?;
    release_checking_memory(&mut kernel)?;
    // The base's input as the sessions start from it, frozen again once a request changed it.
    let mut frozen: Option<std::sync::Arc<leap_kernel::snapshot::Frozen>> = None;
    send(&mut output, &endpoint.response(Ok(endpoint.id.bytes()), None))?;
    loop {
        match requests(&mut kernel, &mut input, &mut output, &mut endpoint)? {
            Stop::Fork(name) => {
                let session = open_session(&mut kernel, &mut frozen, &mut endpoint.changed, &name);
                send(&mut output, &endpoint.response(session.map(|id| id.bytes()), None))?;
            }
            Stop::Quit => return send(&mut output, &endpoint.response(Ok(Vec::new()), None)),
            Stop::Retire => {
                wait_sessions();
                return Ok(());
            }
            Stop::Closed => return Ok(()),
        }
    }
}

/// An endpoint of the kernel process, as its client addresses it: the process, the endpoint's slot, and the serial of
/// the session it serves (0 for the base, which the process's client talks to on its pipes). A session serves one
/// client ([`Request::Fork`]) from the base's input as it was then; its slot serves later sessions once it ends.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EndpointId {
    pid: u32,
    slot: u32,
    serial: u64,
}

impl EndpointId {
    fn bytes(&self) -> Vec<u8> {
        [&self.pid.to_le_bytes()[..], &self.slot.to_le_bytes(), &self.serial.to_le_bytes()].concat()
    }

    fn from_bytes(bytes: &[u8]) -> Result<Self, String> {
        let bytes: [u8; 16] = bytes.try_into().map_err(|_| "a kernel endpoint's address".to_string())?;
        let word = |i: usize| u32::from_le_bytes(bytes[i..i + 4].try_into().unwrap());
        Ok(Self { pid: word(0), slot: word(4), serial: u64::from_le_bytes(bytes[8..].try_into().unwrap()) })
    }

    /// Cancel the endpoint's running check, if it still serves the same client; a session whose client has not
    /// connected yet ends.
    pub fn cancel(&self) {
        use std::os::linux::net::SocketAddrExt;
        let message = [&self.slot.to_le_bytes()[..], &self.serial.to_le_bytes()].concat();
        if let Ok(socket) = std::os::unix::net::UnixDatagram::unbound()
            && let Ok(address) = std::os::unix::net::SocketAddr::from_abstract_name(cancel_socket(self.pid))
        {
            let _ = socket.send_to_addr(&message, &address);
        }
    }

    /// The user and system CPU time of the endpoint's threads, in nanoseconds: its requests thread and its checking
    /// threads, over every client its slot served.
    pub fn cpu_times(&self) -> [u64; 2] {
        let name = endpoint_name(self.slot);
        // `USER_HZ`, in which `/proc` counts CPU time: 100 on Linux.
        const TICK: u64 = 10_000_000;
        let mut total = [0; 2];
        let Ok(tasks) = std::fs::read_dir(format!("/proc/{}/task", self.pid)) else { return total };
        for task in tasks.flatten() {
            let Ok(stat) = std::fs::read_to_string(task.path().join("stat")) else { continue };
            let Some((head, fields)) = stat.rsplit_once(") ") else { continue };
            if head.split_once('(').map(|(_, comm)| comm) != Some(name.as_str()) { continue; }
            // Fields 14 and 15, `utime` and `stime`, counted from field 3.
            let fields: Vec<&str> = fields.split_whitespace().collect();
            for (k, field) in [11, 12].into_iter().enumerate() {
                total[k] += fields.get(field).and_then(|f| f.parse::<u64>().ok()).unwrap_or(0) * TICK;
            }
        }
        total
    }
}

/// The name of an endpoint's threads, by which its CPU time is read ([`EndpointId::cpu_times`]).
fn endpoint_name(slot: u32) -> String { format!("kernel-{slot}") }

/// The abstract datagram socket a kernel process takes cancellations at ([`EndpointId::cancel`]).
fn cancel_socket(pid: u32) -> String { format!("leap-kernel-cancel-{pid}") }

/// A thread that serves one endpoint after another: the base's, or sessions'.
struct Slot {
    index: u32,
    /// Whether the client cancelled the running check (`Limits`).
    cancel: std::sync::atomic::AtomicBool,
    /// The serial of the session the slot serves, and the socket its thread waits at until the session's client
    /// connects.
    session: std::sync::Mutex<(u64, Option<String>)>,
    /// The sessions the slot's thread is to serve; none for the base's.
    queue: Option<std::sync::mpsc::Sender<Session>>,
}

/// A session handed to its slot's thread: its client's socket, the input it starts from, and its address.
struct Session {
    listener: std::os::unix::net::UnixListener,
    frozen: std::sync::Arc<leap_kernel::snapshot::Frozen>,
    id: EndpointId,
}

/// The kernel process's slots, the idle sessions' among them, and the sessions not yet ended.
struct Host {
    slots: Vec<&'static Slot>,
    idle: Vec<u32>,
    live: usize,
    serial: u64,
}

static HOST: std::sync::Mutex<Host> = std::sync::Mutex::new(Host { slots: Vec::new(), idle: Vec::new(), live: 0, serial: 0 });
/// Notified whenever a session ends.
static ENDED: std::sync::Condvar = std::sync::Condvar::new();

thread_local! {
    /// The slot this thread serves.
    static SLOT: std::cell::Cell<Option<&'static Slot>> = const { std::cell::Cell::new(None) };
}

fn new_slot(host: &mut Host, queue: Option<std::sync::mpsc::Sender<Session>>) -> &'static Slot {
    let slot: &'static Slot = Box::leak(Box::new(Slot {
        index: host.slots.len() as u32,
        cancel: std::sync::atomic::AtomicBool::new(false),
        session: std::sync::Mutex::new((0, None)),
        queue,
    }));
    host.slots.push(slot);
    slot
}

/// Make the calling thread `slot`'s: its checks run on checking threads of the slot's own, which carry its name.
fn endpoint_thread(slot: &'static Slot) {
    SLOT.set(Some(slot));
    let name = std::ffi::CString::new(endpoint_name(slot.index)).expect("a thread name");
    // SAFETY: `PR_SET_NAME` reads the NUL-terminated name, which outlives the call.
    leap_kernel::parse::bind_checkers(leap_kernel::parse::checker_pool(move || unsafe { libc::prctl(libc::PR_SET_NAME, name.as_ptr()); }));
}

/// The flag that cancels the calling endpoint thread's running check.
fn cancel_flag() -> &'static std::sync::atomic::AtomicBool {
    &SLOT.get().expect("a kernel endpoint's thread").cancel
}

/// Whether the calling thread serves a session, rather than the base.
fn in_session() -> bool {
    SLOT.get().is_some_and(|slot| slot.queue.is_some())
}

/// Take cancellations ([`EndpointId::cancel`]) on a thread of their own.
fn listen_for_cancels() -> Result<(), String> {
    use std::os::linux::net::SocketAddrExt;
    let name = cancel_socket(std::process::id());
    let address = std::os::unix::net::SocketAddr::from_abstract_name(&name).map_err(|e| e.to_string())?;
    let socket = std::os::unix::net::UnixDatagram::bind_addr(&address).map_err(|e| format!("{name}: {e}"))?;
    std::thread::Builder::new().name("kernel-cancel".into()).spawn(move || {
        let mut message = [0u8; 12];
        loop {
            match socket.recv(&mut message) {
                Ok(12) => {}
                Ok(_) => continue,
                Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                Err(_) => return,
            }
            let index = u32::from_le_bytes(message[..4].try_into().unwrap());
            let serial = u64::from_le_bytes(message[4..].try_into().unwrap());
            let Some(slot) = HOST.lock().unwrap().slots.get(index as usize).copied() else { continue };
            let session = slot.session.lock().unwrap();
            if session.0 != serial { continue; }
            slot.cancel.store(true, std::sync::atomic::Ordering::Relaxed);
            // A session still waiting for its client takes this connection and ends with it at once.
            if let Some(name) = &session.1
                && let Ok(address) = std::os::unix::net::SocketAddr::from_abstract_name(name)
            {
                let _ = std::os::unix::net::UnixStream::connect_addr(&address);
            }
        }
    }).map(drop).map_err(|e| format!("start the kernel's cancellation thread: {e}"))
}

/// Open a session for a client that connects at the abstract socket `name`, from the base's input as it is now: frozen
/// again when a request changed it since the last freeze, the base going on with a thaw of it.
fn open_session(kernel: &mut Kernel, frozen: &mut Option<std::sync::Arc<leap_kernel::snapshot::Frozen>>, changed: &mut bool, name: &str) -> Result<EndpointId, String> {
    use std::os::linux::net::SocketAddrExt;
    let threads = std::num::NonZeroUsize::MIN;
    if *changed || frozen.is_none() {
        let input = std::mem::replace(&mut kernel.input, leap_kernel::parse::Input::new(threads));
        match leap_kernel::snapshot::freeze(input) {
            Ok(f) => {
                kernel.input = leap_kernel::snapshot::thaw(&f, threads);
                *frozen = Some(f);
                *changed = false;
            }
            Err((error, input)) => {
                kernel.input = input;
                return Err(format!("freeze the kernel for a session: {error}"));
            }
        }
    }
    let address = std::os::unix::net::SocketAddr::from_abstract_name(name).map_err(|e| e.to_string())?;
    let listener = std::os::unix::net::UnixListener::bind_addr(&address).map_err(|e| format!("{name}: {e}"))?;
    let mut host = HOST.lock().unwrap();
    let slot = match host.idle.pop() {
        Some(index) => host.slots[index as usize],
        None => session_thread(&mut host)?,
    };
    host.serial += 1;
    let id = EndpointId { pid: std::process::id(), slot: slot.index, serial: host.serial };
    *slot.session.lock().unwrap() = (id.serial, Some(name.to_owned()));
    slot.cancel.store(false, std::sync::atomic::Ordering::Relaxed);
    host.live += 1;
    let session = Session { listener, frozen: frozen.clone().expect("the frozen base"), id };
    slot.queue.as_ref().expect("a session slot").send(session).map_err(|_| "a kernel session thread ended".to_string())?;
    Ok(id)
}

/// A new session slot and its thread, which serves the sessions it is handed one after another.
fn session_thread(host: &mut Host) -> Result<&'static Slot, String> {
    let (queue, sessions) = std::sync::mpsc::channel::<Session>();
    let slot = new_slot(host, Some(queue));
    start_uncounted(endpoint_name(slot.index), Box::new(move || {
        endpoint_thread(slot);
        // Its checking threads, which it starts, inherit the priority.
        crate::build::recovery::yield_to_zygote();
        for session in sessions {
            if let Err(e) = serve_session(slot, session) {
                eprintln!("kernel session {}: {e}", slot.index);
            }
            collect_pages();
            *slot.session.lock().unwrap() = (0, None);
            let mut host = HOST.lock().unwrap();
            host.idle.push(slot.index);
            host.live -= 1;
            ENDED.notify_all();
        }
    })).map_err(|e| format!("start a kernel session thread: {e}"))?;
    Ok(slot)
}

/// A thread to start, by name, and the answer to whether it started.
type Start = (String, Box<dyn FnOnce() + Send>, std::sync::mpsc::Sender<std::io::Result<()>>);

/// The starter thread's queue: it starts the sessions' threads.
static STARTER: std::sync::OnceLock<std::sync::mpsc::Sender<Start>> = std::sync::OnceLock::new();

/// Start the starter thread, before any thread opens a counter. A thread inherits the counters of the thread that
/// starts it, and reading an inherited counter counts its live inheritors too, so a session started by the base would
/// count in each of the base's responses while it runs.
fn starter() -> Result<(), String> {
    let (starts, requests) = std::sync::mpsc::channel::<Start>();
    STARTER.set(starts).map_err(|_| "a second kernel starter thread".to_string())?;
    std::thread::Builder::new().name("kernel-starter".into()).spawn(move || {
        for (name, body, started) in requests {
            let _ = started.send(std::thread::Builder::new().name(name).stack_size(crate::stack::STACK_BYTES).spawn(body).map(drop));
        }
    }).map(drop).map_err(|e| format!("start the kernel's starter thread: {e}"))
}

/// Start a thread on the starter thread, with none of the calling thread's counters.
fn start_uncounted(name: String, body: Box<dyn FnOnce() + Send>) -> std::io::Result<()> {
    let (started, answer) = std::sync::mpsc::channel();
    STARTER.get().expect("the kernel's starter thread").send((name, body, started)).map_err(|_| std::io::Error::other("the kernel's starter thread ended"))?;
    answer.recv().map_err(|_| std::io::Error::other("the kernel's starter thread ended"))?
}

/// Serve a session's client from a thaw of the base it was opened on, with counters from zero, until it closes the
/// connection or quits.
fn serve_session(slot: &'static Slot, session: Session) -> Result<(), String> {
    let Session { listener, frozen, id } = session;
    let (stream, _) = listener.accept().map_err(|e| format!("accept a kernel session's client: {e}"))?;
    slot.session.lock().unwrap().1 = None;
    drop(listener);
    let mut kernel = Kernel { input: leap_kernel::snapshot::thaw(&frozen, std::num::NonZeroUsize::MIN), to: super::ToKernel::new() };
    drop(frozen);
    let mut input = BufReader::new(stream.try_clone().map_err(|e| e.to_string())?);
    let mut output = BufWriter::new(stream);
    let mut endpoint = Endpoint::begin(id);
    send(&mut output, &endpoint.response(Ok(id.bytes()), None))?;
    match requests(&mut kernel, &mut input, &mut output, &mut endpoint)? {
        Stop::Closed => Ok(()),
        Stop::Quit => send(&mut output, &endpoint.response(Ok(Vec::new()), None)),
        Stop::Fork(_) | Stop::Retire => Err("a session opens no sessions and is not retired".into()),
    }
}

/// Wait until every session has ended.
fn wait_sessions() {
    let mut host = HOST.lock().unwrap();
    while host.live > 0 {
        host = ENDED.wait(host).unwrap();
    }
}

/// The client an endpoint thread serves, and its counters when it began to.
struct Endpoint {
    id: EndpointId,
    instructions: u64,
    cycles: u64,
    cpu: [u64; 2],
    /// The base's: whether a request changed its input since the last session's freeze.
    changed: bool,
}

impl Endpoint {
    fn begin(id: EndpointId) -> Self {
        Self { id, instructions: crate::instr::count_with_threads(), cycles: crate::instr::cycles_with_threads(), cpu: id.cpu_times(), changed: true }
    }

    fn response(&self, result: Result<Vec<u8>, String>, report: Option<super::report::Report>) -> Response {
        let cpu = self.id.cpu_times();
        Response {
            result,
            report,
            instructions: crate::instr::count_with_threads() - self.instructions,
            cpu: [cpu[0].saturating_sub(self.cpu[0]), cpu[1].saturating_sub(self.cpu[1])],
            cycles: crate::instr::cycles_with_threads() - self.cycles,
        }
    }

    /// An endpoint on the calling thread with a slot of its own, outside any process's host.
    #[cfg(test)]
    fn local() -> Self {
        let slot: &'static Slot = Box::leak(Box::new(Slot { index: u32::MAX, cancel: Default::default(), session: Default::default(), queue: None }));
        SLOT.set(Some(slot));
        Self::begin(EndpointId { pid: std::process::id(), slot: slot.index, serial: 0 })
    }
}

#[derive(Debug, PartialEq, Eq)]
enum Stop {
    Fork(String),
    Quit,
    Retire,
    Closed,
}

/// Serve requests until `Quit`, `Retire` (answered), clean EOF between requests (`Closed`), or a `Fork`, whose socket
/// name it answers.
fn requests(kernel: &mut Kernel, input: &mut impl Read, output: &mut impl Write, endpoint: &mut Endpoint) -> Result<Stop, String> {
    let mut initial = Store::empty();
    // The decoder's zero level and empty level list survive request-local arena resets.
    initial.lv.checkpoint();
    let mut store = Some(initial);
    let mut module = ModuleTransaction(None);
    let mut tentative = Tentative(Vec::new());
    let mut retiring = false;
    let mut imports_since_trim: u32 = 0;
    // An import root's view, once entered: the checkpoint it lasts in, never committed.
    let mut root: Option<leap_kernel::parse::Checkpoint> = None;
    loop {
        let Some(request) = receive_next(input)? else {
            return Ok(Stop::Closed);
        };
        // A cancellation is its check's: one signalled after the check ended is the next request's to forget.
        cancel_flag().store(false, std::sync::atomic::Ordering::Relaxed);
        if settles(&request) { tentative.settle(kernel)?; }
        if !matches!(request, Request::Fork(_)) { endpoint.changed = true; }
        let result = match request {
            Request::RegisterModule { index, name } => kernel.input.name_native_module(index, &name).map(|()| Vec::new()).map_err(|e| e.to_string()),
            Request::ImportSection(m, at) => import_section(kernel, &m, &at).and_then(|()| {
                imports_since_trim += 1;
                if !in_session()
                    && module.0.is_none()
                    && imports_since_trim >= 32
                {
                    imports_since_trim = 0;
                    release_checking_memory(kernel)?;
                }
                Ok(Vec::new())
            }),
            Request::WriteBootstrapImage(path, set, base) => write_bootstrap_image(&path, &set, base.as_ref().map(|(p, n)| (p.as_path(), *n))).map(|()| Vec::new()),
            Request::LoadBootstrapImage(path, sections) => load_bootstrap_image(&path, &sections)
                .map(|input| { imports_since_trim = 0; *kernel = Kernel { input, to: super::ToKernel::new() }; Vec::new() }),
            Request::LoadRootImage(path, sections) => load_root_image(&path, &sections)
                .map(|input| { imports_since_trim = 0; *kernel = Kernel { input, to: super::ToKernel::new() }; Vec::new() }),
            Request::NewRoot => {
                imports_since_trim = 0;
                *kernel = Kernel { input: leap_kernel::parse::Input::new_root(std::num::NonZeroUsize::MIN), to: super::ToKernel::new() };
                Ok(Vec::new())
            }
            Request::EnterRoot { index, name, imports, partial_axioms } => {
                if root.is_some() || module.0.is_some() {
                    return Err("an import root is entered once, in a kernel of its own".into());
                }
                enter_root(kernel, index, &name, &imports, &partial_axioms).map(|checkpoint| { root = Some(checkpoint); Vec::new() })
            }
            // A module the kernel cannot enter (an import clash) leaves no transaction behind.
            Request::BeginModule(m) => module.begin(kernel, m).map(|()| Vec::new()),
            Request::CommitModule(provenance) => module.commit(kernel, provenance).map(|(hash, mut bytes)| {
                bytes.splice(0..0, hash);
                bytes
            }),
            Request::RollbackModule => module.rollback(kernel).map(|()| Vec::new()),
            Request::Check(bytes, budgets) => {
                let cs = decode(&mut store, &bytes);
                drop(bytes);
                let st = store.as_mut().unwrap();
                tentative.layer(kernel, |kernel| check_recovering(kernel, st, &cs.iter().collect::<Vec<_>>(), &budgets))
                    .map(|refused| if refused.is_empty() { Vec::new() } else { bincode::serialize(&refused).expect("serialize refusals") })
            }
            Request::Tentative(bytes, mutual, budget) => {
                let cs = decode(&mut store, &bytes);
                drop(bytes);
                let st = store.as_ref().unwrap();
                let cs: Vec<_> = cs.iter().collect();
                tentative.layer(kernel, |kernel| check_within(kernel, st, &cs, mutual, budget)).map(|()| Vec::new())
            }
            Request::Probe(bytes, prefix, mutual) => {
                let cs = decode(&mut store, &bytes);
                drop(bytes);
                let st = store.as_mut().unwrap();
                probe_declarations(kernel, st, &cs.iter().collect::<Vec<_>>(), prefix, mutual).map(|()| Vec::new())
            }
            Request::Retract(depth) => tentative.retract(kernel, depth as usize).map(|()| Vec::new()),
            Request::KernelQuery(bytes, nlocals, op) => {
                let mut cs = decode(&mut store, &bytes);
                drop(bytes);
                let st = store.as_mut().unwrap();
                let Some(at) = cs.len().checked_sub(op.arity()) else {
                    return Err("a kernel query without its query terms".into());
                };
                let queries = cs.split_off(at);
                let params = queries[0].lparams.clone();
                let terms: Vec<Expr> = queries.iter().map(|q| q.ready_value().expect("a query definition")).collect();
                kernel.query(st, &params, &cs, &terms, nlocals as usize, op).map(|answer| match answer {
                    super::Answer::Whnf(e) => {
                        let c = Const { name: Name::ANON, lparams: params, ty: e, kind: Kind::Def { value: e, hints: Hints::Opaque, all: Block::Alone, partial: false }, unsafe_: false };
                        Writer::transport(st, &[&c])
                    }
                    super::Answer::IsDefEq(b) => vec![u8::from(b)],
                    super::Answer::Checked => Vec::new(),
                })
            }
            Request::Declared(n) => {
                let st = store.as_mut().unwrap();
                let n = intern(st, n);
                Ok(vec![u8::from(kernel.declared(st, n))])
            }
            Request::Inductive(bytes) => {
                let block = decode(&mut store, &bytes);
                drop(bytes);
                let st = store.as_mut().unwrap();
                tentative.layer(kernel, |kernel| kernel.inductive(st, &block)).map(|out| Writer::transport(st, &out.iter().collect::<Vec<_>>()))
            }
            Request::Fork(name) => {
                if module.0.is_some() { return Err("opening a kernel session inside a module".into()); }
                if imports_since_trim > 0 {
                    imports_since_trim = 0;
                    release_checking_memory(kernel)?;
                }
                return Ok(Stop::Fork(name));
            }
            Request::WriteImage(path, sections) => if module.0.is_some() {
                Err("restaging a kernel worker inside a module".into())
            } else {
                leap_kernel::snapshot::write_bootstrap(&kernel.input, &path, &sections, crate::artifact::toolchain())
                    .map(|()| Vec::new()).map_err(|e| format!("{}: {e}", path.display()))
            },
            Request::Retire => { retiring = true; Ok(Vec::new()) }
            Request::Quit => return Ok(Stop::Quit),
        };
        let report = kernel.take_report().filter(|_| result.is_err());
        reset_request_terms(kernel, store.as_mut().unwrap());
        if kernel.input.take_large_checking_release() {
            collect_pages();
        }
        send(output, &endpoint.response(result, report))?;
        cancel_flag().store(false, std::sync::atomic::Ordering::Relaxed);
        if retiring { return Ok(Stop::Retire); }
    }
}

struct ModuleCheckpoint {
    input: leap_kernel::parse::Checkpoint,
    memo: super::Checkpoint,
}

impl ModuleCheckpoint {
    fn new(kernel: &mut Kernel) -> Result<Self, String> {
        let input = kernel.input.checkpoint().map_err(|e| e.to_string())?;
        Ok(Self { input, memo: kernel.to.checkpoint() })
    }
}

fn probe_declarations(
    kernel: &mut Kernel, st: &mut Store, cs: &[&Const], prefix: usize, mutual: bool,
) -> Result<(), String> {
    let checkpoint = ModuleCheckpoint::new(kernel)?;
    let (prefix, candidates) = cs.split_at(prefix);
    let result = (|| {
        if !prefix.is_empty() {
            check_recovering(kernel, st, prefix, &[])?;
        }
        kernel.check_finished_batch(st, candidates, mutual.then_some(candidates.len()))
    })();
    let rollback = kernel.input.rollback(checkpoint.input).map_err(|e| e.to_string());
    kernel.to.rollback(checkpoint.memo);
    rollback.and(result)
}

/// Check the batch `cs`, its last `budget.candidates` declarations (`mutual`'s) within `budget.heartbeats`.
fn check_within(kernel: &mut Kernel, st: &Store, cs: &[&Const], mutual: Option<usize>, budget: Budget) -> Result<(), String> {
    let (unlimited, candidates) = cs.split_at(cs.len() - budget.candidates);
    if !unlimited.is_empty() {
        kernel.check_finished_batch(st, unlimited, None)?;
    }
    if candidates.is_empty() { return Ok(()) }
    leap_kernel::limits::with_limits(budget.heartbeats, budget.max_rec_depth, cancel_flag(), || kernel.check_finished_batch(st, candidates, mutual))
}

#[cfg(test)]
fn validate(kernel: &mut Kernel, st: &Store, cs: &[&Const], mutual: Option<usize>) -> Result<(), String> {
    let checkpoint = ModuleCheckpoint::new(kernel)?;
    let result = kernel.to.declare_batch(st, &mut kernel.input, cs, mutual)
        .and_then(|()| kernel.input.flush().map_err(|e| e.to_string()));
    let rollback = kernel.input.rollback(checkpoint.input).map_err(|e| e.to_string());
    kernel.to.rollback(checkpoint.memo);
    rollback.and(result)
}

/// The refusals among `refused` of the names `names`, in order, removed from it.
fn take_named(refused: &mut Vec<Refusal>, names: &[WireName]) -> Vec<Refusal> {
    let (taken, kept) = std::mem::take(refused).into_iter().partition(|r| names.contains(&r.name));
    *refused = kept;
    taken
}

/// A declaration the kernel refused in a `Check`, and what Lean's `addAsAxiom` put in its place.
#[derive(Serialize, Deserialize)]
pub struct Refusal {
    name: WireName,
    /// The kernel's error.
    pub message: String,
    /// Its structured exception, read before the refused declaration was rolled back.
    pub report: Option<super::report::Report>,
    pub fallback: Fallback,
}

impl Refusal {
    pub fn name(&self, st: &mut Store) -> Name {
        self.name.iter().fold(Name::ANON, |p, c| match c {
            Component::Str(s) => st.names.str(p, s),
            Component::Num(n) => st.names.num(p, *n),
        })
    }
}

/// `addAsAxiom`'s replacement for a refused declaration, in the order it tries them.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Serialize, Deserialize)]
pub enum Fallback {
    /// A safe axiom at the declaration's type (definitions and theorems).
    AtType,
    /// `axiom n : sorryAx.{1} Prop true`, without universe parameters.
    Sorry,
    /// Neither was accepted: the kernel has nothing of the name.
    None,
}

impl Fallback {
    /// `addAsAxiom`'s checked replacement, with the refused declaration's name.
    pub fn replacement(self, st: &mut Store, c: &Const) -> Option<Const> {
        let (ty, lparams) = match self {
            Self::AtType => (c.ty, c.lparams.clone()),
            Self::Sorry => {
                let sorry = st.names.of("sorryAx");
                let one = st.lv.succ(crate::level::LevelStore::ZERO);
                let f = st.cnst(sorry, &[one]);
                let prop = st.prop();
                let tt = st.names.of("Bool.true");
                let tt = st.cnst(tt, &[]);
                (st.apps(f, &[prop, tt]), Vec::new())
            }
            Self::None => return None,
        };
        Some(Const { name: c.name, lparams, ty, kind: Kind::Axiom, unsafe_: false })
    }
}

/// Lean's `addDeclCore` checking a batch of asynchronously added declarations: the batch at once, and when the kernel
/// refuses it, one declaration or mutual block at a time, a refused single declaration replaced as `addAsAxiom`
/// does while the rest of the batch is checked against the environment with the replacement. A refused block
/// refuses the request.
fn check_recovering(kernel: &mut Kernel, st: &mut Store, cs: &[&Const], budgets: &[CheckLimit]) -> Result<Vec<Refusal>, String> {
    assert!(budgets.is_empty() || budgets.len() == cs.len());
    if budgets.is_empty() || budgets.iter().all(|&budget| budget == budgets[0]) {
        let budget = budgets.first().copied().unwrap_or_default();
        if leap_kernel::limits::with_limits(budget.heartbeats, budget.max_rec_depth, cancel_flag(), || attempt(kernel, st, cs))?.is_ok() {
            return Ok(Vec::new());
        }
    }
    let mut refused = Vec::new();
    for unit in units(st, cs) {
        let limits = unit.iter().filter_map(|(i, _)| budgets.get(*i));
        let budget = CheckLimit {
            heartbeats: limits.clone().map(|limit| limit.heartbeats).filter(|&n| n != 0).min().unwrap_or(0),
            max_rec_depth: limits.map(|limit| limit.max_rec_depth).filter(|&n| n != 0).min().unwrap_or(0),
        };
        let unit: Vec<&Const> = unit.into_iter().map(|(_, c)| c).collect();
        let Err((message, report)) = leap_kernel::limits::with_limits(budget.heartbeats, budget.max_rec_depth, cancel_flag(), || attempt(kernel, st, &unit))? else { continue };
        let [c] = unit[..] else { return Err(message) };
        if matches!(c.kind, Kind::Induct { .. } | Kind::Ctor { .. } | Kind::Rec { .. } | Kind::Quot(..)) {
            return Err(message);
        }
        let at_type = matches!(c.kind, Kind::Def { .. } | Kind::Thm { .. })
            .then(|| Fallback::AtType.replacement(st, c).unwrap());
        let fallback = if let Some(a) = at_type && attempt(kernel, st, &[&a])?.is_ok() {
            Fallback::AtType
        } else {
            let a = Fallback::Sorry.replacement(st, c).unwrap();
            if attempt(kernel, st, &[&a])?.is_ok() { Fallback::Sorry } else { Fallback::None }
        };
        refused.push(Refusal { name: name(st, c.name), message, report, fallback });
    }
    Ok(refused)
}

/// The declaration transactions `Kernel::declare` makes from a batch, with the original indices for their limits.
fn units<'a>(st: &Store, cs: &[&'a Const]) -> Vec<Vec<(usize, &'a Const)>> {
    let by_name: FxHashMap<Name, &Const> = cs.iter().map(|&c| (c.name, c)).collect();
    let indices: FxHashMap<Name, usize> = cs.iter().enumerate().map(|(i, c)| (c.name, i)).collect();
    let mut done = FxHashSet::default();
    let mut out = Vec::new();
    for &c in cs {
        if !done.insert(c.name) { continue }
        let mut members = vec![c.name];
        match &c.kind {
            Kind::Induct { all, .. } | Kind::Rec { all, .. } => {
                members = all.clone();
                for n in all {
                    if let Some(t) = by_name.get(n) && let Kind::Induct { ctors, .. } = &t.kind {
                        members.extend(ctors.iter().copied());
                    }
                }
                members.extend(cs.iter().filter_map(|r| match &r.kind {
                    Kind::Rec { all: a, .. } if a == all => Some(r.name),
                    _ => None,
                }));
            }
            Kind::Def { partial: true, .. } if !c.unsafe_ => {
                members.extend(c.all().iter().copied().filter(|&n| n != c.name));
            }
            Kind::Def { .. } if c.unsafe_ => {
                members.extend(super::unsafe_clique(st, c, &by_name, &done).iter().map(|d| d.name));
            }
            _ => {}
        }
        let mut unit = Vec::new();
        for n in members {
            if let Some(&i) = indices.get(&n) && (n == c.name || done.insert(n)) {
                unit.push((i, cs[i]));
            }
        }
        out.push(unit);
    }
    out
}

/// Check `cs` in a checkpoint of its own: kept when accepted; rolled back when refused, with the kernel's error and
/// its structured exception (read before the rollback invalidates its terms).
fn attempt(kernel: &mut Kernel, st: &Store, cs: &[&Const]) -> Result<Result<(), (String, Option<super::report::Report>)>, String> {
    let checkpoint = ModuleCheckpoint::new(kernel)?;
    let result = kernel.check_finished(st, cs);
    match result {
        Ok(()) => {
            kernel.input.commit_checkpoint(&checkpoint.input).map_err(|e| e.to_string())?;
            Ok(Ok(()))
        }
        Err(message) => {
            let report = kernel.take_report();
            kernel.input.rollback(checkpoint.input).map_err(|e| e.to_string())?;
            kernel.to.rollback(checkpoint.memo);
            Ok(Err((message, report)))
        }
    }
}

/// The tentative layers of the worker: checked batches the elaborator has yet to publish, each in a checkpoint of
/// its own inside the module's transaction.
/// The layers a module's declarations are installed in, each retractable (with the layers after it) until the module
/// ends: a dropped environment takes its declarations back, as Lean's environments are values.
struct Tentative(Vec<ModuleCheckpoint>);

impl Tentative {
    /// What `install` installs, as a layer of its own: kept when it succeeds, rolled back when it fails.
    fn layer<T>(&mut self, kernel: &mut Kernel, install: impl FnOnce(&mut Kernel) -> Result<T, String>) -> Result<T, String> {
        let checkpoint = ModuleCheckpoint::new(kernel)?;
        match install(kernel) {
            Ok(out) => { self.0.push(checkpoint); Ok(out) }
            Err(e) => {
                kernel.input.rollback(checkpoint.input).map_err(|e| e.to_string())?;
                kernel.to.rollback(checkpoint.memo);
                Err(e)
            }
        }
    }
    /// Roll back the layers from `depth` on, innermost first.
    fn retract(&mut self, kernel: &mut Kernel, depth: usize) -> Result<(), String> {
        while self.0.len() > depth {
            let checkpoint = self.0.pop().expect("a tentative layer");
            kernel.input.rollback(checkpoint.input).map_err(|e| e.to_string())?;
            kernel.to.rollback(checkpoint.memo);
        }
        Ok(())
    }
    /// Keep every layer in the enclosing transaction, innermost first.
    fn settle(&mut self, kernel: &mut Kernel) -> Result<(), String> {
        while let Some(checkpoint) = self.0.pop() {
            kernel.input.commit_checkpoint(&checkpoint.input).map_err(|e| e.to_string())?;
        }
        Ok(())
    }
}

/// The transaction of the module being built: its declarations are accepted together at its end, and written as its
/// kernel section, or discarded before stock's stand-in replaces a failed build. Each request's own transactions
/// (declarations accepted or refused together, a query's temporary declarations) nest inside it.
struct ModuleTransaction(Option<(NativeModule, leap_kernel::parse::artifact::ModuleCheckpoint, super::Checkpoint)>);

impl ModuleTransaction {
    fn begin(&mut self, kernel: &mut Kernel, module: NativeModule) -> Result<(), String> {
        assert!(self.0.is_none(), "a module transaction is active");
        let checkpoint = module.with_kernel(&mut kernel.input, |input, m| input.begin_module_artifact(m)).map_err(|e| e.to_string())?;
        self.0 = Some((module, checkpoint, kernel.to.checkpoint()));
        Ok(())
    }
    /// Commit the module. A commit the kernel refuses discards the module there (`commit_module_artifact` rolls it
    /// back), and the conversion memo goes back with it: the transaction ends either way.
    fn commit(&mut self, kernel: &mut Kernel, provenance: Provenance) -> Result<(crate::artifact::Hash, Vec<u8>), String> {
        let (module, checkpoint, memo) = self.0.take().expect("active module");
        let section = match module.with_kernel(&mut kernel.input, |input, m| input.commit_module_artifact(checkpoint, m, provenance.kernel())) {
            Ok(section) => section,
            Err(e) => {
                kernel.to.rollback(memo);
                release_checking_memory(kernel)?;
                return Err(e.to_string());
            }
        };
        if !in_session() { release_checking_memory(kernel)?; }
        Ok((section.hash, section.bytes))
    }
    /// Discard the module; one whose commit failed was discarded with it, and has nothing left to roll back.
    fn rollback(&mut self, kernel: &mut Kernel) -> Result<(), String> {
        let Some((_, checkpoint, memo)) = self.0.take() else { return Ok(()) };
        kernel.input.rollback_module_artifact(checkpoint).map_err(|e| e.to_string())?;
        kernel.to.rollback(memo);
        release_checking_memory(kernel)
    }
}

/// Encoded section bytes replayed between checkpoints, rounded up to a module boundary.
const BOOTSTRAP_REPLAY_BYTES: u64 = 224 << 20;

/// Replay the dependency sections in their canonical order and write their kernel image.
fn write_bootstrap_image(
    path: &std::path::Path,
    set: &BootstrapSections,
    base: Option<(&std::path::Path, usize)>,
) -> Result<(), String> {
    write_bootstrap_image_bounded(path, set, base, BOOTSTRAP_REPLAY_BYTES)
}

fn write_bootstrap_image_bounded(
    path: &std::path::Path,
    set: &BootstrapSections,
    base: Option<(&std::path::Path, usize)>,
    replay_bytes: u64,
) -> Result<(), String> {
    let sections = &set.sections[..];
    let order: Vec<_> = sections.iter().map(|(module, at)| (module.index, at.hash)).collect();
    // The encoder streams the mapped prefix into the next image.
    let load = |path: &std::path::Path, order: &[(u32, crate::artifact::Hash)]| {
        load_bootstrap_image_with(path, order, memmap2::Advice::Sequential)
            .map(|input| Kernel { input, to: super::ToKernel::new() })
    };
    let (mut kernel, mut start) = base.filter(|&(_, len)| 0 < len && len < sections.len())
        .and_then(|(path, len)| load(path, &order[..len]).ok().map(|kernel| (kernel, len)))
        .unwrap_or_else(|| (Kernel::empty(std::num::NonZeroUsize::MIN), 0));
    let save = |kernel: &Kernel, path: &std::path::Path, end| {
        leap_kernel::snapshot::write_bootstrap(&kernel.input, path, &order[..end], crate::artifact::toolchain())
            .map_err(|e| format!("{}: {e}", path.display()))
    };
    let mut remaining = sections[start..].iter().map(|(_, at)| at.len).sum::<u64>();
    // The dependency cache writer lease owns this staging path until the image is published.
    let mut prefix = path.to_path_buf();
    prefix.as_mut_os_string().push(format!(".replay-{}", std::process::id()));
    loop {
        for (module, _) in &sections[start..] {
            kernel.input.name_native_module(module.index, &module.name).map_err(|e| e.to_string())?;
        }
        if remaining <= replay_bytes {
            replay_bootstrap_sections(&mut kernel, &set.partial_axioms, &sections[start..])?;
            return save(&kernel, path, sections.len());
        }
        // Divide the remaining bytes among the fewest batches that fit the budget before rounding to module boundaries.
        let batches = remaining.div_ceil(replay_bytes);
        let first = remaining.div_ceil(batches);
        let mut bytes = 0;
        let end = (start..sections.len()).find_map(|k| {
            bytes += sections[k].1.len;
            (bytes >= first).then_some(k + 1)
        }).expect("a replay batch has enough bytes");
        replay_bootstrap_sections(&mut kernel, &set.partial_axioms, &sections[start..end])?;
        if end == sections.len() {
            return save(&kernel, path, end);
        }
        save(&kernel, &prefix, end)?;
        drop(kernel);
        collect_pages();
        let mapped = load(&prefix, &order[..end]);
        std::fs::remove_file(&prefix).map_err(|e| format!("{}: {e}", prefix.display()))?;
        kernel = mapped?;
        start = end;
        remaining -= bytes;
        if std::env::var_os("LEAP_LOG_STARTUP").is_some() {
            eprintln!("  kernel.image: checkpointed {end}/{} modules", sections.len());
        }
    }
}

/// Read section bytes in parallel batches with `pread` so cold disk I/O overlaps with replay.
fn replay_bootstrap_sections(kernel: &mut Kernel, partial_axioms: &[(u32, WireName)], tail: &[(NativeModule<u32>, SectionAt)]) -> Result<(), String> {
    let mut names = AxiomNames::new(partial_axioms);
    let mut import = |kernel: &mut Kernel, m: &NativeModule<u32>, bytes: &[u8], hash| {
        let seen = names.seen(&mut kernel.input, m);
        m.with_kernel_axioms(&mut kernel.input, &seen, |input, m| input.import_module_artifact(m, bytes, hash))
            .map(|_| ()).map_err(|e| e.to_string())
    };
    if tail.len() < 16 {
        for (m, at) in tail {
            import(kernel, m, &read_section_bytes(at)?, at.hash)?;
        }
    } else {
        const BATCH: usize = 64;
        std::thread::scope(|scope| -> Result<(), String> {
            let (tx, rx) = std::sync::mpsc::sync_channel::<Result<Vec<u8>, String>>(BATCH);
            scope.spawn(move || {
                for chunk in tail.chunks(BATCH) {
                    let batch = crate::build::par::map(chunk, |(_, at)| read_section_bytes(at));
                    for item in batch {
                        if tx.send(item).is_err() {
                            return;
                        }
                    }
                }
            });
            let mut result = Ok(());
            for (m, at) in tail {
                let bytes = match rx.recv() {
                    Ok(Ok(bytes)) => bytes,
                    Ok(Err(e)) => {
                        result = Err(e);
                        break;
                    }
                    Err(_) => {
                        result = Err(format!("{}: kernel section reader exited early", at.path.display()));
                        break;
                    }
                };
                if let Err(e) = import(kernel, m, &bytes, at.hash) {
                    result = Err(e);
                    break;
                }
            }
            drop(rx);
            result
        })?;
    }
    Ok(())
}

/// The dependencies' kernel image at `path`, mapped.
fn load_bootstrap_image(path: &std::path::Path, sections: &[(u32, crate::artifact::Hash)]) -> Result<leap_kernel::parse::Input, String> {
    load_bootstrap_image_with(path, sections, memmap2::Advice::Random)
}

fn load_bootstrap_image_with(
    path: &std::path::Path,
    sections: &[(u32, crate::artifact::Hash)],
    advice: memmap2::Advice,
) -> Result<leap_kernel::parse::Input, String> {
    leap_kernel::snapshot::load_bootstrap_mapped(map_image_with(path, advice)?, sections, crate::artifact::toolchain(), std::num::NonZeroUsize::MIN)
        .map_err(|e| format!("{}: {e}", path.display()))
}

/// The dependencies' kernel image at `path`, mapped, as an import root's kernel.
fn load_root_image(path: &std::path::Path, sections: &[(u32, crate::artifact::Hash)]) -> Result<leap_kernel::parse::Input, String> {
    leap_kernel::snapshot::load_bootstrap_mapped_root(map_image(path)?, sections, crate::artifact::toolchain(), std::num::NonZeroUsize::MIN)
        .map_err(|e| format!("{}: {e}", path.display()))
}

fn map_image(path: &std::path::Path) -> Result<std::sync::Arc<memmap2::Mmap>, String> {
    // Checks read the image's records scattered over it: readahead around each fault would leave most of the image
    // resident in every worker.
    map_image_with(path, memmap2::Advice::Random)
}

fn map_image_with(path: &std::path::Path, advice: memmap2::Advice) -> Result<std::sync::Arc<memmap2::Mmap>, String> {
    let file = std::fs::File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
    // SAFETY: cache entries are replaced only by rename, never written in place.
    let map = unsafe { memmap2::Mmap::map(&file) }.map_err(|e| format!("{}: {e}", path.display()))?;
    map.advise(advice).map_err(|e| format!("{}: {e}", path.display()))?;
    Ok(std::sync::Arc::new(map))
}

/// Enter import root `index` over `imports` in a root's kernel: the checkpoint its view lasts in.
fn enter_root(kernel: &mut Kernel, index: u32, name: &str, imports: &[u32], partial_axioms: &[(u32, WireName)]) -> Result<leap_kernel::parse::Checkpoint, String> {
    let partial_axioms: Vec<_> = partial_axioms.iter().map(|(owner, name)| (*owner, kernel_name(&mut kernel.input, name))).collect();
    let checkpoint = kernel.input.checkpoint().map_err(|e| e.to_string())?;
    match kernel.input.enter_root_view(index, name, imports, &partial_axioms) {
        Ok(()) => Ok(checkpoint),
        Err(e) => {
            kernel.input.rollback(checkpoint).map_err(|e| e.to_string())?;
            Err(e.to_string())
        }
    }
}

/// Read a kernel section slice directly with `pread` (no `mmap`/`munmap` or `MADV_RANDOM` fault storms on sequential reads).
fn read_section_bytes(at: &SectionAt) -> Result<Vec<u8>, String> {
    use std::os::unix::fs::FileExt;
    let len = usize::try_from(at.len)
        .map_err(|_| format!("{}: the kernel section length overflows usize", at.path.display()))?;
    let file = std::fs::File::open(&at.path).map_err(|e| format!("{}: {e}", at.path.display()))?;
    let mut bytes = vec![0u8; len];
    file.read_exact_at(&mut bytes, at.offset)
        .map_err(|e| format!("{}: {e}", at.path.display()))?;
    Ok(bytes)
}

/// Install `module` from the kernel section at `at`. The kernel validates and replays the bytes it is handed.
fn import_section(kernel: &mut Kernel, module: &NativeModule, at: &SectionAt) -> Result<(), String> {
    let bytes = read_section_bytes(at)?;
    module.with_kernel(&mut kernel.input, |input, m| input.import_module_artifact(m, &bytes, at.hash)).map(|_| ()).map_err(|e| e.to_string())
}

fn release_checking_memory(kernel: &mut Kernel) -> Result<(), String> {
    kernel.input.release_checking_memory().map_err(|e| e.to_string())?;
    let _ = kernel.input.take_large_checking_release();
    collect_pages();
    Ok(())
}

/// Return freed allocator pages after the checking thread has joined.
fn collect_pages() {
    unsafe extern "C" { fn mi_collect(force: bool); }
    unsafe { mi_collect(true); }
}

fn reset_request_terms(kernel: &mut Kernel, store: &mut Store) {
    kernel.to.reset();
    store.ex.rewind();
    store.ex.release_unused_pages();
    store.lv.rewind();
}

pub fn serve() {
    // The base runs on a thread of its own, which carries its endpoint's name (the process's main thread names the
    // process): the first slot's.
    let result = starter().and_then(|()| std::thread::Builder::new().name(endpoint_name(0)).stack_size(crate::stack::STACK_BYTES)
        .spawn(|| run(Box::new(BufReader::new(std::io::stdin().lock())), Box::new(BufWriter::new(std::io::stdout().lock()))))
        .map_err(|e| format!("start the kernel's base thread: {e}"))
        .and_then(|base| base.join().unwrap_or_else(|_| Err("the kernel's base thread panicked".into()))));
    // A worker ends without the thread-local destructors and exit handlers `std::process::exit` runs, while its
    // sessions' threads may still run.
    let code = match result {
        Ok(()) => 0,
        Err(e) => { eprintln!("{e}"); 1 }
    };
    use std::io::Write;
    let _ = (std::io::stdout().flush(), std::io::stderr().flush());
    unsafe { libc::_exit(code) }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A kernel for a test's checks, on the calling thread as an endpoint of its own (its cancellation flag).
    fn test_kernel() -> Kernel {
        Endpoint::local();
        Kernel { input: leap_kernel::parse::Input::new(std::num::NonZeroUsize::MIN), to: super::super::ToKernel::new() }
    }

    const fn h(heartbeats: u64) -> CheckLimit { CheckLimit { heartbeats, max_rec_depth: 0 } }
    use crate::expr::BI;

    fn check(packet: Vec<u8>) -> Request {
        Request::Check(packet, Vec::new())
    }

    #[test]
    fn transport_budgets_follow_deduplicated_inductive_order() {
        let mut st = Store::empty();
        let prop = st.prop();
        let axiom = Const { name: st.names.of("Budget.axiom"), lparams: vec![], ty: prop,
            kind: Kind::Axiom, unsafe_: false };
        let root = st.names.of("Budget.Unit");
        let ctor = st.names.str(root, "mk");
        let one = st.lv.succ(crate::level::LevelStore::ZERO);
        let type0 = st.sort(one);
        let unit = st.cnst(root, &[]);
        let block = Const { name: root, lparams: vec![], ty: type0,
            kind: Kind::Induct { nparams: 0, nindices: 0, all: vec![root], ctors: vec![ctor],
                is_rec: false, reflexive: false, nnested: 0 }, unsafe_: false };
        let constructor = Const { name: ctor, lparams: vec![], ty: unit,
            kind: Kind::Ctor { induct: root, cidx: 0, nparams: 0, nfields: 0 }, unsafe_: false };
        let (packet, written) = Writer::transport_ordered(&st, &[&axiom, &axiom, &constructor, &block, &constructor]);
        let budgets: Vec<CheckLimit> = written.iter().map(|c| h(if c.name == axiom.name { 1_000_000 } else { 2_000_000 })).collect();
        assert_eq!(written.iter().map(|c| c.name).collect::<Vec<_>>(), [axiom.name, root, ctor]);
        let (mut st, decoded) = crate::ingest::read_module(st, &packet);
        assert_eq!(decoded.iter().map(|c| c.name).collect::<Vec<_>>(), [axiom.name, root, ctor]);
        let mut kernel = test_kernel();
        kernel.input.name_native_module(0, "Module0").unwrap();
        let module = leap_kernel::parse::artifact::Module { index: 0, name: "Module0", toolchain: [0; 32],
            imports: &[], partial_axioms: &[] };
        kernel.input.begin_module_artifact(&module).unwrap();
        assert!(check_recovering(&mut kernel, &mut st, &decoded.iter().collect::<Vec<_>>(), &budgets).unwrap().is_empty());

        let recursor = Const { name: st.names.of("Budget.Unit.rec"), lparams: vec![], ty: prop,
            kind: Kind::Rec { all: vec![root], nparams: 0, nindices: 0, nmotives: 0,
                nminors: 0, rules: vec![], k: false }, unsafe_: false };
        let (packet, written) = Writer::transport_ordered(&st, &[&block, &constructor, &recursor, &recursor]);
        let (_, decoded) = crate::ingest::read_module(st, &packet);
        assert_eq!(written.iter().map(|c| c.name).collect::<Vec<_>>(),
            decoded.iter().map(|c| c.name).collect::<Vec<_>>());
    }

    #[test]
    fn differing_budgets_keep_mutual_definitions_together() {
        let mut st = Store::empty();
        let prop = st.prop();
        let names = ["Budget.unsafeA", "Budget.unsafeB", "Budget.partialA", "Budget.partialB"]
            .map(|n| st.names.of(n));
        let values = names.map(|n| st.cnst(n, &[]));
        let cs: Vec<Const> = (0..4).map(|i| Const {
            name: names[i], lparams: vec![], ty: prop,
            kind: Kind::Def { value: values[i ^ 1], hints: Hints::Opaque,
                all: Block::Mutual(names[(i / 2) * 2..(i / 2) * 2 + 2].to_vec()), partial: i >= 2 },
            unsafe_: i < 2,
        }).collect();
        let refs: Vec<&Const> = cs.iter().collect();
        assert_eq!(units(&st, &refs).iter().map(Vec::len).collect::<Vec<_>>(), [2, 2]);
        let mut kernel = test_kernel();
        kernel.input.name_native_module(0, "Module0").unwrap();
        let module = leap_kernel::parse::artifact::Module { index: 0, name: "Module0", toolchain: [0; 32],
            imports: &[], partial_axioms: &[] };
        kernel.input.begin_module_artifact(&module).unwrap();
        assert!(check_recovering(&mut kernel, &mut st, &refs, &[h(1_000_000), h(2_000_000), h(3_000_000), h(4_000_000)]).unwrap().is_empty());
    }

    #[test]
    fn asynchronous_check_obeys_its_declaration_budget() {
        let mut st = Store::empty();
        let prop = st.prop();
        let one = st.lv.succ(crate::level::LevelStore::ZERO);
        let two = st.lv.succ(one);
        let sort_one = st.sort(one);
        let sort_two = st.sort(two);
        let mut value = sort_one;
        let mut definitions = Vec::new();
        for i in 0..8 {
            let name = st.names.of(&format!("type_{i}"));
            definitions.push(Const { name, lparams: vec![], ty: sort_two,
                kind: Kind::Def { value, hints: Hints::Regular(1), all: Block::Alone, partial: false }, unsafe_: false });
            value = st.cnst(name, &[]);
        }
        let name = st.names.of("bounded");
        let c = Const { name, lparams: vec![], ty: value,
            kind: Kind::Def { value: prop, hints: Hints::Opaque, all: Block::Alone, partial: false }, unsafe_: false };
        let mut kernel = test_kernel();
        kernel.input.name_native_module(0, "Module0").unwrap();
        let module = leap_kernel::parse::artifact::Module { index: 0, name: "Module0", toolchain: [0; 32], imports: &[], partial_axioms: &[] };
        kernel.input.begin_module_artifact(&module).unwrap();
        let prefix = definitions.iter().collect::<Vec<_>>();
        assert!(check_recovering(&mut kernel, &mut st, &prefix, &[]).unwrap().is_empty());
        let refused = check_recovering(&mut kernel, &mut st, &[&c], &[h(1)]).unwrap();
        assert_eq!(refused.len(), 1);
        assert!(refused[0].message.contains("deterministic timeout"), "{}", refused[0].message);
    }

    fn register(index: u32) -> Request {
        Request::RegisterModule { index, name: format!("Module{index}") }
    }

    /// Module `index` without imports.
    fn native(index: u32) -> NativeModule {
        NativeModule { index, name: format!("Module{index}"), imports: Vec::new(), partial_axioms: Vec::new() }
    }

    /// The kernel section's fixture for the artifacts' format (`artifact::FORMAT`): an axiom, a definition, a theorem,
    /// an opaque constant with universe parameters, and an inductive type whose recursor the kernel makes, committed.
    #[test]
    fn kernel_section_format() {
        let mut st = Store::empty();
        let u = st.names.of("u");
        let lu = st.lv.param(u);
        let level = st.lv.succ(lu);
        let sort = st.sort(level);
        let prop = st.prop();
        let root = st.names.of("Format.Unit");
        let ctor = st.names.str(root, "mk");
        let unit = st.cnst(root, &[]);
        let ax = Const { name: st.names.of("Format.ax"), lparams: vec![u], ty: sort, kind: Kind::Axiom, unsafe_: false };
        let ax_ref = st.cnst(ax.name, &[lu]);
        let def = Const { name: st.names.of("Format.def"), lparams: vec![u], ty: sort, kind: Kind::Def { value: ax_ref, hints: Hints::Regular(2), all: Block::Alone, partial: false }, unsafe_: false };
        let p = Const { name: st.names.of("Format.p"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let p_ref = st.cnst(p.name, &[]);
        let h = Const { name: st.names.of("Format.h"), lparams: vec![], ty: p_ref, kind: Kind::Axiom, unsafe_: false };
        let h_ref = st.cnst(h.name, &[]);
        let thm = Const { name: st.names.of("Format.thm"), lparams: vec![], ty: p_ref, kind: Kind::Thm { value: h_ref.into(), all: Block::Alone }, unsafe_: false };
        let opaque = Const { name: st.names.of("Format.opaque"), lparams: vec![u], ty: sort, kind: Kind::Opaque { value: ax_ref, all: Block::Alone }, unsafe_: false };
        let one = st.lv.succ(crate::level::LevelStore::ZERO);
        let type0 = st.sort(one);
        let block = Const { name: root, lparams: vec![], ty: type0,
            kind: Kind::Induct { nparams: 0, nindices: 0, all: vec![root], ctors: vec![ctor], is_rec: false, reflexive: false, nnested: 0 }, unsafe_: false };
        let constructor = Const { name: ctor, lparams: vec![], ty: unit, kind: Kind::Ctor { induct: root, cidx: 0, nparams: 0, nfields: 0 }, unsafe_: false };
        // The section names the toolchain identity, which the format's hashes make: the fixture names none.
        let mut kernel = test_kernel();
        kernel.input.name_native_module(0, "Module0").unwrap();
        let module = leap_kernel::parse::artifact::Module { index: 0, name: "Module0", toolchain: [0; 32], imports: &[], partial_axioms: &[] };
        let checkpoint = kernel.input.begin_module_artifact(&module).unwrap();
        assert!(check_recovering(&mut kernel, &mut st, &[&ax, &def, &p, &h, &thm, &opaque], &[]).unwrap().is_empty());
        kernel.inductive(&mut st, &[block, constructor]).unwrap();
        let section = kernel.input.commit_module_artifact(checkpoint, &module, Provenance::Source.kernel()).unwrap();
        crate::artifact::assert_format("kernel", &section.bytes);
    }

    /// A dependency, a module checked over it, and both installed again by a fresh kernel from their sections alone.
    #[test]
    fn sections_install_what_their_modules_committed() {
        let mut st = Store::empty();
        let prop = st.prop();
        let a = Const { name: st.names.of("A"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let a_ref = st.cnst(a.name, &[]);
        let b = Const { name: st.names.of("b"), lparams: vec![], ty: prop, kind: Kind::Def { value: a_ref, hints: Hints::Regular(1), all: Block::Alone, partial: false }, unsafe_: false };
        let mut first = Vec::new();
        for request in [register(0), register(1), Request::BeginModule(native(0)), check(Writer::transport(&st, &[&a])),
            Request::CommitModule(Provenance::Source)] {
            send(&mut first, &request).unwrap();
        }
        let new_kernel = || test_kernel();
        let section = |result: Result<Vec<u8>, String>| { let mut bytes = result.unwrap(); let rest = bytes.split_off(32); (<[u8; 32]>::try_from(bytes).unwrap(), rest) };
        let dir = std::env::temp_dir().join(format!("leap-sections-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let at = |name: &str, (hash, bytes): &([u8; 32], Vec<u8>)| {
            let path = dir.join(name);
            std::fs::write(&path, bytes).unwrap();
            SectionAt { path, offset: 0, len: bytes.len() as u64, hash: *hash }
        };
        let run = |stream: Vec<u8>| { let mut output = Vec::new(); requests(&mut new_kernel(), &mut stream.as_slice(), &mut output, &mut Endpoint::local()).unwrap(); output };
        // The dependency's section first: module 1 names its hash.
        send(&mut first, &Request::Quit).unwrap();
        let output = run(first);
        let mut output = output.as_slice();
        for _ in 0..4 { assert!(receive::<Response>(&mut output).unwrap().result.unwrap().is_empty()); }
        let dependency = section(receive::<Response>(&mut output).unwrap().result);
        // Module 1 is checked by a kernel that installed its dependency from the section, written where an artifact would hold it.
        let module1 = NativeModule { imports: vec![(0, dependency.0)], ..native(1) };
        let mut second = Vec::new();
        for request in [register(0), register(1), Request::ImportSection(native(0), at("0", &dependency)), Request::BeginModule(module1.clone()),
            check(Writer::transport(&st, &[&b])), Request::CommitModule(Provenance::Source), Request::Quit] {
            send(&mut second, &request).unwrap();
        }
        let output = run(second);
        let mut output = output.as_slice();
        for _ in 0..5 { assert!(receive::<Response>(&mut output).unwrap().result.unwrap().is_empty()); }
        let built = section(receive::<Response>(&mut output).unwrap().result);
        // A fresh kernel installs both from their sections.
        let mut third = Vec::new();
        for request in [register(0), register(1), Request::ImportSection(native(0), at("0", &dependency)), Request::ImportSection(module1, at("1", &built)),
            Request::Declared(name(&st, a.name)), Request::Declared(name(&st, b.name)), Request::Quit] {
            send(&mut third, &request).unwrap();
        }
        let output = run(third);
        let mut output = output.as_slice();
        for _ in 0..4 { receive::<Response>(&mut output).unwrap().result.unwrap(); }
        for expected in [vec![1], vec![1]] {
            assert_eq!(receive::<Response>(&mut output).unwrap().result.unwrap(), expected);
        }
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn module_rollback_discards_checked_commands_before_a_standin() {
        let mut st = Store::empty();
        let prop = st.prop();
        let sort_level = st.lv.succ(crate::level::LevelStore::ZERO);
        let sort = st.sort(sort_level);
        let kept = Const { name: st.names.of("kept"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let pending = Const { name: st.names.of("pending"), ..kept.clone() };
        let standin = Const { ty: sort, ..pending.clone() };
        // Refused, and no replacement is accepted either: its type names no constant.
        let nope = st.names.of("Nope");
        let nope = st.cnst(nope, &[]);
        let bad = Const { name: st.names.of("bad"), ty: nope, kind: Kind::Def { value: nope, hints: Hints::Opaque, all: Block::Alone, partial: false }, ..kept.clone() };
        let mut input = Vec::new();
        let packet = |c: &Const| Writer::transport(&st, &[c]);
        // Module 1's build fails and is rolled back; it is entered again for its stand-in.
        for request in [register(0), register(1), Request::BeginModule(native(0)), check(packet(&kept)), Request::CommitModule(Provenance::Source),
            Request::BeginModule(native(1)), check(packet(&pending)), check(packet(&bad)), Request::RollbackModule,
            Request::Declared(name(&st, kept.name)), Request::Declared(name(&st, pending.name)), Request::Declared(name(&st, bad.name)),
            Request::BeginModule(native(1)), check(packet(&standin)), Request::CommitModule(Provenance::StandIn),
            Request::Declared(name(&st, pending.name)), Request::Quit] {
            send(&mut input, &request).unwrap();
        }
        let mut kernel = test_kernel();
        let mut output = Vec::new();
        requests(&mut kernel, &mut input.as_slice(), &mut output, &mut Endpoint::local()).unwrap();
        let mut output = output.as_slice();
        for _ in 0..9 {
            let Response { result, .. } = receive(&mut output).unwrap();
            result.unwrap();
        }
        for expected in [vec![1], vec![0], vec![0]] {
            let Response { result, .. } = receive(&mut output).unwrap();
            assert_eq!(result.unwrap(), expected);
        }
        for _ in 0..3 {
            let Response { result, .. } = receive(&mut output).unwrap();
            result.unwrap();
        }
        let Response { result, .. } = receive(&mut output).unwrap();
        assert_eq!(result.unwrap(), [1]);
        assert!(output.is_empty());
        assert_eq!(kernel.input.count(), 2);
    }

    #[test]
    fn queries_discard_their_auxiliaries_and_a_module_rollback_discards_the_rest() {
        let mut st = Store::empty();
        let prop = st.prop();
        let prefix = Const { name: st.names.of("prefix"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let suffix = Const { name: st.names.of("suffix"), ..prefix.clone() };
        let aux = Const { name: st.names.of("aux"), ..prefix.clone() };
        let value = st.cnst(aux.name, &[]);
        let ill_typed = st.app(prop, prop);
        let query = |value| Const { name: Name::ANON, kind: Kind::Def { value, hints: Hints::Opaque, all: Block::Alone, partial: false }, ..prefix.clone() };
        let mut input = Vec::new();
        for request in [register(3), Request::BeginModule(native(3)), check(Writer::transport(&st, &[&prefix])),
            Request::KernelQuery(Writer::transport(&st, &[&aux, &query(value)]), 0, super::super::Op::Check),
            Request::KernelQuery(Writer::transport(&st, &[&aux, &query(ill_typed)]), 0, super::super::Op::Check),
            check(Writer::transport(&st, &[&suffix])), Request::RollbackModule,
            Request::Declared(name(&st, prefix.name)), Request::Declared(name(&st, suffix.name)),
            Request::Declared(name(&st, aux.name)), Request::Quit] {
            send(&mut input, &request).unwrap();
        }
        let mut kernel = test_kernel();
        let mut output = Vec::new();
        requests(&mut kernel, &mut input.as_slice(), &mut output, &mut Endpoint::local()).unwrap();
        let mut output = output.as_slice();
        for success in [true, true, true, true, false, true, true] {
            let Response { result, .. } = receive(&mut output).unwrap();
            assert_eq!(result.is_ok(), success, "{result:?}");
        }
        for expected in [vec![0], vec![0], vec![0]] {
            let Response { result, .. } = receive(&mut output).unwrap();
            assert_eq!(result.unwrap(), expected);
        }
        assert!(output.is_empty());
        assert_eq!(kernel.input.count(), 0);
    }

    #[test]
    fn refusals_are_taken_by_name_and_the_others_kept_in_order() {
        let mut st = Store::empty();
        let [a, b, c] = ["a", "b", "c"].map(|n| st.names.of(n));
        let refusal = |n| Refusal { name: name(&st, n), message: String::new(), report: None, fallback: Fallback::None };
        let mut refused = vec![refusal(a), refusal(b), refusal(c)];
        let taken = take_named(&mut refused, &[name(&st, c), name(&st, a)]);
        assert!(taken.iter().map(|r| r.name.clone()).eq([name(&st, a), name(&st, c)]));
        assert!(refused.iter().map(|r| r.name.clone()).eq([name(&st, b)]));
    }

    #[test]
    fn retracted_layers_are_submitted_again_and_settled_ones_are_not() {
        let mut st = Store::empty();
        let prop = st.prop();
        let a = Const { name: st.names.of("a"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let b = Const { name: st.names.of("b"), ..a.clone() };
        let c = Const { name: st.names.of("c"), ..a.clone() };
        let env = Env::new(vec![a.clone(), b.clone()]);
        let names = |cs: Vec<&Const>| cs.iter().map(|c| c.name).collect::<Vec<_>>();
        let mut kept = Kept::default();
        kept.begin_module();
        kept.add_layer(&st, &env, &[&a]);
        kept.add_layer(&st, &env, &[&b]);
        assert!(kept.unchecked(&st, &[&a, &b], &env).is_empty());
        // Dropping `b` retracts its layer only; dropping `a` would retract both.
        assert_eq!(kept.layer_holding(&[b.name]), Some(1));
        assert_eq!(kept.layer_holding(&[c.name]), None);
        kept.retract(&env, 1);
        assert_eq!(names(kept.unchecked(&st, &[&a, &b], &env)), [b.name]);
        kept.settle();
        assert_eq!(kept.layer_holding(&[a.name]), None);
        // A candidate the environment does not have yet is confirmed by position once published, in its layer.
        kept.add_layer(&st, &env, &[&c]);
        let published = Env::new(vec![a.clone(), b.clone(), c.clone()]);
        kept.resolve(&published);
        assert!(kept.unchecked(&st, &[&c], &published).is_empty());
        kept.retract(&published, 0);
        assert_eq!(names(kept.unchecked(&st, &[&a, &c], &published)), [c.name]);
        kept.add_layer(&st, &published, &[&c]);
        kept.rollback_module();
        assert_eq!(names(kept.unchecked(&st, &[&a, &c], &published)), [a.name, c.name]);
    }

    /// A check confirms the constant it checked, never another constant of the same name: a candidate checked while
    /// the name is the environment's earlier constant confirms nothing of it, and the axiom the kernel holds for a
    /// refused installation confirms the axiom, not the refused declaration the environment keeps.
    #[test]
    fn confirmations_follow_the_checked_constant() {
        let mut st = Store::empty();
        let prop = st.prop();
        let other = st.names.of("T");
        let other = st.cnst(other, &[]);
        let n = st.names.of("n");
        let first = Const { name: n, lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let second = Const { ty: other, ..first.clone() };
        let names = |cs: Vec<&Const>| cs.iter().map(|c| c.name).collect::<Vec<_>>();
        let env = Env::new(vec![first.clone()]);
        let mut kept = Kept::default();
        kept.begin_module();
        kept.add_layer(&st, &env, &[&second]);
        kept.resolve(&env);
        assert_eq!(names(kept.unchecked(&st, &[&first], &env)), [n]);
        kept.retract(&env, 0);
        // `first` is refused and the kernel holds `second` for it.
        kept.held.insert(0, second.clone());
        kept.add_layer(&st, &env, &[&second]);
        assert_eq!(names(kept.unchecked(&st, &[&first], &env)), [n]);
        assert!(kept.unchecked(&st, &[&second], &env).is_empty());

        // A retracted installation waits for its own branch even if another branch defines its name.
        let mut env = env;
        env.push_repeated(second);
        let retracted = kept.retract(&env, 0);
        kept.parked.extend(retracted);
        assert!(kept.with_parked(&st, (&env).into(), &[]).is_empty());
        env.point(0);
        let earlier = kept.with_parked(&st, (&env).into(), &[]);
        assert_eq!(earlier.len(), 1);
        assert!(std::ptr::eq(earlier[0], env.at(&st, 0)));
        kept.remove_replayed((&env).into(), &earlier);
        assert!(kept.parked.is_empty());
    }

    /// An import root's kernel has the build module's constants only through its imports' sections. A root's
    /// declaration identical to a constant the module had when the root was made is confirmed at the root's own
    /// position once published, never at the module's, and a retraction parks only the root's installation, which an
    /// environment version of the root without it does not replay.
    #[test]
    fn a_roots_kernel_confirms_and_parks_only_its_own_positions() {
        let mut st = Store::empty();
        let prop = st.prop();
        let q = Const { name: st.names.of("Quot"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        // The build module's `Quot`; the root is made after it.
        let mut env = Env::new(vec![q.clone()]);
        let own_from = env.len();
        let mut kept = Kept::default();
        // From the module's first position on, the module's identical constant would count as the checked one.
        assert!(kept.key(&st, &env, &q) == Some(Confirmed::At(0)));
        kept.add_layer(&st, Declarations::branch(&env, None, own_from), &[&q]);
        assert!(kept.confirmed.is_empty());
        let i = env.push_repeated(q.clone());
        kept.resolve(Declarations::branch(&env, None, own_from));
        assert!(kept.confirmed.contains(&Confirmed::At(i)) && !kept.confirmed.contains(&Confirmed::At(0)));
        let parked = kept.retract(&env, 0);
        assert!(parked == [Installation { name: q.name, index: i }]);
        kept.parked.extend(parked);
        env.point(0);
        assert!(kept.with_parked(&st, Declarations::branch(&env, None, own_from), &[]).is_empty());
        env.point(i);
        assert_eq!(kept.with_parked(&st, Declarations::branch(&env, None, own_from), &[]).len(), 1);
    }

    /// Kernel declaration tracking must decode lazy dependency constants on demand instead of panicking when
    /// checking a candidate whose name already exists in a lazy dependency snapshot.
    #[test]
    fn lazy_dependency_constants_decode_on_demand_in_declarations_and_kept() {
        let mut st = Store::empty();
        let a_name = st.names.of("LazyKernel.A");
        let prop = st.prop();
        let ax = Const { name: a_name, lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let src_env = Env::new(vec![ax.clone()]);
        let cs = [src_env.at(&st, 0)];
        let const_bytes = crate::build::const_section::write(&st, &cs, &src_env);

        let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
        let root = std::env::temp_dir().join(format!("leap-kernel-lazy-{}-{nonce}", std::process::id()));
        let store_dir = root.join("artifacts");
        let snap_dir = root.join("snap");
        let header = crate::artifact::Header {
            module: "LazyKernel".into(), origin: crate::artifact::Origin::Built, base: [0; 32], direct: vec![],
        };
        let hash = crate::artifact::store(&store_dir, &header, &[], &[(crate::artifact::Section::Constants, &const_bytes)]).unwrap();
        let art = crate::artifact::Artifact::open(&store_dir, &hash).unwrap();
        let (off, len, _) = art.place(crate::artifact::Section::Constants).unwrap();
        drop(art);

        let mut const_index = vec![u32::MAX; a_name.0 as usize + 1];
        const_index[a_name.0 as usize] = 0;
        let spec = crate::env::LazyDepsSpec {
            fallback_artifacts_dir: &store_dir,
            modules: &[(hash, off as u64, len as u64)],
            consts: &[(a_name, 0, 0, 0)],
            wf_lazy: &[],
            structural_lazy: &[],
            const_index: &const_index,
            module_recs: &[crate::env::ModuleRec { hash: 0, bounds: [0, 0, 0, 0, 0, 0, 0, 1] }],
            dups: &[],
            modules_txt: "LazyKernel\n",
            imports_txt: "\n",
            visibility_jsonl: "{\"module\":false,\"absent\":[],\"axioms\":[]}\n",
            export_format: "leap-artifact-test\n",
        };
        crate::env::save_lazy_deps(&snap_dir, &st.names, st.names.len() as u32, &spec).unwrap();
        let (st2, env2, _) = crate::env::load_in(&snap_dir, Some(&store_dir));
        let decls = Declarations::branch(&env2, None, 0);
        let (idx, decoded) = decls.get_indexed(&st2, a_name).expect("lazy dependency constant");
        assert_eq!(idx, 0);
        assert_eq!(decoded.name, a_name);
        let kept = Kept::default();
        assert!(kept.key(&st2, decls, decoded) == Some(Confirmed::At(0)));
        std::fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn tentative_layers_are_checked_once_and_retracted_or_kept() {
        let mut st = Store::empty();
        let prop = st.prop();
        let good = Const { name: st.names.of("good"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let other = Const { name: st.names.of("other"), ..good.clone() };
        let after = Const { name: st.names.of("after"), ..good.clone() };
        let bad = Const { name: st.names.of("bad"), kind: Kind::Thm { value: prop.into(), all: Block::Alone }, ..good.clone() };
        let packet = |c: &Const| Writer::transport(&st, &[c]);
        let declared = |c: &Const| Request::Declared(name(&st, c.name));
        let mut input = Vec::new();
        for request in [register(1), Request::BeginModule(native(1)), Request::Tentative(packet(&bad), None, Budget::NONE), Request::Tentative(packet(&good), None, Budget::NONE),
            Request::Retract(0), declared(&good), Request::Tentative(packet(&good), None, Budget::NONE), Request::Tentative(packet(&other), None, Budget::NONE),
            // A checked batch is a layer too: retracting it keeps the earlier ones.
            Request::Retract(1), declared(&other), declared(&good), check(packet(&after)), Request::Retract(1),
            Request::CommitModule(Provenance::Source), declared(&good), declared(&other), declared(&after), Request::Quit] {
            send(&mut input, &request).unwrap();
        }
        let mut kernel = test_kernel();
        let mut output = Vec::new();
        requests(&mut kernel, &mut input.as_slice(), &mut output, &mut Endpoint::local()).unwrap();
        let mut output = output.as_slice();
        // `None`: an accepted request whose answer is the module's section.
        let expected: [Option<Result<Vec<u8>, ()>>; 17] = [Some(Ok(vec![])), Some(Ok(vec![])), Some(Err(())), Some(Ok(vec![])), Some(Ok(vec![])),
            Some(Ok(vec![0])), Some(Ok(vec![])), Some(Ok(vec![])), Some(Ok(vec![])), Some(Ok(vec![0])), Some(Ok(vec![1])), Some(Ok(vec![])),
            Some(Ok(vec![])), None, Some(Ok(vec![1])), Some(Ok(vec![0])), Some(Ok(vec![0]))];
        for (i, e) in expected.into_iter().enumerate() {
            let Response { result, .. } = receive(&mut output).unwrap();
            match e {
                Some(e) => assert_eq!(result.map_err(|_| ()), e, "response {i}"),
                None => { result.unwrap(); }
            }
        }
        assert!(output.is_empty());
        assert_eq!(kernel.input.count(), 1);
    }

    /// A module that declares a name an unrelated module already declared gets its own copy. Once a tentative layer
    /// installs that copy, retracting a later layer keeps it, and the module's batch resubmits the declaration as an
    /// identical one.
    #[test]
    fn a_kept_copy_is_redeclared_after_a_later_layer_is_retracted() {
        let mut st = Store::empty();
        let prop = st.prop();
        let x = Const { name: st.names.of("x"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let other = Const { name: st.names.of("other"), ..x.clone() };
        let packet = |c: &Const| Writer::transport(&st, &[c]);
        let mut input = Vec::new();
        for request in [register(0), register(1),
            Request::BeginModule(native(0)), check(packet(&x)), Request::CommitModule(Provenance::Source),
            Request::BeginModule(native(1)), Request::Tentative(packet(&x), None, Budget::NONE), Request::Tentative(packet(&other), None, Budget::NONE), Request::Retract(1),
            check(packet(&x)), Request::CommitModule(Provenance::Source), Request::Quit] {
            send(&mut input, &request).unwrap();
        }
        let mut kernel = test_kernel();
        let mut output = Vec::new();
        requests(&mut kernel, &mut input.as_slice(), &mut output, &mut Endpoint::local()).unwrap();
        let mut output = output.as_slice();
        for i in 0..11 {
            let Response { result, .. } = receive(&mut output).unwrap();
            let bytes = result.unwrap_or_else(|e| panic!("response {i}: {e}"));
            // Responses 3 and 9 are the checks: no refusals. 4 and 10 are sections.
            if i == 3 || i == 9 { assert!(bytes.is_empty(), "response {i} refused: {:?}", bincode::deserialize::<Vec<Refusal>>(&bytes).map(|r| r.len())); }
        }
        assert!(output.is_empty());
    }

    /// A module whose import holds a copy of a name (the import declared it outside the first declarer's closure)
    /// and that declares the name again redeclares that copy, identically.
    #[test]
    fn an_imported_copy_is_redeclared_by_an_importer() {
        let mut st = Store::empty();
        let prop = st.prop();
        let x = Const { name: st.names.of("x"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let packet = |c: &Const| Writer::transport(&st, &[c]);
        let section = |result: Result<Vec<u8>, String>| { let mut bytes = result.unwrap(); let rest = bytes.split_off(32); (<[u8; 32]>::try_from(bytes).unwrap(), rest) };
        let mut first = Vec::new();
        for request in [register(0), register(1), register(2),
            Request::BeginModule(native(0)), check(packet(&x)), Request::CommitModule(Provenance::Source),
            Request::BeginModule(native(1)), check(packet(&x)), Request::CommitModule(Provenance::Source), Request::Quit] {
            send(&mut first, &request).unwrap();
        }
        let mut kernel = test_kernel();
        let mut output = Vec::new();
        requests(&mut kernel, &mut first.as_slice(), &mut output, &mut Endpoint::local()).unwrap();
        let mut output = output.as_slice();
        for i in 0..8 {
            let Response { result, .. } = receive(&mut output).unwrap();
            if let Err(e) = result { panic!("response {i}: {e}") }
        }
        let copy = section(receive::<Response>(&mut output).unwrap().result);
        let module2 = NativeModule { imports: vec![(1, copy.0)], ..native(2) };
        let mut second = Vec::new();
        for request in [Request::BeginModule(module2), check(packet(&x)), Request::CommitModule(Provenance::Source), Request::Quit] {
            send(&mut second, &request).unwrap();
        }
        let mut output = Vec::new();
        requests(&mut kernel, &mut second.as_slice(), &mut output, &mut Endpoint::local()).unwrap();
        let mut output = output.as_slice();
        for i in 0..3 {
            let Response { result, .. } = receive(&mut output).unwrap();
            let bytes = result.unwrap_or_else(|e| panic!("module 2, response {i}: {e}"));
            if i == 1 { assert!(bytes.is_empty(), "module 2's check refused its redeclaration: {:?}", bincode::deserialize::<Vec<Refusal>>(&bytes).map(|r| r.len())); }
        }
    }

    #[test]
    fn a_refused_declaration_is_replaced_as_add_as_axiom_does_and_the_batch_goes_on() {
        let mut st = Store::empty();
        let prop = st.prop();
        let first = Const { name: st.names.of("first"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        // Its value is not a proof of its type, which is a proposition: an axiom at the type replaces it.
        let bad_thm = Const { name: st.names.of("badThm"), kind: Kind::Thm { value: prop.into(), all: Block::Alone }, ..first.clone() };
        // Its type names no constant: no replacement is accepted either.
        let nope = st.names.of("Nope");
        let nope = st.cnst(nope, &[]);
        let bad_def = Const { name: st.names.of("badDef"), ty: nope, kind: Kind::Def { value: nope, hints: Hints::Opaque, all: Block::Alone, partial: false }, ..first.clone() };
        let after = Const { name: st.names.of("after"), ..first.clone() };
        let declared = |c: &Const| Request::Declared(name(&st, c.name));
        let mut input = Vec::new();
        for request in [register(1), Request::BeginModule(native(1)), check(Writer::transport(&st, &[&first, &bad_thm, &bad_def, &after])),
            Request::CommitModule(Provenance::Source), declared(&first), declared(&bad_thm), declared(&bad_def), declared(&after), Request::Quit] {
            send(&mut input, &request).unwrap();
        }
        let mut kernel = test_kernel();
        let mut output = Vec::new();
        requests(&mut kernel, &mut input.as_slice(), &mut output, &mut Endpoint::local()).unwrap();
        let mut output = output.as_slice();
        for _ in 0..2 {
            let Response { result, .. } = receive(&mut output).unwrap();
            result.unwrap();
        }
        let Response { result, .. } = receive(&mut output).unwrap();
        let refused: Vec<Refusal> = bincode::deserialize(&result.unwrap()).unwrap();
        let got: Vec<(Name, Fallback)> = refused.iter().map(|r| (r.name(&mut st), r.fallback)).collect();
        assert_eq!(got, [(bad_thm.name, Fallback::AtType), (bad_def.name, Fallback::None)]);
        let Response { result, .. } = receive(&mut output).unwrap();
        result.unwrap();
        for expected in [vec![1], vec![1], vec![0], vec![1]] {
            let Response { result, .. } = receive(&mut output).unwrap();
            assert_eq!(result.unwrap(), expected);
        }
    }

    #[test]
    fn a_declaration_refused_without_replacement_leaves_the_module_transaction_usable() {
        let mut st = Store::empty();
        let prop = st.prop();
        let good = Const { name: st.names.of("good"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let nope = st.names.of("Nope");
        let nope = st.cnst(nope, &[]);
        let bad = Const { name: st.names.of("bad"), ty: nope, kind: Kind::Def { value: nope, hints: Hints::Opaque, all: Block::Alone, partial: false }, ..good.clone() };
        let mut input = Vec::new();
        for request in [register(4), Request::BeginModule(native(4)), check(Writer::transport(&st, &[&bad])),
            check(Writer::transport(&st, &[&good])), Request::CommitModule(Provenance::Source),
            Request::Declared(name(&st, good.name)), Request::Declared(name(&st, bad.name)), Request::Quit] {
            send(&mut input, &request).unwrap();
        }
        let mut kernel = test_kernel();
        let mut output = Vec::new();
        requests(&mut kernel, &mut input.as_slice(), &mut output, &mut Endpoint::local()).unwrap();
        let mut output = output.as_slice();
        for success in [true, true, true, true, true] {
            let Response { result, .. } = receive(&mut output).unwrap();
            assert_eq!(result.is_ok(), success, "{result:?}");
        }
        for expected in [vec![1], vec![0]] {
            let Response { result, .. } = receive(&mut output).unwrap();
            assert_eq!(result.unwrap(), expected);
        }
        assert!(output.is_empty());
    }

    #[test]
    fn a_module_rollback_discards_inductive_blocks_and_the_declarations_around_them() {
        let mut st = Store::empty();
        let prop = st.prop();
        let level = st.lv.succ(crate::level::LevelStore::ZERO);
        let sort = st.sort(level);
        let root = st.names.of("Unit");
        let ctor = st.names.str(root, "mk");
        let unit = st.cnst(root, &[]);
        let prefix = Const { name: st.names.of("prefix"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let suffix = Const { name: st.names.of("suffix"), ..prefix.clone() };
        let block = Const { name: root, ty: sort,
            kind: Kind::Induct { nparams: 0, nindices: 0, all: vec![root], ctors: vec![ctor], is_rec: false, reflexive: false, nnested: 0 }, ..prefix.clone() };
        let constructor = Const { name: ctor, ty: unit,
            kind: Kind::Ctor { induct: root, cidx: 0, nparams: 0, nfields: 0 }, ..prefix.clone() };
        let mut input = Vec::new();
        for request in [register(5), Request::BeginModule(native(5)), check(Writer::transport(&st, &[&prefix])),
            Request::Inductive(Writer::transport(&st, &[&block, &constructor])),
            check(Writer::transport(&st, &[&suffix])), Request::RollbackModule,
            Request::Declared(name(&st, prefix.name)), Request::Declared(name(&st, root)),
            Request::Declared(name(&st, ctor)), Request::Declared(name(&st, suffix.name)), Request::Quit] {
            send(&mut input, &request).unwrap();
        }
        let mut kernel = test_kernel();
        let mut output = Vec::new();
        requests(&mut kernel, &mut input.as_slice(), &mut output, &mut Endpoint::local()).unwrap();
        let mut output = output.as_slice();
        for _ in 0..6 {
            let Response { result, .. } = receive(&mut output).unwrap();
            result.unwrap();
        }
        for expected in [vec![0], vec![0], vec![0], vec![0]] {
            let Response { result, .. } = receive(&mut output).unwrap();
            assert_eq!(result.unwrap(), expected);
        }
        assert!(output.is_empty());
    }

    #[test]
    fn request_universes_are_reclaimed_without_reusing_kernel_memos() {
        let mut source = Store::empty();
        let mut decoded = Store::empty();
        decoded.lv.checkpoint();
        let mut kernel = test_kernel();
        for i in 1..64 {
            let u = source.names.num(Name::ANON, i);
            let level = source.lv.param(u);
            let level = source.lv.succ(level);
            let ty = source.sort(level);
            let c = Const { name: source.names.num(Name::ANON, i + 64), lparams: vec![u], ty, kind: Kind::Axiom, unsafe_: false };
            let (store, cs) = crate::ingest::read_module(decoded, &Writer::transport(&source, &[&c]));
            decoded = store;
            kernel.check(&decoded, &cs.iter().collect::<Vec<_>>()).unwrap();
            reset_request_terms(&mut kernel, &mut decoded);
            assert_eq!(decoded.lv.len(), 1);
            assert_eq!(decoded.lv.list_len(), 1);
            assert!(kernel.declared(&decoded, cs[0].name));
        }
        assert_eq!(kernel.input.count(), 63);
    }

    #[test]
    fn completed_inductive_blocks_are_not_resent_with_later_declarations() {
        let mut st = Store::empty();
        let root = st.names.of("Unit");
        let ctor = st.names.str(root, "mk");
        let instance = st.names.of("unit");
        let level = st.lv.succ(crate::level::LevelStore::ZERO);
        let sort = st.sort(level);
        let ty = st.cnst(root, &[]);
        let block = Const { name: root, lparams: vec![], ty: sort,
            kind: Kind::Induct { nparams: 0, nindices: 0, all: vec![root], ctors: vec![ctor],
                is_rec: false, reflexive: false, nnested: 0 }, unsafe_: false };
        let constructor = Const { name: ctor, ty,
            kind: Kind::Ctor { induct: root, cidx: 0, nparams: 0, nfields: 0 }, ..block.clone() };
        let value = Const { name: instance, ty, kind: Kind::Axiom, ..block.clone() };
        let cs = [&block, &constructor, &value];
        let env = Env::new(cs.iter().map(|c| (*c).clone()).collect());
        let at = |n| Confirmed::At(env.index_of(n).unwrap());
        let mut kept = Kept { confirmed: [at(root), at(ctor)].into_iter().collect(), ..Kept::default() };
        let pending = kept.unchecked(&st, &cs, &env);
        assert_eq!(pending.iter().map(|c| c.name).collect::<Vec<_>>(), [instance]);
        assert!(kept.unchecked(&st, &cs[..2], &env).is_empty());

        // An incomplete confirmation still has to transmit a decodable, whole inductive block.
        kept.confirmed = [at(root)].into_iter().collect();
        let partial = kept.unchecked(&st, &cs, &env);
        let (_, decoded) = crate::ingest::read_module(Store::empty(), &Writer::transport(&st, &partial));
        assert_eq!(decoded.len(), 3);
        let mut kernel = test_kernel();
        kernel.check(&st, &cs[..2]).unwrap();
        kernel.check(&st, &pending).unwrap();
        assert!(kernel.declared(&st, instance));
    }

    #[test]
    fn request_terms_are_reclaimed_and_declarations_checked_once() {
        let mut st = Store::empty();
        let prop = st.prop();
        let x = st.bvar(0);
        let y = st.bvar(1);
        let body = st.pi(Name::ANON, BI::Default, x, y);
        let ty = st.pi(Name::ANON, BI::Default, prop, body);
        let value = st.lam(Name::ANON, BI::Default, x, x);
        let value = st.lam(Name::ANON, BI::Default, prop, value);
        let good = Const { name: st.names.of("identity"), lparams: vec![], ty, kind: Kind::Thm { value: value.into(), all: Block::Alone }, unsafe_: false };
        let bad = Const { name: st.names.num(good.name, 17), kind: Kind::Thm { value: prop.into(), all: Block::Alone }, ..good.clone() };
        let other = Const { name: st.names.of("other"), ty: prop, kind: Kind::Axiom, ..good.clone() };
        let mut input = Vec::new();
        for c in [&good, &good, &bad, &other] { send(&mut input, &check(Writer::transport(&st, &[c]))).unwrap(); }
        let ill_typed = st.app(prop, prop);
        for value in [value, ill_typed] {
            let query = Const { name: Name::ANON, kind: Kind::Def { value, hints: Hints::Opaque, all: Block::Alone, partial: false }, ..good.clone() };
            send(&mut input, &Request::KernelQuery(Writer::transport(&st, &[&query]), 0, super::super::Op::Check)).unwrap();
        }
        send(&mut input, &Request::Declared(name(&st, good.name))).unwrap();
        send(&mut input, &Request::Declared(name(&st, bad.name))).unwrap();
        send(&mut input, &Request::Quit).unwrap();
        let mut kernel = test_kernel();
        let mut output = Vec::new();
        requests(&mut kernel, &mut input.as_slice(), &mut output, &mut Endpoint::local()).unwrap();
        let mut output = output.as_slice();
        // The refused theorem is replaced by an axiom at its type (`addAsAxiom`).
        for success in [true, true, true, true, true, false] {
            let Response { result, .. } = receive(&mut output).unwrap();
            assert_eq!(result.is_ok(), success);
        }
        for expected in [vec![1], vec![1]] {
            let Response { result, .. } = receive(&mut output).unwrap();
            assert_eq!(result.unwrap(), expected);
        }
        assert!(output.is_empty());
        assert_eq!(kernel.input.count(), 3);
    }

    #[test]
    fn requests_exits_cleanly_on_eof_between_requests() {
        let mut st = Store::empty();
        let prop = st.prop();
        let ax = Const { name: st.names.of("eof_ax"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let mut input = Vec::new();
        send(&mut input, &check(Writer::transport(&st, &[&ax]))).unwrap();
        // Close the input stream at a request boundary without sending `Request::Quit`.
        let mut kernel = test_kernel();
        let mut output = Vec::new();
        let stop = requests(&mut kernel, &mut input.as_slice(), &mut output, &mut Endpoint::local()).unwrap();
        assert_eq!(stop, Stop::Closed);
        let mut out_slice = output.as_slice();
        let Response { result, .. } = receive(&mut out_slice).unwrap();
        assert!(result.is_ok());
        assert!(out_slice.is_empty());
    }

    #[test]
    fn requests_rejects_truncated_request_frame() {
        let mut st = Store::empty();
        let prop = st.prop();
        let ax = Const { name: st.names.of("trunc_ax"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let mut input = Vec::new();
        send(&mut input, &check(Writer::transport(&st, &[&ax]))).unwrap();
        input.truncate(2);
        let mut kernel = test_kernel();
        let mut output = Vec::new();
        let err = requests(&mut kernel, &mut input.as_slice(), &mut output, &mut Endpoint::local()).unwrap_err();
        assert!(err.contains("kernel worker read"), "{err}");
    }

    #[test]
    fn worker_spawner_keeps_root_kernel_alive_after_task_thread_exits() {
        // Locate the compiled `leap-elab` binary next to `target/<profile>/deps/<test-bin>`.
        let bin = std::env::current_exe()
            .ok()
            .and_then(|p| p.parent()?.parent().map(|d| d.join("leap-elab")))
            .filter(|p| p.is_file());
        let Some(bin) = bin else { return };

        let spawner = std::sync::Arc::new(std::sync::Mutex::new(WorkerSpawner::with_exe(Some(bin)).unwrap()));
        let spawner_task = std::sync::Arc::clone(&spawner);
        // Open an import root from a short-lived task thread, then let that thread exit.
        let mut root_kernel = std::thread::spawn(move || {
            let mut guard = spawner_task.lock().unwrap();
            BuildKernel::open_root_with(
                || guard.start(),
                &KernelSources::default(),
                &[],
                1,
                "_leap_import_root_1",
                &[],
                &[],
                0,
            )
            .unwrap()
        })
        .join()
        .unwrap();

        // Give the kernel time to deliver `PR_SET_PDEATHSIG` if the worker had been tied to the exited task thread.
        std::thread::sleep(std::time::Duration::from_millis(50));

        // The root kernel must still be alive and handle requests from another thread.
        let mut st = Store::empty();
        let prop = st.prop();
        let ax = Const { name: st.names.of("after_task_exit"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let mut env = Env::new(Vec::new());
        env.push(ax.clone());
        root_kernel.check(&st, &env, &[&ax]).unwrap();
        assert!(root_kernel.declared(&st, ax.name));
        drop(root_kernel);
        drop(spawner);
    }

    /// A module the kernel discarded with its refused commit is not rolled back again: the driver's rollback after the
    /// failure answers like any other, and the kernel takes the next module.
    #[test]
    fn a_rollback_after_a_refused_commit_is_answered() {
        let mut input = Vec::new();
        for request in [register(4), Request::BeginModule(native(4)), Request::RollbackModule, Request::RollbackModule,
            Request::BeginModule(native(4)), Request::CommitModule(Provenance::Source), Request::Quit] {
            send(&mut input, &request).unwrap();
        }
        let mut kernel = test_kernel();
        let mut output = Vec::new();
        requests(&mut kernel, &mut input.as_slice(), &mut output, &mut Endpoint::local()).unwrap();
        let mut output = output.as_slice();
        for _ in 0..6 {
            let Response { result, .. } = receive(&mut output).unwrap();
            assert!(result.is_ok(), "{result:?}");
        }
        assert!(output.is_empty());
    }

    #[test]
    fn write_bootstrap_image_extends_prefix_and_reads_parallel_batches() {
        let mut st = Store::empty();
        let prop = st.prop();
        let a = Const { name: st.names.of("A"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let a_ref = st.cnst(a.name, &[]);
        let b = Const {
            name: st.names.of("b"),
            lparams: vec![],
            ty: prop,
            kind: Kind::Def { value: a_ref, hints: Hints::Regular(1), all: Block::Alone, partial: false },
            unsafe_: false,
        };
        let section = |result: Result<Vec<u8>, String>| {
            let mut bytes = result.unwrap();
            let rest = bytes.split_off(32);
            (<[u8; 32]>::try_from(bytes).unwrap(), rest)
        };
        let run = |stream: Vec<u8>| {
            let mut output = Vec::new();
            requests(&mut test_kernel(), &mut stream.as_slice(), &mut output, &mut Endpoint::local()).unwrap();
            output
        };
        let dir = std::env::temp_dir().join(format!("leap-bootstrap-prefix-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let at = |name: &str, (hash, bytes): &([u8; 32], Vec<u8>)| {
            let path = dir.join(name);
            // Write with a non-zero offset prefix to exercise `read_exact_at`.
            let mut padded = vec![0xA5u8; 37];
            padded.extend_from_slice(bytes);
            std::fs::write(&path, &padded).unwrap();
            SectionAt { path, offset: 37, len: bytes.len() as u64, hash: *hash }
        };
        // Build module 0 (A), module 1 (b over A), and 16 independent empty modules to exercise the parallel path (>= 16).
        let mut first = Vec::new();
        for request in [register(0), Request::BeginModule(native(0)), check(Writer::transport(&st, &[&a])),
            Request::CommitModule(Provenance::Source), Request::Quit] {
            send(&mut first, &request).unwrap();
        }
        let out0 = run(first);
        let mut out0 = out0.as_slice();
        for _ in 0..3 { assert!(receive::<Response>(&mut out0).unwrap().result.unwrap().is_empty()); }
        let sec0 = section(receive::<Response>(&mut out0).unwrap().result);

        let mod1 = NativeModule { imports: vec![(0, sec0.0)], ..native(1) };
        let mut second = Vec::new();
        for request in [register(0), register(1), Request::ImportSection(native(0), at("0", &sec0)),
            Request::BeginModule(mod1.clone()), check(Writer::transport(&st, &[&b])),
            Request::CommitModule(Provenance::Source), Request::Quit] {
            send(&mut second, &request).unwrap();
        }
        let out1 = run(second);
        let mut out1 = out1.as_slice();
        for _ in 0..5 { assert!(receive::<Response>(&mut out1).unwrap().result.unwrap().is_empty()); }
        let sec1 = section(receive::<Response>(&mut out1).unwrap().result);

        let mut all_sections = vec![(native(0), at("0", &sec0)), (mod1.clone(), at("1", &sec1))];
        for idx in 2u32..18u32 {
            let mut reqs = Vec::new();
            for request in [register(idx), Request::BeginModule(native(idx)),
                Request::CommitModule(Provenance::Source), Request::Quit] {
                send(&mut reqs, &request).unwrap();
            }
            let out = run(reqs);
            let mut out = out.as_slice();
            for _ in 0..2 { assert!(receive::<Response>(&mut out).unwrap().result.unwrap().is_empty()); }
            let sec = section(receive::<Response>(&mut out).unwrap().result);
            all_sections.push((native(idx), at(&format!("{idx}"), &sec)));
        }

        let bootstrap = |n: usize| BootstrapSections {
            partial_axioms: Vec::new(),
            sections: all_sections[..n].iter().map(|(m, at)| {
                (NativeModule { index: m.index, name: m.name.clone(), imports: m.imports.clone(), partial_axioms: Vec::new() }, at.clone())
            }).collect(),
        };
        // Write a prefix image for module 0 alone, then extend it with modules 1..18 (17 modules -> parallel path).
        let img_prefix = dir.join("prefix.image");
        write_bootstrap_image(&img_prefix, &bootstrap(1), None).unwrap();
        let img_full = dir.join("full.image");
        write_bootstrap_image(&img_full, &bootstrap(all_sections.len()), Some((&img_prefix, 1))).unwrap();

        // Replay with a checkpoint after every module, including the prefix holding A that b references.
        let img_bounded = dir.join("bounded.image");
        write_bootstrap_image_bounded(&img_bounded, &bootstrap(all_sections.len()), None, 1).unwrap();

        // Both images resolve declarations from the prefix and the later replay.
        let order: Vec<(u32, crate::artifact::Hash)> = all_sections.iter().map(|(m, a)| (m.index, a.hash)).collect();
        for image in [img_full, img_bounded] {
            let mut verify = Vec::new();
            for request in [Request::LoadBootstrapImage(image, order.clone()),
                Request::Declared(name(&st, a.name)), Request::Declared(name(&st, b.name)), Request::Quit] {
                send(&mut verify, &request).unwrap();
            }
            let outv = run(verify);
            let mut outv = outv.as_slice();
            assert!(receive::<Response>(&mut outv).unwrap().result.unwrap().is_empty());
            assert_eq!(receive::<Response>(&mut outv).unwrap().result.unwrap(), vec![1]);
            assert_eq!(receive::<Response>(&mut outv).unwrap().result.unwrap(), vec![1]);
        }

        // Also verify clean fallback when the base image path is missing.
        let img_fallback = dir.join("fallback.image");
        write_bootstrap_image(&img_fallback, &bootstrap(2), Some((&dir.join("missing.image"), 1))).unwrap();
        load_bootstrap_image(&img_fallback, &order[..2]).unwrap();

        std::fs::remove_dir_all(dir).unwrap();
    }
}
