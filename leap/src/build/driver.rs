//! `leap-elab build PROJECT EXPORT META PARSE OUT [MODULE…]` (bench/file-build.md): builds every module of the
//! project checked out at PROJECT, in import order, or the named modules and the project modules they import. The
//! environment starts as the project's dependencies alone, from their stock export (EXPORT, per module, their
//! elaboration data in META, and their parser-extension entries in PARSE, `ParseExport.lean`'s output, of which the
//! project's own modules are dropped); the kernel starts empty and installs each dependency from its bootstrap section,
//! made once per dependency set from the dependency snapshot. A project module sees its imports only as our own
//! outputs, and stock's version of a project module is never loaded. Each module is parsed, every command elaborated,
//! every constant it adds checked with leap-kernel, and its output written to OUT (`M.bin` in the per-module export's
//! binary form, `M.jsonl` its elaboration data, its artifact `artifacts/HASH.oleap` with the kernel's section), then
//! compared with stock's (`M.diff.json`: the differences, and both export forms of the constants). A module that fails,
//! or whose output differs from stock's, is stood in by stock's export of it for its importers, which are measured on
//! the stand-in: a module built on such a stand-in (one in its import closure) is not ours. A module whose import has
//! no stand-in either (stock's export of it failed the kernel check) is blocked by it. `OUT/status.jsonl` has a line per
//! project module: its status, the stage and command it stopped at and why, whether stock's export stood in for it,
//! whether its import closure holds a stand-in, the import that blocked it, whether a built module equals stock's and
//! whether its public interface is compatible with stock's (`equiv::compatible`), its artifact, and the user
//! instructions of each stage. A row marked `countersSound: false` has unusable counts. `OUT/deps/roots.txt` lists
//! the dependency modules the project's modules import, one per line.
use super::output::{self, Required};
use super::cache::KernelImageKeys;
use super::checkpoint::Stripe;
use super::module_data::ModuleData;
use super::layout::Layout;
use super::recovery::{self, Phase, Recovery};
use crate::instr::{delta, difference};
use crate::kernel::worker::RequestError;
use crate::name::Name;
use rustc_hash::{FxHashMap, FxHashSet};
use serde_json::json;
use std::io::Write;
use std::path::Path;

/// Status file written under `OUT` while a `--run-main` invocation is replaying a dependency kernel image,
/// holding the count of dependency modules being replayed; removed as soon as the replay finishes.
pub(crate) const REPLAY_NOTICE_FILE: &str = "kernel-replay";

struct ReplayNoticeGuard(Option<std::path::PathBuf>);

impl ReplayNoticeGuard {
    fn arm(path: Option<std::path::PathBuf>, count: usize) -> Self {
        if let Some(p) = &path {
            let _ = std::fs::write(p, format!("{count}\n"));
        }
        Self(path)
    }
}

impl Drop for ReplayNoticeGuard {
    fn drop(&mut self) {
        if let Some(p) = self.0.take() {
            let _ = std::fs::remove_file(p);
        }
    }
}

/// Environment variable naming a newline-delimited `<module> <artifact_hex>` file of prior workspace stand-in
/// artifacts (`Origin::StandIn`) that default mixed builds should preserve when still valid.
pub(crate) const PREFERRED_STAND_INS_ENV: &str = "LEAP_PREFERRED_STAND_INS";

fn load_preferred_stand_ins(leap_only: bool) -> FxHashMap<String, crate::artifact::Hash> {
    if leap_only {
        return Default::default();
    }
    let Some(path) = std::env::var_os(PREFERRED_STAND_INS_ENV) else {
        return Default::default();
    };
    let Ok(text) = std::fs::read_to_string(path) else {
        return Default::default();
    };
    let mut out = FxHashMap::default();
    for line in text.lines() {
        let Some((module, hex)) = line.rsplit_once(' ') else { continue };
        let Ok(hash) = crate::artifact::of_hex(hex) else { continue };
        out.insert(module.to_owned(), hash);
    }
    out
}

/// How far a module got.
enum Status {
    Probed,
    /// Built, and compared with stock's build when the build has a stock reference.
    Built { compared: Option<Compared> },
    /// Built, but its output differs from stock's (`first_difference`): the build stands stock's version in for it, so
    /// that its importers build on imports equivalent to stock's.
    Incompatible { first_difference: String },
    Failed { stage: &'static str, command: Option<usize>, line: Option<usize>, kind: Option<String>, reason: String },
    Blocked { by: String },
    /// Elaborated, without declarations, and committed to no kernel yet ([`super::checkpoint::waiting_roots`]). `source` is
    /// the digest of the file as it was read, if the elaboration depends on nothing else but the imports and the file's path.
    Waiting { source: Option<crate::artifact::Hash> },
}

/// How a built module compares with stock's build of it.
struct Compared { compatible: bool, first_difference: Option<String>, ir_compatible: Option<bool>, ir_difference: serde_json::Value }

pub(super) fn write_messages(file: &std::path::Path, messages: &str) {
    std::fs::write(file, messages).unwrap_or_else(|e| output::fatal(format_args!("write module messages {}", file.display()), e));
}

fn publish_messages(out: &std::path::Path, top: &std::path::Path, module: &str, messages: &str) {
    if messages.is_empty() { return; }
    let file = format!("{module}.messages");
    write_messages(&out.join(&file), messages);
    if top != out { write_messages(&top.join(file), messages); }
}

fn publish_json_messages(out: &std::path::Path, top: &std::path::Path, module: &str, messages: &str) {
    if messages.is_empty() { return; }
    let file = format!("{module}.messages.json");
    write_messages(&out.join(&file), messages);
    if top != out { write_messages(&top.join(file), messages); }
}

/// Write `bytes` to `path` atomically via an exclusively-created sibling temp file, matching
/// `Lean/Shell.lean`'s `writeFileAtomically`.
fn write_file_atomically(path: &Path, bytes: &[u8]) -> Result<(), String> {
    use std::io::Write as _;
    use std::sync::atomic::{AtomicU64, Ordering};
    static COUNTER: AtomicU64 = AtomicU64::new(0);
    let pid = std::process::id();
    let (tmp, mut file) = loop {
        let seq = COUNTER.fetch_add(1, Ordering::Relaxed);
        let mut tmp_name = path.as_os_str().to_os_string();
        tmp_name.push(format!(".tmp.{pid}.{seq}"));
        let tmp = std::path::PathBuf::from(tmp_name);
        match std::fs::OpenOptions::new().write(true).create_new(true).open(&tmp) {
            Ok(f) => break (tmp, f),
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(format!("{}: {e}", path.display())),
        }
    };
    let write_res = file.write_all(bytes).and_then(|()| file.flush());
    drop(file);
    if let Err(e) = write_res {
        let _ = std::fs::remove_file(&tmp);
        return Err(format!("{}: {e}", path.display()));
    }
    if let Err(e) = std::fs::rename(&tmp, path) {
        let _ = std::fs::remove_file(&tmp);
        return Err(format!("{}: {e}", path.display()));
    }
    Ok(())
}

/// The stages of a module's build, with their user instructions.
#[derive(Default)]
pub(super) struct Stages {
    load: u64,
    parse: u64,
    elaborate: u64,
    /// Lean's compiler on the module's definitions, run interpreted (`compileDecls`), apart from the elaboration it
    /// ends.
    compile: u64,
    write: u64,
    compare: u64,
    stand_in: u64,
    stand_in_check: u64,
    meta: [u64; 2],
    compile_meta: [u64; 2],
    /// The kernel check's, its worker threads' included.
    check: u64,
}

/// `trace.jsonl`: the build's work units for the span simulator (`bench/span.py`). Each module's `elaborate`,
/// `check`, `compile` and `write`, with their instructions and the units they wait for; a `startup` unit; and, in a
/// striped build, the instructions each restored module cost to install. A sequential build runs elaboration,
/// compilation and writing on its main thread and checks on its one kernel worker, the units' serial resources.
struct Trace {
    file: Option<std::fs::File>,
    path: std::path::PathBuf,
    striped: bool,
}

impl Trace {
    /// A lane is a process per module: each of its processes, a replay after a fault included, appends its units to
    /// the lane's. A sequential replay builds every module again.
    fn start(out: &Path, striped: bool, startup: u64, startup_cycles: u64) -> Self {
        if !crate::instr::enabled() {
            return Trace { file: None, path: Default::default(), striped };
        }
        let path = out.join("trace.jsonl");
        let file = std::fs::File::options().create(true).write(true).append(striped).truncate(!striped)
            .open(&path).required("open", || path.clone());
        let mut trace = Trace { file: Some(file), path, striped };
        let mut unit = json!({"unit": "startup", "module": null, "stage": "startup", "instructions": startup, "cycles": startup_cycles,
            "after": [], "resource": null});
        if striped { unit["perModule"] = json!(true); }
        trace.write(unit);
        trace
    }

    /// A module this process restored from its artifact: published by another, so it waits for nothing here.
    fn restore(&mut self, module: &str, instructions: u64, cycles: u64) {
        if self.file.is_none() { return; }
        self.write(json!({"unit": format!("{module}/restore"), "module": module, "stage": "restore", "instructions": instructions,
            "cycles": cycles, "after": [], "resource": null}));
    }

    fn write(&mut self, unit: serde_json::Value) {
        let Some(file) = &mut self.file else { return };
        std::io::Write::write_all(file, output::trace_line(unit).as_bytes()).required("write", || self.path.clone());
    }

    /// The units of `module` from its status row's `instructions` and its kernel worker's: elaboration is the rest of
    /// the module's total, apart from the comparison with stock, which is not build work. Each unit also gets the
    /// user and kernel CPU time of the process that ran it ([`crate::instr::cpu_times`], in nanoseconds, as
    /// `cpuUser` and `cpuKernel`): `check` the kernel worker's, the build process's stages theirs in proportion to
    /// their instructions. Its `cycles` are counted the same way: `cycles` is the build thread's and the kernel worker's.
    fn module(&mut self, module: &str, imports: &[String], instructions: &serde_json::Value, kernel: u64, main_cpu: [u64; 2],
              kernel_cpu: [u64; 2], cycles: [u64; 2]) {
        if self.file.is_none() { return; }
        let get = |key: &str| instructions[key].as_u64().unwrap_or(0);
        let (compile, write) = (get("compile"), get("write"));
        let elaborate = get("total").saturating_sub(kernel + compile + write + get("compare"));
        let ready: Vec<String> = if imports.is_empty() { vec!["startup".into()] } else { imports.to_vec() };
        let (main, checker) = if self.striped { (json!(null), json!(null)) } else { (json!("main"), json!("kernel")) };
        let unit = |stage: &str| format!("{module}/{stage}");
        for (stage, n, after, resource) in [
            ("elaborate", elaborate, ready.clone(), &main),
            ("check", kernel, ready, &checker),
            ("compile", compile, vec![unit("elaborate")], &main),
            ("write", write, vec![unit("elaborate"), unit("check"), unit("compile")], &main),
        ] {
            let mut record = json!({"unit": unit(stage), "module": module, "stage": stage, "instructions": n, "after": after, "resource": resource});
            let [user, kernel_time] = match stage {
                "check" => kernel_cpu,
                _ => main_cpu.map(|t| (t as u128 * n as u128 / (elaborate + compile + write).max(1) as u128) as u64),
            };
            record["cpuUser"] = json!(user);
            record["cpuKernel"] = json!(kernel_time);
            record["cycles"] = json!(match stage {
                "check" => cycles[1],
                _ => (cycles[0] as u128 * n as u128 / (elaborate + compile + write).max(1) as u128) as u64,
            });
            self.write(record);
        }
    }
}

/// The build process's CPU time with its native compiler tools'.
fn main_cpu_times() -> [u64; 2] {
    let (own, tools) = (crate::instr::cpu_times(), crate::instr::tools_cpu_times());
    [own[0] + tools[0], own[1] + tools[1]]
}

fn meta_instructions() -> [u64; 2] {
    crate::elab::lean_meta::run_instructions::<crate::meta::Meta>()
}

impl Stages {
    /// The stages since `start` (this thread's instructions), `meta` and `workers` (the checker process's and the native
    /// compiler's tools' totals then): the checker's instructions are the check, the tools' are compiling.
    fn elaborated(&mut self, start: u64, meta: [u64; 2], workers: (u64, u64)) {
        self.check += delta(crate::instr::background(), workers.0);
        let compile = crate::elab::lean_meta::take_compile_instructions();
        self.elaborate += delta(crate::instr::raw(), start).saturating_sub(compile.total);
        self.compile += compile.total + delta(crate::instr::tools(), workers.1);
        let end = meta_instructions();
        for i in 0..2 {
            self.meta[i] += delta(end[i], meta[i]).saturating_sub(compile.runs[i]);
            self.compile_meta[i] += compile.runs[i];
        }
    }
}

pub fn build(inputs: &super::Inputs, out: &Path, targets: &super::Targets) {
    build_with(inputs, out, targets, None, None, None);
}

/// Build in `lanes` forked from this process once it has loaded the dependencies, which the lanes then share: the
/// build's exit code. A lane process ends inside, with its own.
#[allow(clippy::type_complexity)]
pub(super) fn build_lanes(
    inputs: &super::Inputs,
    out: &Path,
    targets: &super::Targets,
    lanes: &mut recovery::Lanes,
    out_selected: &mut Vec<bool>,
    preloaded: (
        super::deps::DependencySet,
        Layout,
        Option<(super::plan::Plan, super::plan::RunPlanMeta)>,
    ),
) -> i32 {
    let built = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        build_with(inputs, out, targets, Some(lanes), Some(out_selected), Some(preloaded))
    }));
    match built {
        Ok(Some(code)) => code,
        Ok(None) => std::process::exit(0),
        // A lane must end here: its thread is the process's only one, and a panic ending it would exit with success.
        // The panic hook recorded the panic for the parent.
        Err(_) if recovery::in_lane() => recovery::end_lane(101),
        Err(panic) => std::panic::resume_unwind(panic),
    }
}

/// The parser base shared by builds and the language server. Its name delta ends before any workspace names
/// are interned. Every writer compiles the dependency entries, even when the dependency set was already complete
/// and no startup-only build ran. An entry which needs an importer's initializers is retried in that importer.
pub(super) fn base_parsers(
    mut m: crate::meta::Meta, snap: &Path, export_key: &str, export: &crate::parse::state::Export, publish: bool,
) -> Result<(crate::meta::Meta, crate::parse::parsers::Parsers, bool), String> {
    use crate::parse::parsers::{Parsers, PlainStore, Src, TopScope};
    let key = super::cache::base_parsers(export_key, export);
    let file = format!("parsers-base-{key}.bin");
    let sidecars = crate::elab::lean_meta::TrustedCacheDirs::snapshot_sidecars(snap);
    for dir in &sidecars.read_dirs {
        if let Some(ps) = crate::parse::cache::load(&dir.join(&file), &mut m.st) {
            return Ok((m, ps, true));
        }
    }
    let first_name = m.st.names.len();
    let mut tables = PlainStore { st: &mut m.st, env: &m.env, ns: &TopScope };
    let mut ps = Parsers::new(&mut Src::new(&mut tables, None), export);
    ps.dependencies(export);
    // A program loads its own roots first. It can reuse a prepared base, but its runtime is private.
    if !publish { return Ok((m, ps, false)); }
    let mut e = crate::elab::Elab::new(m);
    ps.import_aliases(crate::elab::lean_meta::parser::registered_aliases(&mut e)?);
    ps.compile_modules(&mut Src::new(&mut e, None), export);
    crate::elab::lean_meta::assert_initializers_pending(&mut e);
    let ps = match &sidecars.write_dir {
        Some(dir) => crate::parse::cache::save(&dir.join(&file), &e.m.st, first_name, ps),
        None => ps,
    };
    Ok((e.m, ps, false))
}

#[allow(clippy::too_many_arguments)]
fn lookup_check_only_hit(
    cache: &super::user_cache::UserCache,
    key: &crate::artifact::Hash,
    source: &Path,
    workspace: &Path,
    leap_only: bool,
    inputs: Option<&str>,
    reject_stand_in: bool,
    pref: Option<&crate::artifact::Hash>,
    file_name_override: bool,
    json_messages: bool,
) -> Option<String> {
    if file_name_override {
        return None;
    }
    if let Some(messages) = cache.lookup_check_only(key, source, workspace, inputs) {
        // Under `--json`, a cached entry with no messages has empty JSON output and hits the cache;
        // one with messages needs elaboration so `SerialMessage` metadata (`kind`, `caption`,
        // `keepFullRange`) is exact.
        if json_messages && !messages.is_empty() {
            return None;
        }
        return Some(messages);
    }
    let entry = cache.lookup_in_prefer(key, source, workspace, leap_only, pref, inputs, None)?;
    if json_messages && !entry.messages.is_empty() {
        return None;
    }
    if reject_stand_in && super::user_cache::stand_in(cache, &entry) { return None; }
    Some(entry.messages)
}

/// The file with the modules, a line each, that a build takes from the cache or not at all: it elaborates none of them.
pub(crate) const ONLY_CACHED: &str = "LEAP_ONLY_CACHED";
/// The stage at which such a module fails.
pub(crate) const ONLY_CACHED_STAGE: &str = "only-cached";

fn is_only_cached(module: &str) -> bool {
    static NAMES: std::sync::LazyLock<FxHashSet<String>> = std::sync::LazyLock::new(|| {
        let Some(file) = std::env::var_os(ONLY_CACHED) else { return Default::default() };
        let names = std::fs::read_to_string(&file).unwrap_or_else(|e| super::output::fatal_message(&format!("{}: {e}", std::path::Path::new(&file).display())));
        names.lines().map(str::to_owned).collect()
    });
    NAMES.contains(module)
}

/// A build; with `lanes`, the shared dependency load of lanes forked from this process, whose exit code it returns,
/// and in each lane, its share of the modules.
#[allow(clippy::type_complexity)]
fn build_with(
    inputs: &super::Inputs,
    out: &Path,
    targets: &super::Targets,
    mut lanes: Option<&mut recovery::Lanes>,
    out_selected: Option<&mut Vec<bool>>,
    preloaded: Option<(
        super::deps::DependencySet,
        Layout,
        Option<(super::plan::Plan, super::plan::RunPlanMeta)>,
    )>,
) -> Option<i32> {
    let super::Targets { only, parser_bootstrap, lake_workspace, toolchain, header_references, startup_only, exact_image, image_coming, run_main, app_path, lean_file, file_name, json_messages, emit_c_path, emit_ilean_path, lean_env, no_user_cache, dynlibs, check_only } = targets;
    let (only, parser_bootstrap, lake_workspace, toolchain, header_references, run_main, app_path, file_name, json_messages, emit_c_path, emit_ilean_path, no_user_cache, check_only) =
        (only.as_slice(), *parser_bootstrap, *lake_workspace, *toolchain, *header_references, *run_main, *app_path, *file_name, *json_messages, *emit_c_path, *emit_ilean_path, *no_user_cache, *check_only);
    let check_only = check_only
        && matches!(inputs, super::Inputs::Plan { .. })
        && !toolchain
        && parser_bootstrap.is_none()
        && run_main.is_none()
        && emit_c_path.is_none()
        && emit_ilean_path.is_none();
    let is_dynlib_file = |file: &Path| {
        !dynlibs.is_empty() && lean_file.as_deref().is_none_or(|f| file == f)
    };
    // Whether module `m` of `file` is the target whose messages and outputs are asked for: the file that `lean` checks, which can come after
    // dependencies that are built with it, or the first target.
    let is_checked_target = |file: &Path, m: &str| match lean_file {
        Some(checked) => file == *checked && only.iter().any(|t| t == m),
        None => only.first().is_some_and(|t| t == m),
    };
    // `--run-main`'s program's executable: `--app-path`'s, or one that runs this build again up to its OUT argument,
    // with the arguments after it but the program's (run_module_main).
    let app = match app_path { Some(file) => App::File(file.to_path_buf()), None => App::Rerun({
        let path = |p: &Path| std::path::absolute(p).expect("an absolute path").display().to_string();
        let exe = leap_sys::process::current_exe().expect("this executable").display().to_string();
        let mut head = vec![exe, "build".into()];
        head.extend(inputs.args());
        let mut tail: Vec<String> = parser_bootstrap.iter().flat_map(|p| ["--parser-bootstrap".into(), path(p)]).collect();
        tail.extend(lake_workspace.iter().flat_map(|p| ["--lake-workspace".into(), path(p)]));
        if header_references {
            tail.push("--header-references".into());
        }
        tail.extend(only.iter().cloned());
        (head, tail)
    }) };
    if matches!(inputs, super::Inputs::Plan { .. })
        && std::env::var_os("LEAP_PROFILE_BUILD").is_none()
        && std::env::var_os("LEAP_PROFILE_META").is_none()
    {
        crate::instr::disable();
    }
    let mut startup = crate::instr::count_with_workers();
    let mut startup_cycles = crate::instr::cycles_with_workers();
    // The lanes' parent starts no thread, kernel worker or memory sampler: each lane starts its own after the fork.
    let mut recovery = if lanes.is_some() { Recovery::default() } else { Recovery::start() };
    output::create_dir_all(out);
    let track_mem = std::env::var_os("LEAP_PROFILE_BUILD").is_some() || !matches!(inputs, super::Inputs::Plan { .. });
    let mut memory = (lanes.is_none() && track_mem).then(|| super::memory::Tracker::start(out, recovery.replaying()));
    // Bootstrap the kernel before retaining the elaborator's imported environment and parser state.
    let kernel_start = crate::instr::count_with_workers();
    // A probe checks too: Lean code that catches the kernel's refusal of a declaration takes another path. A lanes
    // build's worker is the zygote's, which forks one for each of the lanes' processes.
    let mut kernel_worker = crate::kernel::worker::BuildKernel::start();
    if let Err(e) = &kernel_worker { eprintln!("kernel check: {e}"); }
    let dependency_start = crate::instr::count_with_workers();
    let mut kernel_setup = dependency_start.saturating_sub(kernel_start);
    eprintln!("kernel base loaded: {:.3} G instructions (setup)", kernel_setup as f64 / 1e9);
    let mut phase = crate::instr::raw();
    // A probe builds its module from source, over the set below it.
    let (mut set, mut layout, mut loaded_plan) = match inputs {
        super::Inputs::Stock { project, deps, export, .. } if crate::tactic_dump::enabled() => {
            let set = super::deps::DependencySet::load(deps).within(export).without(&only[0]);
            let layout = Layout::probe(&set, export, project);
            (set, layout, None)
        }
        _ => match preloaded {
            Some((set, layout, loaded_plan)) => (set, layout, loaded_plan),
            None => inputs.layout_with_plan(),
        },
    };
    // The modules of a Lake project have their references for the language server.
    let emit_ilean = matches!(inputs, super::Inputs::Plan { .. })
        && run_main.is_none()
        && parser_bootstrap.is_none()
        && !toolchain
        && !*startup_only;
    // When running a program (`--run-main` over `Inputs::Plan`), split `set` at its base layer
    // (`deps::Layers::base`: the dependency set the workspace's own modules were built over) into that already-cached
    // prefix and the small suffix of program modules built over it. Reusing the base snapshot, kernel image, and
    // parser caches and restoring the suffix from its artifacts avoids rebuilding a full snapshot per executable or edit.
    let mut program_extra: Vec<(super::deps::Module, bool)> = Vec::new();
    let program_extra_store = set.dir.join("artifacts");
    if run_main.is_some()
        && matches!(inputs, super::Inputs::Plan { .. })
        && lanes.is_none()
        && parser_bootstrap.is_none()
        && !toolchain
        && kernel_worker.is_ok()
        && let Some(split) = set.layers.map(|l| l.base)
        && split > 0
        && split < set.modules.len()
    {
        if set.built_over_itself(&(split..set.modules.len()).collect::<Vec<_>>()) {
            let suffix = set.modules.split_off(split);
            // The prefix is the base layer over the toolchain's.
            set.layers = set.layers.map(|l| super::deps::Layers { toolchain: l.toolchain, base: split });
            for (idx, m) in suffix.into_iter().enumerate() {
                let a = m.open();
                let data: super::deps::SetModuleData = crate::json::from_slice_deep(
                    a.section(crate::artifact::Section::Module)
                        .unwrap_or_else(|e| panic!("{}: {e}", m.header.module)),
                )
                .expect("program module data");
                let is_mod = data.is_module();
                layout.module[split + idx] = is_mod;
                program_extra.push((m, is_mod));
            }
            layout.deps = split;
        }
    }
    let full_deps = layout.deps + program_extra.len();
    startup_phase("dependency set", &mut phase);
    // What the build's own dependency caches are kept by: the stock export a file build compares with, or the user's
    // shared content-addressed snapshot cache for plan builds (`leap build`, `leap lean`, `lake serve`).
    // Cached workspace-prefix sets (`ws-sets/`) keep their snapshots and kernel images in `ws-snapshots/` so they
    // never evict the underlying external dependency set's snapshot or kernel image.
    let user_cache_source = crate::elab::lean_meta::cache_dir();
    let is_ws_set = matches!(inputs, super::Inputs::Plan { .. })
        && set.dir.parent().and_then(Path::file_name) == Some(std::ffi::OsStr::new("ws-sets"));
    crate::elab::lean_meta::set_allow_startup_pack_create(is_ws_set || (*startup_only && set.layers.is_some()));
    let ws_cache_source = user_cache_source.join("ws-snapshots");
    let cache_source = match inputs {
        super::Inputs::Stock { export, .. } => export.as_path(),
        super::Inputs::Plan { .. } if is_ws_set => ws_cache_source.as_path(),
        super::Inputs::Plan { .. } => user_cache_source.as_path(),
    };
    let mut selected = layout.closure(only);
    let mut stripe = Stripe::from_env();
    let deps = out.join("deps");
    output::create_dir_all(&deps);
    let _set_reader_lease = super::deps::acquire_reader_lease(&set.dir);
    #[derive(serde::Deserialize)]
    struct Precompile { precompile: bool }
    let mut search_path = Vec::new();
    let mut untraced_oleans: rustc_hash::FxHashSet<String> = Default::default();
    let mut given_headers: FxHashMap<String, super::layout::Given> = Default::default();
    let mut archives: FxHashMap<String, crate::artifact::Hash> = Default::default();
    // The imports whose builds by stock Lake's check took from the leap cache's records, with leap's artifact that each record is of.
    let mut recorded_builds: std::collections::HashMap<String, crate::artifact::Hash> = Default::default();
    let (settings, plan_precompiled, leap_only, olean_only, skip_precompile, mut native_keys) = match inputs {
        super::Inputs::Stock { project, .. } => {
            let targets: Vec<_> = (full_deps..layout.names.len()).filter(|&k| selected[k]).map(|k| layout.names[k].as_str()).collect();
            let mut settings = super::options::resolve(project, lake_workspace, &targets);
            if super::plan::synchronous_pass() {
                for &m in &targets {
                    let row = super::plan::synchronous(settings.get(m).map(|raw| &**raw));
                    settings.insert(m.to_owned(), row);
                }
            }
            let plan_precompiled: Vec<String> = settings
                .iter()
                .filter(|(_, row)| serde_json::from_str::<Precompile>(row.get()).expect("a resolved module's precompile flag").precompile)
                .map(|(m, _)| m.clone())
                .collect();
            (settings, plan_precompiled, false, false, rustc_hash::FxHashSet::default(), std::collections::HashMap::new())
        }
        super::Inputs::Plan { plan, .. } => {
            let (rows, run_meta) = loaded_plan
                .take()
                .unwrap_or_else(|| super::plan::Plan::load_for_run(plan));
            let resolved = rows.resolve_natives_for_run_with(plan, run_meta.native_keys);
            crate::elab::lean_meta::precompiled::set_natives(resolved.files);
            let plan_precompiled = rows.precompiled_modules(&run_meta.precompiled_deps);
            search_path = rows.search_path();
            archives = rows.modules.iter().filter_map(|m| Some((m.name.clone(), *run_meta.archives.get(rows.package_of.get(&m.name).unwrap_or(&m.package).as_deref()?)?))).collect();
            recorded_builds = run_meta.recorded;
            untraced_oleans = rows.modules.iter().filter(|m| m.untraced_olean).map(|m| m.name.clone()).collect();
            given_headers = rows.modules.iter().filter(|m| m.given_imports || m.given_module)
                .map(|m| (m.name.clone(), super::layout::Given { imports: m.given_imports, module: m.given_module })).collect();
            let buildable: rustc_hash::FxHashSet<&str> = layout.names[full_deps..].iter().map(String::as_str).collect();
            (rows.settings_for(&buildable), plan_precompiled, rows.leap_only, rows.olean_only, resolved.unverified_modules, resolved.fingerprints)
        }
    };
    let mut settings = share_settings(settings);
    // `leap build`'s cache of module artifacts across builds, from which a plan's build takes the modules it has; a
    // program's run builds its one module afresh.
    let cache = (matches!(inputs, super::Inputs::Plan { .. })
        && run_main.is_none()
        && !no_user_cache
        && !(lean_file.is_none() && !dynlibs.is_empty()))
        .then(|| super::user_cache::UserCache::open().for_lean_file(*lean_file).bypass_lean_file(!dynlibs.is_empty()));
    if let Some(cache) = &cache { cache.over(&set.dir); }
    let preferred_stand_ins = if cache.is_some() {
        load_preferred_stand_ins(leap_only)
    } else {
        Default::default()
    };
    let workspace = std::env::current_dir().unwrap_or_default();
    let set_hashes: Vec<crate::artifact::Hash> = set.modules.iter().map(|m| m.hash).collect();
    let set_stand_ins: Vec<bool> = set.modules.iter().map(|m| m.header.origin == crate::artifact::Origin::StandIn).collect();
    let set_toolchain = set.toolchain_len();
    let mut set_digests = super::interface::dep_set_digests(&set);
    // The toolchain's set the build lies over, which its artifacts and cache keys name, whatever of the rest the
    // dependency set holds.
    let base = set.toolchain_key();
    let selected_build_count = selected[full_deps..].iter().filter(|&&build| build).count();
    let check_only = check_only
        && selected_build_count == 1
        && (full_deps..layout.names.len())
            .find(|&k| selected[k])
            .is_some_and(|k| layout.dependencies(k).all(|j| j < layout.deps));
    // The bundled working set also applies to a program split off its toolchain above.
    let mut started_list = super::startup_files::prefetch(inputs, &set, &base, selected_build_count);
    if check_only
        && selected_build_count == 1
        && !*startup_only
        && !started_list.is_capture()
        && let Some(cache_ref) = cache.as_ref()
        && let Some(k) = (full_deps..layout.names.len()).find(|&k| selected[k])
        && layout.dependencies(k).all(|j| j < layout.deps)
    {
        let m = &layout.names[k];
        let module_key = module_cache_key(
            &layout,
            &base,
            k,
            settings.get(m).map_or("", |raw| raw.get()),
            native_keys.get(m).map(|n| n.key.as_str()),
        );
        if let Some(key) = cache_key(&layout, &module_key, &set_hashes, k, |_| None) {
            let inputs = native_keys.get(m).and_then(|n| n.inputs.as_deref());
            let reject_stand_in = native_keys.get(m).is_some_and(|n| n.is_unverified()) && layout.oleans[k].is_none();
            let pref = (!reject_stand_in).then(|| preferred_stand_ins.get(m)).flatten();
            let is_only_target = is_checked_target(&layout.files[k], m);
            let hit_messages = lookup_check_only_hit(
                cache_ref,
                &key,
                &layout.files[k],
                &workspace,
                leap_only,
                inputs,
                reject_stand_in,
                pref,
                file_name.is_some() && is_only_target,
                json_messages.is_some() && is_only_target,
            );
            if let Some(messages) = hit_messages {
                let line = json!({
                    "module": m,
                    "status": "built",
                    "artifact": null,
                    "cached": true,
                    "onStandIns": false,
                    "runtimeSwallowed": 0,
                    "runtimeDeferred": 0,
                    "instructions": {"load": 0, "parse": 0, "elaborate": 0, "compile": 0, "check": 0, "write": 0, "compare": 0, "standIn": 0, "standInCheck": 0, "total": 0},
                    "coreTactics": {},
                });
                if let Some(lanes) = lanes.as_deref() {
                    let lane_dir = lanes.root.join("0");
                    output::create_dir_all(&lane_dir);
                    publish_messages(&lane_dir, out, m, &messages);
                    let stripe = Stripe::lane(lanes.checkpoints.clone(), 0, lanes.count);
                    stripe.publish(k, &line);
                    if let Ok(mut f) = std::fs::File::options().create(true).append(true).open(out.join("progress.jsonl")) {
                        let _ = std::io::Write::write_all(&mut f, format!("{line}\n").as_bytes());
                    }
                } else {
                    publish_messages(out, out, m, &messages);
                    output::write(out.join("status.jsonl"), format!("{line}\n"));
                }
                drop(kernel_worker);
                drop(cache);
                return Some(0);
            }
        }
    }
    let mut precomputed_user_cache = None;
    let mut preselected_ws_kernel = None;
    let mut preselected_dep_sections: Option<Vec<(u32, crate::artifact::Hash)>> = None;
    if lanes.is_some()
        && matches!(inputs, super::Inputs::Plan { .. })
        && !toolchain
        && parser_bootstrap.is_none()
        && program_extra.is_empty()
        && layout.dep_end == layout.deps
        && kernel_worker.is_ok()
        && let Some(cache_ref) = cache.as_ref()
    {
        let ci = super::checkpoint::CacheInputs {
            cache: cache_ref,
            base,
            set_hashes: &set_hashes,
            set_stand_ins: &set_stand_ins,
            set_toolchain,
            set_digests: &set_digests,
            settings: &settings,
            native_keys: &native_keys,
            leap_only,
            preferred_stand_ins: &preferred_stand_ins,
            archives: &archives,
        };
        let mut precomputed = super::checkpoint::precompute_user_cache(&layout, &selected, &ci);
        if super::checkpoint::has_ws_kernel_candidates(cache_source)
            && let Some(dep_sections) = try_read_dep_kernel_sections(&set.key(), set.modules.len(), cache_source)
                .or_else(|| is_ws_set.then(|| expected_ws_dep_kernel_sections(&set, cache_source)).flatten())
            && let Some(pre) = super::checkpoint::select_reusable_ws_kernel(
                cache_source,
                &dep_sections,
                &set.key(),
                &layout,
                &selected,
                &precomputed,
            )
        {
            let ws_entries = pre.manifest_entries();
            if let Some(old_to_new) = layout.align_to_ws_kernel(&ws_entries, &mut selected) {
                precomputed.remap(&old_to_new, layout.names.len());
                if let Some(l) = lanes.as_deref_mut() {
                    l.names = layout.names.clone();
                }
                if let Some(out_sel) = out_selected {
                    *out_sel = selected.clone();
                }
                preselected_ws_kernel = Some(pre);
                preselected_dep_sections = Some(dep_sections);
            }
        }
        precomputed_user_cache = Some(precomputed);
    }
    // The modules of the build this process holds: a lane's process inherits those its zygote installed.
    let mut held = super::checkpoint::Held::new(layout.names.len());
    seed_dep_stand_ins(&mut held, &set, &layout);
    let (order, mut lane) = stripe.as_ref().map_or_else(
        || ((full_deps..layout.names.len()).filter(|&k| selected[k]).collect(), None),
        |stripe| { let (order, lane) = stripe.plan(&layout, &selected, &held.present); (order, Some(lane)) },
    );
    if stripe.is_some() && order.is_empty() { return None; }
    // Restrict eager precompiled native installation to modules actually reachable from this build's
    // targets (`run_main` keeps full set scope since programs may dynamically import any set module).
    let reachable_names: Option<rustc_hash::FxHashSet<String>> = run_main.is_none().then(|| {
        let reachable = layout.reachable(&order);
        layout
            .names
            .iter()
            .enumerate()
            .filter(|&(k, _)| reachable[k])
            .map(|(_, name)| name.clone())
            .collect()
    });
    crate::elab::lean_meta::precompiled::set_precompiled(
        plan_precompiled
            .into_iter()
            .filter(|m| !skip_precompile.contains(m.as_str())
                && reachable_names.as_ref().is_none_or(|allowed| allowed.contains(m.as_str()))),
    );
    crate::elab::lean_meta::precompiled::set_startup_scope(reachable_names.clone());
    // A running program may import any module of its set at run time (`Lean.importModules`): its run maps them all, and
    // runs at start the initializers of its static imports alone.
    let direct_roots = || -> Vec<String> {
        if program_extra.is_empty() {
            layout.roots(&order).into_iter().map(str::to_owned).collect()
        } else {
            let mut imported = vec![false; full_deps];
            for &k in &order {
                for j in layout.dependencies(k) {
                    if j < full_deps { imported[j] = true; }
                }
            }
            (0..full_deps).filter(|&j| imported[j]).map(|j| layout.names[j].clone()).collect()
        }
    };
    let header_roots = || -> Vec<String> {
        let mut seen = vec![false; full_deps];
        let mut out = Vec::new();
        for &k in &order {
            for j in layout.dependencies(k) {
                if j < full_deps && !std::mem::replace(&mut seen[j], true) {
                    out.push(layout.names[j].clone());
                }
            }
        }
        out
    };
    let (roots, direct_fallback, startup_roots, program_roots) = if run_main.is_some() {
        crate::elab::lean_meta::set_running_program();
        (
            layout.names[..full_deps].to_vec(),
            None,
            crate::elab::lean_meta::STOCK_STARTUP_ROOTS.map(String::from).to_vec(),
            Some(header_roots()),
        )
    } else {
        let direct = direct_roots();
        let (roots, fallback) = if program_extra.is_empty()
            && !toolchain
            && let Some(layers) = set.layers
        {
            let dep_layer_end = if is_ws_set || layers.base > layers.toolchain {
                layers.base
            } else {
                full_deps
            };
            let canonical: Vec<String> = layout
                .canonical_roots(&order, layers.toolchain, dep_layer_end)
                .into_iter()
                .map(str::to_owned)
                .collect();
            let fallback = (canonical != direct).then_some(direct);
            (canonical, fallback)
        } else {
            (direct, None)
        };
        (roots, fallback, crate::elab::lean_meta::STOCK_STARTUP_ROOTS.map(String::from).to_vec(), None)
    };
    output::write(deps.join("roots.txt"), roots.iter().map(|n| format!("{n}\n")).collect::<String>());
    // The meta layer imports the dependencies alone; the project's modules are the build's own.
    startup_phase("input plan", &mut phase);
    let snap = deps.join("snap");
    let mut bootstrap_lease_early: Option<DependencyImage> = None;
    let mut preselected_dep_lease: Option<DependencyImage> = None;
    let mut preselected_ws_fallback_dep: Option<super::checkpoint::WsFallbackDep> = None;
    let mut deferred_dep_replay: Option<DeferredDepKernelReplay> = None;
    let mut early_kernel_hashes: Option<Vec<(u32, crate::artifact::Hash)>> = None;
    let mut projected_replay = Vec::new();
    let mut bound_program_extra: Vec<(usize, crate::artifact::Hash)> = Vec::new();
    let mut early_sources = crate::kernel::worker::KernelSources::default();
    let mut pending_live_ws_placed: Option<Vec<crate::kernel::worker::SectionAt>> = None;
    let mut pending_live_ws_base: Option<(std::path::PathBuf, Vec<(u32, crate::artifact::Hash)>, Option<std::fs::File>)> = None;
    if is_ws_set
        && preselected_ws_kernel.is_some()
        && let Some(expected_sections) = preselected_dep_sections.take()
    {
        let placed = place_kernel_sections(&set);
        early_kernel_hashes = Some(placed.iter().enumerate().map(|(k, at)| (k as u32, at.hash)).collect());
        if let Some(dep_img) = try_cached_ws_bootstrap(&set, &placed, cache_source) {
            preselected_dep_lease = Some(dep_img);
        } else {
            let manifest_meta = dep_manifest_meta_for(&set, &placed);
            preselected_ws_fallback_dep = Some(super::checkpoint::WsFallbackDep::BuildOnDemand {
                source: cache_source.to_path_buf(),
                key: KernelImageKeys::dependencies().key(&set.key()),
                placed,
                expected_sections,
                manifest_meta,
                dep_partial_axioms_len: 0,
            });
        }
    }
    // Loading an image resolves its exports against the kernel's paged name and declaration
    // tables. Avoid that speculative read when all selected modules may be published already.
    // The zygote makes the final decision after publishing hits and checking for exact repacks.
    let capture = started_list.is_capture();
    let expect_kernel_work = lanes.as_ref().is_none_or(|lanes| {
        if capture || is_ws_set || !program_extra.is_empty() { return true; }
        if *startup_only { return false; }
        let stripe = Stripe::lane(lanes.checkpoints.clone(), 0, lanes.count);
        order.iter().any(|&k| {
            !precomputed_user_cache.as_ref().is_some_and(|pre| matches!(pre.hits[k], Some(Some(_))))
                && !stripe.published(k)
        })
    });
    let early_live_ws = is_ws_set
        && program_extra.is_empty()
        && stripe.is_none()
        && run_main.is_none()
        && !*startup_only
        && preselected_ws_kernel.is_none()
        && kernel_worker.is_ok();
    let mut skip_startup_only_kernel_image = false;
    if early_live_ws {
        if set.layers.is_some()
            && let Some(plan) = packed_kernel_image_plan(&set, &layout, &[], cache_source, true)
        {
            bootstrap_lease_early = Some(plan.image);
            early_kernel_hashes = Some(plan.sections);
            early_sources.image_slots = Some(plan.slots);
            projected_replay = plan.replay;
        } else {
            let placed = place_kernel_sections(&set);
            if let Some(dep_img) = try_cached_ws_bootstrap(&set, &placed, cache_source) {
                early_kernel_hashes = Some(placed.iter().enumerate().map(|(k, at)| (k as u32, at.hash)).collect());
                bootstrap_lease_early = Some(dep_img);
            } else {
                pending_live_ws_placed = Some(placed);
            }
        }
    } else if !is_ws_set
        && set.layers.is_some()
        && matches!(inputs, super::Inputs::Plan { .. })
        && !toolchain
        && parser_bootstrap.is_none()
        && !*exact_image
        && program_extra.is_empty()
        && stripe.is_none()
        && run_main.is_none()
        && preselected_ws_kernel.is_none()
        && kernel_worker.is_ok()
        && (expect_kernel_work || *startup_only)
        && try_read_dep_kernel_sections(&set.key(), set.modules.len(), cache_source).is_none()
    {
        let placed = place_kernel_sections(&set);
        if try_cached_ws_bootstrap(&set, &placed, cache_source).is_none() {
            if let Some(plan) = packed_kernel_image_plan(&set, &layout, &[], cache_source, false) {
                bootstrap_lease_early = Some(plan.image);
                early_kernel_hashes = Some(plan.sections);
                early_sources.image_slots = Some(plan.slots);
                projected_replay = plan.replay;
            } else if let Some(base) = find_base_kernel_image(&set, cache_source, &placed)
                && placed.len().saturating_sub(base.1.len()) < LIVE_WS_RESTAGE_MIN_SUFFIX
                && placed[base.1.len()..].iter().all(|at| {
                    std::fs::metadata(&at.path)
                        .is_ok_and(|meta| at.offset.saturating_add(at.len) <= meta.len())
                })
            {
                if *startup_only {
                    skip_startup_only_kernel_image = true;
                } else {
                    pending_live_ws_placed = Some(placed);
                    pending_live_ws_base = Some(base);
                }
            }
        }
    }
    // Held to the end of the build, so that no other process prunes the snapshot meanwhile.
    // On a cold single-module workspace-prefix set, kick off live kernel replay inside `deps_snapshot`
    // as soon as `partial_axioms` and `is_module` are decoded, overlapping replay with snapshot indexing.
    let cache_lease = deps_snapshot_with_hook(&set, &snap, cache_source, &mut |_| {}, &mut |partial_axioms, unexposed_defs, is_module| {
        if let Some(placed) = pending_live_ws_placed.as_ref()
            && deferred_dep_replay.is_none()
            && let Ok(kernel) = kernel_worker.as_mut()
        {
            let graph = crate::modules::Modules::from_import_graph(&set.import_edges(), is_module);
            if let Some(replay) = try_start_live_ws_replay(kernel, &set, &layout, placed, partial_axioms, unexposed_defs, &graph, cache_source, pending_live_ws_base.take()) {
                early_kernel_hashes = Some(placed.iter().enumerate().map(|(k, at)| (k as u32, at.hash)).collect());
                deferred_dep_replay = Some(replay);
                pending_live_ws_placed = None;
            }
        }
    }).unwrap_or_else(|e| output::fatal("prepare dependency snapshot", e));
    startup_phase("dependency snapshot", &mut phase);
    // The snapshot's own data from the snapshot itself; `snap` may be a run's mirror of it (`lean_meta::writable_snapshot`).
    let partial_axioms = bincode::deserialize(&std::fs::read(cache_lease.path.join(SET_PARTIAL_AXIOMS)).expect("the set's partial axiom exports"))
        .expect("the set's partial axiom exports");
    let unexposed_defs = bincode::deserialize(&std::fs::read(cache_lease.path.join(SET_UNEXPOSED_DEFS)).expect("the set's unexposed definitions"))
        .expect("the set's unexposed definitions");
    let mut artifacts = super::artifacts::Artifacts::new_with_digests(
        stripe.as_ref().map_or_else(|| out.join("artifacts"), Stripe::artifacts),
        &set,
        &layout,
        partial_axioms,
        unexposed_defs,
        Some(&set_digests),
    );
    artifacts.cached = cache.as_ref().map(|c| c.store().to_path_buf());
    if let Some(hashes) = early_kernel_hashes.take() {
        for (k, hash) in hashes {
            artifacts.set_kernel(k as usize, hash);
        }
    }
    if let Some(super::checkpoint::WsFallbackDep::BuildOnDemand { dep_partial_axioms_len, .. }) =
        preselected_ws_fallback_dep.as_mut()
    {
        *dep_partial_axioms_len = artifacts.partial_axioms().len();
    }
    if expect_kernel_work && let Ok(kernel) = kernel_worker.as_mut() {
        if let Some(pre) = &preselected_ws_kernel {
            let path = pre.dir.join("kernel.image");
            if path.is_file() {
                let hidden = early_sources.image_hidden(artifacts.unexposed_defs(), &pre.sections);
                let _ = kernel.load_bootstrap_image_async(&path, pre.sections.clone(), hidden);
            }
        } else if let Some(image) = &bootstrap_lease_early {
            let hidden = early_sources.image_hidden(artifacts.unexposed_defs(), &image.sections);
            kernel.load_bootstrap_image_async(&image.lease.path.join("kernel.image"), image.sections.clone(), hidden)
                .unwrap_or_else(|e| panic!("starting dependencies' kernel image load: {e}"));
        }
    }
    startup_phase("artifact store", &mut phase);
    let set_data = super::deps::SetDataBin::read(&cache_lease.path.join(SET_DATA))
        .expect("the set's module data");
    assert_eq!(set_data.len(), set.modules.len(), "the dependency snapshot's module data is the set's");
    if let Some(placed) = pending_live_ws_placed.take()
        && deferred_dep_replay.is_none()
        && let Ok(kernel) = kernel_worker.as_mut()
    {
        let graph = crate::modules::Modules::from_import_graph(&set.import_edges(), set_data.is_module_flags());
        if let Some(replay) = try_start_live_ws_replay(kernel, &set, &layout, &placed, artifacts.partial_axioms(), artifacts.unexposed_defs(), &graph, cache_source, pending_live_ws_base.take()) {
            for (k, at) in placed.iter().enumerate() {
                artifacts.set_kernel(k, at.hash);
            }
            deferred_dep_replay = Some(replay);
        }
    }
    startup_phase("dependency module data", &mut phase);
    // The meta layer's images of the set's modules are made from their artifacts: the stack's builds, and the stand-ins
    // converted from stock's `.olean` files, whose entries and IR their artifacts hold.
    // The set's modules converted from stock's `.olean` files (the mixing rule's, [`mixing`]).
    let stock_deps: FxHashSet<String> = set.modules.iter().filter(|m| m.header.origin == crate::artifact::Origin::StandIn)
        .map(|m| m.header.module.clone()).collect();
    let set_is_module: Vec<bool> = set_data.is_module_flags().to_vec();
    let bundled = started_list.is_bundled();
    let uncached_build_count = precomputed_user_cache.as_ref().map_or(selected_build_count, |pre| {
        (full_deps..layout.names.len())
            .filter(|&k| selected[k] && !matches!(pre.hits[k], Some(Some(_))))
            .count()
    });
    crate::elab::lean_meta::set_multi_module_build(uncached_build_count >= 16 && !bundled);
    eprintln!("dependency snapshot prepared: {:.3} G instructions", delta(crate::instr::count_with_workers(), dependency_start) as f64 / 1e9);
    let i0 = crate::instr::raw();
    phase = i0;
    let mut m = crate::load_with_artifacts(cache_lease.path.to_str().expect("a path in UTF-8"), &set.dir.join("artifacts"));
    if let Some(slots) = early_sources.image_slots {
        m.root_kernels.sources.image_slots = Some(slots);
    }
    m.root_kernels.sources.workspace_start = Some(full_deps as u32);
    startup_phase("native environment", &mut phase);
    // The set's modules' renames, agreed across them once ([`visible_renames`]): every module of the build sees its set.
    let set_renames: FxHashMap<u32, Vec<(Name, Name)>> = set_data.renames(&mut m.st.names);
    let base_recursion = set_data.into_base_recursion();
    let set_renamed = visible_renames(&set_renames, |_| true);
    let set_renamed_stock = renamed_stock(&set_renames);
    let sidecar_root = if crate::elab::lean_meta::cache_base_dir().is_some() { &cache_lease.path } else { &snap };
    let mut modules = crate::modules::Modules::load_cached(sidecar_root, &mut m.st.names, &m.env);
    let kernel_prep = if bootstrap_lease_early.is_some()
        || deferred_dep_replay.is_some()
        || preselected_dep_lease.is_some()
        || preselected_ws_fallback_dep.is_some()
        || skip_startup_only_kernel_image
        || *image_coming
    {
        None
    } else if kernel_worker.is_ok() {
        // Also with dependencies still to build (`layout.dep_end`): what this build then does not save, an image of them all, the next one
        // makes of the projected image and them alone.
        let can_project = set.layers.is_some() && stripe.is_none() && !*exact_image;
        let replay_notice = run_main.is_some().then(|| out.join(REPLAY_NOTICE_FILE));
        let mut prep = if is_ws_set && can_project && run_main.is_none() {
            packed_kernel_image(&set, &layout, &[], cache_source, true, &mut m.root_kernels.sources, &mut artifacts, &mut bound_program_extra)
                .unwrap_or_else(|| start_prepare_dependencies(&mut artifacts, &modules, &set, &layout, &[], cache_source, false, &mut m.root_kernels.sources, &mut bound_program_extra, None))
        } else {
            start_prepare_dependencies(&mut artifacts, &modules, &set, &layout, &program_extra, cache_source, can_project, &mut m.root_kernels.sources, &mut bound_program_extra, replay_notice)
        };
        if let KernelImagePrep::Projected(_, replay, _) = &mut prep { projected_replay = std::mem::take(replay); }
        let start_early = expect_kernel_work && ((lanes.is_none() && prep.is_cached())
            || (preselected_ws_kernel.is_none()
                && (matches!(prep, KernelImagePrep::Projected(..))
                    || (!*startup_only && prep.is_cached()))));
        if start_early {
            let dep_img = prep.finish();
            let path = dep_img.lease.path.join("kernel.image");
            if let Ok(kernel) = kernel_worker.as_mut() {
                let hidden = m.root_kernels.sources.image_hidden(artifacts.unexposed_defs(), &dep_img.sections);
                kernel.load_bootstrap_image_async(&path, dep_img.sections.clone(), hidden)
                    .unwrap_or_else(|e| panic!("starting dependencies' kernel image load: {e}"));
            }
            bootstrap_lease_early = Some(dep_img);
            None
        } else {
            Some(prep)
        }
    } else {
        None
    };
    // Load/save the dependency parser export BEFORE interning per-build module names into `m.st.names` so
    // `Inputs::Plan` builds (`leap build`, `leap lean`) and `lake serve` share the exact same `NameDelta` and
    // `parser-plan-*.bin` cache entry for a given dependency set.
    let first_export_name = m.st.names.len();
    let bootstrap = parser_bootstrap.map(super::deps::DependencySet::load);
    let bootstrap_parser = bootstrap.as_ref().map(|set| set.dir.join(super::deps::BUILTIN_PARSER));
    let boot_key = bootstrap.as_ref().zip(bootstrap_parser.as_ref()).map(|(set, parser)| {
        super::cache::parser_plan(parser, &set.key())
    });
    let plan = match inputs {
        super::Inputs::Plan { .. } if boot_key.is_none() => {
            bincode::serialize(&("plan-v1", set.key())).expect("parser module plan")
        }
        _ => bincode::serialize(&(&layout.names, &layout.imports, layout.deps, set.key(), &boot_key))
            .expect("parser module plan"),
    };
    // The builtin state: stock's parser export's, with the project's modules a file build compares with; the
    // set's for a plan's.
    let parse = match inputs {
        super::Inputs::Stock { parse, .. } => parse.clone(),
        super::Inputs::Plan { .. } => set.dir.join(super::deps::BUILTIN_PARSER),
    };
    let parse = parse.as_path();
    let export_key = super::cache::parser_plan(parse, &plan);
    let plan_file = format!("parser-plan-{export_key}.bin");
    let plan_sidecars = crate::elab::lean_meta::TrustedCacheDirs::snapshot_sidecars(sidecar_root);
    let loaded_export = plan_sidecars
        .read_dirs
        .iter()
        .find_map(|dir| crate::parse::cache::load_export(&dir.join(&plan_file), &mut m.st.names));
    let mut pexport = loaded_export.unwrap_or_else(|| {
        let extended = if matches!(inputs, super::Inputs::Plan { .. })
            && bootstrap.is_none()
        {
            try_extend_parser_export(&cache_lease.path, cache_source, parse, &set, &set_renames, &mut m.st.names)
        } else {
            None
        };
        let export = extended.unwrap_or_else(|| {
            // The dependencies' parser entries are their artifacts'.
            let mut export = crate::parse::state::Export::load(parse.to_str().expect("parser export path"), &mut m.st.names);
            // Read the builtin state and resolve its initializer names in the same set as their declarations.
            if let Some((boot, parser)) = bootstrap.as_ref().zip(bootstrap_parser.as_ref()) {
                let builtin = crate::parse::state::Export::load(parser.to_str().expect("bootstrap parser path"), &mut m.st.names).take_builtin();
                export.set_builtin(boot.renaming(&mut m.st.names).apply(builtin));
            } else {
                let pairs: Vec<_> = set_renamed.iter().map(|(&a, &b)| (a, b)).collect();
                let builtin = export.take_builtin();
                export.set_builtin(super::equiv::RecordRenaming::new(&m.st.names, &pairs).apply(builtin));
            }
            for (name, module) in set.parser_modules(&mut m.st.names) {
                export.add(name, module);
            }
            export
        });
        assert_eq!(super::cache::parser_plan(parse, &plan), export_key, "parser export changed while preparing its import plan");
        match &plan_sidecars.write_dir {
            Some(dir) => crate::parse::cache::save_export(&dir.join(&plan_file), &m.st.names, first_export_name, export),
            None => export,
        }
    });
    drop(plan);
    // The parser export is the last reader of artifact headers and section directories.
    // Move `set.modules` directly into the meta layer's dependency images instead of cloning every
    // module's header, direct-import list, and section directory; keep the reader lease.
    let mut images: Vec<(String, crate::elab::lean_meta::DependencyImage)> =
        set.modules.into_iter().zip(set_is_module).map(|(m, is_module)| {
            let name = m.header.module.clone();
            (name, crate::elab::lean_meta::DependencyImage {
                path: m.path, hash: m.hash, header: m.header, directory: m.directory, cold_exts: m.cold_exts,
                is_module,
            })
        }).collect();
    for (m, is_mod) in &program_extra {
        images.push((
            m.header.module.clone(),
            crate::elab::lean_meta::DependencyImage {
                path: m.path.clone(),
                hash: m.hash,
                header: m.header.clone(),
                directory: m.directory.clone(),
                cold_exts: m.cold_exts.clone(),
                is_module: *is_mod,
            },
        ));
    }
    crate::elab::lean_meta::set_build_imports(&roots, startup_roots, &layout.names[full_deps..], images);
    crate::elab::lean_meta::set_program_roots(program_roots);
    crate::elab::lean_meta::set_direct_imports(direct_fallback.zip(reachable_names));
    if lanes.is_none() {
        set_digests.clear();
        set_digests.shrink_to_fit();
        crate::elab::return_freed_memory();
    }
    pexport.omit_empty_dependencies(&layout.names[..layout.deps]);
    // The dependency base is shared with the language server. Its name delta must end
    // before any workspace names are interned.
    let shared_base_ps = if matches!(inputs, super::Inputs::Plan { .. }) && bootstrap.is_none() && !toolchain {
        m.modules = Some(modules);
        let (meta, ps, restored) = base_parsers(m, sidecar_root, &export_key, &pexport, run_main.is_none())
            .expect("read startup parser aliases");
        m = meta;
        modules = m.modules.take().expect("the dependency modules");
        Some((ps, restored))
    } else { None };
    for k in layout.deps..layout.names.len() {
        // A module name as `Name.toString` writes it (`elab.«13407»`).
        let name = crate::meta::discr::parse_name(&mut m.st.names, &layout.names[k]);
        let imports: Vec<(u32, bool, bool, bool)> =
            layout.imports[k].iter().map(|(j, f)| (*j as u32, f.contains('p'), f.contains('a'), f.contains('m'))).collect();
        modules.add_module(name, &imports, layout.module[k]);
    }
    let plugin_modules = add_plugin_modules(&layout, &mut m.st.names, &mut modules);
    m.modules = Some(modules);
    m.info.cache_views(sidecar_root);
    let planned_modules: Vec<u32> = if program_extra.is_empty() {
        if let Some(pre) = precomputed_user_cache.as_ref() {
            order.iter().copied()
                .filter(|&k| pre.hits[k].as_ref().and_then(|o| o.as_ref()).is_none())
                .map(|k| k as u32)
                .collect()
        } else {
            order.iter().map(|&k| k as u32).collect()
        }
    } else {
        (layout.deps..full_deps)
            .chain(order.iter().copied())
            .map(|k| k as u32)
            .collect()
    };
    m.info.plan_views(m.modules.as_ref().expect("the build's modules"), planned_modules.iter().copied());
    m.modules.as_mut().expect("the build's modules").clear_closures();
    crate::elab::return_freed_memory();
    startup_phase("module visibility", &mut phase);
    let parser_prefixes = {
        let dependency_names: rustc_hash::FxHashSet<&str> = layout.names[..layout.deps].iter().map(String::as_str).collect();
        // Warm each distinct parser prefix once, in first-use order. Module names borrow from the
        // export while comparing paths, so only the distinct paths need owned names in the disk plan.
        let mut seen = rustc_hash::FxHashSet::default();
        let mut prefixes = Vec::new();
        let order_u32;
        let iter_targets: &[u32] = if shared_base_ps.is_some() && precomputed_user_cache.is_some() {
            &planned_modules
        } else {
            order_u32 = order.iter().map(|&k| k as u32).collect::<Vec<_>>();
            &order_u32
        };
        for &k_u32 in iter_targets {
            let k = k_u32 as usize;
            let Some(sources) = pexport.parser_sources_of(&layout.names[k], layout.module[k]) else { continue };
            let prefix: Vec<_> = sources.into_iter()
                .take_while(|name| dependency_names.contains(name)).collect();
            if !seen.contains(&prefix) {
                prefixes.push(prefix.iter().map(|&name| name.to_owned()).collect());
                seen.insert(prefix);
            }
        }
        prefixes
    };
    // Stock's parser entries of the project's modules are their stand-ins'.
    let reference = match inputs {
        super::Inputs::Stock { export, meta, .. } => {
            let mut parse = rustc_hash::FxHashMap::default();
            for k in layout.deps..layout.names.len() {
                if let Some(x) = pexport.remove(&layout.names[k]) {
                    parse.insert(layout.names[k].clone(), x);
                }
            }
            Some(Reference { export: export.clone(), meta: meta.clone(), parse, visibility: layout.project_visibility(export), header_references })
        }
        super::Inputs::Plan { .. } => None,
    };
    startup_phase("parser import plan", &mut phase);
    let mut e = crate::elab::Elab::new(m);
    // Attach the set's modules' recursion index (functional induction, equations) lazily.
    e.set_base_recursion(base_recursion);
    crate::elab::return_freed_memory();
    let parser_boot = bootstrap.map(|set| std::rc::Rc::new(load_parser_bootstrap(set, &mut e.m.st.names)));
    let first_parser_name = e.m.st.names.len();
    let runtime = if shared_base_ps.is_some() {
        crate::elab::lean_meta::preload::<crate::meta::Meta>();
        Vec::new()
    } else {
        crate::elab::lean_meta::cache_inputs::<crate::meta::Meta>()
    };
    startup_phase("Lean runtime load", &mut phase);
    // The import plan's readers are the modules a process builds: a sequential build's, in order; a lane's process
    // builds one module, and plans it before it does (below).
    if lanes.is_none() { crate::elab::lean_meta::plan_imports(&e, planned_modules.iter().copied()); }
    let (parser_cache, restored, ps) = if let Some((ps, restored)) = shared_base_ps {
        drop(runtime);
        (None, restored, ps)
    } else {
        let plan = bincode::serialize(&(&parser_prefixes, &boot_key)).expect("parser import plan");
        let parser_key = super::cache::parsers(export_key.as_bytes(), &plan, &runtime);
        drop(plan);
        drop(runtime);
        let parser_cache = snap.join(format!("parsers-{parser_key}.bin"));
        let cached = (!toolchain).then(|| crate::parse::cache::load(&parser_cache, &mut e.m.st)).flatten();
        let restored = cached.is_some();
        let ps = cached.unwrap_or_else(|| {
            let st = &mut e.m.st;
            if toolchain { return crate::parse::parsers::Parsers::empty(&mut st.names); }
            let boot = parser_boot.as_deref().map(|(ex, env)| (ex, env));
            let mut tables = crate::parse::parsers::PlainStore { st, env: &e.m.env, ns: &crate::parse::parsers::TopScope };
            let mut src = crate::parse::parsers::Src::new(&mut tables, boot);
            let mut ps = crate::parse::parsers::Parsers::new(&mut src, &pexport);
            ps.dependencies(&pexport);
            ps
        });
        (Some(parser_cache), restored, ps)
    };
    startup_phase("parser tables", &mut phase);
    let stock_records = match &cache {
        Some(_) if !recorded_builds.is_empty() => super::dependency_cache::stock_records(&crate::elab::lean_meta::cache_dir(), archives.values()),
        _ => Default::default(),
    };
    let stock_request = super::stock_records::request();
    let mut cx = Cx { e, ps: Lent::new(ps), parser_boot, export: pexport, source_read: None, given_headers, unloaded: None, supervised: recovery.active(), reference, set_renamed, set_renamed_stock, renamed: FxHashMap::default(), stock_ir_heads: FxHashMap::default(), stock_helpers: FxHashMap::default(), stock_oleans: FxHashMap::default(), stock_records, stock_recorded: FxHashMap::default(), search_path, stock_auxiliaries: FxHashMap::default(),
        out: out.to_path_buf(), replay_notice: run_main.is_some().then(|| out.join(REPLAY_NOTICE_FILE)), recovery_image: RecoveryImage::new(&set.dir, cache_source, &artifacts), artifacts, plugin_modules };
    // From here on the parser reads the elaborator, whose meta layer runs the parsers written in Lean.
    let defer_dep_parsers = lanes.is_some() && parser_cache.is_none() && !toolchain;
    if !toolchain {
        let boot = cx.parser_boot.as_deref().map(|(ex, env)| (ex, env));
        let aliases = crate::elab::lean_meta::parser::registered_aliases(&mut cx.e).expect("read startup parser aliases");
        cx.ps.import_aliases(aliases);
        let mut src = crate::parse::parsers::Src::new(&mut cx.e, boot);
        if restored { crate::parse::cache::bind(&mut cx.ps, &mut src); }
        cx.ps.warm(&mut src, &cx.export, &parser_prefixes);
        // For stock builds with a parser cache, compile all dependency parser entries before saving the cache;
        // for plan builds, defer until after `publish_cached` so single-module edits skip unused dependency parsers.
        if lanes.is_some() && !defer_dep_parsers { cx.ps.compile_modules(&mut src, &cx.export); }
    }
    if let Some(parser_cache) = parser_cache && !toolchain && !restored {
        let saved = crate::parse::cache::save(&parser_cache, &cx.e.m.st, first_parser_name, *cx.ps.take());
        cx.ps = Lent::new(saved);
    }
    drop(parser_prefixes);
    startup_phase("parser binding", &mut phase);
    let load = delta(crate::instr::raw(), i0);
    eprintln!("dependencies loaded: {} constants, {:.2} G instructions", cx.e.m.env.len(), load as f64 / 1e9);
    // Held to the end of the build, as the dependency snapshot's lease is.
    let has_early_bootstrap = bootstrap_lease_early.is_some();
    let mut bootstrap_lease = bootstrap_lease_early
        .or(preselected_dep_lease)
        .or_else(|| kernel_prep.map(|prep| prep.finish()));
    let mut _fallback_dep_lease: Option<DependencyImage> = None;
    let mut _ws_kernel_lease: Option<std::fs::File> = None;
    let mut _live_ws_base_lease: Option<std::fs::File> = None;
    startup_phase("dependencies' kernel image", &mut phase);
    // Join any background startup prefetch before `Zygote::new` or module elaboration so no reader thread
    // can ever be alive across `restage_simp`, `restage_inst`, `fork_lanes`, or `--run-main` forks.
    started_list.finish();
    // A lanes build's startup ends when the zygote has warmed what the lanes share, just before it forks them.
    // For release packaging include the lazy reads during helper elaboration.
    if lanes.is_none() && !capture && !*startup_only {
        super::startup_files::record(inputs, &mut started_list);
    }
    cx.unloaded = match kernel_worker {
        Ok(kernel) => { cx.e.m.kernel = Some(kernel); None }
        Err(reason) => Some(reason),
    };
    let mut deferred_dep_write: Option<DetachedDepKernelWrite> = None;
    let defer_kernel_init = lanes.is_some()
        && program_extra.is_empty()
        && cx.e.m.kernel.is_some()
        && deferred_dep_replay.is_none()
        && (projected_replay.is_empty() || *startup_only)
        && !(is_ws_set && has_early_bootstrap);
    if !defer_kernel_init && !skip_startup_only_kernel_image && !*image_coming {
        if let Some(replay) = deferred_dep_replay.take() {
            if cx.e.m.kernel.is_some() {
                let live_dep_suffix = !is_ws_set && replay.suffix_imported.len() >= super::checkpoint::MIN_WS_KERNEL_IMAGE_MODULES;
                deferred_dep_write = finish_live_ws_bootstrap(
                    &mut cx,
                    replay,
                    &mut bootstrap_lease,
                    &mut _live_ws_base_lease,
                    !*startup_only,
                );
                if live_dep_suffix && !*startup_only {
                    let _ = std::fs::write(out.join("live-replayed-dep"), b"");
                }
            }
        } else if cx.e.m.kernel.is_some() {
            bootstrap_lease = install_dependencies(&mut cx, bootstrap_lease.take().expect("the dependencies' kernel image"));
            if cx.e.m.root_kernels.sources.image_slots.is_some() {
                replay_projected_modules(&mut cx, projected_replay);
                for (k, hash) in bound_program_extra.drain(..) {
                    cx.artifacts.set_kernel(k, hash);
                    cx.e.m.ws_kernel_preinstalled.insert(k as u32);
                }
            } else {
                bound_program_extra.clear();
            }
        }
        if let Some(kernel) = &mut cx.e.m.kernel {
            // The kernel knows the build's own modules by their index here, which their sections name.
            // Program modules bound to slots already present in the projected image keep those registrations.
            let mods: Vec<(u32, String)> = (layout.deps..layout.names.len())
                .filter(|k| !cx.e.m.ws_kernel_preinstalled.contains(&(*k as u32)))
                .map(|k| (cx.e.m.root_kernels.sources.image_index(k as u32), layout.names[k].clone()))
                .collect();
            if !mods.is_empty() {
                kernel.register_modules(&mods).expect("register the build's modules");
                cx.e.m.root_kernels.sources.registered.extend(mods);
            }
        }
    }
    // Restore any split-off program suffix modules over the cached base snapshot.
    for (idx, (dep_mod, _)) in program_extra.iter().enumerate() {
        let k = layout.deps + idx;
        super::checkpoint::restore_artifact_from(
            &mut cx,
            &program_extra_store,
            k,
            &dep_mod.header.module,
            &dep_mod.hash,
            true,
            false,
        )
        .unwrap_or_else(|| panic!("{}: failed to restore program module from dependency set", dep_mod.header.module));
        held.present[k] = true;
        cx.e.reset();
    }
    let top_out = out;
    let lane_out;
    let mut learned_prefix = None;
    let mut in_process_single = false;
    let mut single_failed = false;
    let mut deferred_restage: Option<super::checkpoint::DetachedKernelRestage> = None;
    let out: &Path = if let Some(lanes) = lanes.as_deref() {
        assert!(memory.is_none(), "the lanes' parent forks before starting a sampler");
        let dep_toolchain_len = set.layers.map_or(layout.deps, |l| l.toolchain);
        // The next build replays a few new dependencies over the image of the others ([`packed_kernel_image_plan`]),
        // or live-replays a small dependency suffix in memory. Not that of a project of many modules:
        // this build also makes an image of these, which is only of builds over the dependencies' own.
        let next_projects = should_skip_dep_kernel_save(
            layout.names.len() - layout.dep_end,
            layout.deps - dep_toolchain_len,
            layout.dep_end - layout.deps,
        );
        let can_save_dep_kernel = matches!(inputs, super::Inputs::Plan { .. })
            && !next_projects
            && !toolchain
            && !is_ws_set
            && parser_bootstrap.is_none()
            && cx.e.m.root_kernels.sources.image_slots.is_none();
        let dep_kernel_cache = (can_save_dep_kernel
            && layout.dep_end > layout.deps
            && cx.e.m.kernel.is_some()
            && (layout.deps..layout.dep_end).all(|k| selected[k]))
            .then(|| super::checkpoint::DepKernelCache {
                base_hashes: set_hashes[..layout.deps].to_vec(),
                toolchain_len: dep_toolchain_len,
                cache_source: cache_source.to_path_buf(),
                dep_end: layout.dep_end,
            });
        let cached = cache.as_ref().map(|cache| super::checkpoint::CacheInputs { cache, base, set_hashes: &set_hashes, set_stand_ins: &set_stand_ins, set_toolchain, set_digests: &set_digests, settings: &settings, native_keys: &native_keys, leap_only, preferred_stand_ins: &preferred_stand_ins, archives: &archives });
        let ws_kernel_source = (defer_kernel_init
            && matches!(inputs, super::Inputs::Plan { .. })
            && !toolchain
            && parser_bootstrap.is_none()
            && cached.is_some()
            && cx.e.m.root_kernels.sources.image_slots.is_none())
            .then_some(cache_source);
        let can_arm_ws_capture = !defer_kernel_init
            && is_ws_set
            && matches!(inputs, super::Inputs::Plan { .. })
            && !toolchain
            && parser_bootstrap.is_none()
            && cached.is_some()
            && cx.e.m.kernel.is_some()
            && cx.e.m.root_kernels.sources.image_slots.is_none();
        let mut zygote = super::checkpoint::Zygote::new(&mut cx, &layout, &selected, lanes, &mut held, cached, dep_kernel_cache, defer_kernel_init, precomputed_user_cache);
        zygote.set_pending_dep_write(deferred_dep_write.take());
        zygote.publish_cached();
        // Re-evaluate dependency image capture with the cached dependency hits `publish_cached`
        // just resolved (e.g. an incremental edit over `toolchain` where most deps hit `UserCache`).
        let cached_dep_hits = zygote.published_dep_count(layout.dep_end);
        let can_save_dep_kernel = can_save_dep_kernel
            && !should_skip_dep_kernel_save(
                layout.names.len() - layout.dep_end,
                (layout.deps - dep_toolchain_len) + cached_dep_hits,
                (layout.dep_end - layout.deps).saturating_sub(cached_dep_hits),
            );
        if !can_save_dep_kernel {
            zygote.disable_dep_kernel_cache();
        }
        // A startup-only run prepares the dependency image on disk and warms the parser and
        // runtime. Only a working lane, a pending repack or a working-set capture needs to
        // install that image in the live checker. Keep dependency image publication intact.
        let need_image = capture || (!*startup_only && ((can_save_dep_kernel && layout.dep_end > layout.deps) || !zygote.done()));
        if defer_kernel_init && need_image {
            let fallback_dep = preselected_ws_fallback_dep.take().unwrap_or_else(|| {
                super::checkpoint::WsFallbackDep::Ready(bootstrap_lease.take().expect("the dependencies' kernel image"))
            });
            _ws_kernel_lease = zygote.init_kernel_image(
                fallback_dep,
                ws_kernel_source,
                preselected_ws_kernel,
            );
        } else if can_arm_ws_capture {
            zygote.arm_ws_kernel_capture(cache_source);
        }
        if zygote.remaining_unpublished() > 1 {
            if zygote.is_remaining_chain() {
                zygote.finish_before_fork();
            } else if zygote.should_defer_multi_lane_warm() {
                zygote.arm_deferred_multi_lane_warm(defer_dep_parsers);
                zygote.finish_before_fork();
            } else {
                if defer_dep_parsers {
                    zygote.compile_dependency_parsers();
                }
                zygote.warm_for_multi_lane(&settings);
                zygote.build_image_caches();
            }
        }
        crate::elab::return_freed_memory();
        super::startup_files::record(inputs, &mut started_list);
        let shared = (difference(crate::instr::count_with_workers(), startup), difference(crate::instr::cycles_with_workers(), startup_cycles));
        if *startup_only {
            drop(zygote);
            drop(cx.e.m.kernel.take());
            if *image_coming { prepare_coming_image(&mut cx, &set.dir, &layout, cache_source); }
            cx.forget();
            return Some(0);
        }
        let single_k = if matches!(inputs, super::Inputs::Plan { .. })
            && !toolchain
            && parser_bootstrap.is_none()
            && zygote.remaining_unpublished() == 1
        {
            zygote.prepare_single_in_process()
        } else {
            None
        };
        if let Some(only_k) = single_k {
            if only_k >= layout.dep_end && can_save_dep_kernel {
                zygote.save_dependency_kernel_image(&set_hashes, dep_toolchain_len, cache_source, layout.dep_end);
            }
            deferred_restage = zygote.detach_kernel_restage(true);
            deferred_dep_write = zygote.take_pending_dep_write();
            _fallback_dep_lease = zygote.take_fallback_dep_lease();
            drop(zygote);
            let only_name = layout.names[only_k].clone();
            settings.retain(|k, _| k == &only_name);
            settings.shrink_to_fit();
            native_keys.retain(|k, _| k == &only_name);
            native_keys.shrink_to_fit();
            crate::elab::lean_meta::trim_dependency_images_after_load();
            crate::elab::lean_meta::set_single_module_mode(&mut cx.e);
            cx.e.m.kernel_replayed.clear();
            cx.e.m.kernel_replayed.shrink_to_fit();
            crate::elab::return_freed_memory();
            in_process_single = true;
            if crate::instr::enabled() {
                let unit = serde_json::json!({"unit": "startup", "module": null, "stage": "startup", "instructions": shared.0,
                    "cycles": shared.1, "after": [], "resource": null});
                output::write(lanes.root.join("startup.jsonl"), output::trace_line(unit));
            }
            cx.ps.layer_for_lane();
            startup = crate::instr::count_with_workers();
            startup_cycles = crate::instr::cycles_with_workers();
            lane_out = lanes.root.join("0");
            output::create_dir_all(&lane_out);
            cx.out = lane_out.clone();
            let s = super::checkpoint::Stripe::lane(lanes.checkpoints.clone(), 0, lanes.count);
            lane = Some(s.forked_batch(&layout, &[only_k], &held.present));
            stripe = Some(s);
            &lane_out
        } else {
        let track_mem = std::env::var_os("LEAP_PROFILE_BUILD").is_some() || !matches!(inputs, super::Inputs::Plan { .. });
        let index = match recovery::fork_lanes(lanes, out, shared, track_mem, &mut zygote) {
            recovery::Fork::Parent(code) => {
                // The lanes handed the zygote what they prepared and resolved: it keeps them for later runs.
                // Prefix sets share one learned table keyed by their underlying external dependency set so
                // non-leaf workspace edits do not accumulate per-prefix `learned/*.bin` files.
                let learned_key = is_ws_set.then(|| super::deps::WsSetMeta::read(&set.dir)).flatten()
                    .map(|meta| meta.base_key)
                    .unwrap_or_else(|| super::deps::DependencySet::key_of(&set_hashes));
                zygote.save_persisted_learned(&crate::artifact::hex(&learned_key));
                if code == 0 && can_save_dep_kernel {
                    zygote.save_dependency_kernel_image(&set_hashes, dep_toolchain_len, cache_source, layout.dep_end);
                }
                deferred_dep_write = if code == 0 {
                    zygote.finish_pending_dep_write()
                } else {
                    zygote.take_pending_dep_write()
                };
                if code == 0 && deferred_dep_write.is_none() {
                    zygote.prepare_final_capture();
                }
                let restage = zygote.detach_kernel_restage(deferred_dep_write.is_none());
                crate::elab::lean_meta::finish_run::<crate::meta::Meta>();
                _fallback_dep_lease = zygote.take_fallback_dep_lease();
                drop(zygote);
                let unsettled = restage.and_then(|write| write.finish_workspace(&mut cx.e.m.kernel, &cx.artifacts, top_out));
                drop(cx.e.m.kernel.take());
                drop(unsettled);
                drop(deferred_dep_write.take());
                cx.forget();
                return Some(code);
            }
            recovery::Fork::Lane(index) => index,
        };
        // The parent owns any background workspace-prefix image restage; never await or unlink its staging dir in a lane.
        std::mem::forget(deferred_dep_write.take());
        // Before anything maps an image of the lane's own.
        crate::elab::lean_meta::note_inherited_images();
        let learn = zygote.remaining_unpublished() > 1;
        zygote.forget_in_lane();
        // The lane: its own counters, persisted terms, recovery state, sampler and kernel worker, and its plan.
        crate::instr::after_fork();
        crate::elab::lean_meta::restart_profile_in_lane::<crate::meta::Meta>();
        // Small objects from chunks of the lane's own: a lane that filled the inherited chunks' free cells would copy them.
        lean_rt::obj::after_fork();
        // Isolate post-fork mimalloc allocations in a fresh heap so lanes do not CoW-dirty inherited zygote slabs.
        crate::elab::allocator_after_fork();
        cx.e.m.info.layer_for_lane();
        cx.e.m.xcache.freeze_for_lane();
        cx.e.m.env.layer_for_lane();
        if let Some(m) = cx.e.m.modules.as_mut() { m.layer_for_lane(); }
        cx.ps.layer_for_lane();
        crate::elab::lean_meta::layer_for_lane(&mut cx.e);
        if learn {
            learned_prefix = Some(cx.e.m.env.mapped_len());
            crate::elab::lean_meta::begin_learning();
        }
        startup = crate::instr::count_with_workers();
        startup_cycles = crate::instr::cycles_with_workers();
        lane_out = lanes.root.join(index.to_string());
        cx.out = lane_out.clone();
        recovery = Recovery::start();
        cx.supervised = recovery.active();
        let track_lane_mem = std::env::var_os("LEAP_PROFILE_BUILD").is_some() || !matches!(inputs, super::Inputs::Plan { .. });
        memory = track_lane_mem.then(|| super::memory::Tracker::start_after_fork(&lane_out));
        // The zygote's kernel worker stays the zygote's: close its inherited pipe/control fds in this lane
        // and adopt the pre-connected session socketpair the zygote opened on that worker.
        if let Some(zygote_kernel) = cx.e.m.kernel.take() {
            let worker_pid = zygote_kernel.worker_pid().expect("the zygote kernel's PID");
            let cancel = zygote_kernel.cancel_pipe();
            zygote_kernel.close_inherited_in_fork();
            let kernel_start = crate::instr::count_with_workers();
            let stream = super::recovery::take_lane_kernel_stream().expect("the lane's kernel stream");
            match crate::kernel::worker::BuildKernel::from_stream(stream, worker_pid, cancel) {
                Ok(mut kernel) => {
                    let extra = std::mem::take(&mut cx.e.m.kernel_lane_extra);
                    for (native, at, from_cache) in extra {
                        let mapped = cx.e.m.root_kernels.sources.image_module(native);
                        let res = if from_cache {
                            kernel.import_cached_section_async(mapped, at)
                        } else {
                            kernel.import_section_async(mapped, at)
                        };
                        res.unwrap_or_else(|reason| {
                            panic!("{}: replaying pending kernel import: {reason}", crate::kernel::worker::LOST_IDLE);
                        });
                    }
                    kernel.flush_imports().unwrap_or_else(|reason| {
                        panic!("{}: replaying pending kernel import: {reason}", crate::kernel::worker::LOST_IDLE);
                    });
                    cx.e.m.kernel = Some(kernel);
                }
                Err(reason) => panic!("{}: {reason}", crate::kernel::worker::LOST_IDLE),
            }
            kernel_setup = delta(crate::instr::count_with_workers(), kernel_start);
        }
        stripe = Stripe::from_env();
        let modules: Vec<usize> = match std::env::var("LEAP_BUILD_MODULES") {
            Ok(list) if !list.is_empty() => list.split(',').map(|s| s.parse().expect("a module index")).collect(),
            _ => vec![std::env::var("LEAP_BUILD_MODULE").expect("the lane's module").parse().expect("a module index")],
        };
        lane = Some(stripe.as_ref().expect("a lane's stripe").forked_batch(&layout, &modules, &held.present));
        &lane_out
        }
    } else if *startup_only {
        drop(cx.e.m.kernel.take());
        if *image_coming { prepare_coming_image(&mut cx, &set.dir, &layout, cache_source); }
        cx.forget();
        return Some(0);
    } else {
        if order.len() == 1
            && matches!(inputs, super::Inputs::Plan { .. })
            && !toolchain
            && parser_bootstrap.is_none()
        {
            let only_name = layout.names[order[0]].clone();
            settings.retain(|k, _| k == &only_name);
            settings.shrink_to_fit();
            native_keys.retain(|k, _| k == &only_name);
            native_keys.shrink_to_fit();
            crate::elab::lean_meta::trim_dependency_images_after_load();
            crate::elab::lean_meta::set_single_module_mode(&mut cx.e);
            cx.e.m.kernel_replayed.clear();
            cx.e.m.kernel_replayed.shrink_to_fit();
            crate::elab::return_freed_memory();
        }
        out
    };
    // Each line one write, so a build that aborts leaves whole lines.
    let mut status = std::fs::File::options().create(true).write(true).append(stripe.is_some()).truncate(stripe.is_none())
        .open(out.join("status.jsonl")).required("open", || out.join("status.jsonl"));
    let mut trace = Trace::start(out, stripe.is_some(), difference(crate::instr::count_with_workers(), startup),
        difference(crate::instr::cycles_with_workers(), startup_cycles));
    // Stand-ins count among the project's own modules: the dependency board counts the set's. A module installed from
    // its artifact, by the zygote or here, is a unit of the build's trace: its importers' units wait for it.
    let mut installed = if recovery::in_lane() { Vec::new() } else { held.present.clone() };
    let profiling = std::env::var_os("LEAP_PROFILE_BUILD").is_some();
    let mut sequential = if stripe.is_some() && lane.is_some() { Vec::new() } else { order.clone() }.into_iter();
    // The module this process built last: a lane's process leaves what it learned under its name.
    let mut built_module: Option<String> = None;
    let lane_batch_len = if recovery::in_lane() {
        std::env::var("LEAP_BUILD_MODULES").ok().map_or(1, |s| s.split(',').filter(|x| !x.is_empty()).count().max(1))
    } else {
        1
    };
    let mut lane_batch_done = 0usize;
    // Why the stock `.olean` file of the lane's module can't be converted: another process builds it from source.
    let mut not_converted: Option<String> = None;
    let mut dynlibs_loaded = false;
    while let Some(k) = match (&stripe, &mut lane) { (Some(stripe), Some(lane)) => lane.next(stripe), _ => sequential.next() } {
        let batch_has_more = lane_batch_len > 1 && lane_batch_done + 1 < lane_batch_len;
        let m = &layout.names[k];
        let project_imports = || layout.dependencies(k).filter(|&j| j >= layout.deps);
        let blocker = project_imports().find(|&j| !held.present[j]);
        let upstream = layout.dependencies(k).any(|j| held.on_stand_ins[j]);
        let failure = recovery.failure(m);
        // A module of another lane's: its checkpoint, waited for. A lane the zygote forked waits for none: the zygote forks
        // it only once the imports of its module are published, so a missing one would never come.
        let theirs = lane.as_ref().is_some_and(|lane| !lane.owned[k]);
        if needs_dedicated_kernel(failure, blocker.is_some(), theirs, cx.e.m.kernel.is_some()) {
            // The module's request was running when the kernel process ended: it builds with a kernel process of its
            // own, so that if it ends that one too, no other module's kernel ends with it. Record the active module
            // before reconstruction so a persistent bootstrap/load EOF charges `m` instead of replaying without
            // `active.json`.
            recovery.enter(m, Phase::Build);
            let own = cx.e.m.kernel_from_sources().unwrap_or_else(|e| panic!("{m}: a kernel process of its own: {e}"));
            cx.e.m.kernel = Some(own);
            recovery.leave();
        }
        let cached = stripe.as_ref().and_then(|stripe| stripe.load(k, theirs && !recovery::in_lane()));
        if theirs && cached.is_none() {
            panic!("{m}: no checkpoint of it, which the module this lane builds imports");
        }
        if let Some(row) = &cached {
            // A built module, or a stand-in, from its artifact.
            if cx.unloaded.is_none() && failure.is_none_or(|f| f.restore.is_none()) {
                recovery.enter(m, Phase::Restore);
                let start = (crate::instr::count_with_workers(), crate::instr::cycles_with_workers());
                let restored = stripe.as_ref().unwrap().install(&mut cx, &layout, k, row, &mut held) == super::checkpoint::Install::Installed;
                if let Some(slot) = installed.get_mut(k) { *slot = restored; }
                recovery.leave();
                if restored {
                    trace.restore(m, delta(crate::instr::count_with_workers(), start.0), delta(crate::instr::cycles_with_workers(), start.1));
                    continue;
                }
            }
            if row["status"] != "built" && row["standIn"] != true {
                if let Some(reference) = &mut cx.reference { reference.drop_module(m, layout.stock[k]); }
                continue;
            }
        }
        if profiling { profile_module(m, true); }
        if stripe.is_some() && built_module.is_none() && !recovery::in_lane() {
            crate::elab::lean_meta::plan_imports(&cx.e, [k as u32]);
        }
        built_module = Some(m.clone());
        let wall_start = std::time::Instant::now();
        let memory_before = memory.as_ref().map(|tr| tr.begin_module(m));
        let meta_start = meta_instructions();
        let module_start = crate::instr::count_with_workers();
        let parts_start = InstructionParts::now();
        let kernel_start = crate::instr::background();
        let cpu_start = (main_cpu_times(), crate::instr::background_cpu_times());
        let cycles_start = [crate::instr::cycles_with_threads() + crate::instr::tools_cycles(), crate::instr::background_cycles()];
        let mut stages = Stages::default();
        let mut start = cx.e.m.env.len();
        // Whether the module came from the user's cache, and whether from stock's `.olean` of it.
        let mut from_cache = false;
        let mut from_olean_module = false;
        // What the imports are to a root that waits.
        let mut interface = None;
        let prior_fault = failure.and_then(|f| f.build.as_ref().or(f.stand_in.as_ref()));
        let cached_stand_in = cached.as_ref().filter(|r| r["standIn"] == true);
        let s = if let Some(j) = blocker {
            Status::Blocked { by: layout.names[j].clone() }
        } else if let Some(import) = layout.missing.get(&k) {
            // Lean's error, where it reports one of a header.
            let source = std::fs::read(&layout.files[k]).map(|b| crlf_to_lf(decode_lossy_utf8(&b)).to_string()).unwrap_or_default();
            let (line, column) = super::plan::line_col(&source, crate::parse::module::raw_header_start_pos(&source));
            let message = super::lsp_env::format_import_not_found(import, &cx.search_path, &[]);
            publish_messages(&cx.out, top_out, m, &format!("{line}:{column}: error: {message}\n"));
            Status::Failed { stage: "imports", command: None, line: Some(line), kind: None, reason: format!("it imports {import}, which no package has") }
        } else if let Some(reason) = &cx.unloaded {
            // A direct worker without a kernel cannot install even a cache hit.
            Status::Failed { stage: "check", command: None, line: None, kind: None, reason: reason.clone() }
        } else if let Some(cause) = prior_fault {
            let reason = if failure.is_some_and(|f| f.build.is_some()) {
                cause.reason()
            } else {
                format!("installing stock stand-in: {}", cause.reason())
            };
            Status::Failed { stage: cause.stage(), command: None, line: None, kind: None, reason }
        } else if let Some(row) = cached_stand_in {
            Status::Failed { stage: "stand-in", command: None, line: None, kind: None,
                reason: row["reason"].as_str().unwrap_or("using checked stock stand-in").into() }
        } else if toolchain {
            Status::Failed { stage: "stand-in", command: None, line: None, kind: None, reason: "a module of the toolchain: stock's".into() }
        } else if layout.sourceless[k] {
            Status::Failed { stage: "stand-in", command: None, line: None, kind: None, reason: "a probe's import without source: stock's".into() }
        } else {
            let settings = settings.remove(m);
            let is_only_target = is_checked_target(&layout.files[k], m);
            let display_name = file_name.filter(|_| is_only_target);
            let json_file = json_messages.filter(|_| is_only_target);
            let target_emit_c = emit_c_path.filter(|_| is_only_target);
            let target_emit_ilean = emit_ilean_path.filter(|_| is_only_target);
            let mod_cache = if display_name.is_some() || target_emit_c.is_some() || target_emit_ilean.is_some() { None } else { cache.as_ref() };
            // The module's module key and key in the user's cache, and the cache's artifact of it.
            let (source, module_key) = mod_cache.map(|_| {
                let bytes = std::fs::read(&layout.files[k]).unwrap_or_default();
                (*blake3::hash(&bytes).as_bytes(), super::user_cache::UserCache::module_key_with_natives(&base, m, &bytes,
                    settings.as_deref().map_or("", |raw| raw.get()), native_keys.get(m).map(|n| n.key.as_str())))
            }).unzip();
            // When any direct import is restored on a kernel-equivalent baseline substitute (`V_0` for `V_1`), `key`
            // names the baseline closure rather than the present imports, so entries marked `no_interface` (dynamic
            // `Lean.importModules`) must not reuse an exact-key hit over that baseline.
            let on_baseline = cx.artifacts.on_baseline_override(k);
            let key = module_key.as_ref().and_then(|module| cache_key(&layout, module, &set_hashes, k, |j| cx.artifacts.artifact(j)));
            let iface_key = module_key.as_ref().and_then(|module| cx.artifacts.interface_cache_key(k, module, layout.module[k]));
            let module_check_only = check_only
                && !on_baseline
                && cx.reference.is_none()
                && only.iter().any(|t| t == m)
                && !(full_deps..layout.names.len()).any(|j| j != k && layout.dependencies(j).any(|d| d == k));
            let check_only_hit = if module_check_only
                && let (Some(cache), Some(key)) = (mod_cache, &key)
            {
                let inputs = native_keys.get(m).and_then(|n| n.inputs.as_deref());
                let reject_stand_in = native_keys.get(m).is_some_and(|n| n.is_unverified()) && layout.oleans[k].is_none();
                let pref = (!reject_stand_in).then(|| preferred_stand_ins.get(m)).flatten();
                lookup_check_only_hit(
                    cache,
                    key,
                    &layout.files[k],
                    &workspace,
                    leap_only,
                    inputs,
                    reject_stand_in,
                    pref,
                    display_name.is_some(),
                    json_file.is_some(),
                )
            } else {
                None
            };
            let hit = if check_only_hit.is_some() {
                None
            } else {
                mod_cache.and_then(|cache| {
                    let reject_stand_in = native_keys.get(m).is_some_and(|k| k.is_unverified())
                        && layout.oleans[k].is_none();
                    let pref = (!reject_stand_in)
                        .then(|| preferred_stand_ins.get(m))
                        .flatten();
                    let inputs = native_keys.get(m).and_then(|n| n.inputs.as_deref());
                    let try_key = |lookup_key: &crate::artifact::Hash| -> Option<super::user_cache::Entry> {
                        let entry = cache.lookup_in_prefer(lookup_key, &layout.files[k], &workspace, leap_only, pref, inputs, archives.get(m))?;
                        // Under `--json`, a cached entry with no messages has empty JSON output and hits the cache;
                        // one with messages needs elaboration so `SerialMessage` metadata (`kind`, `caption`,
                        // `keepFullRange`) is exact.
                        if json_file.is_some() && !entry.messages.is_empty() {
                            return None;
                        }
                        // Under `--olean-only`, never serve a cached stock `.olean` stand-in for a module with unverified
                        // native libraries once stock Lake no longer considers that `.olean` up to date (e.g. after a C edit).
                        if reject_stand_in && super::user_cache::stand_in(cache, &entry) {
                            return None;
                        }
                        Some(entry)
                    };
                    if let Some(exact) = key.as_ref().and_then(try_key).filter(|e| !(on_baseline && e.no_interface)) {
                        cache.fetch(&exact.artifact, &cx.artifacts.dir);
                        Some((exact, false))
                    } else if let Some(iface_hit) = iface_key.as_ref().and_then(try_key) {
                        cache.fetch(&iface_hit.artifact, &cx.artifacts.dir);
                        Some((iface_hit, true))
                    } else {
                        None
                    }
                })
            };
            let restored = if check_only_hit.is_some() {
                None
            } else {
                hit.and_then(|(entry, from_iface)| {
                    recovery.enter(m, Phase::Restore);
                    let res = super::checkpoint::restore_artifact_from_cache_with_repack(
                        &mut cx,
                        mod_cache.expect("user cache").store(),
                        k,
                        m,
                        &entry.artifact,
                        from_iface,
                    );
                    recovery.leave();
                    let (_, repacked) = res?;
                    if let (Some(new_hash), Some(cache), Some(module), Some(exact), Some(ik)) =
                        (repacked, mod_cache, &module_key, &key, &iface_key)
                    {
                        cache.record_repacked(module, exact, ik, &entry.artifact, &new_hash, &layout.files[k], &workspace, &cx.artifacts.dir, leap_only);
                    }
                    Some(entry)
                })
            };
            if let Some(messages) = check_only_hit {
                publish_messages(&cx.out, top_out, m, &messages);
                from_cache = true;
                Status::Built { compared: None }
            } else if let Some(entry) = restored {
                // A conversion of stock's `.olean` the cache kept: from stock's `.olean`, as converted now.
                from_olean_module = cache.as_ref().is_some_and(|cache| super::user_cache::stand_in(cache, &entry));
                publish_messages(&cx.out, top_out, m, &entry.messages);
                from_cache = true;
                Status::Built { compared: None }
            } else {
                let mut olean_error: Option<OleanError> = None;
                let mut over_records = false;
                let dynlib_target = is_dynlib_file(&layout.files[k]);
                let stood = if !dynlib_target && let Some(olean) = layout.oleans[k].clone() {
                    if let Some(cause) = failure.and_then(|f| f.olean.as_ref()) {
                        // A conversion that faulted on an earlier attempt (discarded via clean-process recovery)
                        // leaves this fresh process cleanly ready to build the module from source (or fail in
                        // `--olean-only` mode).
                        let reason = match cause {
                            recovery::Cause::NotConverted(reason) => reason.clone(),
                            cause => format!("{}: {}", cause.stage(), cause.reason()),
                        };
                        eprintln!("{m}: its stock .olean is not used: {reason}");
                        olean_error = Some(OleanError::retryable(reason));
                        None
                    } else {
                        // Stock's build of the module, which Lake's build takes as up to date, rather than ours: converted once,
                        // into an artifact the user's cache keeps under the module's key.
                        recovery.enter(m, Phase::Olean);
                        let imports = layout.imports[k].iter().map(|(j, flags)| crate::parse::state::Import {
                            module: layout.names[*j].clone(), exported: flags.contains('p'), all: flags.contains('a') }).collect();
                        // The modules of its import closure leap built itself, but the toolchain's ([`mixing`]).
                        let mut unfounded = None;
                        let leap_built: Vec<LeapBuilt> = {
                            let mut seen = vec![false; layout.names.len()];
                            let mut todo: Vec<usize> = layout.imports[k].iter().map(|&(j, _)| j).collect();
                            let mut out = Vec::new();
                            while let Some(j) = todo.pop() {
                                if std::mem::replace(&mut seen[j], true) { continue; }
                                todo.extend(layout.imports[j].iter().map(|&(i, _)| i));
                                let n = &layout.names[j];
                                let own = if j < layout.deps { !stock_deps.contains(n) } else { !held.stand_in[j] };
                                if j < set_toolchain { continue; }
                                // Lake's check read stock's build of the import, or took the record of it, which is of one build of leap's.
                                let record = recorded_builds.get(n).and_then(|recorded| {
                                    let artifact = if j < layout.deps { set_hashes[j] } else { cx.artifacts.hash(j) };
                                    let record = cx.stock_records.get(recorded).filter(|_| *recorded == artifact).cloned();
                                    if record.is_none() && unfounded.is_none() { unfounded = Some(n.clone()); }
                                    record
                                });
                                if own { out.push(LeapBuilt { module: n.clone(), source: layout.files[j].clone(), record }); }
                            }
                            out
                        };
                        let ilean = emit_ilean.then(|| std::fs::read(olean.with_extension("ilean")).ok()).flatten().map(|raw| super::ilean::encode_section(&raw));
                        let i0 = crate::instr::count_with_workers();
                        let r = if let Some(import) = unfounded {
                            Err(OleanError::retryable(format!("the leap cache records stock's build of {import} beside another build than the one that is taken of it")))
                        } else { from_olean(&mut cx, m, k, &olean, &layout.files[k], untraced_oleans.contains(m), imports, settings.as_deref().map(|raw| raw.get()),
                            &leap_built, start, &mut stages, batch_has_more, crate::elab::lean_meta::is_precompiled_module(m),
                            ilean.as_deref()) };
                        stages.stand_in += delta(crate::instr::count_with_workers(), i0);
                        over_records = leap_built.iter().any(|b| b.record.is_some());
                        match r {
                            Ok(stood) => {
                                recovery.leave();
                                Some(stood)
                            }
                            Err(OleanError::Retryable { kind, reason }) => {
                                recovery.leave();
                                // Confirmed pre-commit failure with clean rollback: safe to build from source (in a lane, by
                                // a process that the lanes' parent starts for it) or report in `--olean-only` mode.
                                if recovery::in_lane() && !olean_only && !is_only_cached(m) && layout.files[k].extension().is_none_or(|e| e != "olean") {
                                    not_converted = Some(reason);
                                } else {
                                    eprintln!("{m}: its stock .olean is not used: {reason}");
                                    olean_error = Some(OleanError::Retryable { kind, reason });
                                }
                                None
                            }
                            Err(OleanError::Irreversible { kind, reason }) => {
                                cx.retire_kernel(format!("irreversible stock .olean conversion failure for {m}: {reason}"));
                                recovery.leave();
                                eprintln!("{m}: its stock .olean conversion failed irreversibly: {reason}");
                                olean_error = Some(OleanError::Irreversible { kind, reason });
                                None
                            }
                        }
                    }
                } else {
                    None
                };
                if let Some((messages, stock_files)) = stood {
                    // The messages stock's build logged, which Lake replays for the module.
                    from_olean_module = true;
                    publish_messages(&cx.out, top_out, m, &messages);
                    if let (Some(cache), Some(module), Some(key)) = (&cache, &module_key, &key) {
                        // Stock `.olean` elaboration was not observed by `lean-rt`: scope conservatively to this
                        // workspace, canonical source, and stock file hashes rather than publishing to `index/<key>`.
                        // A record is of one build of an import: another one of the same interface can differ in what the conversion relied on.
                        cache.record_stand_in_with_interface(
                            module, key, iface_key.as_ref().filter(|_| !over_records), cx.artifacts.self_digests(k), &cx.artifacts.hash(k), &messages,
                            native_keys.get(m).and_then(|n| n.inputs.as_deref()), &layout.files[k], &workspace, &stock_files, &cx.artifacts.dir,
                        );
                    }
                    Status::Built { compared: None }
                } else if not_converted.is_some() {
                    break;
                } else if let Some(OleanError::Irreversible { kind, reason }) = olean_error {
                    Status::Failed {
                        stage: "olean",
                        command: None,
                        line: None,
                        kind: kind.map(str::to_owned),
                        reason,
                    }
                } else if olean_only {
                    match olean_error {
                        Some(OleanError::Retryable { kind, reason }) | Some(OleanError::Irreversible { kind, reason }) => Status::Failed {
                            stage: "olean",
                            command: None,
                            line: None,
                            kind: kind.map(str::to_owned),
                            reason,
                        },
                        None => Status::Failed {
                            stage: "olean",
                            command: None,
                            line: None,
                            kind: None,
                            reason: "no up-to-date stock .olean (from-source build disabled)".into(),
                        },
                    }
                } else if layout.files[k].extension().is_some_and(|e| e == "olean") {
                    // The build is all there is of the module ([`super::plan::Headers`] or untraced `LEAN_PATH` fallback).
                    let reason = match olean_error {
                        Some(OleanError::Retryable { reason, .. } | OleanError::Irreversible { reason, .. }) => reason,
                        None => "not converted".into(),
                    };
                    let suffix = if untraced_oleans.contains(m) { "no source file" } else { "its source is gone" };
                    Status::Failed { stage: "olean", command: None, line: None, kind: None, reason: format!("{reason} ({suffix})") }
                } else if is_only_cached(m) {
                    Status::Failed { stage: ONLY_CACHED_STAGE, command: None, line: None, kind: None, reason: "its cached build could not be taken".into() }
                } else if lane_batch_len > 1 && lane_batch_done > 0 {
                    break;
                } else {
                if dynlib_target && !dynlibs_loaded {
                    // Load `--load-dynlib` libraries only when the checked file itself starts (after all its
                    // imports have built and cached cleanly without the library).
                    for lib in dynlibs {
                        if let Err(e) = lean_rt::capi::load_global_lazy(lib) {
                            super::output::fatal_message(&format!("error loading library, {}: {e}", lib.display()));
                        }
                    }
                    dynlibs_loaded = true;
                }
                recovery.enter(m, Phase::Build);
                // Messages Lean code logged outside a module's commands are not the module's.
                drop(cx.e.take_module_messages());
                if mod_cache.is_some() && !dynlib_target { crate::elab::lean_meta::record_file_reads(&mut cx.e); }
                let drop_export_after_start = !recovery::in_lane()
                    && run_main.is_none()
                    && (in_process_single || stripe.is_none() || lane.is_none())
                    && sequential.len() == 0
                    && cx.reference.is_none();
                let forget_lane_state = recovery::in_lane()
                    && !batch_has_more
                    && run_main.is_none()
                    && stock_request.is_none()
                    && cx.reference.is_none();
                let defer_program_inits = run_main.is_some() && only.first().is_some_and(|t| t == m);
                if is_only_target && !lean_env.is_empty() { lean_rt::prims::io::change_environment(lean_env.clone()); }
                let s = module(&mut cx, &layout, &layout.files[k], display_name, m, k, layout.stock[k], start, settings.as_deref().map(|raw| raw.get()), drop_export_after_start, forget_lane_state, defer_program_inits, module_check_only, target_emit_c, target_emit_ilean, &mut stages, emit_ilean && !module_check_only);
                if is_only_target && !lean_env.is_empty() { lean_rt::prims::io::change_environment(Vec::new()); }
                if let Some(request) = stock_request.as_ref().filter(|_| matches!(s, Status::Built { .. })) { super::stock_records::answer(&mut cx, request); }
                if cx.artifacts.waiting[k] {
                    set_waiting_root(&mut cx, None);
                    // The key is of the text that `source` is of, and the root's record of the one that was elaborated.
                    interface = iface_key.filter(|_| source == cx.source_read).map(|key| super::checkpoint::waiting_interface(&key, native_keys.get(m).and_then(|n| n.inputs.as_deref())));
                }
                let mut reads = if mod_cache.is_some() && !dynlib_target { crate::elab::lean_meta::take_file_reads(&mut cx.e) } else { None };
                let looked_outside = reads.as_ref().is_none_or(|reads| !reads.files.is_empty() || !reads.linter_files.is_empty() || reads.untracked || reads.path_observed || reads.dynamic_imports.is_some());
                // Built in place of stock's file, which was not usable: another there may be.
                if settings.as_deref().is_some_and(super::plan::is_as_is) { reads = None; }
                // What a checked file saw of Lake's variables is not what the module's own build sees.
                if is_only_target && !lean_env.is_empty() && reads.as_ref().is_some_and(|reads| reads.untracked) { reads = None; }
                if !(forget_lane_state && matches!(s, Status::Built { .. })) {
                    cx.e.leave_local_simp_scope(0);
                }
                // The module's messages (`M.messages`, `line:column: severity: text`), as Lean's build prints them.
                let (msgs, json_msgs) = cx.e.take_module_messages_with_json(json_file);
                let messages = if msgs.is_empty() { String::new() } else { msgs.join("\n") + "\n" };
                // A root that waits can be built again as it was: from its file and its imports alone, wherever the file is, without a word.
                if let Status::Waiting { source } = &s && (looked_outside || !messages.is_empty()) { super::commit_root(m, &source.expect("a waiting root's source")); }
                publish_messages(&cx.out, top_out, m, &messages);
                if let Some(jmsgs) = json_msgs && !jmsgs.is_empty() {
                    let jtext = jmsgs.join("\n") + "\n";
                    publish_json_messages(&cx.out, top_out, m, &jtext);
                }
                if let (Some(cache), Some(module), Some(key), Some(reads), Status::Built { .. }) = (mod_cache, &module_key, &key, &reads, &s)
                    // The key is of the text that was elaborated, not of one that an edit replaced in between.
                    && source == cx.source_read
                {
                    // A module it imported dynamically outside its imports is one of the set's: no other is loaded. The
                    // toolchain's are in every key.
                    let toolchain_end = set.layers.map_or(set_hashes.len(), |l| l.toolchain).min(layout.deps);
                    let imported: Option<Vec<(String, crate::artifact::Hash)>> = reads.dynamic_imports.as_ref().map(|names| {
                        let names: rustc_hash::FxHashSet<&str> = names.iter().map(String::as_str).collect();
                        layout.names[..layout.deps].iter().zip(&set_hashes).skip(toolchain_end).filter(|(n, _)| names.contains(n.as_str()))
                            .map(|(n, &hash)| (n.clone(), hash)).collect()
                    });
                    if module_check_only {
                        cache.record_check_only(
                            key,
                            &messages,
                            &super::user_cache::Observed {
                                files: reads,
                                inputs: native_keys.get(m).and_then(|n| n.inputs.as_deref()),
                                imported: imported.as_deref(),
                                path_dependent: true,
                            },
                            &layout.files[k],
                            &workspace,
                            Some(m),
                        );
                    } else if let Ok(path_dependent) = embeds_source_path(&cx.artifacts.dir, &cx.artifacts.hash(k), &messages, &layout.files[k], &workspace, m) {
                        cache.record_module(
                            module,
                            key,
                            iface_key.as_ref(),
                            cx.artifacts.self_digests(k),
                            &cx.artifacts.hash(k),
                            &messages,
                            &super::user_cache::Observed {
                                files: reads,
                                inputs: native_keys.get(m).and_then(|n| n.inputs.as_deref()),
                                imported: imported.as_deref(),
                                path_dependent,
                            },
                            &layout.files[k],
                            &workspace,
                            Some(m),
                            &cx.artifacts.dir,
                        );
                    }
                }
                // `--run-main`: the elaborated module's `main`, before a stand-in replaces the module.
                if let Some(args) = run_main && only.first().is_some_and(|t| t == m)
                    && matches!(s, Status::Built { .. } | Status::Incompatible { .. })
                {
                    run_module_main(&mut cx, m, args, &app);
                }
                s
                }
            }
        };
        held.present[k] = matches!(s, Status::Built { .. });
        if in_process_single { single_failed = !held.present[k]; }
        // A build with no stock reference stands nothing in: a module that failed is discarded, and its importers are
        // blocked.
        if cx.reference.is_none() && matches!(s, Status::Failed { .. }) {
            discard_build(&mut cx, m, start);
        }
        let mut stood_in = None;
        // A probe's own module reports its failure; its imports without source are stock's. A build with no stock
        // reference has no stand-in: its importers are blocked.
        if cx.reference.is_some() && (!crate::tactic_dump::enabled() || layout.sourceless[k])
            && matches!(s, Status::Failed { .. } | Status::Incompatible { .. }) {
            let r = if let Some(reason) = &cx.unloaded {
                Err(reason.clone())
            } else if let Some(cause) = failure.and_then(|f| f.stand_in.as_ref()) {
                Err(format!("{} installing stock stand-in: {}", cause.stage(), cause.reason()))
            } else {
                recovery.enter(m, Phase::StandIn);
                let i0 = crate::instr::count_with_workers();
                if let Some(kernel) = &mut cx.e.m.kernel {
                    kernel.rollback_module().expect("rollback the kernel module transaction");
                }
                stages.check += delta(crate::instr::count_with_workers(), i0);
                let i0 = crate::instr::count_with_workers();
                if prior_fault.is_some() || cached_stand_in.is_some() {
                    enter_module(&mut cx, m);
                }
                let reference = cx.reference.as_mut().expect("a stock reference");
                let parse = reference.parse.remove(m).unwrap_or_default();
                let visibility = reference.visibility.remove(&layout.stock[k]).expect("project visibility");
                let r = stand_in(&mut cx, m, k, layout.stock[k], &visibility, start, parse, &mut stages);
                stages.stand_in += difference(delta(crate::instr::count_with_workers(), i0), stages.stand_in_check);
                r
            };
            held.present[k] = r.is_ok();
            stood_in = Some(r.err());
        }
        if let Some(reference) = &mut cx.reference { reference.visibility.remove(&layout.stock[k]); }
        // Completed module outputs and extension entries own their persistent terms. Discard the final
        // command's scratch state before retaining the module or starting its successor.
        if !(recovery::in_lane() && memory.is_none()) {
            let meta0 = meta_instructions();
            let workers0 = (crate::instr::background(), crate::instr::tools());
            let i0 = crate::instr::raw();
            cx.e.reset();
            // The module's discarded terms: their pages, reused by each declaration of the module, go back at its end.
            cx.e.m.st.ex.release_unused_pages();
            cx.e.m.st.ex.release_file_pages();
            // Module exports own their live allocations; return the completed command's free pages.
            crate::elab::return_freed_memory();
            stages.elaborated(i0, meta0, workers0);
        }
        if recovery.replaying() && !matches!(s, Status::Built { .. }) {
            recovery::remove_outputs(out, m).expect("remove incomplete module outputs");
        }
        let line = match s {
            Status::Probed => json!({"module": m, "status": "probed"}),
            Status::Built { compared: Some(Compared { compatible, first_difference, ir_compatible, ir_difference }) } => {
                json!({"module": m, "status": "built", "compatible": compatible, "firstDifference": first_difference, "irCompatible": ir_compatible, "irDifference": ir_difference,
                    "artifact": crate::artifact::hex(&cx.artifacts.hash(k))})
            }
            Status::Waiting { source } => json!({"module": m, "status": "built", "waiting": true, "source": source.map(|s| crate::artifact::hex(&s)),
                "imports": cx.artifacts.imported(layout.imports[k].iter().map(|&(j, _)| j)), "interface": interface}),
            Status::Built { compared: None } => json!({"module": m, "status": "built", "artifact": cx.artifacts.artifact(k).map(|h| crate::artifact::hex(&h))}),
            Status::Incompatible { first_difference } => {
                json!({"module": m, "status": "built", "compatible": false, "firstDifference": first_difference, "irCompatible": null, "irDifference": null})
            }
            Status::Failed { stage, command, line, kind, reason } => {
                json!({"module": m, "status": "failed", "stage": stage, "command": command, "line": line, "kind": kind, "reason": reason})
            }
            Status::Blocked { by } => json!({"module": m, "status": "blocked", "by": by}),
        };
        let mut line = line;
        if from_cache { line["cached"] = json!(true); }
        if from_olean_module { line["olean"] = json!(true); }
        if cx.artifacts.on_baseline_override(k) { line["ifaceHit"] = json!(true); }
        if let Some(d) = cx.artifacts.self_digests(k) {
            line["selfDigests"] = serde_json::to_value(d).expect("selfDigests json");
        }
        if let Some(c) = cx.artifacts.compared(k) {
            line["compared"] = c.json();
        }
        held.on_stand_ins[k] = upstream || matches!(stood_in, Some(None)) || from_olean_module;
        held.stand_in[k] = matches!(stood_in, Some(None)) || from_olean_module;
        if let Some(r) = stood_in {
            line["standIn"] = match r {
                None => json!(true),
                Some(reason) => json!(reason),
            };
            if line["standIn"] == true {
                line["artifact"] = json!(crate::artifact::hex(&cx.artifacts.hash(k)));
            }
        }
        line["onStandIns"] = json!(upstream);
        // Runtime exceptions (resource limits, interrupts) native code dropped instead of propagating them.
        line["runtimeSwallowed"] = json!(crate::meta::take_swallowed());
        // Runtime exceptions a step that cannot fail left to the next limit check (`Runtime::defer`).
        line["runtimeDeferred"] = json!(crate::meta::take_deferred());
        line["instructions"] = json!({"load": stages.load, "parse": stages.parse, "elaborate": stages.elaborate, "compile": stages.compile, "check": stages.check, "write": stages.write, "compare": stages.compare, "standIn": stages.stand_in, "standInCheck": stages.stand_in_check,
            "total": delta(crate::instr::count_with_workers(), module_start)});
        line["instructionParts"] = InstructionParts::now().since(&parts_start);
        // The outermost runs of Lean's own elaborators, tactics and commands on the meta layer in the module, each with
        // every instruction of its run, nested work included: `{kind: [runs, instructions]}`.
        line["coreTactics"] = crate::elab::lean_meta::core_tactics_json(&crate::elab::lean_meta::take_core_tactics::<crate::meta::Meta>());
        if profiling {
            let meta_end = meta_instructions();
            line["metaRuns"] = json!({"native": delta(meta_end[0], meta_start[0]), "irRuntime": delta(meta_end[1], meta_start[1])});
            line["elaborationRuns"] = json!({"native": stages.meta[0], "irRuntime": stages.meta[1]});
            line["compileRuns"] = json!({"native": stages.compile_meta[0], "irRuntime": stages.compile_meta[1]});
        }
        if let (Some(tr), Some(memory_before)) = (memory.as_ref(), memory_before) {
            let (memory_after, peak_private) = tr.end_module();
            let growth = memory_after.total().zip(memory_before.total()).map(|(after, before)| after as i64 - before as i64);
            line["memory"] = json!({"before": memory_before, "after": memory_after, "peakPrivate": peak_private, "growth": growth});
        }
        if profiling {
            line["memory"]["terms"] = json!({"total": cx.e.m.st.ex.len(), "persistent": cx.e.m.st.ex.persisted_len(), "local": cx.e.m.st.ex.local_len(), "constants": cx.e.m.env.len(), "names": cx.e.m.st.names.len()});
            line["memory"]["meta"] = crate::elab::lean_meta::memory_counts::<crate::meta::Meta>();
        }
        let cycles_end = [crate::instr::cycles_with_threads() + crate::instr::tools_cycles(), crate::instr::background_cycles()];
        let cycles = std::array::from_fn(|i| delta(cycles_end[i], cycles_start[i]));
        let kernel_instructions = delta(crate::instr::background(), kernel_start);
        if !crate::instr::counters_sound() { line["countersSound"] = json!(false); }
        line["elapsedMs"] = json!(wall_start.elapsed().as_millis() as u64);
        std::io::Write::write_all(&mut status, format!("{line}\n").as_bytes()).required("write", || out.join("status.jsonl"));
        status.flush().required("flush", || out.join("status.jsonl"));
        let imports: Vec<String> = project_imports().map(|j| {
            let restored = installed.get(j).copied().unwrap_or_else(|| held.present[j]);
            format!("{}/{}", layout.names[j], if restored { "restore" } else { "write" })
        }).collect();
        let (main_start, kernel_cpu_start) = cpu_start;
        let (main_end, kernel_end) = (main_cpu_times(), crate::instr::background_cpu_times());
        trace.module(m, &imports, &line["instructions"], kernel_instructions,
                     std::array::from_fn(|i| main_end[i].saturating_sub(main_start[i])),
                     std::array::from_fn(|i| kernel_end[i].saturating_sub(kernel_cpu_start[i])),
                     cycles);
        if let Some(stripe) = &stripe {
            if let Some(row) = cached {
                if line["status"] != row["status"] || line["standIn"] != row["standIn"] {
                    eprintln!("{m}: import reconstruction: {line}");
                }
            } else {
                stripe.publish(k, &line);
                if in_process_single {
                    if let Ok(mut f) = std::fs::File::options().create(true).append(true).open(top_out.join("progress.jsonl")) {
                        let _ = std::io::Write::write_all(&mut f, format!("{line}\n").as_bytes());
                    }
                }
            }
        }
        recovery.leave();
        lane_batch_done += 1;
        if lane_batch_len > 1 {
            if batch_has_more && from_olean_module {
                recovery.record_committed(out);
            } else {
                break;
            }
        }
        if profiling { profile_module(m, false); }
        // `LEAP_PROFILE_META`'s profile of the module's interpreted Lean code.
        crate::elab::lean_meta::report_profile::<crate::meta::Meta>();
    }
    status.flush().required("write", || out.join("status.jsonl"));
    drop(status);
    if capture { super::startup_files::record(inputs, &mut started_list); }
    if let Some(inherited) = learned_prefix && !output::skip_cache_writes() && recovery::in_lane() && let (Some(stripe), Some(m)) = (&stripe, &built_module) {
        let dir = stripe.learned_dir();
        if let Err(e) = crate::elab::lean_meta::save_learned(&dir, m, cx.e.m.env.lane_constant_misses(inherited)) {
            output::cache_failure(&dir.join(format!("{m}.bin")), e);
        } else {
            super::checkpoint::save_parser_report(&dir, m, &cx.ps.report(&cx.e.m.st.names));
        }
    }
    crate::elab::lean_meta::finish_run::<crate::meta::Meta>();
    // A compiled program's report: the unverified externs the build's interpreted code reached.
    let externs_path = out.join("externs.json");
    let externs_unchanged = recovery::in_lane()
        && stripe.is_some()
        && externs_path.is_file()
        && crate::elab::lean_meta::externs_unchanged_since_fork::<crate::meta::Meta>();
    if !externs_unchanged {
        let mut externs = crate::elab::lean_meta::unverified_externs_reached::<crate::meta::Meta>();
        let skip_externs = stripe.is_some() && externs.as_array().is_some_and(|a| a.is_empty()) && externs_path.is_file();
        if !skip_externs {
            // A lane's processes report the externs their modules reached: the lane's are their union.
            if stripe.is_some() && let Ok(text) = std::fs::read_to_string(&externs_path) {
                let earlier: serde_json::Value = serde_json::from_str(&text).expect("a lane's externs.json");
                let list = externs.as_array_mut().expect("the externs reached");
                for e in earlier.as_array().expect("a lane's externs").iter() {
                    if !list.contains(e) { list.push(e.clone()); }
                }
            }
            eprintln!("unverified externs reached: {}", externs.as_array().map_or(0, |a| a.len()));
            output::write(&externs_path, format!("{externs}\n"));
        }
    }
    if std::env::var_os("LEAP_LOG_STARTUP").is_some() {
        crate::elab::lean_meta::Meta::log_mapped_oleans(&mut cx.e);
    }
    if !recovery::in_lane() {
        crate::elab::lean_meta::save_region_headers();
    }
    let teardown = crate::instr::count_with_workers();
    if recovery::in_lane() && let (Some(path), Some(m)) = (super::census::file(), &built_module) {
        super::census::append(&path, &cx.e.m, &cx.ps, "lane", m);
    }
    let unsettled_restage = deferred_restage.take()
        .and_then(|write| write.finish_workspace(&mut cx.e.m.kernel, &cx.artifacts, top_out));
    let unsettled_dep_write = if single_failed {
        deferred_dep_write.take()
    } else {
        deferred_dep_write.take().and_then(|write| write.finish_bounded(&mut cx.e.m.kernel, top_out))
    };
    if recovery::in_lane() {
        // `_exit` closes the lane's kernel session socket and the zygote cancels it immediately: skip the synchronous `Quit` RPC.
        cx.forget();
    } else if !profiling {
        // The process ends here and the OS reclaims its memory: only shut its kernel worker down rather than walk
        // and free the loaded environment. Shut the worker down before dropping any unfinished image write so no
        // background thread races with staging directory removal.
        drop(cx.e.m.kernel.take());
        drop(unsettled_restage);
        drop(unsettled_dep_write);
        cx.forget();
    } else {
        drop(cx);
        drop(unsettled_restage);
        drop(unsettled_dep_write);
    }
    drop(memory);
    eprintln!("build state released: {:.3} G instructions", delta(crate::instr::count_with_workers(), teardown) as f64 / 1e9);
    let build_total = difference(crate::instr::count_with_workers(), startup);
    let build_instructions = difference(build_total, kernel_setup);
    if let Some(stripe) = &stripe { stripe.report_restores(); }
    eprintln!("file build: {:.3} G instructions", build_instructions as f64 / 1e9);
    if crate::instr::multiplexed() {
        eprintln!("hardware counters were time-shared: the build's instruction and cycle counts undercount");
    }
    if profiling {
        let (reserved, live) = lean_rt::obj::small_object_memory();
        eprintln!("runtime small objects: {reserved} bytes reserved, {live} bytes live");
    }
    // A lane's process builds the one module its zygote claimed for it: the lane's next runs in a process forked afresh.
    if recovery::in_lane() {
        match not_converted {
            Some(reason) => recovery::end_for_source(&reason),
            None => recovery::end_lane(recovery::NEXT_MODULE),
        }
    }
    if in_process_single { Some(0) } else { None }
}

fn compare_ir(
    e: &mut crate::elab::Elab<crate::meta::Meta>, module: &str, known: &[(Name, Name)],
) -> (Option<bool>, serde_json::Value) {
    match crate::elab::lean_meta::module_ir_difference(e, module, known) {
        None => (None, serde_json::Value::Null),
        Some(Err(error)) => (None, json!({ "error": error })),
        Some(Ok(diff)) => {
            let compatible = diff.is_empty();
            let json = if compatible && diff.renamed.is_empty() {
                serde_json::Value::Null
            } else {
                serde_json::to_value(diff).expect("an IR difference")
            };
            (Some(compatible), json)
        }
    }
}

fn startup_phase(name: &str, start: &mut u64) {
    if std::env::var_os("LEAP_LOG_STARTUP").is_some()
        || crate::cli::is_verbose()
    {
        let end = crate::instr::raw();
        let (anon, file) = resident();
        eprintln!("startup {name}: {:.3} G instructions, {} MiB anonymous and {} MiB file-backed resident",
            (end - *start) as f64 / 1e9, anon >> 20, file >> 20);
    }
    *start = crate::instr::raw();
}

/// This process's resident memory split, in bytes: on Linux, `(RssAnon, RssFile)` from `/proc/self/status`;
/// on macOS, `(ri_phys_footprint, ri_resident_size.saturating_sub(ri_phys_footprint))` from `proc_pid_rusage`
/// (note that `ri_phys_footprint` includes compressed pages, so under memory pressure it can exceed `ri_resident_size`
/// and the second component saturates to 0).
fn resident() -> (u64, u64) {
    #[cfg(target_os = "linux")]
    {
        let status = std::fs::read_to_string("/proc/self/status").expect("/proc/self/status");
        let field = |key: &str| status.lines().find_map(|l| l.strip_prefix(key))
            .and_then(|v| v.split_whitespace().next()?.parse::<u64>().ok()).expect("a resident set field") << 10;
        (field("RssAnon:"), field("RssFile:"))
    }
    #[cfg(target_os = "macos")]
    {
        leap_sys::memory::process_memory(std::process::id())
            .map(|m| (m.phys_footprint, m.rss.saturating_sub(m.phys_footprint)))
            .unwrap_or((0, 0))
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    {
        (0, 0)
    }
}

fn monotonic_now() -> libc::timespec {
    let ns = leap_sys::uv::hrtime();
    libc::timespec { tv_sec: (ns / 1_000_000_000) as libc::time_t, tv_nsec: (ns % 1_000_000_000) as libc::c_long }
}

/// Module boundaries on perf's monotonic clock, for instruction samples attributed to individual modules.
fn profile_module(module: &str, entering: bool) {
    let clock = monotonic_now();
    eprintln!("module profile: {}.{:09} {} {module} pid {}", clock.tv_sec, clock.tv_nsec, if entering { "begin" } else { "end" }, std::process::id());
}

/// Two parts of a module's instructions: the import work the meta layer does on first use (`instr::excluding`), which
/// its `elaborate` stage includes, and the work of the threads the build thread started that ended, which no stage
/// counts but its `total` does.
struct InstructionParts { raw: u64, count: u64, threads: u64 }

impl InstructionParts {
    fn now() -> Self {
        Self { raw: crate::instr::raw(), count: crate::instr::count(), threads: crate::instr::count_with_threads() }
    }

    /// The parts' growth since `start`, at least 0: the counters are read one after another (and are 0 where perf's are
    /// unavailable, as in the unit tests), so a part can read below its earlier value.
    fn since(&self, start: &Self) -> serde_json::Value {
        let import = |p: &Self| p.raw.saturating_sub(p.count);
        let threads = |p: &Self| p.threads.saturating_sub(p.raw);
        json!({"importWork": import(self).saturating_sub(import(start)),
            "otherThreads": threads(self).saturating_sub(threads(start))})
    }
}

/// Where a command profile line falls: a command's (or one it generates') beginning or end, or the command's last end,
/// after its linters, with the errors it logged.
enum Boundary<'a> {
    Begin,
    End,
    Last(&'a [String]),
}

/// How a command ended, from the errors it logged: `ok`, `tc-timeout` (a typeclass search's timeout, reported as a
/// failure to synthesize), `timeout` (another heartbeat budget's) or `error`.
fn command_status(errors: &[String]) -> &'static str {
    if errors.iter().any(|e| e.contains("(deterministic) timeout at `typeclass`")) {
        "tc-timeout"
    } else if errors.iter().any(|e| e.contains("(deterministic) timeout at") && e.contains("maximum number of heartbeats")) {
        "timeout"
    } else if errors.is_empty() {
        "ok"
    } else {
        "error"
    }
}

/// Command boundaries on perf's monotonic clock, keyed `MODULE:LINE:K` (K the command's index in the module, as status
/// lines report it), with the build thread's instruction counters there: without the import work the meta layer does on
/// first use (`instr::count`), and with it (`instr::raw`), and the heartbeat count (`IO.getNumHeartbeats`) the command's
/// budgets are measured against, with its engine parts, the meta layer's instructions in interpreted Lean code and in
/// the native callbacks it makes, the native work units per path, the times Lean code took an object's address
/// (`obj::addr_uses`), and whether the command elaborates under `Elab.async` (its proofs and linters in tasks of their
/// own, which its heartbeats do not include). A command's last end adds how it ended (`command_status`).
struct CommandProfile {
    clock: libc::timespec,
    instructions: u64,
    raw: u64,
    heartbeats: u64,
    meta: [u64; 2],
    units: [u64; crate::units::PATHS.len()],
    addr_uses: u64,
    elab_async: bool,
}

fn profile_command(m: &mut crate::meta::Meta) -> CommandProfile {
    CommandProfile {
        clock: monotonic_now(),
        instructions: crate::instr::count(),
        raw: crate::instr::raw(),
        heartbeats: m.heartbeats(),
        meta: meta_instructions(),
        units: crate::units::by_path(),
        addr_uses: lean_rt::obj::addr_uses(),
        elab_async: m.opts.elab_async,
    }
}

impl CommandProfile {
    fn emit(self, module: &str, line: usize, k: usize, at: Boundary<'_>) {
        let Self { clock, instructions, raw, heartbeats, meta: [meta_native, meta_ir], units, addr_uses, elab_async } = self;
        let units = crate::units::PATHS.iter().zip(units)
            .map(|(p, n)| format!(" unit_{} {n}", p.name())).collect::<String>();
        let (phase, status) = match at {
            Boundary::Begin => ("begin", String::new()),
            Boundary::End => ("end", String::new()),
            Boundary::Last(errors) => ("end", format!(" status {}", command_status(errors))),
        };
        eprintln!("command profile: {}.{:09} {phase} {module}:{line}:{k} instructions {instructions} raw {raw} heartbeats {heartbeats} \
            meta_ir {meta_ir} meta_native {meta_native}{units} addr_uses {addr_uses} elab_async {elab_async}{status}", clock.tv_sec, clock.tv_nsec);
    }
}

/// The dependency snapshot's file of what a build takes of the set's modules' data ([`super::deps::SetModuleData`]),
/// in the set's order (`LSDT0001`).
pub(super) const SET_DATA: &str = "set-data.bin";
/// Sparse export forms from the dependency set, indexed before same-named declarations are merged.
pub(super) const SET_PARTIAL_AXIOMS: &str = "partial-axioms.bin";
/// Non-partial definitions exported as axioms from the dependency set, grouped by module index.
pub(super) const SET_UNEXPOSED_DEFS: &str = "unexposed-defs.bin";
/// Metadata recorded when a snapshot was extended directly from an earlier published base prefix snapshot.
pub(super) const BASE_PREFIX_META: &str = "base-prefix.bin";

/// The files of a dependency snapshot as a build writes and seals it ([`deps_snapshot_with_hook`]), but for
/// [`BASE_PREFIX_META`], which one extending a snapshot of a prefix of its set has: what a downloaded snapshot holds alone
/// (`super::dependency_cache`). The caches a process adds to a snapshot after its seal are not of it.
pub(super) const SNAPSHOT_FILES: [&str; 27] = [
    "const_index.bin", "dups.bin", "elab.bin", "env.bin", "export-format", "imports.txt", "info.bin", "inst.bin",
    "lazy_deps.bin", "modules.bin", "modules.txt", "name_depth.bin", "name_nodes.bin", "name_table.bin", "nodes.bin",
    SET_PARTIAL_AXIOMS, SET_DATA, "simp.bin", "stamp.bin", "structural.bin", "sym_bytes.bin", "sym_end.bin",
    "sym_table.bin", "table.bin", SET_UNEXPOSED_DEFS, "visibility.jsonl", "wf.bin",
];

#[derive(serde::Serialize, serde::Deserialize)]
struct BasePrefixMeta {
    base_snap_key: String,
    base_set_key: crate::artifact::Hash,
    base_stamp: u64,
    base_env_names: u32,
    base_names_fp: [u8; 32],
    layers_base: u32,
}

fn try_acquire_base_snapshot_lease(source: &Path, key: &str) -> Option<super::cache::Lease> {
    if let Some(lease) = super::cache::Lease::try_acquire_bundled(key) {
        return Some(lease);
    }
    if let Some(lease) = super::cache::Lease::try_acquire_existing(source, key) {
        return Some(lease);
    }
    if source.file_name() == Some(std::ffi::OsStr::new("ws-snapshots")) {
        let base_source = crate::elab::lean_meta::cache_dir();
        if base_source != source
            && let Some(lease) = super::cache::Lease::try_acquire_existing(&base_source, key)
        {
            return Some(lease);
        }
    }
    None
}

struct LoadedBaseSnapshot {
    raw: crate::env::RawLazyDeps,
    set_data: super::deps::SetDataBin,
    visibility_lines: Vec<String>,
    partial_axioms: Vec<(u32, crate::kernel::worker::WireName)>,
    unexposed_defs: crate::kernel::worker::HiddenByModule,
    names: crate::name::Names,
    base_names_fp: [u8; 32],
    info: crate::info::Info,
}

fn validate_visibility_line(line: &str) -> bool {
    // The line is copied verbatim. Check each name component without owning its text.
    struct VisComp;
    impl serde::de::Visitor<'_> for VisComp {
        type Value = Self;
        fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str("a string or unsigned integer name component")
        }
        fn visit_str<E>(self, _: &str) -> Result<Self, E> { Ok(Self) }
        fn visit_u64<E>(self, _: u64) -> Result<Self, E> { Ok(Self) }
    }
    impl<'de> serde::Deserialize<'de> for VisComp {
        fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
            d.deserialize_any(Self)
        }
    }
    #[derive(serde::Deserialize)]
    struct VisLine {
        module: bool,
        #[serde(default)]
        absent: Option<Vec<Vec<VisComp>>>,
        #[serde(default)]
        axioms: Option<Vec<Vec<VisComp>>>,
    }
    let Ok(parsed) = serde_json::from_str::<VisLine>(line) else { return false };
    let _ = (parsed.module, parsed.absent, parsed.axioms);
    true
}

/// A module a dependency snapshot is loaded over ([`snapshot_loads`]): its artifact, the file that holds it and the place
/// of its constants section in it.
pub(super) struct SnapshotModule {
    pub artifact: crate::artifact::Hash,
    pub path: std::path::PathBuf,
    pub constants: (u64, u64),
}

/// Whether the dependency snapshot in `dir` is the one a build writes of the set of `modules`, in order, whose names and
/// imports are `names` and `imports` (`modules.txt` and `imports.txt`), and loads as a build loads it: each of its files
/// there, of its form, and of those modules. A dependency snapshot holds no terms of its own (`save_lazy_deps`).
pub(super) fn snapshot_loads(dir: &Path, modules: &[SnapshotModule], names: &str, imports: &str) -> bool {
    let read = |name: &str| std::fs::read(dir.join(name)).ok();
    let empty = |name: &str| std::fs::symlink_metadata(dir.join(name)).is_ok_and(|m| m.is_file() && m.len() == 0);
    let export_format = format!("leap-artifact-{}\n", crate::artifact::hex(&crate::artifact::toolchain()));
    read("env.bin").is_some_and(|env| env.len() == 24 && env[4..].iter().all(|&b| b == 0))
        && ["nodes.bin", "info.bin", "table.bin", "dups.bin"].into_iter().all(empty)
        && ["wf.bin", "structural.bin"].into_iter().all(|name| read(name).is_some_and(|b| b == [0; 4]))
        && read("modules.txt").is_some_and(|b| b == names.as_bytes())
        && read("imports.txt").is_some_and(|b| b == imports.as_bytes())
        && read("export-format").is_some_and(|b| b == export_format.as_bytes())
        && !dir.join(super::deps::LOSSY_MODULES).exists()
        && !dir.join(super::deps::CONVERTED_MODULES).exists()
        && load_snapshot(dir, modules).is_some()
}

fn try_load_base_snapshot(base_dir: &Path, prefix: &[super::deps::Module]) -> Option<LoadedBaseSnapshot> {
    let modules = prefix.iter().map(|m| {
        let (off, len, _) = m.directory.place(crate::artifact::Section::Constants).ok()?;
        Some(SnapshotModule { artifact: m.hash, path: m.path.clone(), constants: (off as u64, len as u64) })
    }).collect::<Option<Vec<_>>>()?;
    load_snapshot(base_dir, &modules)
}

fn load_snapshot(base_dir: &Path, prefix: &[SnapshotModule]) -> Option<LoadedBaseSnapshot> {
    use std::os::unix::fs::FileExt;
    let expected_mods: Vec<_> = prefix.iter().map(|m| (m.artifact, m.constants.0, m.constants.1)).collect();
    let raw = crate::env::try_read_lazy_deps_raw(base_dir, &expected_mods)?;
    // Validate wf/structural equation indices against the 24-byte ConstSection header of only the
    // modules that actually contribute wf or structural entries.
    let mut eqn_bounds: FxHashMap<usize, (Option<u32>, Option<u32>)> = FxHashMap::default();
    for (&(_, _), &(mod_idx, wf_idx)) in &raw.wf_map {
        let e = eqn_bounds.entry(mod_idx as usize).or_insert((None, None));
        e.0 = Some(e.0.map_or(wf_idx, |cur| cur.max(wf_idx)));
    }
    for (&(_, _), &(mod_idx, struct_idx)) in &raw.structural_map {
        let e = eqn_bounds.entry(mod_idx as usize).or_insert((None, None));
        e.1 = Some(e.1.map_or(struct_idx, |cur| cur.max(struct_idx)));
    }
    if !eqn_bounds.is_empty() {
        let checks: Vec<(usize, Option<u32>, Option<u32>)> = eqn_bounds.into_iter().map(|(k, (w, s))| (k, w, s)).collect();
        let eqns_ok = super::par::map(&checks, |&(k, max_wf, max_st)| {
            let (_, off, len) = expected_mods[k];
            if len < 24 {
                return false;
            }
            let Ok(f) = std::fs::File::open(&prefix[k].path) else { return false };
            let mut hdr = [0u8; 24];
            if f.read_exact_at(&mut hdr, off).is_err() {
                return false;
            }
            if &hdr[..8] != super::const_section::MAGIC {
                return false;
            }
            let ver = u32::from_le_bytes(hdr[8..12].try_into().unwrap());
            let num_consts = u32::from_le_bytes(hdr[12..16].try_into().unwrap()) as usize;
            let num_wf = u32::from_le_bytes(hdr[16..20].try_into().unwrap());
            let num_struct = u32::from_le_bytes(hdr[20..24].try_into().unwrap());
            let mod_start = if k == 0 { 0 } else { raw.module_recs[k - 1].bounds[7] as usize };
            let mod_consts = raw.module_recs[k].bounds[7] as usize - mod_start;
            ver == super::const_section::VERSION
                && mod_consts == num_consts
                && max_wf.is_none_or(|w| w < num_wf)
                && max_st.is_none_or(|s| s < num_struct)
        })
        .into_iter()
        .all(|ok| ok);
        if !eqns_ok {
            return None;
        }
    }
    let set_data = super::deps::SetDataBin::read(&base_dir.join(SET_DATA)).ok()?;
    if set_data.len() != prefix.len() {
        return None;
    }
    let visibility_text = std::fs::read_to_string(base_dir.join("visibility.jsonl")).ok()?;
    let visibility_lines: Vec<String> = visibility_text.lines().map(str::to_owned).collect();
    if visibility_lines.len() != prefix.len() {
        return None;
    }
    let vis_ok = super::par::map(&visibility_lines, |l| validate_visibility_line(l))
        .into_iter()
        .all(|ok| ok);
    if !vis_ok {
        return None;
    }
    let partial_axioms: Vec<(u32, crate::kernel::worker::WireName)> =
        bincode::deserialize(&std::fs::read(base_dir.join(SET_PARTIAL_AXIOMS)).ok()?).ok()?;
    if partial_axioms.iter().any(|&(owner, _)| (owner as usize) >= prefix.len()) {
        return None;
    }
    let unexposed_defs: crate::kernel::worker::HiddenByModule =
        bincode::deserialize(&std::fs::read(base_dir.join(SET_UNEXPOSED_DEFS)).ok()?).ok()?;
    if unexposed_defs.iter().any(|(owner, _)| (*owner as usize) >= prefix.len()) {
        return None;
    }
    let names = crate::name::Names::try_open_base(base_dir)?;
    if names.len() != raw.env_names as usize {
        return None;
    }
    let base_names_fp = names.prefix_fingerprint(raw.env_names as usize)?;
    let info = crate::info::Info::try_read(base_dir, raw.stamp)?;
    Some(LoadedBaseSnapshot { raw, set_data, visibility_lines, partial_axioms, unexposed_defs, names, base_names_fp, info })
}

fn try_extend_parser_export(
    snap: &Path,
    cache_source: &Path,
    parse: &Path,
    set: &super::deps::DependencySet,
    set_renames: &FxHashMap<u32, Vec<(Name, Name)>>,
    names: &mut crate::name::Names,
) -> Option<crate::parse::state::Export> {
    let meta: BasePrefixMeta = bincode::deserialize(&std::fs::read(snap.join(BASE_PREFIX_META)).ok()?).ok()?;
    let layers_base = meta.layers_base as usize;
    if layers_base == 0
        || layers_base >= set.modules.len()
        || set_renames.keys().any(|&k| k as usize >= layers_base)
    {
        return None;
    }
    let actual_base_key = super::deps::DependencySet::key_of(set.modules[..layers_base].iter().map(|m| &m.hash));
    if actual_base_key != meta.base_set_key {
        return None;
    }
    // The base snapshot's name of its set's key, checked above, rather than the one the metadata gives.
    let base_lease = try_acquire_base_snapshot_lease(cache_source, &super::cache::dependency_set(&meta.base_set_key))?;
    let base_dir = &base_lease.path;
    let stamp_bytes = std::fs::read(base_dir.join("stamp.bin")).ok()?;
    let stamp = u64::from_le_bytes(stamp_bytes.try_into().ok()?);
    let env_bytes = std::fs::read(base_dir.join("env.bin")).ok()?;
    if env_bytes.len() != 24 {
        return None;
    }
    let env_names = u32::from_le_bytes(env_bytes[0..4].try_into().ok()?);
    if stamp != meta.base_stamp || env_names != meta.base_env_names || names.len() < env_names as usize {
        return None;
    }
    let base_plan = bincode::serialize(&("plan-v1", meta.base_set_key)).ok()?;
    let base_export_key = super::cache::parser_plan(parse, &base_plan);
    let plan_file = format!("parser-plan-{base_export_key}.bin");
    let mut base_plan_cache = base_dir.join(&plan_file);
    if !base_plan_cache.is_file() && base_lease.is_bundled() {
        let base_canon = std::fs::canonicalize(base_dir).unwrap_or_else(|_| base_dir.to_path_buf());
        if let Some(mirror) = crate::elab::lean_meta::existing_writable_snapshot(&base_canon) {
            base_plan_cache = mirror.join(&plan_file);
        }
    }
    let export = crate::parse::cache::extend_export_from_base(
        &base_plan_cache,
        env_names as usize,
        meta.base_names_fp,
        names,
        |names| set.parser_modules_from(layers_base, names),
    )?;
    if std::env::var_os("LEAP_LOG_STARTUP").is_some() {
        eprintln!(
            "  parser-plan: extended base prefix {layers_base}/{} modules",
            set.modules.len()
        );
    }
    drop(base_lease);
    Some(export)
}

pub(crate) fn deps_snapshot(set: &super::deps::DependencySet, snap: &Path, source: &Path) -> std::io::Result<super::cache::Lease> {
    deps_snapshot_with_progress(set, snap, source, &mut |_| {})
}

pub(crate) fn deps_snapshot_with_progress(
    set: &super::deps::DependencySet,
    snap: &Path,
    source: &Path,
    on_phase: &mut dyn FnMut(&str),
) -> std::io::Result<super::cache::Lease> {
    deps_snapshot_with_hook(set, snap, source, on_phase, &mut |_, _, _| {})
}

fn snapshot_error(path: &Path, error: std::io::Error) -> std::io::Error {
    std::io::Error::new(error.kind(), format!("{}: {error}", path.display()))
}

fn write_snapshot_file(path: std::path::PathBuf, data: impl AsRef<[u8]>) -> std::io::Result<()> {
    std::fs::write(&path, data).map_err(|e| snapshot_error(&path, e))
}

#[allow(clippy::type_complexity)]
fn deps_snapshot_with_hook(
    set: &super::deps::DependencySet,
    snap: &Path,
    source: &Path,
    on_phase: &mut dyn FnMut(&str),
    on_module_data: &mut dyn FnMut(
        &[(u32, crate::kernel::worker::WireName)],
        &crate::kernel::worker::HiddenByModule,
        &[bool],
    ),
) -> std::io::Result<super::cache::Lease> {
    let mut phase = crate::instr::raw();
    let lossy_modules = set.lossy_modules();
    let set_key = if lossy_modules.is_empty() {
        set.key()
    } else {
        let mut h = blake3::Hasher::new();
        h.update(&set.key());
        h.update(b"\0lossy-modules\0");
        for m in lossy_modules {
            h.update(m.as_bytes());
            h.update(b"\n");
        }
        *h.finalize().as_bytes()
    };
    let key = super::cache::dependency_set(&set_key);
    let mut lease = match super::cache::Lease::try_acquire_bundled(&key) {
        Some(lease) => lease,
        None => super::cache::Lease::try_acquire(source, &key)
            .map_err(|e| snapshot_error(&super::cache::cache_root(source).join(&key), e))?,
    };
    startup_phase("cache retention", &mut phase);
    lease.try_prepare_snapshot(|temp| {
        use crate::artifact::Section;
        on_phase("Preparing startup snapshot (loading dependencies)...");

        // Try extending an already-published base prefix snapshot (typically the external dependency layer)
        // so workspace-suffix snapshots avoid re-reading and re-indexing thousands of unchanged base modules.
        let mut base_lease_guard: Option<super::cache::Lease> = None;
        let mut base_prefix_meta: Option<BasePrefixMeta> = None;
        let mut extended_state: Option<(
            usize,
            LoadedBaseSnapshot,
            Vec<super::deps::SetModuleData>,
            Vec<String>,
            Vec<Vec<serde_json::Value>>,
            Vec<Vec<crate::kernel::worker::WireName>>,
        )> = None;
        if let Some(layers) = set.layers {
            let mut candidates = Vec::new();
            for n in [layers.base, layers.toolchain] {
                if n > 0 && n < set.modules.len() && !candidates.contains(&n) {
                    candidates.push(n);
                }
            }
            for n in candidates {
                let base_set_key = super::deps::DependencySet::key_of(set.modules[..n].iter().map(|m| &m.hash));
                let base_snap_key = super::cache::dependency_set(&base_set_key);
                let Some(b_lease) = try_acquire_base_snapshot_lease(source, &base_snap_key) else { continue };
                let (suffix_data, suffix_vis, suffix_axioms, suffix_unexposed) = set.snapshot_module_data_range(n);
                if suffix_data.iter().any(|d| !d.renames.is_empty()) {
                    continue;
                }
                if let Some(loaded) = try_load_base_snapshot(&b_lease.path, &set.modules[..n]) {
                    base_prefix_meta = Some(BasePrefixMeta {
                        base_snap_key,
                        base_set_key,
                        base_stamp: loaded.raw.stamp,
                        base_env_names: loaded.raw.env_names,
                        base_names_fp: loaded.base_names_fp,
                        layers_base: n as u32,
                    });
                    base_lease_guard = Some(b_lease);
                    extended_state = Some((n, loaded, suffix_data, suffix_vis, suffix_axioms, suffix_unexposed));
                    break;
                }
            }
        }

        let (
            start_mod,
            set_data,
            visibility_lines,
            mut st,
            mut info,
            from_added,
            from_inst,
            mut lazy_modules,
            mut lazy_consts,
            mut const_index,
            mut repeated,
            mut alike_repeated,
            mut module_recs,
            mut wf_map,
            mut structural_map,
        ) = if let Some((n, loaded, suffix_data, suffix_vis, suffix_axioms, suffix_unexposed)) = extended_state {
            startup_phase("cache module data", &mut phase);
            if std::env::var_os("LEAP_LOG_STARTUP").is_some() {
                eprintln!("  deps_snapshot: extended base prefix {n}/{} modules", set.modules.len());
            }
            let set_data = loaded.set_data.extend(&suffix_data);
            let mut visibility_lines = loaded.visibility_lines;
            visibility_lines.extend(suffix_vis);
            let mut partial_axioms = loaded.partial_axioms;
            {
                let mut scratch = crate::name::Names::new();
                for (offset, axioms) in suffix_axioms.iter().enumerate() {
                    let k = (n + offset) as u32;
                    for j in axioms {
                        let nm = crate::info::name(&mut scratch, j);
                        partial_axioms.push((k, crate::kernel::worker::wire_name(&scratch, nm)));
                    }
                }
            }
            let mut unexposed_defs = loaded.unexposed_defs;
            for (offset, defs) in suffix_unexposed.into_iter().enumerate() {
                if !defs.is_empty() {
                    unexposed_defs.insert((n + offset) as u32, defs.into());
                }
            }
            on_module_data(&partial_axioms, &unexposed_defs, set_data.is_module_flags());
            write_snapshot_file(
                temp.join(SET_PARTIAL_AXIOMS),
                bincode::serialize(&partial_axioms).expect("the set's partial axiom exports"),
            )?;
            write_snapshot_file(
                temp.join(SET_UNEXPOSED_DEFS),
                bincode::serialize(&unexposed_defs).expect("the set's unexposed definitions"),
            )?;
            drop(partial_axioms);
            drop(unexposed_defs);
            let mut st = crate::env::Store::empty();
            st.names = loaded.names;
            let info = loaded.info;
            let from_added = info.added_len();
            let from_inst = info.instances.len();
            let mut lazy_modules = loaded.raw.modules;
            lazy_modules.reserve(set.modules.len() - n);
            let mut module_recs = loaded.raw.module_recs;
            module_recs.reserve(set.modules.len() - n);
            (
                n,
                set_data,
                visibility_lines,
                st,
                info,
                Some(from_added),
                Some(from_inst),
                lazy_modules,
                loaded.raw.consts,
                loaded.raw.const_index,
                loaded.raw.repeated,
                loaded.raw.alike_repeated,
                module_recs,
                loaded.raw.wf_map,
                loaded.raw.structural_map,
            )
        } else {
            let (raw_set_data, visibility_lines, raw_partial_axioms, raw_unexposed_defs) = set.snapshot_module_data();
            let set_data = super::deps::SetDataBin::from_slice(&raw_set_data);
            drop(raw_set_data);
            startup_phase("cache module data", &mut phase);
            let mut st = crate::env::Store::empty();
            // Partial axiom exports from each module's ModuleData (no constant decoding needed).
            let mut partial_axioms = Vec::new();
            {
                let mut scratch = crate::name::Names::new();
                for (k, axioms) in raw_partial_axioms.iter().enumerate() {
                    for j in axioms {
                        let n = crate::info::name(&mut scratch, j);
                        partial_axioms.push((k as u32, crate::kernel::worker::wire_name(&scratch, n)));
                    }
                }
            }
            let unexposed_defs: crate::kernel::worker::HiddenByModule = raw_unexposed_defs
                .into_iter()
                .enumerate()
                .filter_map(|(k, defs)| (!defs.is_empty()).then(|| (k as u32, crate::kernel::worker::HiddenNames::from(defs))))
                .collect();
            on_module_data(&partial_axioms, &unexposed_defs, set_data.is_module_flags());
            write_snapshot_file(
                temp.join(SET_PARTIAL_AXIOMS),
                bincode::serialize(&partial_axioms).expect("the set's partial axiom exports"),
            )?;
            write_snapshot_file(
                temp.join(SET_UNEXPOSED_DEFS),
                bincode::serialize(&unexposed_defs).expect("the set's unexposed definitions"),
            )?;
            drop(partial_axioms);
            drop(unexposed_defs);
            drop(raw_partial_axioms);
            // Apply `head.jsonl` (renamed for the set's auxiliary declarations) before module records.
            let mut info = crate::info::Info::default();
            {
                let mut scratch = crate::name::Names::new();
                let pairs = set_data.all_renames(&mut scratch);
                let renaming = super::equiv::RecordRenaming::new(&scratch, &pairs);
                let head = std::fs::read_to_string(set.dir.join("head.jsonl")).expect("the set's head.jsonl");
                let head: String = head
                    .lines()
                    .filter(|l| !l.is_empty())
                    .map(|l| renaming.apply(crate::json::from_str_deep(l).expect("a head.jsonl record")).to_string() + "\n")
                    .collect();
                info.load_bytes(&mut st.names, head.as_bytes(), crate::info::ALWAYS, "head.jsonl");
            }
            (
                0,
                set_data,
                visibility_lines,
                st,
                info,
                None,
                None,
                Vec::with_capacity(set.modules.len()),
                Vec::new(),
                Vec::new(),
                Vec::new(),
                FxHashSet::default(),
                Vec::with_capacity(set.modules.len()),
                FxHashMap::default(),
                FxHashMap::default(),
            )
        };

        let base_repeated_len = repeated.len();
        let empty_renames = FxHashMap::default();
        on_phase("Preparing startup snapshot (indexing declarations and metadata)...");
        const BATCH: usize = 256;
        for (base_k, chunk) in set.modules[start_mod..].chunks(BATCH).enumerate() {
            let start_k = start_mod + base_k * BATCH;
            let loaded = super::par::map(chunk, |module| {
                let a = module.open();
                let (const_off, const_len, _) = a.place(Section::Constants).unwrap_or_else(|e| panic!("{}: {e}", module.header.module));
                let sec = super::const_section::ConstSection::of_artifact(&a)
                    .unwrap_or_else(|e| panic!("{}: random-access constants section: {e}", module.header.module));
                sec.prefault_index();
                let rec_bytes = a.section(Section::Records).unwrap_or_else(|e| panic!("{}: {e}", module.header.module)).to_vec();
                (a, const_off as u64, const_len as u64, rec_bytes)
            });
            for (offset_k, ((a, const_off, const_len, rec_bytes), module)) in loaded.into_iter().zip(chunk.iter()).enumerate() {
                let k = start_k + offset_k;
                lazy_modules.push((module.hash, const_off, const_len));
                let sec = super::const_section::ConstSection::of_artifact(&a)
                    .unwrap_or_else(|e| panic!("{}: random-access constants section: {e}", module.header.module));
                let mut memo = super::const_section::DecodeMemo::default();
                let mut sink = super::const_section::MutStoreSink { st: &mut st, persist: false, renamed: &empty_renames };
                for i in 0..sec.const_count() {
                    let (name_id, lparams) = sec.const_name_and_lparams(i);
                    let name = sec.decode_name(name_id, &mut sink, &mut memo);
                    // Independent imports may prove the same theorem with different dependencies.
                    // Preserve each row so the importing module can select the last subsuming proof.
                    let idx = lazy_consts.len() as u32;
                    let name_idx = name.0 as usize;
                    if name_idx >= const_index.len() {
                        const_index.resize(name_idx + 1, u32::MAX);
                    }
                    let prev = std::mem::replace(&mut const_index[name_idx], idx);
                    if prev != u32::MAX {
                        repeated.push([prev, idx]);
                    }
                    lazy_consts.push((name, k as u32, i as u32, lparams));
                }
                for i in 0..sec.wf_count() {
                    let name = sec.decode_name(sec.wf_name_id(i), &mut sink, &mut memo);
                    wf_map.insert((name, k as u32), (k as u32, i as u32));
                }
                for i in 0..sec.structural_count() {
                    let name = sec.decode_name(sec.structural_name_id(i), &mut sink, &mut memo);
                    structural_map.insert((name, k as u32), (k as u32, i as u32));
                }
                module_recs.push(crate::env::ModuleRec { hash: 0, bounds: [0, 0, 0, 0, 0, 0, 0, lazy_consts.len() as u32] });
                info.load_bytes(&mut st.names, &rec_bytes, k as u32, &module.header.module);
            }
        }
        startup_phase("cache lazy index & metadata", &mut phase);
        update_alike_repeated(
            &mut alike_repeated,
            |m| set.modules[m as usize].open(),
            &lazy_consts,
            &repeated,
            base_repeated_len,
        );
        let mut alike_repeated_list: Vec<Name> = alike_repeated.into_iter().collect();
        alike_repeated_list.sort_unstable_by_key(|n| n.0);
        startup_phase("cache alike repeated", &mut phase);
        let wf_lazy: Vec<_> = wf_map.into_iter().map(|((n, owner), (m, i))| (n, m, i, owner)).collect();
        let structural_lazy: Vec<_> = structural_map.into_iter().map(|((n, owner), (m, i))| (n, m, i, owner)).collect();
        let modules_txt: String = set.names().map(|n| format!("{n}\n")).collect();
        let imports_txt: String = set.imports().iter()
            .map(|is| is.iter().map(|(j, f)| format!("{j}{f}")).collect::<Vec<_>>().join(" ") + "\n").collect();
        let visibility_jsonl: String = visibility_lines.into_iter().map(|l| l + "\n").collect();
        let export_format = format!("leap-artifact-{}\n", crate::artifact::hex(&crate::artifact::toolchain()));
        let env_names = st.names.len() as u32;
        on_phase("Preparing startup snapshot (writing cache)...");
        let fallback_artifacts = set.dir.join("artifacts");
        let stamp = {
            let spec = crate::env::LazyDepsSpec {
                fallback_artifacts_dir: &fallback_artifacts,
                modules: &lazy_modules,
                consts: &lazy_consts,
                wf_lazy: &wf_lazy,
                structural_lazy: &structural_lazy,
                const_index: &const_index,
                module_recs: &module_recs,
                repeated: &repeated,
                alike_repeated: &alike_repeated_list,
                modules_txt: &modules_txt,
                imports_txt: &imports_txt,
                visibility_jsonl: &visibility_jsonl,
                export_format: &export_format,
            };
            crate::env::save_lazy_deps(temp, &st.names, env_names, &spec)?
        };
        drop((lazy_modules, lazy_consts, wf_lazy, structural_lazy, const_index, module_recs, repeated, alike_repeated_list, modules_txt, imports_txt, visibility_jsonl, export_format));
        let crate::env::Store { names, .. } = st;
        info.save_snapshot_view(names, from_added.zip(from_inst), temp, stamp)?;
        if let Some(meta) = &base_prefix_meta {
            write_snapshot_file(
                temp.join(BASE_PREFIX_META),
                bincode::serialize(meta).expect("serialize base prefix metadata"),
            )?;
        }
        drop(base_lease_guard);
        write_snapshot_file(temp.join(SET_DATA), set_data.as_bytes())?;
        for (file, listed) in [(super::deps::LOSSY_MODULES, lossy_modules.to_vec()), (super::deps::CONVERTED_MODULES, set.converted_modules())] {
            if listed.is_empty() { continue; }
            write_snapshot_file(temp.join(file), listed.join("\n") + "\n")?;
        }
        startup_phase("cache snapshot write", &mut phase);
        Ok(())
    }).map_err(|e| snapshot_error(&lease.path, e))?;
    let target = std::fs::canonicalize(&lease.path).map_err(|e| snapshot_error(&lease.path, e))?;
    let target = crate::elab::lean_meta::writable_snapshot(&target, lease.is_bundled())?;
    if !std::fs::read_link(snap).is_ok_and(|p| p == target) {
        let link = snap.with_extension(format!("{}.tmp", leap_sys::fs::unique_name()));
        std::os::unix::fs::symlink(target, &link).map_err(|e| snapshot_error(&link, e))?;
        let publish = || {
            if snap.is_dir() && !snap.is_symlink() { std::fs::remove_dir_all(snap)?; }
            std::fs::rename(&link, snap)
        };
        publish().map_err(|e| {
            let _ = std::fs::remove_file(&link);
            snapshot_error(snap, e)
        })?;
    }
    lease.try_published().map_err(|e| snapshot_error(&lease.path, e))?;
    Ok(lease)
}

/// A mapped `Section::Constants` slice whose underlying `File` has already been closed, so
/// scanning thousands of modules never exhausts the process's open-file descriptor limit.
struct MappedConstSection {
    map: memmap2::Mmap,
    range: std::ops::Range<usize>,
    layout: super::const_section::ConstSectionLayout,
}

impl MappedConstSection {
    fn from_artifact(a: crate::artifact::Artifact) -> Self {
        let layout = *super::const_section::ConstSection::of_artifact(&a)
            .unwrap_or_else(|e| panic!("{}: random-access constants section: {e}", a.header.module));
        let (map, range) = a
            .into_section_prefix(crate::artifact::Section::Constants)
            .unwrap_or_else(|e| panic!("{e}"));
        Self { map, range, layout }
    }

    #[inline]
    fn section(&self) -> super::const_section::ConstSection<'_> {
        super::const_section::ConstSection::from_layout(&self.map[self.range.clone()], self.layout)
    }
}

/// For each repeated name that gained a slot in the suffix of `set.modules` (`repeated[base_repeated_len..]`),
/// check whether all of its dependency slots are mutually subsuming theorems ([`crate::env::alike_theorems`]).
/// Entries carried over from a base snapshot for names without a new slot stay untouched.
fn update_alike_repeated(
    alike: &mut FxHashSet<crate::name::Name>,
    open_module: impl Fn(u32) -> crate::artifact::Artifact,
    lazy_consts: &[(crate::name::Name, u32, u32, u32)],
    repeated: &[[u32; 2]],
    base_repeated_len: usize,
) {
    if repeated.len() == base_repeated_len {
        return;
    }
    let mut dirty = FxHashSet::default();
    for &[_, next] in &repeated[base_repeated_len..] {
        dirty.insert(lazy_consts[next as usize].0);
    }
    for name in &dirty {
        alike.remove(name);
    }
    let mut by_name: FxHashMap<crate::name::Name, Vec<u32>> = FxHashMap::default();
    for &[prev, next] in repeated {
        let name = lazy_consts[next as usize].0;
        if dirty.contains(&name) {
            by_name.entry(name).or_insert_with(|| vec![prev]).push(next);
        }
    }
    // Equal universe parameter count is necessary for `alike_theorems` and costs no artifact reads.
    let candidates: Vec<(crate::name::Name, Vec<u32>)> = by_name
        .into_iter()
        .filter(|(_, slots)| {
            let lp = lazy_consts[slots[0] as usize].3;
            slots[1..].iter().all(|&s| lazy_consts[s as usize].3 == lp)
        })
        .collect();
    if candidates.is_empty() {
        return;
    }
    let mut needed_mods = FxHashSet::default();
    for (_, slots) in &candidates {
        for &s in slots {
            needed_mods.insert(lazy_consts[s as usize].1);
        }
    }
    // Open and map one module at a time, closing each `File` immediately so peak open FDs stays O(1).
    let opened: FxHashMap<u32, MappedConstSection> = needed_mods
        .into_iter()
        .map(|m| (m, MappedConstSection::from_artifact(open_module(m))))
        .collect();
    let chunks: Vec<&[(crate::name::Name, Vec<u32>)]> = candidates.chunks(64).collect();
    let verified: Vec<Vec<crate::name::Name>> = super::par::map(&chunks, |chunk| {
        let empty_renames = FxHashMap::default();
        let mut scratch = crate::env::Store::empty();
        let mut memos: FxHashMap<u32, super::const_section::DecodeMemo> = FxHashMap::default();
        let mut out = Vec::new();
        for (name, slots) in *chunk {
            let all_thms = slots.iter().all(|&s| {
                let (_, mod_idx, const_idx, _) = lazy_consts[s as usize];
                opened[&mod_idx].section().kind_tag(const_idx as usize) == crate::env::Kind::THEOREM
            });
            if !all_thms {
                continue;
            }
            let decode = |s: u32, scratch: &mut crate::env::Store, memos: &mut FxHashMap<u32, super::const_section::DecodeMemo>| {
                let (_, mod_idx, const_idx, _) = lazy_consts[s as usize];
                let sec = opened[&mod_idx].section();
                let memo = memos.entry(mod_idx).or_default();
                let mut sink = super::const_section::MutStoreSink { st: scratch, persist: false, renamed: &empty_renames };
                sec.decode_const(const_idx as usize, Some(mod_idx), &mut sink, memo)
            };
            let first = decode(slots[0], &mut scratch, &mut memos);
            let same = slots[1..].iter().all(|&s| {
                let other = decode(s, &mut scratch, &mut memos);
                crate::env::alike_theorems(&scratch, &first, &other)
            });
            if same {
                out.push(*name);
            }
        }
        out
    });
    for names in verified {
        alike.extend(names);
    }
}

pub(super) const KERNEL_SECTIONS_FILE: &str = "sections.bin";

/// Encode `(index: u32 LE, hash: [u8; 32])` for every module in replay order so later sets can load or extend the image.
pub(super) fn encode_kernel_sections_pairs(sections: &[(u32, crate::artifact::Hash)]) -> Vec<u8> {
    let mut out = Vec::with_capacity(sections.len() * 36);
    for &(k, hash) in sections {
        out.extend_from_slice(&k.to_le_bytes());
        out.extend_from_slice(&hash);
    }
    out
}

/// Decode `sections.bin` into `(index, hash)` pairs in the image's recorded replay order.
pub(super) fn decode_kernel_sections(bytes: &[u8]) -> Option<Vec<(u32, crate::artifact::Hash)>> {
    if bytes.len() % 36 != 0 { return None; }
    let mut out = Vec::with_capacity(bytes.len() / 36);
    for chunk in bytes.chunks_exact(36) {
        let k = u32::from_le_bytes(chunk[..4].try_into().ok()?);
        let hash: crate::artifact::Hash = chunk[4..36].try_into().ok()?;
        out.push((k, hash));
    }
    Some(out)
}

/// Whether `recorded` is a bijection onto `(0..n)` matching `placed[k].hash` for every `k < n`.
fn matches_kernel_prefix(recorded: &[(u32, crate::artifact::Hash)], placed: &[crate::kernel::worker::SectionAt], n: usize) -> bool {
    if recorded.len() != n { return false; }
    let mut seen = vec![false; n];
    for &(k, hash) in recorded {
        let idx = k as usize;
        if idx >= n || std::mem::replace(&mut seen[idx], true) || placed[idx].hash != hash {
            return false;
        }
    }
    true
}

/// Read the recorded replay order of a published kernel image directory covering `placed[..n]`, falling back
/// to sequential `0..n` when an older image has no `sections.bin`.
fn read_kernel_sections(dir: &Path, placed: &[crate::kernel::worker::SectionAt], n: usize) -> Option<Vec<(u32, crate::artifact::Hash)>> {
    match std::fs::read(dir.join(KERNEL_SECTIONS_FILE)) {
        Ok(bytes) => {
            let secs = decode_kernel_sections(&bytes)?;
            matches_kernel_prefix(&secs, placed, n).then_some(secs)
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            Some((0..n).map(|k| (k as u32, placed[k].hash)).collect())
        }
        Err(_) => None,
    }
}

/// Find the longest already-published prefix `kernel.image` covering `set.modules[..n]` (`0 < n < total`) in `source`'s
/// snapshot cache or `$LEAP_TOOLCHAIN/snapshots`. Holds a non-blocking shared lease on a cache entry while the caller
/// extends it so concurrent pruning cannot remove the base image.
fn find_base_kernel_image(
    set: &super::deps::DependencySet,
    source: &Path,
    placed: &[crate::kernel::worker::SectionAt],
) -> Option<(std::path::PathBuf, Vec<(u32, crate::artifact::Hash)>, Option<std::fs::File>)> {
    let total = set.modules.len();
    if total <= 1 {
        return None;
    }
    let root = super::cache::cache_root(source);
    let keys = KernelImageKeys::dependencies();
    let mut best: Option<(std::path::PathBuf, Vec<(u32, crate::artifact::Hash)>, Option<std::fs::File>)> = None;
    let consider = |best: &mut Option<(std::path::PathBuf, Vec<(u32, crate::artifact::Hash)>, Option<std::fs::File>)>,
                    path: std::path::PathBuf, secs: Vec<(u32, crate::artifact::Hash)>, lease: Option<std::fs::File>| {
        let n = secs.len();
        if n > 0 && n < total && path.is_file() && best.as_ref().is_none_or(|(_, b, _)| n > b.len()) {
            *best = Some((path, secs, lease));
        }
    };
    let mut roots = vec![root.clone()];
    if source.file_name() == Some(std::ffi::OsStr::new("ws-snapshots")) {
        let base_root = super::cache::cache_root(&crate::elab::lean_meta::cache_dir());
        if base_root != root {
            roots.push(base_root);
        }
    }
    if let Some(layers) = set.layers {
        for layer_len in [layers.base, layers.toolchain] {
            if layer_len == 0 || layer_len >= total {
                continue;
            }
            let layer_key = keys.key(&super::deps::DependencySet::key_of(
                set.modules[..layer_len].iter().map(|m| &m.hash),
            ));
            for search_root in &roots {
                if let Some((dir, lease)) = super::cache::try_lease_existing(search_root, &layer_key)
                    && let Some(secs) = read_kernel_sections(&dir, placed, layer_len)
                {
                    consider(&mut best, dir.join("kernel.image"), secs, Some(lease));
                }
            }
            // Also in the read-only home cache of a run that caches apart from it.
            for bundled_root in super::cache::bundled_snapshot_roots() {
                let dir = bundled_root.join(&layer_key);
                if super::cache::snapshot_complete(&dir, &layer_key)
                    && let Some(secs) = read_kernel_sections(&dir, placed, layer_len)
                {
                    consider(&mut best, dir.join("kernel.image"), secs, None);
                }
            }
        }
    }
    if let Ok(entries) = std::fs::read_dir(&root) {
        for entry in entries.flatten() {
            let name = entry.file_name();
            let Some(key) = name.to_str() else { continue };
            if !keys.matches(key) {
                continue;
            }
            let Some((dir, lease)) = super::cache::try_lease_existing(&root, key) else { continue };
            let sections_path = dir.join(KERNEL_SECTIONS_FILE);
            let Ok(meta) = std::fs::metadata(&sections_path) else { continue };
            let byte_len = meta.len() as usize;
            if byte_len == 0 || byte_len % 36 != 0 {
                continue;
            }
            let n = byte_len / 36;
            if n >= total || best.as_ref().is_some_and(|(_, b, _)| n <= b.len()) {
                continue;
            }
            // The image of the set's first n modules: its key is theirs, which binds their artifacts, so a prefix whose kernel
            // sections match but whose modules differ otherwise is not taken.
            if key == keys.key(&super::deps::DependencySet::key_of(set.modules[..n].iter().map(|m| &m.hash)))
                && let Ok(bytes) = std::fs::read(&sections_path)
                && let Some(secs) = decode_kernel_sections(&bytes)
                && matches_kernel_prefix(&secs, placed, n)
            {
                consider(&mut best, dir.join("kernel.image"), secs, Some(lease));
            }
        }
    }
    // The bootstrap writer can extend only a compact prefix with unchanged slots. The live
    // projection path also handles workspace captures with gaps or a different module order.
    if source.file_name() == Some(std::ffi::OsStr::new("ws-snapshots"))
        && let Some(base) = set.layers.map(|l| l.base).filter(|&n| n < total)
        && best.as_ref().is_none_or(|(_, secs, _)| secs.len() < total - 1)
    {
        let dep_sections: Vec<_> = placed[..base].iter().enumerate().map(|(k, at)| (k as u32, at.hash)).collect();
        let base_artifacts = super::deps::DependencySet::key_of(set.modules[..base].iter().map(|m| &m.hash));
        let wanted = set.modules[base..].iter().map(|m| (m.header.module.as_str(), Some(m.hash))).collect();
        let min_matches = best.as_ref().map_or(0, |(_, secs, _)| secs.len().saturating_sub(base)) + 1;
        if let Some(pre) = super::checkpoint::find_ws_kernel(source, &dep_sections, &base_artifacts, &wanted, min_matches)
            && pre.sections.len() < total
            && matches_kernel_prefix(&pre.sections, placed, pre.sections.len())
            && pre.manifest.modules.iter().all(|entry| {
                let m = &set.modules[entry.index as usize];
                m.header.module == entry.name && m.hash == entry.artifact
            })
        {
            consider(&mut best, pre.dir.join("kernel.image"), pre.sections, Some(pre.lease_file));
        }
    }
    // The entry that an image is extended from is used, as one that serves a build is: the cache lets go of the others first.
    if let Some((path, _, Some(_))) = &best
        && let Some(dir) = path.parent()
        && let (Some(root), Some(key)) = (dir.parent(), dir.file_name().and_then(|n| n.to_str()))
    {
        super::cache::touch_lease(root, key);
    }
    best
}

/// The dependencies' kernel image: the replay of their dependency set's kernel sections in order, which
/// [`install_dependencies`] maps. The image is kept in the build cache for this kernel, keyed by the sections' hashes in
/// order; when missing, a kernel worker of its own makes it. Lanes share it from the process they are forked from.
/// In-flight (or cached) preparation of the dependencies' kernel image, started right after `Modules::load_cached`
/// so cold `kernel.image` replay overlaps with parser/runtime loading on another core.
enum KernelImagePrep {
    /// An image that has most of the set's modules or all, the few it lacks, which the build's kernel replays over it, and the names of the
    /// modules that it has beside the set's.
    Projected(DependencyImage, Vec<(usize, crate::kernel::worker::SectionAt)>, Vec<String>),
    /// Shared lease already acquired at hit-check time so concurrent pruning cannot evict `kernel.image`
    /// before [`KernelImagePrep::finish`] uses it.
    Cached(super::cache::Lease, Vec<crate::kernel::worker::SectionAt>),
    Building(std::thread::JoinHandle<DependencyImage>),
}

impl KernelImagePrep {
    fn is_cached(&self) -> bool {
        !matches!(self, Self::Building(_))
    }

    fn finish(self) -> DependencyImage {
        match self {
            Self::Projected(image, ..) => image,
            Self::Building(bg) => bg.join().expect("prepare the dependencies' kernel image"),
            Self::Cached(mut lease, placed) => {
                lease.published();
                let sections = read_kernel_sections(&lease.path, &placed, placed.len())
                    .unwrap_or_else(|| placed.iter().enumerate().map(|(k, at)| (k as u32, at.hash)).collect());
                DependencyImage { lease, sections }
            }
        }
    }
}

pub(super) fn try_read_dep_kernel_sections(
    set_key: &crate::artifact::Hash,
    module_count: usize,
    source: &Path,
) -> Option<Vec<(u32, crate::artifact::Hash)>> {
    let key = KernelImageKeys::dependencies().key(set_key);
    let (dir, _lease) = if let Some(lease) = super::cache::Lease::try_acquire_bundled(&key) {
        (lease.path.clone(), None)
    } else {
        let root = super::cache::cache_root(source);
        let (dir, lease) = super::cache::try_lease_existing(&root, &key)?;
        (dir, Some(lease))
    };
    let bytes = std::fs::read(dir.join(KERNEL_SECTIONS_FILE)).ok()?;
    let secs = decode_kernel_sections(&bytes)?;
    (secs.len() == module_count).then_some(secs)
}

/// Build the expected kernel section replay order for `placed` over an optional base prefix replay order
/// `base_secs`, shared between [`try_start_live_ws_replay`] and [`expected_ws_dep_kernel_sections`].
fn merge_base_dep_order(
    placed: &[crate::kernel::worker::SectionAt],
    base_secs: Option<&[(u32, crate::artifact::Hash)]>,
) -> Vec<(u32, crate::artifact::Hash)> {
    let mut order: Vec<(u32, crate::artifact::Hash)> =
        placed.iter().enumerate().map(|(k, at)| (k as u32, at.hash)).collect();
    if let Some(base) = base_secs {
        let start = base.len();
        if start > 0 && start < order.len() {
            order[..start].copy_from_slice(base);
        }
    }
    order
}

/// Compute the kernel section replay order for a workspace-prefix dependency set (`ws-sets/`) when its
/// `ws-snapshots/<key>-image` has not been materialized on disk, matching [`try_start_live_ws_replay`]'s exact
/// `recorded_order` (`base_secs` followed by sequential suffix sections).
fn expected_ws_dep_kernel_sections(
    set: &super::deps::DependencySet,
    source: &Path,
) -> Option<Vec<(u32, crate::artifact::Hash)>> {
    if set.modules.is_empty() {
        return None;
    }
    let placed = place_kernel_sections(set);
    let base = find_base_kernel_image(set, source, &placed);
    Some(merge_base_dep_order(&placed, base.as_ref().map(|(_, secs, _)| secs.as_slice())))
}

struct PackedKernelPlan {
    image: DependencyImage,
    /// The modules of the image that the set does not have.
    unused: Vec<String>,
    sections: Vec<(u32, crate::artifact::Hash)>,
    slots: (Vec<u32>, u32),
    replay: Vec<(usize, crate::kernel::worker::SectionAt)>,
    bound_extra: Vec<(usize, crate::artifact::Hash)>,
}

/// A workspace capture omits leaves. Give missing modules fresh slots after the entire image,
/// including unselected modules and gaps, in the dependency set's topological order.
fn project_kernel_slots<'a>(
    base: usize,
    mut end: u32,
    entries: &[super::checkpoint::WsKernelManifestEntry],
    wanted: impl Iterator<Item = (&'a str, crate::artifact::Hash, crate::artifact::Hash)>,
) -> Option<(Vec<u32>, u32, Vec<usize>)> {
    let by_name: FxHashMap<_, _> = entries.iter().map(|m| (m.name.as_str(), m)).collect();
    if by_name.len() != entries.len() { return None; }
    let mut slots: Vec<u32> = (0..base as u32).collect();
    let mut missing = Vec::new();
    for (name, artifact, hash) in wanted {
        if let Some(image) = by_name.get(name) {
            if image.artifact != artifact || image.kernel_hash != hash { return None; }
            slots.push(image.index);
        } else {
            missing.push(slots.len());
            slots.push(end);
            end = end.checked_add(1)?;
        }
    }
    Some((slots, end, missing))
}

/// A projected module's direct imports must already be in the image. Only the replayed
/// modules (sorted by dependency index) may depend on other replayed modules.
fn projection_is_closed(imports: &[Vec<(usize, &'static str)>], base: usize, missing: &[usize]) -> bool {
    (base..imports.len()).all(|k| {
        missing.binary_search(&k).is_ok() || imports[k].iter().all(|(j, _)| missing.binary_search(j).is_err())
    })
}

/// The cached dependency image that has the most of the modules `wanted`, at least `min_matches`, of those the workspace may take
/// ([`super::checkpoint::find_dep_kernel`]).
fn dependency_kernel(
    toolchain: &[(u32, crate::artifact::Hash)],
    toolchain_artifacts: &crate::artifact::Hash,
    wanted: &FxHashMap<&str, Option<crate::artifact::Hash>>,
    extra: &FxHashMap<&str, crate::artifact::Hash>,
    min_matches: usize,
    source: &Path,
) -> Option<super::checkpoint::PreselectedWsKernel> {
    // The sets whose derived files a get took, in this run's cache and the home cache it reads.
    let downloaded = || {
        let mut sets = super::dependency_cache::downloaded_sets(&crate::elab::lean_meta::cache_dir())?;
        if let Some(home) = crate::elab::lean_meta::cache_base_dir() {
            sets.extend(super::dependency_cache::downloaded_sets(&home)?);
        }
        Ok(sets)
    };
    super::checkpoint::find_dep_kernel(source, toolchain, toolchain_artifacts, wanted, extra, min_matches, &downloaded)
}

/// Extend the cached image that has the most of SET's modules by the others, into a cache entry of its own that a projection finds by
/// its manifest: a package beside Mathlib leaves Mathlib's downloaded image as it is, whose replay would need all its kernel sections.
/// Whether there is one now; none is made when an image of the set's first modules, which `prepare_dependency_image` extends, has as many.
fn extend_dependency_image(
    set: &super::deps::DependencySet,
    layout: &Layout,
    program_extra: &[(super::deps::Module, bool)],
    placed: &[crate::kernel::worker::SectionAt],
    artifacts: &super::artifacts::Artifacts,
    modules: &crate::modules::Modules,
    source: &Path,
) -> std::io::Result<bool> {
    let Some(base) = set.layers.map(|l| l.toolchain).filter(|&n| n > 0 && n < set.modules.len()) else { return Ok(false) };
    let suffix = &set.modules[base..];
    let toolchain: Vec<_> = placed[..base].iter().enumerate().map(|(k, at)| (k as u32, at.hash)).collect();
    let toolchain_artifacts = super::deps::DependencySet::key_of(set.modules[..base].iter().map(|m| &m.hash));
    let wanted = suffix.iter().map(|m| (m.header.module.as_str(), Some(m.hash)))
        .chain(layout.names[set.modules.len() + program_extra.len()..].iter().map(|name| (name.as_str(), None))).collect();
    let extra = program_extra.iter().map(|(m, _)| (m.header.module.as_str(), m.hash)).collect();
    let Some(image) = dependency_kernel(&toolchain, &toolchain_artifacts, &wanted, &extra, 1, source) else { return Ok(false) };
    let Some((slots, _, missing)) = project_kernel_slots(
        base, next_image_slot(&image.sections), &image.manifest.modules,
        suffix.iter().zip(&placed[base..]).map(|(m, at)| (m.header.module.as_str(), m.hash, at.hash)),
    ) else { return Ok(false) };
    if missing.is_empty() { return Ok(true); }
    let prefix = find_base_kernel_image(set, source, placed).map_or(base, |(_, sections, _)| sections.len());
    if set.modules.len() - missing.len() <= prefix || !projection_is_closed(&layout.imports[..set.modules.len()], base, &missing) {
        return Ok(false);
    }
    let mut hash = blake3::Hasher::new_derive_key("leap extended dependency kernel image");
    hash.update(image.cache_key.as_bytes());
    for &k in &missing { hash.update(&set.modules[k].hash); }
    let key = KernelImageKeys::dependencies().key(hash.finalize().as_bytes());
    super::cache::touch_lease(&super::cache::cache_root(source), &image.cache_key);
    let failed = |e| snapshot_error(&super::cache::cache_root(source).join(&key), e);
    let mut lease = super::cache::Lease::try_acquire(source, &key).map_err(failed)?;
    let mut refused = false;
    let made = lease.try_prepare_snapshot(|staging| {
        use crate::kernel::worker::BuildKernel;
        let sections = artifacts.extension_sections(placed, modules, &image.sections, &missing, &slots);
        // Return freed startup allocations before the replay worker starts using memory.
        crate::elab::return_freed_memory();
        let written = BuildKernel::start().map_err(std::io::Error::other)?
            .extend_bootstrap_image(&staging.join("kernel.image"), sections, (image.dir.join("kernel.image"), image.sections.clone()))
            .map_err(build_image_error)?;
        let Some(order) = written else {
            refused = true;
            return Err(std::io::Error::other("the kernel refused the image to extend"));
        };
        let mut manifest = image.manifest.clone();
        manifest.modules.extend(missing.iter().map(|&k| super::checkpoint::WsKernelManifestEntry {
            index: slots[k],
            name: set.modules[k].header.module.clone(),
            artifact: set.modules[k].hash,
            kernel_hash: placed[k].hash,
        }));
        write_snapshot_file(staging.join(KERNEL_SECTIONS_FILE), encode_kernel_sections_pairs(&order))?;
        write_snapshot_file(staging.join(super::checkpoint::WS_MANIFEST_FILE), bincode::serialize(&manifest).map_err(std::io::Error::other)?)
    });
    if refused { return Ok(false); }
    made.map_err(failed)?;
    lease.try_published().map_err(failed)?;
    Ok(true)
}

/// Project a cached kernel image (`ws-kernels/` for a workspace-prefix set, or `snapshots/*-image-<version>`
/// for a dependency set such as a project importing a subset of Mathlib) onto `set`'s compact elaborator layout,
/// translating module indices only at kernel entry via `sources.image_slots`. For `--run-main`, any `program_extra`
/// module already present in the image with matching artifact/kernel hashes and image-bound direct imports is bound
/// to its existing image slot instead of replaying or disqualifying the image.
fn packed_kernel_image_plan(
    set: &super::deps::DependencySet,
    layout: &Layout,
    program_extra: &[(super::deps::Module, bool)],
    cache_source: &Path,
    is_ws_set: bool,
) -> Option<PackedKernelPlan> {
    let layers = set.layers?;
    let base = if is_ws_set { layers.base } else { layers.toolchain };
    let suffix = set.modules.get(base..)?;
    if suffix.is_empty() { return None; }
    let sections = set.modules.iter().enumerate().map(|(k, m)| {
        let (_, _, hash) = m.directory.place(crate::artifact::Section::Kernel).ok()?;
        Some((k as u32, hash))
    }).collect::<Option<Vec<_>>>()?;
    let base_artifacts = super::deps::DependencySet::key_of(set.modules[..base].iter().map(|m| &m.hash));
    let full_deps = set.modules.len() + program_extra.len();
    let wanted = suffix.iter().map(|m| (m.header.module.as_str(), Some(m.hash)))
        .chain(layout.names[full_deps..].iter().map(|name| (name.as_str(), None))).collect();
    let extra_by_name: FxHashMap<&str, crate::artifact::Hash> = program_extra.iter()
        .map(|(m, _)| (m.header.module.as_str(), m.hash)).collect();
    let (touch_root, pre) = if is_ws_set {
        let source = crate::elab::lean_meta::cache_dir();
        let min_matches = super::checkpoint::workspace_projection_min_matches(suffix.len());
        let pre = super::checkpoint::find_ws_kernel(&source, &sections[..base], &base_artifacts, &wanted, min_matches)?;
        (super::cache::ws_kernel_root(&source), pre)
    } else {
        let min_matches = if program_extra.is_empty() { super::checkpoint::workspace_projection_min_matches(suffix.len()) } else { suffix.len() };
        let pre = dependency_kernel(&sections[..base], &base_artifacts, &wanted, &extra_by_name, min_matches, cache_source)?;
        (super::cache::cache_root(cache_source), pre)
    };
    let (mut slots, mut end, missing) = project_kernel_slots(
        base, next_image_slot(&pre.sections), &pre.manifest.modules,
        suffix.iter().zip(&sections[base..]).map(|(m, &(_, hash))| (m.header.module.as_str(), m.hash, hash)),
    )?;
    if !missing.is_empty() {
        // Prefer an exact snapshot. An installed module cannot import one absent from its image.
        if try_read_dep_kernel_sections(&set.key(), set.modules.len(), cache_source).is_some() {
            return None;
        }
        if !projection_is_closed(&layout.imports[..set.modules.len()], base, &missing) {
            return None;
        }
    }
    let mut bound_extra = Vec::new();
    if !program_extra.is_empty() {
        debug_assert!(missing.is_empty(), "program_extra projection requires all base dependencies in the image");
        let by_name: FxHashMap<&str, &super::checkpoint::WsKernelManifestEntry> =
            pre.manifest.modules.iter().map(|m| (m.name.as_str(), m)).collect();
        if by_name.len() != pre.manifest.modules.len() {
            return None;
        }
        let mut in_image = vec![false; full_deps];
        in_image[..set.modules.len()].fill(true);
        for (idx, (dep_mod, _)) in program_extra.iter().enumerate() {
            let k = set.modules.len() + idx;
            let (_, _, kernel_hash) = dep_mod.directory.place(crate::artifact::Section::Kernel).ok()?;
            let imports_in_image = layout.imports[k].iter().all(|&(j, _)| in_image.get(j).copied().unwrap_or(false));
            if let Some(entry) = by_name.get(dep_mod.header.module.as_str()) {
                if entry.artifact != dep_mod.hash || entry.kernel_hash != kernel_hash || !imports_in_image {
                    return None;
                }
                slots.push(entry.index);
                in_image[k] = true;
                bound_extra.push((k, kernel_hash));
            } else {
                slots.push(end);
                end = end.checked_add(1)?;
            }
        }
    }
    let replay = missing.into_iter().map(|k| {
        let m = &set.modules[k];
        let (offset, len, hash) = m.directory.place(crate::artifact::Section::Kernel).ok()?;
        Some((k, crate::kernel::worker::SectionAt { path: m.path.clone(), offset: offset as u64, len: len as u64, hash }))
    }).collect::<Option<Vec<_>>>()?;
    if std::env::var_os("LEAP_LOG_STARTUP").is_some() {
        eprintln!(
            "  kernel.image: projected {}/{} modules from {}, replaying {}, bound extra {}",
            suffix.len() - replay.len(),
            pre.manifest.modules.len(),
            pre.cache_key,
            replay.len(),
            bound_extra.len(),
        );
    }
    super::cache::touch_lease(&touch_root, &pre.cache_key);
    let lease = super::cache::Lease::reader(pre.dir, pre.lease_file);
    let image = DependencyImage { lease, sections: pre.sections };
    let own: FxHashSet<&str> = suffix.iter().map(|m| m.header.module.as_str()).collect();
    let unused = pre.manifest.modules.into_iter().map(|m| m.name).filter(|name| !own.contains(name.as_str())).collect();
    Some(PackedKernelPlan { image, unused, sections, slots: (slots, end), replay, bound_extra })
}

fn next_image_slot(sections: &[(u32, crate::artifact::Hash)]) -> u32 {
    sections.iter().map(|&(idx, _)| idx + 1).max().unwrap_or(0)
}

#[allow(clippy::too_many_arguments)]
fn packed_kernel_image(
    set: &super::deps::DependencySet,
    layout: &Layout,
    program_extra: &[(super::deps::Module, bool)],
    cache_source: &Path,
    is_ws_set: bool,
    sources: &mut crate::kernel::worker::KernelSources,
    artifacts: &mut super::artifacts::Artifacts,
    bound_extra: &mut Vec<(usize, crate::artifact::Hash)>,
) -> Option<KernelImagePrep> {
    let plan = packed_kernel_image_plan(set, layout, program_extra, cache_source, is_ws_set)?;
    // A workspace's image with modules to replay is taken before this, by the builds that use it.
    if is_ws_set && !plan.replay.is_empty() { return None; }
    for (k, hash) in plan.sections { artifacts.set_kernel(k as usize, hash); }
    sources.image_slots = Some(plan.slots);
    *bound_extra = plan.bound_extra;
    Some(KernelImagePrep::Projected(plan.image, plan.replay, plan.unused))
}

/// Keep the recovery log in elaborator indices. Only registration and kernel requests use image slots.
pub(super) fn replay_projected_modules(cx: &mut Cx, replay: Vec<(usize, crate::kernel::worker::SectionAt)>) {
    if replay.is_empty() { return; }
    let meta = &mut cx.e.m;
    let sources = &mut meta.root_kernels.sources;
    let modules = meta.modules.as_ref().expect("the build's modules");
    let kernel = meta.kernel.as_mut().expect("the build's kernel");
    for (k, at) in replay {
        let mut native = cx.artifacts.native(k, modules);
        let mapped = sources.image_module(native.clone());
        let registration = (mapped.index, mapped.name.clone());
        kernel.register_modules(std::slice::from_ref(&registration)).expect("register a workspace dependency");
        kernel.import_cached_section(mapped, at.clone())
            .unwrap_or_else(|e| match crate::artifact::hash_of(&at.path) {
                Some(artifact) if kernel.alive() => super::partial::refused(&artifact, Some(&native.name), &e),
                _ => panic!("replaying workspace dependency {}: {e}", native.name),
            });
        sources.registered.push(registration);
        meta.kernel_replayed.push((native.index, at.clone(), true));
        native.partial_axioms.clear();
        sources.imported.push((native, at, true));
    }
}

fn place_kernel_sections(set: &super::deps::DependencySet) -> Vec<crate::kernel::worker::SectionAt> {
    use crate::artifact::Section;
    let mut placed = Vec::with_capacity(set.modules.len());
    for module in &set.modules {
        let (offset, len, hash) = module.directory.place(Section::Kernel).unwrap_or_else(|e| panic!("{}: {e}", module.header.module));
        placed.push(crate::kernel::worker::SectionAt { path: module.path.clone(), offset: offset as u64, len: len as u64, hash });
    }
    placed
}

/// A dependency kernel image's manifest data: the toolchain's module count and artifacts' identity, and each other
/// module's slot, name, artifact and kernel section hash.
pub(super) type DepManifestMeta = (usize, crate::artifact::Hash, Vec<(u32, String, crate::artifact::Hash, crate::artifact::Hash)>);

fn dep_manifest_meta_for(
    set: &super::deps::DependencySet,
    placed: &[crate::kernel::worker::SectionAt],
) -> Option<DepManifestMeta> {
    set.layers.filter(|l| l.toolchain > 0 && l.toolchain < set.modules.len()).map(|l| {
        let entries = set.modules[l.toolchain..]
            .iter()
            .enumerate()
            .map(|(i, m)| {
                let k = l.toolchain + i;
                (k as u32, m.header.module.clone(), m.hash, placed[k].hash)
            })
            .collect();
        (l.toolchain, super::deps::DependencySet::key_of(set.modules[..l.toolchain].iter().map(|m| &m.hash)), entries)
    })
}

struct DeferredDepKernelReplay {
    key: String,
    source: std::path::PathBuf,
    base_lease: Option<std::fs::File>,
    base_image: (std::path::PathBuf, Vec<(u32, crate::artifact::Hash)>),
    placed: Vec<crate::kernel::worker::SectionAt>,
    suffix_registered: Vec<(u32, String)>,
    suffix_imported: Vec<(crate::kernel::worker::NativeModule, crate::kernel::worker::SectionAt)>,
    recorded_order: Vec<(u32, crate::artifact::Hash)>,
    manifest_meta: Option<DepManifestMeta>,
}

pub(super) struct DetachedDepKernelWrite {
    worker_pid: u32,
    _staging: super::cache::WsDepStaging,
    image: std::path::PathBuf,
    source: std::path::PathBuf,
    key: String,
    sections: Vec<(u32, crate::artifact::Hash)>,
    manifest_meta: Option<DepManifestMeta>,
}

/// Allow for in-memory encoding and the final sync of a multi-gigabyte file between visible writes.
const IMAGE_WRITE_IDLE_LIMIT: std::time::Duration = std::time::Duration::from_secs(30);

pub(super) struct ImageWrite<'a> {
    pub(super) image: &'a Path,
    pub(super) worker_pid: u32,
}

impl ImageWrite<'_> {
    fn is_done_with_alive(&self, alive: bool) -> bool {
        self.image.exists() || self.image.with_extension("err").exists() || !alive
    }

    pub(super) fn is_done(&self, kernel: &mut Option<crate::kernel::worker::BuildKernel>) -> bool {
        let alive = kernel.as_mut()
            .is_some_and(|k| k.worker_pid() == Some(self.worker_pid) && k.alive());
        self.is_done_with_alive(alive)
    }

    fn wait_while_growing(
        &self,
        mut is_done: impl FnMut(&Self) -> bool,
        mut poll: impl FnMut() -> std::time::Duration,
    ) -> bool {
        let tmp = super::checkpoint::staged_tmp_path(self.image, self.worker_pid);
        let mut bytes = 0;
        let mut last_growth = std::time::Duration::ZERO;
        loop {
            output::check();
            if output::skip_cache_writes() { return false; }
            if is_done(self) { return true; }
            let elapsed = poll();
            if let Ok(meta) = std::fs::metadata(&tmp) && meta.len() > bytes {
                bytes = meta.len();
                last_growth = elapsed;
            } else if elapsed.saturating_sub(last_growth) >= IMAGE_WRITE_IDLE_LIMIT {
                // A rename between the completion check and stat also removes the temporary file.
                return is_done(self);
            }
        }
    }

    pub(super) fn wait(&self, kernel: &mut Option<crate::kernel::worker::BuildKernel>, out: &Path) -> bool {
        let start = std::time::Instant::now();
        let mut notified = false;
        self.wait_while_growing(|w| w.is_done(kernel), || {
            std::thread::sleep(std::time::Duration::from_millis(5));
            let elapsed = start.elapsed();
            if !notified && elapsed >= std::time::Duration::from_millis(250) {
                notified = true;
                if let Ok(mut f) = std::fs::File::options().create(true).append(true).open(out.join("progress.jsonl")) {
                    let _ = std::io::Write::write_all(&mut f, b"{\"phase\":\"save-ws-kernel\"}\n");
                }
            }
            elapsed
        })
    }
}

impl DetachedDepKernelWrite {
    pub(super) fn progress(&self) -> ImageWrite<'_> {
        ImageWrite { image: &self.image, worker_pid: self.worker_pid }
    }

    /// Keep a stalled write's staging directory alive until the caller stops its kernel worker.
    pub(super) fn finish_bounded(
        self,
        kernel: &mut Option<crate::kernel::worker::BuildKernel>,
        out: &Path,
    ) -> Option<Self> {
        if !self.progress().wait(kernel, out) {
            return Some(self);
        }
        self.finish(kernel);
        None
    }

    pub(super) fn finish(self, kernel: &mut Option<crate::kernel::worker::BuildKernel>) {
        let wait_res = if let Some(k) = kernel.as_mut()
            && k.worker_pid() == Some(self.worker_pid)
            && k.alive()
        {
            k.await_restage(&self.image)
        } else if self.image.exists() {
            Ok(())
        } else {
            Err("kernel worker exited before finishing image restage".into())
        };
        output::check();
        if output::skip_cache_writes() { return; }
        match wait_res {
            Ok(()) if self.image.exists() => {
                if let Err(e) = publish_staged_dep_kernel_image(
                    &self.source,
                    &self.key,
                    &self.image,
                    &self.sections,
                    self.manifest_meta.as_ref(),
                ) {
                    output::cache_failure(&super::cache::cache_root(&self.source).join(&self.key), e);
                }
            }
            Ok(()) => {
                eprintln!("workspace dependency kernel image skipped: staging image missing");
            }
            Err(msg) => {
                eprintln!("workspace dependency kernel image skipped: {msg}");
            }
        }
    }
}

/// Publish a staged workspace-prefix dependency kernel image under nonblocking cache admission:
/// skips cleanly with `Ok(false)` (leaving no partial snapshot) if a concurrent build holds the
/// cache lock or maker slot.
fn publish_staged_dep_kernel_image(
    source: &Path,
    key: &str,
    image: &Path,
    sections: &[(u32, crate::artifact::Hash)],
    manifest_meta: Option<&DepManifestMeta>,
) -> std::io::Result<bool> {
    publish_dep_kernel_image(source, key, sections, manifest_meta, |dst| {
        std::fs::hard_link(image, dst).or_else(|_| std::fs::rename(image, dst))
    })
}

fn publish_dep_kernel_image(
    source: &Path,
    key: &str,
    sections: &[(u32, crate::artifact::Hash)],
    manifest_meta: Option<&DepManifestMeta>,
    install: impl FnOnce(&Path) -> std::io::Result<()>,
) -> std::io::Result<bool> {
    let Some(mut lease) = super::cache::Lease::try_acquire_nonblocking(source, key)? else {
        return Ok(false);
    };
    let prepared = lease.try_prepare_snapshot_nonblocking(|staging| {
        install(&staging.join("kernel.image"))?;
        let section_bytes = encode_kernel_sections_pairs(sections);
        std::fs::write(staging.join(KERNEL_SECTIONS_FILE), &section_bytes)?;
        if let Some((dep_count, base_artifacts, entries)) = manifest_meta
            && sections.len() >= *dep_count
        {
            let manifest = super::checkpoint::build_dep_kernel_manifest(
                *dep_count,
                &sections[..*dep_count],
                base_artifacts,
                entries.iter().cloned(),
            );
            if let Ok(mb) = bincode::serialize(&manifest) {
                let _ = std::fs::write(staging.join(super::checkpoint::WS_MANIFEST_FILE), &mb);
            }
        }
        Ok(())
    })?;
    if !prepared {
        return Ok(false);
    }
    lease.try_published()?;
    Ok(true)
}

fn try_cached_ws_bootstrap(
    set: &super::deps::DependencySet,
    placed: &[crate::kernel::worker::SectionAt],
    source: &Path,
) -> Option<DependencyImage> {
    let key = KernelImageKeys::dependencies().key(&set.key());
    let mut lease = super::cache::Lease::try_acquire_bundled(&key)
        .or_else(|| super::cache::Lease::try_acquire_existing(source, &key))?;
    lease.published();
    let sections = read_kernel_sections(&lease.path, placed, placed.len())
        .unwrap_or_else(|| placed.iter().enumerate().map(|(k, at)| (k as u32, at.hash)).collect());
    Some(DependencyImage { lease, sections })
}

/// For single-module workspace-prefix builds that have a cached base prefix image but not yet the
/// workspace dependency kernel image, replay the workspace suffix directly in the live kernel worker
/// instead of spawning a separate worker to write and reload a ~1 GB bootstrap image before elaboration.
/// Once replay finishes, `StartWriteImage` writes the reusable `ws-snapshots/<key>-image-<abi>`
/// concurrently with elaboration.
#[allow(clippy::too_many_arguments)]
fn try_start_live_ws_replay(
    kernel: &mut crate::kernel::worker::BuildKernel,
    set: &super::deps::DependencySet,
    layout: &Layout,
    placed: &[crate::kernel::worker::SectionAt],
    partial_axioms: &[(u32, crate::kernel::worker::WireName)],
    unexposed_defs: &crate::kernel::worker::HiddenByModule,
    modules: &crate::modules::Modules,
    source: &Path,
    preselected_base: Option<(std::path::PathBuf, Vec<(u32, crate::artifact::Hash)>, Option<std::fs::File>)>,
) -> Option<DeferredDepKernelReplay> {
    let key = KernelImageKeys::dependencies().key(&set.key());
    let (base_path, base_secs, base_lease) = preselected_base.or_else(|| find_base_kernel_image(set, source, placed))?;
    let start = base_secs.len();
    if start == 0 || start >= placed.len() {
        return None;
    }
    let suffix_bytes: u64 = placed[start..].iter().map(|at| at.len).sum();
    if suffix_bytes > leap_sys::memory::available_memory() / 4 {
        return None;
    }
    let manifest_meta = dep_manifest_meta_for(set, placed);
    let sections = super::artifacts::bootstrap_sections_from(
        &layout.names,
        &layout.imports,
        partial_axioms,
        unexposed_defs,
        placed,
        modules,
        start,
    );
    let recorded_order = merge_base_dep_order(placed, Some(&base_secs));
    let suffix_registered: Vec<(u32, String)> = sections.sections[start..]
        .iter()
        .map(|(m, _)| (m.index, m.name.clone()))
        .collect();
    let suffix_imported: Vec<(crate::kernel::worker::NativeModule, crate::kernel::worker::SectionAt)> =
        sections.sections[start..]
            .iter()
            .map(|(m, at)| {
                (
                    crate::kernel::worker::NativeModule {
                        index: m.index,
                        name: m.name.clone(),
                        imports: m.imports.clone(),
                        partial_axioms: Vec::new(),
                        expose_all: m.expose_all,
                        expose_private_of: m.expose_private_of.clone(),
                        unexposed_defs: Default::default(),
                    },
                    at.clone(),
                )
            })
            .collect();
    let base_image = (base_path, base_secs);
    kernel
        .load_and_replay_bootstrap_async(Some(base_image.clone()), sections, recorded_order.clone())
        .unwrap_or_else(|e| panic!("starting live workspace kernel replay: {e}"));
    Some(DeferredDepKernelReplay {
        key,
        source: source.to_path_buf(),
        base_lease,
        base_image,
        placed: placed.to_vec(),
        suffix_registered,
        suffix_imported,
        recorded_order,
        manifest_meta,
    })
}

pub(super) fn build_dep_kernel_image_from_placed(
    artifacts: &super::artifacts::Artifacts,
    modules: &crate::modules::Modules,
    source: &Path,
    key: &str,
    placed: &[crate::kernel::worker::SectionAt],
    manifest_meta: Option<DepManifestMeta>,
    partial_axioms_len: Option<usize>,
) -> DependencyImage {
    let sections = match partial_axioms_len {
        Some(len) => artifacts.bootstrap_sections_prefix(placed, modules, len),
        None => artifacts.bootstrap_sections(placed, modules),
    };
    prepare_dependency_image(source, key, placed, |staging| {
        write_dependency_image(staging, sections, None, manifest_meta).map_err(build_image_error)
    }).unwrap_or_else(|e| output::fatal("prepare dependency kernel image", e))
}

/// The build installs its dependencies from the published image. Let the lease remove any partial
/// snapshot before reporting a required write failure, including when preparation runs in a thread.
fn prepare_dependency_image(
    source: &Path,
    key: &str,
    placed: &[crate::kernel::worker::SectionAt],
    write_image: impl FnOnce(&Path) -> std::io::Result<()>,
) -> std::io::Result<DependencyImage> {
    let mut lease = super::cache::Lease::try_acquire(source, key)
        .map_err(|e| snapshot_error(&super::cache::cache_root(source).join(key), e))?;
    lease.try_prepare_snapshot(write_image).map_err(|e| snapshot_error(&lease.path, e))?;
    lease.try_published().map_err(|e| snapshot_error(&lease.path, e))?;
    let sections = read_kernel_sections(&lease.path, placed, placed.len())
        .unwrap_or_else(|| placed.iter().enumerate().map(|(k, at)| (k as u32, at.hash)).collect());
    Ok(DependencyImage { lease, sections })
}

/// A build restarts a lost worker. A reported internal failure or write error must reach
/// the caller after the snapshot lease cleans up. The editor reports all three errors.
fn build_image_error(error: crate::kernel::worker::BootstrapImageError) -> std::io::Error {
    use crate::kernel::worker::BootstrapImageError;
    match error {
        BootstrapImageError::Kernel(e) => panic!("writing the dependencies' kernel image: {e}"),
        BootstrapImageError::Internal(e) | BootstrapImageError::Write(e) => std::io::Error::other(e),
    }
}

fn write_dependency_image(
    staging: &Path,
    sections: crate::kernel::worker::BootstrapSections,
    base: Option<(std::path::PathBuf, Vec<(u32, crate::artifact::Hash)>)>,
    manifest_meta: Option<DepManifestMeta>,
) -> Result<(), crate::kernel::worker::BootstrapImageError> {
    use crate::kernel::worker::{BootstrapImageError, BuildKernel};
    let mut kernel = BuildKernel::start()?;
    let recorded_order = kernel.write_bootstrap_image(&staging.join("kernel.image"), sections, base)?;
    write_snapshot_file(staging.join(KERNEL_SECTIONS_FILE), encode_kernel_sections_pairs(&recorded_order))
        .map_err(|e| BootstrapImageError::Write(e.to_string()))?;
    if let Some((dep_count, base_artifacts, entries)) = manifest_meta
        && recorded_order.len() >= dep_count && !output::skip_cache_writes()
    {
        let manifest = super::checkpoint::build_dep_kernel_manifest(
            dep_count,
            &recorded_order[..dep_count],
            &base_artifacts,
            entries.into_iter(),
        );
        if let Ok(mb) = bincode::serialize(&manifest) {
            let path = staging.join(super::checkpoint::WS_MANIFEST_FILE);
            if let Err(e) = std::fs::write(&path, mb) {
                let _ = std::fs::remove_file(&path);
                output::cache_failure(&path, e);
            }
        }
    }
    Ok(())
}

/// Record live-replayed bootstrap suffix sections in `kernel_replayed` in replay order so
/// `kernel_replayed.len()` matches the worker's `replayed_count` across subsequent freezes and forks.
pub(crate) fn seed_live_replayed_suffix(
    kernel_replayed: &mut Vec<(u32, crate::kernel::worker::SectionAt, bool)>,
    suffix: &[(crate::kernel::worker::NativeModule, crate::kernel::worker::SectionAt)],
) {
    kernel_replayed.extend(suffix.iter().map(|(m, at)| (m.index, at.clone(), true)));
}

/// Persist a ~0.5–1 GiB workspace-prefix kernel image only when the replayed workspace suffix is
/// large enough (or actually stalled startup long enough) that amortizing the multi-second image
/// serialization + fsync pays off on subsequent edits.
pub(crate) const LIVE_WS_RESTAGE_MIN_SUFFIX: usize = 256;
const LIVE_WS_RESTAGE_MIN_AWAIT: std::time::Duration = std::time::Duration::from_secs(2);

fn should_start_live_ws_restage(
    allow_restage: bool,
    suffix_len: usize,
    await_elapsed: std::time::Duration,
) -> bool {
    allow_restage
        && (suffix_len >= LIVE_WS_RESTAGE_MIN_SUFFIX || await_elapsed >= LIVE_WS_RESTAGE_MIN_AWAIT)
}

/// Skip materializing a full dependency `kernel.image` after an incremental dependency build when
/// the next build can either project the cached prefix image or live-replay the small suffix in memory.
/// Projects with many own modules (`>= MIN_WS_KERNEL_IMAGE_MODULES`) still capture an exact dependency
/// image so workspace-prefix images can build over it.
fn should_skip_dep_kernel_save(own_modules: usize, dep_cached: usize, dep_new: usize) -> bool {
    let dep_total = dep_cached.saturating_add(dep_new);
    own_modules < super::checkpoint::MIN_WS_KERNEL_IMAGE_MODULES
        && (dep_cached >= super::checkpoint::workspace_projection_min_matches(dep_total)
            || (dep_cached > 0
                && dep_new < super::checkpoint::MIN_WS_KERNEL_IMAGE_MODULES
                && dep_total < LIVE_WS_RESTAGE_MIN_SUFFIX))
}

fn finish_live_ws_bootstrap(
    cx: &mut Cx,
    replay: DeferredDepKernelReplay,
    bootstrap_lease: &mut Option<DependencyImage>,
    base_lease_slot: &mut Option<std::fs::File>,
    allow_restage: bool,
) -> Option<DetachedDepKernelWrite> {
    let await_start = std::time::Instant::now();
    let await_res = cx.e.m.kernel.as_mut().expect("the build's kernel").await_bootstrap_image();
    let await_elapsed = await_start.elapsed();
    if let Err(e) = await_res {
        eprintln!("workspace prefix kernel image unreadable ({e}); rebuilding dependencies' kernel image");
        // A live replay can also fail in its suffix. Discard the leased base
        // only if the kernel refuses that image on its own.
        let (path, sections) = replay.base_image;
        let sources = &cx.e.m.root_kernels.sources;
        let hidden = sources.image_hidden(cx.artifacts.unexposed_defs(), &sections);
        let kernel = cx.e.m.kernel.as_mut().expect("the build's kernel");
        if kernel.alive() && kernel.load_bootstrap_image(&path, sections, hidden).is_err() && kernel.alive() {
            let removed = match replay.base_lease {
                Some(file) => super::cache::Lease::reader(path.parent().unwrap().to_path_buf(), file).discard_refused(),
                None => Err(std::io::Error::other("read-only bundled snapshot")),
            };
            if let Err(e) = removed {
                output::image_warning(&path, e);
            }
        }
        let modules = cx.e.m.modules.as_ref().expect("the build's modules");
        let dep_img = build_dep_kernel_image_from_placed(
            &cx.artifacts,
            modules,
            &replay.source,
            &replay.key,
            &replay.placed,
            replay.manifest_meta,
            None,
        );
        *bootstrap_lease = install_dependencies(cx, dep_img);
        return None;
    }
    // Retain the base-image lease for the full build independently of optional background publication.
    *base_lease_slot = replay.base_lease;
    let kernel = cx.e.m.kernel.as_mut().expect("the build's kernel");
    let suffix_len = replay.suffix_imported.len();
    if std::env::var_os("LEAP_LOG_STARTUP").is_some() {
        eprintln!(
            "  kernel.image: live-replayed {suffix_len} modules over {} (await {:.1} ms)",
            replay.base_image.1.len(),
            await_elapsed.as_secs_f64() * 1000.0,
        );
    }
    cx.e.m.root_kernels.sources.image = Some(replay.base_image);
    cx.e.m.root_kernels.sources.registered.extend(replay.suffix_registered);
    seed_live_replayed_suffix(&mut cx.e.m.kernel_replayed, &replay.suffix_imported);
    cx.e.m.root_kernels.sources.imported.extend(replay.suffix_imported.into_iter().map(|(m, at)| (m, at, true)));
    cx.e.m.root_kernels.sources.partial_axioms = cx.artifacts.partial_axioms().to_vec();
    cx.e.m.root_kernels.sources.unexposed_defs = cx.artifacts.unexposed_defs().clone();
    cx.e.m.root_kernels.sources.trust_log = kernel.trust_log_path().map(std::path::Path::to_path_buf);

    if output::skip_cache_writes() || !should_start_live_ws_restage(allow_restage, suffix_len, await_elapsed) {
        return None;
    }

    // Stage outside the pruned `ws-snapshots` root (on the same filesystem) with an exclusive lock
    // so `cache::prune` never touches it and future runs sweep any staging dir left by an aborted build.
    let worker_pid = kernel.worker_pid()?;
    let staging = super::cache::WsDepStaging::create(&replay.source)
        .inspect_err(|e| output::cache_failure(&super::cache::cache_root(&replay.source), e)).ok()?;
    let image = staging.dir.join("kernel.image");
    match kernel.start_restage(&image) {
        Ok(snapshot_sections) => Some(DetachedDepKernelWrite {
            worker_pid,
            _staging: staging,
            image,
            source: replay.source,
            key: replay.key,
            sections: if snapshot_sections.len() == replay.recorded_order.len() {
                snapshot_sections
            } else {
                replay.recorded_order
            },
            manifest_meta: replay.manifest_meta,
        }),
        Err(e) => {
            eprintln!("workspace dependency kernel image restage skipped: {e}");
            None
        }
    }
}
/// Capture everything needed to stage a dependency image on this thread or a background thread.
/// The worker decides whether the prefix loads. Both indexes use the order it actually wrote.
fn dependency_image_writer(
    set: &super::deps::DependencySet,
    source: &Path,
    placed: &[crate::kernel::worker::SectionAt],
    sections: crate::kernel::worker::BootstrapSections,
) -> impl FnOnce(&Path) -> Result<(), crate::kernel::worker::BootstrapImageError> + use<> {
    let manifest_meta = dep_manifest_meta_for(set, placed);
    let (base, base_lease) = match find_base_kernel_image(set, source, placed) {
        Some((path, order, lease)) => (Some((path, order)), lease),
        None => (None, None),
    };
    move |staging| {
        let _base_lease = base_lease;
        write_dependency_image(staging, sections, base, manifest_meta)
    }
}

#[allow(clippy::too_many_arguments)]
fn start_prepare_dependencies(
    artifacts: &mut super::artifacts::Artifacts,
    modules: &crate::modules::Modules,
    set: &super::deps::DependencySet,
    layout: &Layout,
    program_extra: &[(super::deps::Module, bool)],
    source: &Path,
    allow_project: bool,
    sources: &mut crate::kernel::worker::KernelSources,
    bound_extra: &mut Vec<(usize, crate::artifact::Hash)>,
    replay_notice: Option<std::path::PathBuf>,
) -> KernelImagePrep {
    use crate::artifact::Section;
    let mut placed = Vec::with_capacity(set.modules.len());
    for (k, module) in set.modules.iter().enumerate() {
        let (offset, len, hash) = module.directory.place(Section::Kernel).unwrap_or_else(|e| panic!("{}: {e}", module.header.module));
        artifacts.set_kernel(k, hash);
        placed.push(crate::kernel::worker::SectionAt { path: module.path.clone(), offset: offset as u64, len: len as u64, hash });
    }
    let key = KernelImageKeys::dependencies().key(&set.key());
    if let Some(lease) = super::cache::Lease::try_acquire_bundled(&key)
        .or_else(|| super::cache::Lease::try_acquire_existing(source, &key))
    {
        return KernelImagePrep::Cached(lease, placed);
    }
    if allow_project
        && let Some(projected) = packed_kernel_image(set, layout, program_extra, source, false, sources, artifacts, bound_extra)
    {
        return projected;
    }
    if allow_project
        && extend_dependency_image(set, layout, program_extra, &placed, artifacts, modules, source).unwrap_or_else(|e| output::fatal("prepare dependency kernel image", e))
        && let Some(projected) = packed_kernel_image(set, layout, program_extra, source, false, sources, artifacts, bound_extra)
    {
        return projected;
    }
    let replay_count = set.modules.len().saturating_sub(set.layers.map_or(0, |l| l.toolchain));
    let sections = artifacts.bootstrap_sections(&placed, modules);
    let write_image = dependency_image_writer(set, source, &placed, sections);
    let source_bg = source.to_path_buf();
    let bg = std::thread::spawn(move || {
        let _notice = ReplayNoticeGuard::arm(replay_notice, replay_count);
        prepare_dependency_image(&source_bg, &key, &placed, |staging| write_image(staging).map_err(build_image_error))
            .unwrap_or_else(|e| output::fatal("prepare dependency kernel image", e))
    });
    KernelImagePrep::Building(bg)
}

/// [`prepare_dependencies`] once the image that is on its way is here, or is not to come: when standard input ends.
fn prepare_coming_image(cx: &mut Cx, set: &Path, layout: &Layout, source: &Path) {
    let set = super::deps::DependencySet::load(set);
    eprintln!("prepared but for the kernel image");
    let _ = std::io::copy(&mut std::io::stdin().lock(), &mut std::io::sink());
    eprintln!("the kernel image is here");
    prepare_dependencies(cx, &set, layout, source).unwrap_or_else(|e| output::fatal("prepare dependency kernel image", e));
}

/// The language server's: the image of SET for its base, the modules to replay over it ([`replay_projected_modules`]), and the names of those
/// it has beside the set's. LAYOUT is the set's, with the names of the workspace's own modules after it, none of which the image has. As a build it takes the exact one, else one that has all of its modules but a few or can be extended
/// to ([`packed_kernel_image`], [`extend_dependency_image`]), else makes the exact one.
pub(super) fn prepare_dependencies(cx: &mut Cx, set: &super::deps::DependencySet, layout: &Layout, source: &Path)
    -> std::io::Result<(DependencyImage, Vec<(usize, crate::kernel::worker::SectionAt)>, Vec<String>)>
{
    use crate::artifact::Section;
    let mut placed = Vec::with_capacity(set.modules.len());
    for (k, module) in set.modules.iter().enumerate() {
        let (offset, len, hash) = module.directory.place(Section::Kernel).unwrap_or_else(|e| panic!("{}: {e}", module.header.module));
        cx.artifacts.set_kernel(k, hash);
        placed.push(crate::kernel::worker::SectionAt { path: module.path.clone(), offset: offset as u64, len: len as u64, hash });
    }
    // The set's identities also bind the import flags and export forms used when checking each section.
    let key = KernelImageKeys::dependencies().key(&set.key());
    if super::cache::Lease::try_acquire_bundled(&key).or_else(|| super::cache::Lease::try_acquire_existing(source, &key)).is_none() {
        let modules = cx.e.m.modules.as_ref().expect("the build's modules");
        let sources = &mut cx.e.m.root_kernels.sources;
        let mut projected = packed_kernel_image(set, layout, &[], source, false, sources, &mut cx.artifacts, &mut Vec::new());
        if projected.is_none() && extend_dependency_image(set, layout, &[], &placed, &cx.artifacts, modules, source)? {
            projected = packed_kernel_image(set, layout, &[], source, false, sources, &mut cx.artifacts, &mut Vec::new());
        }
        if let Some(KernelImagePrep::Projected(image, replay, unused)) = projected { return Ok((image, replay, unused)); }
    }
    prepare_dependency_image(source, &key, &placed, |staging| {
        let modules = cx.e.m.modules.as_ref().expect("the build's modules");
        let sections = cx.artifacts.bootstrap_sections(&placed, modules);
        let write_image = dependency_image_writer(set, source, &placed, sections);
        // Return freed startup allocations before the replay worker starts using memory.
        crate::elab::return_freed_memory();
        use crate::kernel::worker::BootstrapImageError;
        write_image(staging).map_err(|e| match e {
            BootstrapImageError::Kernel(e) => std::io::Error::other(format!("kernel worker: {e}")),
            BootstrapImageError::Internal(e) | BootstrapImageError::Write(e) => std::io::Error::other(e),
        })
    }).map(|image| (image, Vec::new(), Vec::new()))
}

/// The dependencies' kernel image in the build cache and the kernel sections it replays.
pub(super) struct DependencyImage {
    pub(super) lease: super::cache::Lease,
    pub(super) sections: Vec<(u32, crate::artifact::Hash)>,
}

/// Keep the private recovery file for import roots and worker restarts even
/// if publication fails or the published image is pruned.
pub(super) struct RecoveryImage {
    source: std::path::PathBuf,
    store: std::path::PathBuf,
    partial_axioms_len: usize,
    staging: Option<super::cache::WsDepStaging>,
}

impl RecoveryImage {
    pub(super) fn new(dir: &Path, source: &Path, artifacts: &super::artifacts::Artifacts) -> Self {
        Self { source: source.to_path_buf(), store: dir.join("artifacts"), partial_axioms_len: artifacts.partial_axioms().len(), staging: None }
    }

    /// Evict only the refused entry. A projection may have a different
    /// order or extra modules, so publish under the replay's own key.
    fn repair(
        &self,
        refused: super::cache::Lease,
        artifacts: &super::artifacts::Artifacts,
        path: &Path,
        sections: &[(u32, crate::artifact::Hash)],
    ) -> std::io::Result<()> {
        refused.discard_refused()?;
        let (hash, manifest) = artifacts.recovery_key();
        let key = KernelImageKeys::dependencies().key(&hash);
        if !publish_dep_kernel_image(&self.source, &key, sections, manifest.as_ref(), |dst| std::fs::hard_link(path, dst))? {
            return Err(std::io::Error::other("cache busy"));
        }
        Ok(())
    }

    /// Reuse a toolchain only if its recorded order matches the requested
    /// sections. The worker replays from zero if it rejects that prefix too.
    fn rebuild(
        &mut self,
        artifacts: &super::artifacts::Artifacts,
        modules: &crate::modules::Modules,
        kernel: &mut crate::kernel::worker::BuildKernel,
        notice: Option<std::path::PathBuf>,
    ) -> (std::path::PathBuf, Vec<(u32, crate::artifact::Hash)>) {
        use super::cache::Lease;
        let source = crate::elab::lean_meta::cache_dir();
        let placed = artifacts.recovery_sections(&self.store);
        let prefix = artifacts.toolchain_prefix().and_then(|(len, hash)| {
            let key = KernelImageKeys::dependencies().key(&hash);
            let lease = Lease::try_acquire_bundled(&key).or_else(|| Lease::try_acquire_existing(&source, &key))?;
            Some((lease, len))
        });
        let base = prefix.as_ref().and_then(|(lease, len)| {
            let sections = read_kernel_sections(&lease.path, &placed, *len)?;
            Some((lease.path.join("kernel.image"), sections))
        });
        let bootstrap = artifacts.bootstrap_sections_prefix(&placed, modules, self.partial_axioms_len);
        let replay_count = placed.len().saturating_sub(artifacts.toolchain_prefix().map_or(0, |(len, _)| len));
        let _notice = ReplayNoticeGuard::arm(notice, replay_count);
        let staging = super::cache::WsDepStaging::create(&self.source)
            .unwrap_or_else(|e| output::fatal("create dependency image staging directory", e));
        let path = staging.dir.join("kernel.image");
        let sections = kernel.write_bootstrap_image(&path, bootstrap, base)
            .unwrap_or_else(|e| output::fatal("rebuild dependency kernel image", build_image_error(e)));
        self.staging = Some(staging);
        (path, sections)
    }
}

/// Install the dependencies in the build's kernel from their image ([`prepare_dependencies`]).
#[must_use = "retain the image lease for as long as the kernel can reopen it"]
pub(super) fn install_dependencies(cx: &mut Cx, image: DependencyImage) -> Option<DependencyImage> {
    let path = image.lease.path.join("kernel.image");
    let sections = &image.sections;
    let kernel = cx.e.m.kernel.as_mut().expect("the build's kernel");
    let sources = &mut cx.e.m.root_kernels.sources;
    let load = if kernel.has_pending_bootstrap() {
        kernel.await_bootstrap_image()
    } else {
        let hidden = sources.image_hidden(cx.artifacts.unexposed_defs(), sections);
        kernel.load_bootstrap_image(&path, sections.clone(), hidden)
    };
    let lease = match load {
        Ok(()) => {
            sources.image = Some((path, sections.clone()));
            Some(image)
        }
        Err(e) => {
            eprintln!("dependency kernel image unreadable ({e}); replaying dependencies");
            sources.image_slots = None;
            let modules = cx.e.m.modules.as_ref().expect("the build's modules");
            let notice = cx.replay_notice.clone();
            let (path, sections) = cx.recovery_image.rebuild(&cx.artifacts, modules, kernel, notice);
            let hidden = sources.image_hidden(cx.artifacts.unexposed_defs(), &sections);
            kernel.load_bootstrap_image(&path, sections.clone(), hidden)
                .unwrap_or_else(|e| output::fatal("load rebuilt dependency kernel image", std::io::Error::other(e)));
            let refused = image.lease.path.join("kernel.image");
            if let Err(e) = cx.recovery_image.repair(image.lease, &cx.artifacts, &path, &sections) {
                output::image_warning(&refused, e);
            }
            sources.image = Some((path, sections));
            None
        }
    };
    sources.partial_axioms = cx.artifacts.partial_axioms().to_vec();
    sources.unexposed_defs = cx.artifacts.unexposed_defs().clone();
    sources.trust_log = kernel.trust_log_path().map(Path::to_path_buf);
    lease
}

/// Load the bootstrap set's declarations into a separate expression store and environment sharing `names`,
/// for builtin parser initializers and `ParserDescr` compilation when `e.m.env` starts without `Lean`.
fn load_parser_bootstrap(set: super::deps::DependencySet, names: &mut crate::name::Names) -> (crate::expr::Exprs, crate::env::Env) {
    let mut st = crate::env::Store::empty();
    st.names = std::mem::take(names);
    let mut consts = Vec::new();
    for module in set.modules {
        let artifact = module.open_whole();
        let bytes = artifact.section(crate::artifact::Section::Constants).expect("parser bootstrap constants");
        let (next, cs) = crate::ingest::read_module(st, bytes);
        st = next;
        consts.extend(cs);
    }
    *names = st.names;
    (st.ex, crate::env::Env::new(consts))
}

/// Stock's build of the project's modules: what the equivalence check compares a built module with, and what stands
/// in for a module that fails or differs.
pub(super) struct Reference {
    /// Stock's export and elaboration data, per module.
    export: std::path::PathBuf,
    meta: std::path::PathBuf,
    /// Stock's parser entries of each module not yet built.
    parse: rustc_hash::FxHashMap<String, crate::parse::state::Module>,
    /// Stock's visibility row of each module not yet built, by stock index.
    visibility: FxHashMap<usize, String>,
    /// `--header-references`: a module that differs from its stock reference, an import header, stays the build's.
    header_references: bool,
}

impl Reference {
    /// Drop module `m`'s (stock's `stock`-th) parser entries and visibility: the build will not need them.
    pub(super) fn drop_module(&mut self, m: &str, stock: usize) {
        self.parse.remove(m);
        self.visibility.remove(&stock);
    }
}

/// Owned parser state temporarily moved into `CommandParser` while a command runs.
pub(super) struct Lent<T>(Option<Box<T>>);

impl<T> Lent<T> {
    pub(super) fn new(value: T) -> Self { Self(Some(Box::new(value))) }
    pub(super) fn take(&mut self) -> Box<T> { self.0.take().expect("parser state lent to CommandParser") }
    pub(super) fn put(&mut self, value: Box<T>) { self.0 = Some(value); }
}

impl<T> std::ops::Deref for Lent<T> {
    type Target = T;
    fn deref(&self) -> &T { self.0.as_deref().expect("parser state lent to CommandParser") }
}

impl<T> std::ops::DerefMut for Lent<T> {
    fn deref_mut(&mut self) -> &mut T { self.0.as_deref_mut().expect("parser state lent to CommandParser") }
}

/// What the build keeps across modules: the environment, the parsers and the parser-extension entries of the modules
/// built so far.
pub(super) struct Cx {
    pub(super) e: crate::elab::Elab<crate::meta::Meta>,
    pub(super) ps: Lent<crate::parse::parsers::Parsers>,
    pub(super) parser_boot: Option<std::rc::Rc<(crate::expr::Exprs, crate::env::Env)>>,
    pub(super) export: crate::parse::state::Export,
    /// The digest of the last module's source as its build read it.
    pub(super) source_read: Option<crate::artifact::Hash>,
    /// What the plan of a module does not take from its file's header.
    pub(super) given_headers: FxHashMap<String, super::layout::Given>,
    /// Why the kernel is unavailable, if it failed to load or was retired.
    pub(super) unloaded: Option<String>,
    /// A supervisor can restart this worker at its recorded module and phase.
    pub(super) supervised: bool,
    /// Stock's build of the project's modules, which a file build compares its own with; none for a plan's build.
    pub(super) reference: Option<Reference>,
    /// The dependency set's checked pairs of stock and own auxiliary declarations, agreed across its modules.
    pub(super) set_renamed: FxHashMap<Name, Name>,
    /// The stock names of the dependency set's pairs ([`renamed_stock`]), which its own build gives other declarations
    /// or none.
    pub(super) set_renamed_stock: FxHashSet<Name>,
    /// Checked pairs of stock and own auxiliary declarations, by defining project module.
    pub(super) renamed: FxHashMap<u32, Vec<(Name, Name)>>,
    /// The interfaces of functions of stock's builds of imports leap built ([`same_interfaces`]), by import and
    /// function (none for one it has no compiled code of), read once per import for the functions asked; or why that
    /// build is not read.
    pub(super) stock_ir_heads: FxHashMap<Name, Result<FxHashMap<Name, Option<Head>>, String>>,
    /// Each helper's immediate dependencies or mismatch, independent of the consumer's import view.
    pub(super) stock_helpers: FxHashMap<(Name, Name, HelperPhase), Result<Vec<Name>, String>>,
    /// Stock's builds of imports leap built whose auxiliary definitions were compared ([`stock_olean`]), by import, or
    /// why one is not read.
    pub(super) stock_oleans: FxHashMap<Name, Result<crate::elab::lean_meta::StockOlean, String>>,
    /// Of stock's builds that leap's package cache records, by leap's artifact of the module.
    pub(super) stock_records: super::stock_records::Records,
    /// Of imports leap built whose stock build is recorded and not here, what differs between the two ([`recorded`]).
    pub(super) stock_recorded: FxHashMap<Name, Option<std::rc::Rc<super::stock_records::Differing>>>,
    /// Where `lean` looks for the `.olean` files of the plan's modules.
    pub(super) search_path: Vec<String>,
    /// Of auxiliary definitions of imports leap built that were compared with stock's ([`same_auxiliaries`]), by import
    /// and name: none when neither build has one; else none when stock's is leap's, or how it differs.
    pub(super) stock_auxiliaries: FxHashMap<(Name, Name), Option<Option<String>>>,
    pub(super) out: std::path::PathBuf,
    /// Status file written while a `--run-main` invocation replays a dependency kernel image.
    pub(super) replay_notice: Option<std::path::PathBuf>,
    pub(super) recovery_image: RecoveryImage,
    /// The build's module artifacts.
    pub(super) artifacts: super::artifacts::Artifacts,
    /// For each module whose library has plugins, the module that imports them ([`add_plugin_modules`]).
    pub(super) plugin_modules: FxHashMap<usize, Name>,
}

/// Add to `modules` a module without contents for each list of plugins of the libraries, which imports them: the plugins'
/// initializers run in its environment, and the library's modules see nothing of them. By module of the build.
pub(super) fn add_plugin_modules(layout: &Layout, names: &mut crate::name::Names, modules: &mut crate::modules::Modules) -> FxHashMap<usize, Name> {
    let mut made: FxHashMap<&[usize], Name> = FxHashMap::default();
    let mut users: Vec<_> = layout.plugins.iter().collect();
    users.sort_unstable_by_key(|&(k, _)| k);
    users.into_iter().map(|(&k, plugins)| {
        let count = made.len();
        (k, *made.entry(plugins).or_insert_with(|| {
            // No file has a module of this name.
            let root = names.str(Name::ANON, "_plugins");
            let name = names.num(root, count as u64);
            let imports: Vec<(u32, bool, bool, bool)> = plugins.iter().map(|&j| (j as u32, true, false, false)).collect();
            modules.add_module(name, &imports, false);
            name
        }))
    }).collect()
}

impl Cx {
    /// Release any private replay file even when leaving the in-memory state
    /// for the operating system to reclaim at process exit.
    fn forget(mut self) {
        drop(self.recovery_image.staging.take());
        std::mem::forget(self);
    }

    /// A failed installation cannot be rolled back. Supervised workers restart from their
    /// recovery position. A direct build records the failure without reusing the kernel.
    fn retire_kernel(&mut self, reason: String) {
        if self.supervised { panic!("{reason}"); }
        self.e.m.kernel = None;
        self.unloaded = Some(format!("kernel tainted: {reason}"));
    }
}

/// Modules in a library usually share a settings row. Intern by the exact JSON bytes
/// used in the module cache key, including any per-module command-line overrides.
pub(super) type Settings = std::collections::HashMap<String, std::sync::Arc<serde_json::value::RawValue>>;

fn share_settings(rows: std::collections::HashMap<String, Box<serde_json::value::RawValue>>) -> Settings {
    use std::sync::Arc;
    let mut shared = FxHashMap::<String, Arc<serde_json::value::RawValue>>::default();
    rows.into_iter().map(|(module, row)| {
        let value = match shared.get(row.get()) {
            Some(value) => Arc::clone(value),
            None => {
                let key = row.get().to_owned();
                let value = Arc::from(row);
                shared.insert(key, Arc::clone(&value));
                value
            }
        };
        (module, value)
    }).collect()
}

/// Module `k`'s module key in the user's cache over the toolchain's set of key `base`: its source and its Lake settings
/// `settings`.
pub(super) fn module_cache_key(
    layout: &Layout,
    base: &crate::artifact::Hash,
    k: usize,
    settings: &str,
    native_key: Option<&str>,
) -> crate::artifact::Hash {
    let source = std::fs::read(&layout.files[k]).unwrap_or_default();
    super::user_cache::UserCache::module_key_with_natives(base, &layout.names[k], &source, settings, native_key)
}

/// Module `k`'s key in the user's cache from its module key `module` and its imports' artifacts, the set's (`set_hashes`)
/// or the build's (`artifact`); none while an import of the build's has none.
pub(super) fn cache_key(layout: &Layout, module: &crate::artifact::Hash, set_hashes: &[crate::artifact::Hash], k: usize,
    mut artifact: impl FnMut(usize) -> Option<crate::artifact::Hash>) -> Option<crate::artifact::Hash>
{
    let imports: Vec<crate::artifact::Hash> = layout.dependencies(k)
        .map(|j| if j < layout.deps { Some(set_hashes[j]) } else { artifact(j) }).collect::<Option<_>>()?;
    Some(super::user_cache::UserCache::key(module, &imports))
}

/// Whether `messages` or the artifact `hash` in `store` embeds the module's source path, package root, or workspace
/// path (raw or canonical): another checkout's module would hold its own.
fn embeds_source_path(
    store: &Path,
    hash: &crate::artifact::Hash,
    messages: &str,
    file: &Path,
    workspace: &Path,
    module_name: &str,
) -> Result<bool, String> {
    let mut needles: Vec<String> = Vec::with_capacity(6);
    let mut push_path = |p: &Path, min_components: usize| {
        if p.components().count() < min_components {
            return;
        }
        let s = p.to_string_lossy();
        // Any match for a path also matches every shorter needle it contains.
        if s.is_empty() || needles.iter().any(|n| s.contains(n)) {
            return;
        }
        needles.retain(|n| !n.contains(s.as_ref()));
        needles.push(s.into_owned());
    };
    let canon = file.canonicalize().unwrap_or_else(|_| file.to_path_buf());
    push_path(&canon, 1);
    push_path(file, 1);
    let canon_ws = workspace.canonicalize().unwrap_or_else(|_| workspace.to_path_buf());
    push_path(&canon_ws, 3);
    push_path(workspace, 3);
    if let Some(mod_root) = super::user_cache::module_source_root(file, module_name) {
        let canon_root = mod_root.canonicalize().unwrap_or_else(|_| mod_root.clone());
        push_path(&canon_root, 3);
        push_path(&mod_root, 3);
    }
    if needles.iter().any(|n| messages.contains(n)) {
        return Ok(true);
    }
    let artifact = crate::artifact::Artifact::open(store, hash)?;
    for n in &needles {
        if artifact.contains_bytes(n.as_bytes())? { return Ok(true); }
    }
    Ok(false)
}

pub(super) fn enter_module(cx: &mut Cx, m: &str) -> crate::name::Name {
    let name = enter_module_engine(cx, m);
    // Lean code run for the module sees what a build of it imports, as the engine does.
    enter_module_lean_meta(cx);
    name
}

pub(super) fn enter_module_name(cx: &mut Cx, name: crate::name::Name) {
    cx.e.m.project_opts = Default::default();
    cx.e.project_options.clear();
    cx.e.m.set_opts(cx.e.m.project_opts);
    cx.e.module = name;
    cx.e.m.enter_module(name);
    cx.e.refused_consts.clear();
    cx.e.simp_const_thms.clear();
    enter_module_lean_meta(cx);
}

/// Enter module `m` in the native engine without updating `lean_meta`'s view (used by zygote restores,
/// which only call `enter_module_lean_meta` on the few restored modules that need parser pre-decoding).
pub(super) fn enter_module_engine(cx: &mut Cx, m: &str) -> crate::name::Name {
    cx.e.m.project_opts = Default::default();
    cx.e.project_options.clear();
    cx.e.m.set_opts(cx.e.m.project_opts);
    let name = crate::meta::discr::parse_name(&mut cx.e.m.st.names, m);
    cx.e.module = name;
    cx.e.m.enter_module(name);
    cx.e.refused_consts.clear();
    // Theorems made of constants under one module's entries.
    cx.e.simp_const_thms.clear();
    name
}

pub(super) fn enter_module_restore(cx: &mut Cx, m: &str, warm_views: bool) -> crate::name::Name {
    cx.e.m.project_opts = Default::default();
    cx.e.project_options.clear();
    cx.e.m.set_opts(cx.e.m.project_opts);
    let name = crate::meta::discr::parse_name(&mut cx.e.m.st.names, m);
    cx.e.module = name;
    cx.e.m.enter_module_for_restore(name, warm_views);
    cx.e.refused_consts.clear();
    cx.e.simp_const_thms.clear();
    name
}

pub(super) fn enter_module_lean_meta(cx: &Cx) {
    let (view, order) = (cx.e.m.module_view(), cx.e.m.module_import_order());
    crate::elab::lean_meta::enter_module(&cx.e, &view, &order);
}

/// The module being built waits for the kernel, as long as it does without it: `root`, and the digest of its source.
fn set_waiting_root(cx: &mut Cx, root: Option<(String, crate::artifact::Hash)>) {
    if let Some(kernel) = &mut cx.e.m.kernel { kernel.set_waiting_root(root.clone()); }
    crate::elab::lean_meta::set_waiting_root(&mut cx.e, root);
}

/// Build module `m` of the project: its header, then each command parsed with the parser state the commands
/// before it left, elaborated, and its constants checked; then its output written and compared with stock's.
#[allow(clippy::too_many_arguments)]
fn module(cx: &mut Cx, layout: &Layout, file: &Path, display_name: Option<&str>, m: &str, k: usize, stock: usize, start: usize, settings: Option<&str>, drop_export_after_start: bool, forget_lane_state: bool, defer_program_inits: bool, check_only: bool, emit_c_path: Option<&Path>, emit_ilean_path: Option<&Path>, stages: &mut Stages, emit_ilean: bool) -> Status {
    use crate::parse::module::Frontend;
    use crate::parse::parsers::Src;
    let mut mod_phase = crate::instr::raw();
    let i0 = mod_phase;
    // Use `file` as supplied by the layout: Lake plans carry Lake's exact lexical `mod.leanFile` (workspace and
    // package roots resolved by Lake, individual file/subdir symlinks preserved), so `getFileName` and relative
    // `include_str` match stock Lake. Synthetic stock-export layouts canonicalize their symlink farms in `Layout::place`.
    // `lean` reads its file as bytes and decodes them lossily (`decodeLossyUTF8`); `mkInputContext` normalizes its line
    // endings (`String.crlfToLf`, which keeps every character's line and column).
    let waiting = cx.artifacts.waiting[k];
    cx.source_read = None;
    let whole = std::fs::read(file).map(|b| {
        cx.source_read = Some(*blake3::hash(&b).as_bytes());
        crlf_to_lf(decode_lossy_utf8(&b))
    });
    let name = enter_module(cx, m);
    stages.load += delta(crate::instr::raw(), i0);
    let whole = match whole {
        Ok(t) => t,
        Err(e) => return Status::Failed { stage: "load", command: None, line: None, kind: None, reason: e.to_string() },
    };
    let text = crate::parse::module::strip_hash_lang(&whole).unwrap_or(&whole);
    let source = cx.source_read.filter(|_| waiting);
    if let Some(source) = source {
        if !super::plan::only_imports(&text) { super::commit_root(m, &source); }
        set_waiting_root(cx, Some((m.to_owned(), source)));
    }
    let boot = cx.parser_boot.as_deref().map(|(ex, env)| (ex, env));
    let i0 = crate::instr::raw();
    let (fe, header) = {
        let mut src = Src::new(&mut cx.e, boot);
        let (mut fe, header) = Frontend::new(&cx.ps, &mut src, &text);
        if crate::tactic_dump::enabled() {
            fe.imports.push(crate::parse::state::Import { module: format!("{m}._divergencePrefix"), exported: false, all: false });
        }
        (fe, header)
    };
    let mut fe = Box::new(fe);
    stages.parse += delta(crate::instr::raw(), i0);
    // What a setup file gives stands in the place of what the file's header says, in the parser's state and for the elaborator.
    let given = cx.given_headers.get(m).copied().unwrap_or_default();
    if given.imports { fe.imports = layout.parser_imports(k); }
    fe.is_module |= given.module;
    cx.e.new_file(name, fe.is_module);
    cx.e.set_max_errors(Some(crate::elab::log::DEFAULT_MAX_ERRORS));
    cx.e.file_text = fe.file.src.clone();
    (*cx.e.file_lines).clone_from(&fe.file.lines);
    let e = &mut cx.e;
    let display = display_name.map(std::borrow::Cow::Borrowed).unwrap_or_else(|| file.to_string_lossy());
    // Lean.Language.parseHeader stops at a malformed header before processing
    // imports or commands. Retain the file map for the parser's diagnostics.
    if !fe.file.errors.is_empty() {
        if let Err(reason) = crate::elab::lean_meta::diagnostic_file(e, &display, &text) {
            return Status::Failed { stage: "parse", command: None, line: None, kind: None, reason };
        }
        for (pos, end, msg) in std::mem::take(&mut fe.file.errors) {
            if let Err(x) = e.log_parse_error(pos, end, msg) {
                return Status::Failed { stage: "parse", command: None, line: None, kind: None, reason: message(e, x) };
            }
        }
        let errors = e.command_logged_errors();
        return Status::Failed { stage: "parse", command: None, line: None, kind: None, reason: errors.join("\n") };
    }
    // A file can be edited while the build runs, and what the module sees was settled by the header it had when the build was planned.
    if cx.reference.is_none() {
        let with_lang = (text.len() != whole.len()).then_some(&*whole);
        let unfit = match crate::parse::module::header_of(&mut e.m.st.names, &header) {
            Ok(header) => layout.header_changed(k, &header, with_lang, given),
            Err(errors) => Some(errors.into_iter().map(|(_, _, message)| message).collect::<Vec<_>>().join("\n")),
        };
        if let Some(reason) = unfit { return Status::Failed { stage: "import", command: None, line: None, kind: None, reason }; }
    }
    // Lean's environment construction finds a declaration two imports both define, once the header is processed.
    if let Some(reason) = e.m.import_conflict() {
        return Status::Failed { stage: "import", command: None, line: None, kind: None, reason };
    }
    // Header-only `--run-main` wrappers (`RunMain.lean`: `import Main\n`, from `cli::run_program_core`)
    // have no commands to elaborate: prepare header options without building the environment or running
    // imported initializers in the parent, so both happen once inside the forked program process.
    if defer_program_inits && cx.reference.is_none() && fe.file.pos as usize >= text.len() {
        // This wrapper skips begin_module_start, which normally drains the program's
        // imports. Wait before forking so a dynamic import on a separate kernel
        // session sees the committed sections even if it runs ahead of the parent.
        if let Some(kernel) = &mut cx.e.m.kernel && let Err(reason) = kernel.flush_imports() {
            if !kernel.alive() { cx.retire_kernel(reason.clone()); }
            return Status::Failed { stage: "import", command: None, line: None, kind: None, reason };
        }
        if let Err(reason) = crate::elab::lean_meta::prepare_program_module(&mut cx.e, &display, &text, settings) {
            return Status::Failed { stage: "import", command: None, line: None, kind: None, reason };
        }
        return Status::Built { compared: None };
    }
    let i0 = crate::instr::count_with_workers();
    if let Some(kernel) = &mut cx.e.m.kernel && !waiting {
        let modules = cx.e.m.modules.as_ref().expect("the build's modules");
        if let Err(error) = kernel.begin_module_start(cx.e.m.root_kernels.sources.image_module(cx.artifacts.native(k, modules))) {
            let reason = match error {
                RequestError::Refused(reason) => reason,
                RequestError::Irreversible(reason) => {
                    cx.retire_kernel(reason.clone());
                    reason
                }
            };
            return Status::Failed { stage: "check", command: None, line: None, kind: None, reason };
        }
    }
    stages.check += delta(crate::instr::count_with_workers(), i0);
    let drain_pending_begin = |cx: &mut Cx| {
        if let Some(kernel) = &mut cx.e.m.kernel
            && let Err(RequestError::Irreversible(why)) = kernel.begin_module_finish()
        {
            cx.retire_kernel(why);
        }
    };
    if let Err(reason) = crate::elab::lean_meta::begin_module(&mut cx.e, &display, &text, settings, cx.plugin_modules.get(&k).copied()) {
        drain_pending_begin(cx);
        return Status::Failed { stage: "import", command: None, line: None, kind: None, reason };
    }
    if drop_export_after_start {
        cx.e.m.info.clear_views();
        crate::elab::return_freed_memory();
    }
    startup_phase("module begin", &mut mod_phase);
    // Import initializers register aliases before the imported parser descriptions use them.
    let i0 = crate::instr::raw();
    let aliases = match crate::elab::lean_meta::parser::registered_aliases(&mut cx.e) {
        Ok(aliases) => aliases,
        Err(reason) => {
            drain_pending_begin(cx);
            return Status::Failed { stage: "import", command: None, line: None, kind: None, reason };
        }
    };
    cx.ps.import_aliases(aliases);
    {
        let mut src = Src::new(&mut cx.e, boot);
        if drop_export_after_start {
            fe.start_once(&mut cx.ps, &mut src, &cx.export);
            cx.export = Default::default();
            cx.ps.release_single_module_scratch();
            cx.e.m.env.clear_decode_memos();
            cx.e.reset();
            cx.e.m.st.ex.release_unused_pages();
            lean_rt::obj::reclaim_unused_small_objects_now();
            crate::elab::return_freed_memory();
        } else {
            fe.start(&mut cx.ps, &mut src, &cx.export);
        }
    }
    startup_phase("module fe.start", &mut mod_phase);
    stages.parse += delta(crate::instr::raw(), i0);
    let i0 = crate::instr::count_with_workers();
    if let Some(kernel) = &mut cx.e.m.kernel
        && !waiting
        && let Err(error) = kernel.begin_module_finish()
    {
        let reason = match error {
            RequestError::Refused(reason) => reason,
            RequestError::Irreversible(reason) => {
                cx.retire_kernel(reason.clone());
                reason
            }
        };
        return Status::Failed { stage: "check", command: None, line: None, kind: None, reason };
    }
    stages.check += delta(crate::instr::count_with_workers(), i0);
    let e = &mut cx.e;
    crate::tactic_dump::options(e);
    e.m.project_opts = crate::meta::Opts::default();
    for (key, value) in &e.project_options { e.m.project_opts.set(key, value); }
    e.m.set_opts(e.m.project_opts);
    if let Err(x) = e.lean_meta_header_checks(&header.to_syntax()) {
        return Status::Failed { stage: "import", command: None, line: None, kind: None, reason: message(e, x) };
    }
    let (mut consts, mut parser_entries) = (Vec::new(), Vec::new());
    let aliases = cx.ps.alias_info.clone();
    let profiling = std::env::var_os("LEAP_PROFILE_BUILD").is_some();
    // Lean's frontend logs a command's parse and elaboration errors and goes on with the next command; a module whose
    // messages have errors fails, at its first.
    let mut first_error: Option<Status> = None;
    let early_errors = std::rc::Rc::new(std::cell::RefCell::new(super::early_errors::Errors::of(m)));
    e.tell_errors_so_far(super::early_errors::OfRunningCommand(std::rc::Rc::downgrade(&early_errors)));
    let lint_mode = std::env::var("LEAP_TEST_LINT_MODE");
    let reader_available = matches!(lint_mode.as_deref(), Ok("worker"));
    let mut pipeline = CommandPipeline {
        proofs: Proofs::new(), pending_lints: Default::default(), lints: LintResults::default(),
    };
    pipeline.lints.trace = reader_available;
    if emit_ilean {
        let direct_imports = super::ilean::collect_header_imports(&e.m.st.names, &header);
        pipeline.lints.ilean = Some(super::ilean::IleanCollector::new(m.to_owned(), &text, direct_imports));
    }
    let mut last_prepared = None;
    let mut ilean_infos: Option<Vec<crate::elab::lean_meta::CommandInfo>> = emit_ilean_path.map(|_| Vec::new());
    let mut line_pos: usize = 0;
    let mut line_num: usize = 1;
    macro_rules! flush_pending_lint {
        () => { flush_pending_lint!(true) };
        ($barrier:expr) => {
            if let Err(status) = pipeline.finish_due(e, &cx.unloaded, stages, &mut consts, &mut first_error, $barrier) {
                return first_error.unwrap_or(status);
            }
        };
    }
    // The module's errors by now, those of the parser and of earlier commands' linters and proofs too, before a command that
    // can take long.
    macro_rules! keep_first_errors {
        () => {{
            let mut early_errors = early_errors.borrow_mut();
            if early_errors.has_new(e.module_error_count()) { early_errors.found(e.first_errors(super::early_errors::KEPT)); }
        }};
    }
    for k in 0.. {
        let i0 = crate::instr::raw();
        let start = fe.file.pos as usize;
        if start >= line_pos {
            line_num += text[line_pos..start].bytes().filter(|&b| b == b'\n').count();
        } else {
            line_num = text[..start].bytes().filter(|&b| b == b'\n').count() + 1;
        }
        line_pos = start;
        // The parser reads the scope's `doc.verso` options.
        fe.file.verso = e.scope_option("doc.verso").as_deref() == Some("true");
        fe.file.verso_module = e.scope_option("doc.verso.module").map(|v| v == "true");
        let stx = {
            let mut src = Src::new(&mut *e, boot);
            fe.next_command(&mut cx.ps, &mut src)
        };
        stages.parse += delta(crate::instr::raw(), i0);
        if let Some((d, _)) = fe.file.unsupported.iter().next() {
            flush_pending_lint!();
            let mut reason = format!("parser {} is not supported", e.m.st.names.display(*d));
            if let Some((_, cause)) = cx.ps.failures.iter().rev().find(|(decl, _)| decl == d) {
                reason.push_str(&format!(": {cause}"));
            }
            return first_error.unwrap_or(Status::Failed { stage: "parse", command: Some(k), line: None, kind: None, reason });
        }
        let parse_errors = std::mem::take(&mut fe.file.errors);
        if !parse_errors.is_empty() {
            flush_pending_lint!();
            for (pos, end, msg) in parse_errors {
                if let Err(x) = e.log_parse_error(pos, end, msg) {
                    return first_error.unwrap_or(Status::Failed { stage: "parse", command: Some(k), line: None, kind: None, reason: message(e, x) });
                }
            }
        }
        let errors = e.command_logged_errors();
        if first_error.is_none() && !errors.is_empty() {
            flush_pending_lint!();
            first_error.get_or_insert(Status::Failed { stage: "parse", command: Some(k), line: Some(line_num), kind: None, reason: errors.join("\n") });
        }
        if e.max_errors_reached() {
            flush_pending_lint!();
            first_error.get_or_insert(Status::Failed {
                stage: "parse",
                command: Some(k),
                line: Some(line_num),
                kind: None,
                reason: crate::elab::log::max_errors_message(e.max_errors_limit()),
            });
            break;
        }
        let is_eoi = Frontend::is_eoi(&cx.ps, &stx);
        if is_eoi { flush_pending_lint!(); keep_first_errors!(); }
        if is_eoi && !e.has_end_of_input_elaborator(&stx) {
            e.enter_top_level_command(&stx, &fe.file.src);
            e.end_of_input = true;
            let eoi = stx.to_syntax();
            let meta0 = meta_instructions();
            let workers0 = (crate::instr::background(), crate::instr::tools());
            let i0 = crate::instr::raw();
            let elaborated = e.elab_eoi(&eoi).and_then(|()| e.lean_meta_frontend_linters(&eoi));
            let errors = if elaborated.is_ok() { e.command_logged_errors() } else { Vec::new() };
            stages.elaborated(i0, meta0, workers0);
            if let Err(x) = elaborated {
                return first_error.unwrap_or(Status::Failed { stage: "elaborate", command: Some(k), line: None, kind: None, reason: message(e, x) });
            }
            if first_error.is_none() && !errors.is_empty() {
                first_error = Some(Status::Failed { stage: "elaborate", command: Some(k), line: None, kind: None, reason: errors.join("\n") });
            }
            break;
        }
        // An ordinary linter can update an imported IO.Ref. Commands
        // that can observe linter effects wait for the checked reports.
        let candidate = ilean_infos.is_none() && !pipeline.proofs.unavailable && !reader_available && !profiling
            && e.m.kernel.is_some() && !crate::tactic_dump::enabled() && !e.lints_in_place()
            && e.proof_candidate(&stx);
        let proof_command = candidate && pipeline.proofs.admit(start, text.len());
        let outstanding = !pipeline.pending_lints.is_empty() || !pipeline.lints.running.is_empty() || !pipeline.proofs.pending.is_empty();
        // An admitted declaration macro can expand while earlier proofs
        // run. Its command elaborator still waits unless the expansion is
        // itself a single theorem.
        let barrier = !proof_command && !pipeline.proofs.pending.is_empty()
            || (outstanding || last_prepared.is_some()) && (e.lints_in_place()
                || !proof_command && !e.is_overlap_safe_command(&stx));
        if let Some(work) = last_prepared.take() && !barrier { pipeline.lints.admission.observe(work); }
        if pipeline.lints.lane.as_ref().is_some_and(|lane| lane.retired()) { pipeline.lints.unavailable = true; }
        let concurrent = ilean_infos.is_none() && reader_available && !pipeline.lints.unavailable && (pipeline.lints.trace || pipeline.lints.admission.admit(start, text.len()));
        if outstanding {
            if !barrier && !matches!(lint_mode.as_deref(), Ok("defer")) && let Some(kernel) = &mut e.m.kernel {
                // A failed check is reported by the command that submitted it.
                let _ = kernel.poll_checks();
            }
            // Decide after parsing the successor, before it elaborates.
            // There is nothing to overlap at an observation boundary. Keep
            // that version local rather than publishing and then waiting.
            if !barrier && reader_available && let Some(pending) = pipeline.pending_lints.last_mut()
                && pending.report.cmd_idx + 1 == k && matches!(pending.target, LintTarget::Owner)
            {
                if concurrent && (pipeline.lints.trace || pipeline.lints.admission.attempts.probe()) {
                    // A runtime-local resource keeps this command on the owner.
                    let input = lint_worker::Input::capture(e, &pending.lint);
                    pipeline.lints.admission.attempts.published(input.is_ok());
                    match input {
                        Ok(input) => pending.target = LintTarget::Reader(input),
                        Err(reason) => {
                            pipeline.lints.refused_capture += 1;
                            if pipeline.lints.trace { eprintln!("linter reader declined: capture refused: {reason}"); }
                        }
                    }
                }
            }
            flush_pending_lint!(barrier);
        }
        keep_first_errors!();
        let heap_start = lean_rt::obj::small_object_reserved();
        let terminal = Frontend::is_terminal(&cx.ps, &stx);
        // The command's first line, after the whitespace and comments before it.
        let cmd_line = {
            let rest = &text[start..fe.file.pos as usize];
            let lead = rest.lines().take_while(|l| { let t = l.trim(); t.is_empty() || t.starts_with("--") }).count();
            line_num + lead
        };
        let kind = stx.node_kind().map(|n| e.m.st.names.display(n).to_string());
        let top_ref = stx.to_syntax();
        let mut cmd_const_names: Vec<crate::name::Name> = Vec::new();
        let mut captured_lint: Option<DriverPendingLint> = None;
        let mut scheduled = None;
        let mut proof_records = Vec::new();
        if proof_command && !pipeline.proofs.unavailable && pipeline.proofs.lane.is_none() {
            let proof_width = pipeline.proofs.width;
            match crate::elab::lean_meta::Lane::pool(e, proof_width, pipeline.proofs.forced) {
                Ok(lane) => {
                    // A standalone build has no zygote to shed the pages
                    // touched by initialization. Before the readers begin
                    // allocating, keep just the working set they fault in.
                    if drop_export_after_start {
                        crate::elab::lean_meta::release_startup_pages(e);
                        crate::elab::lean_meta::release_image_pages(e);
                        e.m.env.release_mapped_pages();
                    }
                    pipeline.proofs.lane = Some(std::rc::Rc::new(lane));
                    pipeline.proofs.window = 2 * proof_width;
                }
                Err(lint_worker::Decline::Capture(reason)) => {
                    if pipeline.proofs.forced { eprintln!("proof reader: capture refused: {reason}"); }
                    pipeline.proofs.slots.clear();
                    pipeline.proofs.unavailable = true;
                }
                Err(reason) => {
                    flush_pending_lint!();
                    return first_error.unwrap_or(Status::Failed { stage: "elaborate", command: Some(k),
                        line: Some(cmd_line), kind, reason: format!("proof reader: {reason}") });
                }
            }
        }
        if proof_command && pipeline.proofs.lane.is_none() {
            flush_pending_lint!();
        }
        let compile = concurrent && !profiling && !terminal
            && !crate::tactic_dump::enabled() && e.m.kernel.is_some() && !e.lints_in_place()
            && e.is_overlap_safe_command(&stx);
        if compile {
            pipeline.lints.ensure_reader(e);
            if pipeline.lints.trace && let Some(lint_worker::Decline::Unexpected(reason)) = &pipeline.lints.start_decline {
                let reason = format!("command reader unavailable: {reason}");
                flush_pending_lint!();
                return first_error.unwrap_or(Status::Failed { stage: "elaborate", command: Some(k), line: Some(cmd_line), kind, reason });
            }
        }
        crate::tactic_dump::enter_command(e, &top_ref);
        e.enter_top_level_command(&stx, &fe.file.src);
        e.end_of_input = is_eoi;
        e.suppress_elab_errors = stx.has_missing() && e.scope_option("showPartialSyntaxErrors").as_deref() != Some("true");
        // The command, then those it elaborates next (a deriving handler's), each in the scope the ones before leave.
        let cmd = crate::elab::command::HandlerCommand::Elaborate(stx.clone());
        let mut todo = std::collections::VecDeque::from([(cmd, fe.file.src.clone(), None::<crate::elab::command::HandlerScope>)]);
        while let Some((cmd, text, hscope)) = todo.pop_front() {
            if profiling { profile_command(&mut e.m).emit(m, cmd_line, k, Boundary::Begin); }
            let meta0 = meta_instructions();
            let workers0 = (crate::instr::background(), crate::instr::tools());
            let i0 = crate::instr::raw();
            e.set_parser_view(crate::elab::syntax_cmds::elab_host::ParserView { scope: fe.scope().clone(), aliases: aliases.clone(), src: text.clone() });
            e.parser_frontend = Some(Box::new(CommandParser::new(
                fe, cx.ps.take(), std::mem::take(&mut parser_entries),
                cx.parser_boot.clone(), aliases.clone(), text.clone(),
            )));
            // A deriving handler's command runs in the namespace and visibility that generated it.
            e.info_readers += 1;
            e.defer_task_logs = true;
            let mut failed = None;
            let readers = if hscope.is_none() && candidate {
                if proof_command { pipeline.proofs.lane.clone() }
                else {
                    if pipeline.proofs.width == 0 { e.proof_nodes = Some(0); }
                    None
                }
            } else { None };
            let compiler = if compile && hscope.is_none() && !pipeline.lints.unavailable {
                pipeline.lints.lane.clone()
            } else { None };
            let trace = pipeline.lints.trace;
            let mut finish = |e: &mut crate::elab::Elab<crate::meta::Meta>, job: Option<crate::elab::lean_meta::compilation::Pending>| {
                // Check the declarations while the reader compiles. An
                // owner retry waits for the preceding linter's effects.
                let check = if job.is_some() {
                    if trace { eprintln!("compiler worker: {}:{}", m, k); }
                    submit_declarations(&mut e.m, &cx.unloaded, stages)
                } else { Ok(()) };
                pipeline.finish_due(e, &cx.unloaded, stages, &mut consts, &mut first_error, true)
                    .map_err(|status| {
                        failed = Some(status);
                        crate::meta::Ex::abort()
                    })?;
                let result = match job {
                    Some(job) => job.finish(e),
                    None => Ok(()),
                };
                if let Err(reason) = check {
                    failed = Some(Status::Failed { stage: "check", command: Some(k), line: Some(cmd_line), kind: kind.clone(), reason });
                    return Err(crate::meta::Ex::abort());
                }
                result
            };
            use crate::elab::command::{Compiler, Schedule};
            let r = if let Some(readers) = readers {
                e.run_handler_command(cmd, hscope, Schedule::Theorem { readers, finish: &mut |e| finish(e, None) })
            } else if let Some(reader) = compiler {
                e.run_handler_command(cmd, hscope, Schedule::Compiler(Compiler {
                    reader, finish: &mut |e, job| finish(e, Some(job)),
                }))
            } else {
                e.run_handler_command(cmd, hscope, Schedule::Ordered)
            };
            if let Some(nodes) = e.proof_nodes.take() { pipeline.proofs.admission.observe(nodes); }
            if let Some(proof) = e.scheduled_proof.take() {
                assert!(scheduled.is_none());
                scheduled = Some(proof);
            }
            e.defer_task_logs = false;
            e.info_readers -= 1;
            let (fe_back, ps_back, entries_back) = e.parser_frontend.take().expect("command parser")
                .into_any().downcast::<CommandParser>().expect("command parser").into_parts();
            fe = fe_back;
            cx.ps.put(ps_back);
            parser_entries = entries_back;
            if let Some(status) = failed { return first_error.unwrap_or(status); }
            let r = r.or_else(|x| match x.into_caught() {
                Err(interrupt) if interrupt.kind() == crate::meta::RuntimeLimit::Interrupt => {
                    interrupt.report();
                    Ok(())
                }
                x => Err(x.map_or_else(crate::meta::Runtime::raise, crate::meta::Caught::raise)),
            });
            if r.is_err() {
                todo.clear();
                e.effects.commands.clear();
            }
            let r = if todo.is_empty() && e.effects.commands.is_empty() {
                let uses = e.record_used_syntax_kinds(&top_ref, &cx.ps.builtin.kinds);
                r.and(uses)
            } else { r };
            stages.elaborated(i0, meta0, workers0);
            // The last handler's command ends after its linters and the snapshot tasks its messages wait for.
            if profiling && !(todo.is_empty() && e.effects.commands.is_empty()) { profile_command(&mut e.m).emit(m, cmd_line, k, Boundary::End); }
            // `withLoggingExceptions`: the command's exception is logged, an interrupt silently, and the next command
            // elaborates.
            if let Err(x) = r {
                if crate::stack::take_exceeded() {
                    flush_pending_lint!();
                    return first_error.unwrap_or(Status::Failed { stage: "elaborate", command: Some(k), line: Some(cmd_line), kind, reason: "declined: recursion depth".into() });
                }
                let x = lean_exception(e, x);
                let is_error_ex = x.is_error();
                let fallback_text = is_error_ex.then(|| x.message().map(|m| e.error_text(m).to_owned())).flatten();
                let had_own_error = e.own_error_count() > 0;
                if let Err(x) = e.with_ref(&top_ref, |e| e.log_command_exception(x)) {
                    flush_pending_lint!();
                    return first_error.unwrap_or(Status::Failed { stage: "elaborate", command: Some(k), line: Some(cmd_line), kind, reason: message(e, x) });
                }
                if is_error_ex && !had_own_error && e.own_error_count() == 0 && first_error.is_none() {
                    flush_pending_lint!();
                    let reason = fallback_text.unwrap_or_else(|| "command failed with suppressed error".into());
                    first_error.get_or_insert(Status::Failed { stage: "elaborate", command: Some(k), line: Some(cmd_line), kind: kind.clone(), reason });
                }
            }
            let last_handler = todo.is_empty() && e.effects.commands.is_empty();
            // The command's linters and the snapshot tasks its messages wait for (a theorem's proof elaborated
            // asynchronously) are its elaboration's, as Lean's `elabCommandTopLevel` runs them (`runLintersAsync`):
            // under `Elab.async` once the tasks are done, their messages first (interleaved in snapshot preorder
            // with kernel refusals); otherwise in place, before them.
            let mut errors = Vec::new();
            if !last_handler && let Err(x) = e.report_task_logs_so_far() {
                flush_pending_lint!();
                return first_error.unwrap_or(Status::Failed { stage: "elaborate", command: Some(k), line: Some(cmd_line), kind, reason: message(e, x) });
            }
            if last_handler {
                let lint_in_place = e.lints_in_place();
                let meta0 = meta_instructions();
                let workers0 = (crate::instr::background(), crate::instr::tools());
                let i0 = crate::instr::raw();
                e.complete_command_info(0, &top_ref);
                let all: Vec<crate::name::Name> = cmd_const_names.iter().copied().chain(e.effects.consts.iter().map(|c| c.name)).collect();
                // Until the last reply, all async linters go to the
                // same reader in source order. A non-declaring command
                // then has the same kernel prerequisite as its predecessor.
                let pending_reader = concurrent && (!pipeline.pending_lints.is_empty() || !pipeline.lints.running.is_empty());
                let async_lint = scheduled.is_some() || !lint_in_place
                    && (pending_reader || !all.is_empty())
                    && !terminal
                    && !crate::tactic_dump::enabled()
                    && !e.has_pending_lean_tasks()
                    && e.m.kernel.is_some();
                let can_defer = async_lint && !profiling
                    && (pending_reader || !e.m.kernel_pending.is_empty()
                        || e.m.kernel.as_ref().is_some_and(|kernel| kernel.has_pending_batch() || kernel.has_parked()));
                stages.elaborated(i0, meta0, workers0);
                let mut input = crate::elab::lean_meta::LintInput::Recorded(&top_ref);
                if let Some(ref mut infos) = ilean_infos {
                    match e.command_info(&top_ref) {
                        Ok(Some(prepared)) => {
                            infos.push(prepared.clone());
                            input = crate::elab::lean_meta::LintInput::Frozen(prepared);
                        }
                        Ok(None) => {}
                        Err(x) => {
                            flush_pending_lint!();
                            return first_error.unwrap_or(Status::Failed { stage: "elaborate", command: Some(k), line: Some(cmd_line), kind, reason: message(e, x) });
                        }
                    }
                } else if async_lint {
                    if scheduled.is_none() && !pipeline.proofs.pending.is_empty() { flush_pending_lint!(); }
                    // Let the kernel work during info conversion. When it wins the race,
                    // consume the prepared trees directly without freezing a command.
                    if scheduled.is_none() && let Err(reason) = submit_declarations(&mut e.m, &cx.unloaded, stages) {
                        flush_pending_lint!();
                        return first_error.unwrap_or(Status::Failed { stage: "check", command: None, line: None, kind: None, reason });
                    }
                    let meta0 = meta_instructions();
                    let workers0 = (crate::instr::background(), crate::instr::tools());
                    let i0 = crate::instr::raw();
                    let prep = e.command_info(&top_ref);
                    let prepared = match prep {
                        Ok(prepared) => prepared,
                        Err(x) => {
                            stages.elaborated(i0, meta0, workers0);
                            flush_pending_lint!();
                            return first_error.unwrap_or(Status::Failed { stage: "elaborate", command: Some(k), line: Some(cmd_line), kind, reason: message(e, x) });
                        }
                    };
                    if let Some(prepared) = prepared {
                        if reader_available && !concurrent {
                            last_prepared = Some((fe.file.pos as usize).saturating_sub(start));
                        }
                        let kernel = e.m.kernel.as_mut().expect("deferring checks to a kernel");
                        let ready = match lint_mode.as_deref() {
                            _ if scheduled.is_some() => Ok(false),
                            _ if !can_defer => Ok(true),
                            Ok("defer") => Ok(false),
                            Ok("sync") => kernel.finish().map(|()| true),
                            _ if concurrent => Ok(false),
                            _ => kernel.poll_checks(),
                        };
                        match ready {
                            Ok(true) => input = crate::elab::lean_meta::LintInput::Frozen(prepared),
                            Ok(false) => match e.capture_pending_lint(&top_ref, all.clone(), prepared) {
                                Ok(lint) => {
                                    captured_lint = Some(DriverPendingLint {
                                        lint, target: LintTarget::Owner, recycle: None,
                                        report: CommandReport {
                                            cmd_idx: k,
                                            cmd_line,
                                            kind: kind.clone(),
                                            from_handler: !std::sync::Arc::ptr_eq(&text, &fe.file.src),
                                        },
                                    });
                                }
                                Err(x) => {
                                    stages.elaborated(i0, meta0, workers0);
                                    flush_pending_lint!();
                                    return first_error.unwrap_or(Status::Failed { stage: "elaborate", command: Some(k), line: Some(cmd_line), kind, reason: message(e, x) });
                                }
                            },
                            Err(reason) => {
                                stages.elaborated(i0, meta0, workers0);
                                flush_pending_lint!();
                                return first_error.unwrap_or(Status::Failed { stage: "check", command: None, line: None, kind: None, reason });
                            }
                        }
                    }
                    stages.elaborated(i0, meta0, workers0);
                }
                if captured_lint.is_none() {
                    flush_pending_lint!();
                    let meta0 = meta_instructions();
                    let workers0 = (crate::instr::background(), crate::instr::tools());
                    let i0 = crate::instr::raw();
                    // Command.runLintersAsync uses a task even when the kernel is
                    // already done. Its counter is independent of the command's,
                    // just as when run_deferred_lint completes the same work.
                    let hb = matches!(input, crate::elab::lean_meta::LintInput::Frozen(_)).then(|| e.m.enter_realization_heartbeats());
                    let (linted, later, later_packed) = match lint_command_sync(e, &cx.unloaded, stages, input, &all, &mut consts, lint_in_place, true, |info| info) {
                        Ok(l) => {
                            let linted = l.linted.map(|info| {
                                if let (Some(c), Some(info)) = (pipeline.lints.ilean.as_mut(), info.as_ref()) {
                                    c.collect_command(e, info);
                                }
                            });
                            (linted, l.later, l.later_packed)
                        }
                        Err(reason) => {
                            if let Some(hb) = hb { e.m.leave_realization_heartbeats(hb); }
                            return first_error.unwrap_or(Status::Failed { stage: "check", command: None, line: None, kind: None, reason });
                        }
                    };
                    let linted = linted.and_then(|()| {
                        let mut cmd_consts = std::mem::take(&mut e.effects.consts);
                        e.apply_refusal_fallbacks(&later, &mut consts);
                        let r = if later_packed {
                            e.apply_refusal_fallbacks(&later, &mut cmd_consts);
                            Ok(())
                        } else if lint_in_place {
                            e.report_task_logs_with(0, later, &mut cmd_consts)
                        } else if later.is_empty() {
                            Ok(())
                        } else {
                            e.report_kernel_refusals_in_command(later, &mut cmd_consts)
                        };
                        e.effects.consts = cmd_consts;
                        r
                    });
                    // Match stock's sample immediately after elabCommandAtFrontend. The status needs
                    // the rendered errors, but rendering the final log is the frontend's work.
                    let sample = |meta: &mut crate::meta::Meta| profiling.then(|| {
                        let mut end = profile_command(meta);
                        if let Some(hb) = &hb { end.heartbeats = hb.beats; }
                        end
                    });
                    let end;
                    if linted.is_ok() {
                        (errors, end) = e.report_command(sample);
                    } else {
                        end = sample(&mut e.m);
                    }
                    if let Some(hb) = hb {
                        e.m.leave_realization_heartbeats(hb);
                    }
                    stages.elaborated(i0, meta0, workers0);
                    if let Some(end) = end { end.emit(m, cmd_line, k, Boundary::Last(&errors)); }
                    if let Err(x) = linted {
                        let reason = message(e, x);
                        return first_error.unwrap_or(Status::Failed { stage: "elaborate", command: Some(k), line: Some(cmd_line), kind, reason });
                    }
                }
            }
            if first_error.is_none() && !errors.is_empty() {
                let mut reason = errors.join("\n");
                if !std::sync::Arc::ptr_eq(&text, &fe.file.src) {
                    reason = format!("{reason} (in a deriving handler's command)");
                }
                first_error.get_or_insert(Status::Failed { stage: "elaborate", command: Some(k), line: Some(cmd_line), kind: kind.clone(), reason });
            }
            if let Err(x) = e.add_no_index_records() {
                let reason = message(e, x);
                flush_pending_lint!();
                return first_error.unwrap_or(Status::Failed { stage: "elaborate", command: Some(k), line: Some(cmd_line), kind, reason });
            }
            let effects = e.take_effects();
            {
                let mut src = Src::new(&mut *e, boot);
                if let Err(x) = apply_parser_effects(&mut fe, &mut cx.ps, &mut src, &mut parser_entries, effects.parser) {
                    flush_pending_lint!();
                    return first_error.unwrap_or(Status::Failed { stage: "parse", command: Some(k), line: None, kind, reason: x });
                }
            }
            cmd_const_names.extend(effects.consts.iter().map(|c| c.name));
            consts.extend(effects.consts);
            if scheduled.is_some() {
                proof_records.extend(effects.entries.into_records());
            } else {
                e.module_records.extend(effects.entries.into_records());
            }
            let handler: std::sync::Arc<str> = "".into();
            for (at, (c, scope)) in effects.commands.into_iter().enumerate() {
                todo.insert(at, (c, handler.clone(), Some(scope)));
            }
        }
        e.suppress_elab_errors = false;
        e.leave_top_level_command();
        if crate::tactic_dump::enabled() {
            if crate::tactic_dump::done(fe.file.pos) {
                let refs: Vec<_> = consts.iter().collect();
                let cur_mod = e.m.modules.as_ref().and_then(|m| m.current);
                let bin = super::write::Writer::module_in(&e.m.st, &e.m.env, &refs, cur_mod);
                super::output::write(cx.out.join("command.bin"), bin);
                return Status::Probed;
            }
            if terminal { break; }
            continue;
        }
        // Its messages come with the module's end, and a later command can take long.
        keep_first_errors!();
        if early_errors.borrow().wants() && let Some(captured) = &mut captured_lint && let Ok(errors) = e.pending_errors(&mut captured.lint) {
            early_errors.borrow_mut().found(errors);
        }
        if let Some(proof) = scheduled {
            let Some(lint) = captured_lint else {
                flush_pending_lint!();
                return first_error.unwrap_or(Status::Failed { stage: "elaborate", command: Some(k), line: Some(cmd_line), kind,
                    reason: "a scheduled proof needs a deferred command".into() });
            };
            let at = consts.iter().rposition(|c| matches!(c.kind, crate::env::Kind::Thm { value: crate::env::LazyExpr::Pending(_), .. }))
                .expect("published theorem");
            e.reserve_deferred_messages();
            pipeline.proofs.push(ProofCommand { proof, lint, at, records: proof_records, heap_start, kernel: std::mem::take(&mut e.m.kernel_pending) });
        } else if let Some(captured) = captured_lint {
            if let Err(reason) = submit_declarations(&mut e.m, &cx.unloaded, stages) {
                flush_pending_lint!();
                return first_error.unwrap_or(Status::Failed { stage: "check", command: None, line: None, kind: None, reason });
            }
            e.reserve_deferred_messages();
            pipeline.pending_lints.push(e.m.kernel.as_ref(), heap_start, captured);
        } else {
            let submits = !e.m.kernel_pending.is_empty();
            if let Err(reason) = submit_declarations(&mut e.m, &cx.unloaded, stages) {
                return first_error.unwrap_or(Status::Failed { stage: "check", command: None, line: None, kind: None, reason });
            }
            // Profiling checks the command's declarations before the next command elaborates, so that the kernel worker's
            // instructions for them are the command's.
            if profiling && let Some(kernel) = &mut e.m.kernel {
                let b0 = crate::instr::background();
                let result = kernel.finish();
                let checked = delta(crate::instr::background(), b0);
                stages.check += checked;
                if let Err(reason) = result {
                    return first_error.unwrap_or(Status::Failed { stage: "check", command: None, line: None, kind: None, reason });
                }
                eprintln!("command kernel: {m}:{cmd_line}:{k} instructions {checked}");
            }
            // A refused declaration is replaced (`addAsAxiom`) and the module goes on, failing at its end as Lean's
            // logged kernel error fails it.
            match kernel_refusals(e, &mut consts) {
                Err(reason) => return Status::Failed { stage: "check", command: None, line: None, kind: None, reason },
                Ok(refused) if first_error.is_none() && !refused.is_empty() => {
                    first_error = Some(Status::Failed { stage: "check", command: None, line: None, kind: None, reason: refused.join("\n") });
                }
                Ok(_) => {}
            }
            // A batch's kernel messages follow its command's: a command that submits nothing keeps them there while the
            // batch is still being checked, as Lean reports the command snapshots in order.
            if submits || !e.m.kernel.as_ref().is_some_and(|kernel| kernel.has_pending_batch()) {
                e.mark_kernel_batch();
            }
        }
        if e.max_errors_reached() {
            flush_pending_lint!();
            first_error.get_or_insert(Status::Failed {
                stage: "elaborate",
                command: Some(k),
                line: Some(cmd_line),
                kind,
                reason: crate::elab::log::max_errors_message(e.max_errors_limit()),
            });
            break;
        }
        if terminal { break; }
    }
    flush_pending_lint!();
    let mut order = std::mem::take(&mut pipeline.proofs.order);
    let ilean_collector = pipeline.lints.ilean.take();
    drop(pipeline);
    let meta0 = meta_instructions();
    let workers0 = (crate::instr::background(), crate::instr::tools());
    let i0 = crate::instr::raw();
    let end = e.end_file();
    stages.elaborated(i0, meta0, workers0);
    startup_phase("module commands", &mut mod_phase);
    if let Err(x) = end {
        return first_error.unwrap_or(Status::Failed { stage: "elaborate", command: None, line: None, kind: None, reason: message(e, x) });
    }
    if let Some(failed) = first_error {
        // Lean's frontend reports the kernel checks still running when the file ends, a failed file's too.
        if let Some(kernel) = &mut e.m.kernel
            && let Err(reason) = kernel.finish()
        {
            return Status::Failed { stage: "check", command: None, line: None, kind: None, reason };
        }
        if let Err(reason) = kernel_refusals(e, &mut consts) {
            return Status::Failed { stage: "check", command: None, line: None, kind: None, reason };
        }
        return failed;
    }
    match e.has_postponed_compile_decls() {
        Ok(true) => {
            // Finish kernel checks before compiling postponed declarations, matching `leanir`
            // running only after elaboration and kernel checking succeed.
            if let Err(reason) = submit_declarations(&mut e.m, &cx.unloaded, stages) {
                return Status::Failed { stage: "check", command: None, line: None, kind: None, reason };
            }
            if let Some(kernel) = &mut e.m.kernel {
                let i0 = crate::instr::count_with_workers();
                let checked = kernel.finish();
                stages.check += delta(crate::instr::count_with_workers(), i0);
                if let Err(reason) = checked {
                    return Status::Failed { stage: "check", command: None, line: None, kind: None, reason };
                }
            }
            match kernel_refusals(e, &mut consts) {
                Err(reason) => return Status::Failed { stage: "check", command: None, line: None, kind: None, reason },
                Ok(refused) if !refused.is_empty() => {
                    return Status::Failed { stage: "check", command: None, line: None, kind: None, reason: refused.join("\n") };
                }
                Ok(_) => {}
            }
            let meta0 = meta_instructions();
            let workers0 = (crate::instr::background(), crate::instr::tools());
            let i0 = crate::instr::raw();
            let resumed = e.lean_meta_resume_postponed_compile();
            let (errors, ()) = e.report_command(|_| ());
            stages.elaborated(i0, meta0, workers0);
            if let Err(x) = resumed {
                let reason = if errors.is_empty() { message(e, x) } else { errors.join("\n") };
                return Status::Failed { stage: "elaborate", command: None, line: None, kind: None, reason };
            }
            if !errors.is_empty() {
                return Status::Failed { stage: "elaborate", command: None, line: None, kind: None, reason: errors.join("\n") };
            }
        }
        Ok(false) => {}
        Err(x) => return Status::Failed { stage: "elaborate", command: None, line: None, kind: None, reason: message(e, x) },
    }
    let imports = std::mem::take(&mut fe.imports);
    if drop_export_after_start {
        fe.scopes.clear();
        fe.scopes.shrink_to_fit();
        drop(fe);
        let empty_ps = crate::parse::parsers::Parsers::empty(&mut cx.e.m.st.names);
        drop(cx.ps.take());
        cx.ps = Lent::new(empty_ps);
        crate::elab::return_freed_memory();
        startup_phase("module drop parsers", &mut mod_phase);
    } else if forget_lane_state {
        // Single-module forked lanes `_exit` right after publishing without dropping `cx`: forgetting `fe` avoids
        // CoW-dirtying inherited zygote `Arc`/`Rc` refcounts in `fe.scopes` (`discr::Node`, `TokenStr`) on drop.
        std::mem::forget(fe);
    }
    let e = &mut cx.e;
    let own: rustc_hash::FxHashSet<crate::name::Name> = consts.iter().map(|c| c.name).collect();
    let entries = if check_only {
        Vec::new()
    } else {
        let mut entries = std::mem::take(&mut e.module_records);
        // Extra dependencies come from the final environment: Lean commands may replace their extension state.
        let uses = match e.extra_mod_uses_for_export(&mut order) {
            Ok(uses) => uses,
            Err(error) => return Status::Failed { stage: "write", command: None, line: None, kind: None, reason: message(e, error) },
        };
        entries.retain(|r| !matches!(r, crate::record::Record::ExtraModUse { .. }));
        entries.extend(uses.into_iter().map(|(module, exported, meta)| crate::record::Record::ExtraModUse { module, exported, meta }));
        module_records(e, entries, &own)
    };
    if let Some(kernel) = &mut e.m.kernel {
        let i0 = crate::instr::count_with_workers();
        kernel.keep_module(&e.m.env, &own);
        stages.check += delta(crate::instr::count_with_workers(), i0);
    }
    // A root that waits has no declarations. One of its own is a request to the kernel, but a constant that Lean code realized
    // for an import, and that the module adopts, is none.
    if let Some(source) = source && !consts.is_empty() { super::commit_root(m, &source); }
    let refs: Vec<&crate::env::Const> = consts.iter().collect();
    if !refs.is_empty() {
        // The kernel checks while the caller writes the module's persistent-extension entries.
        // Constants adopted from imported modules (realizations merged from imports) are already checked in the
        // kernel's import view and must not be re-submitted as new declarations of this module.
        let i0 = crate::instr::count_with_workers();
        let m = &mut cx.e.m;
        let own_refs: Vec<&crate::env::Const> = refs.iter().copied().filter(|c| m.is_own_const(c.name)).collect();
        let r = match (&mut m.kernel, &cx.unloaded) {
            (Some(k), _) => k.submit(&m.st, &m.env, &own_refs),
            (None, e) => Err(e.clone().unwrap_or_else(|| "no kernel".into())),
        };
        stages.check += delta(crate::instr::count_with_workers(), i0);
        if let Err(reason) = r {
            return Status::Failed { stage: "check", command: None, line: None, kind: None, reason };
        }
    }
    let region = if check_only {
        Ok(None)
    } else {
        // The module's checked constants are what its exported entries are made from and what importers load: one Lean's
        // environment kept as the preliminary constant of a declaration the kernel refused is `addAsAxiom`'s axiom (unless
        // Lean code declared the name again). The kernel has the module's constants already.
        for n in std::mem::take(&mut cx.e.refused_consts) {
            let Some(c) = consts.iter().rev().find(|c| c.name == n) else { continue };
            if cx.e.m.env.get(&cx.e.m.st, n).is_some_and(|e| e.ty != c.ty || e.lparams != c.lparams || cx.e.m.env.value(&cx.e.m.st, e) != cx.e.m.env.value(&cx.e.m.st, c)
                || e.unsafe_ != c.unsafe_ || std::mem::discriminant(&e.kind) != std::mem::discriminant(&c.kind))
            {
                cx.e.m.install_checked_const(c.clone());
            }
        }
        let i0 = crate::instr::raw();
        let names: Vec<crate::name::Name> = refs.iter().map(|c| c.name).collect();
        let region = crate::elab::lean_meta::export_module_entries(&mut cx.e, &names, &order);
        stages.write += delta(crate::instr::raw(), i0);
        startup_phase("module export entries", &mut mod_phase);
        region
    };
    if !refs.is_empty() {
        let i0 = crate::instr::count_with_workers();
        let checked = cx.e.m.kernel.as_mut().expect("submitted kernel check").finish();
        stages.check += delta(crate::instr::count_with_workers(), i0);
        if let Err(reason) = checked {
            return Status::Failed { stage: "check", command: None, line: None, kind: None, reason };
        }
    }
    drop(refs);
    match kernel_refusals(&mut cx.e, &mut consts) {
        Err(reason) => return Status::Failed { stage: "check", command: None, line: None, kind: None, reason },
        Ok(refused) if !refused.is_empty() => {
            return Status::Failed { stage: "check", command: None, line: None, kind: None, reason: refused.join("\n") };
        }
        Ok(_) => {}
    }
    if let Err(reason) = crate::elab::lean_meta::finish_profile(&mut cx.e, m) {
        return Status::Failed { stage: "write", command: None, line: None, kind: None, reason };
    }
    if check_only {
        let i0 = crate::instr::count_with_workers();
        let verified = match cx.e.m.kernel.as_mut().map(|kernel| kernel.verify_module()) {
            Some(Ok(())) => Ok(()),
            Some(Err(error)) => {
                let reason = match error {
                    RequestError::Refused(reason) => reason,
                    RequestError::Irreversible(reason) => {
                        cx.retire_kernel(format!("irreversible kernel verify failure for {m}: {reason}"));
                        reason
                    }
                };
                Err(Status::Failed { stage: "check", command: None, line: None, kind: None, reason })
            }
            None => Err(Status::Failed { stage: "check", command: None, line: None, kind: None, reason: cx.unloaded.clone().unwrap_or_else(|| "no kernel".into()) }),
        };
        stages.check += delta(crate::instr::count_with_workers(), i0);
        if let Err(status) = verified {
            return status;
        }
        crate::elab::lean_meta::finish_terminal_lane_write(&mut cx.e, m);
        startup_phase("module finish", &mut mod_phase);
        return Status::Built { compared: None };
    }
    let refs: Vec<&crate::env::Const> = consts.iter().collect();
    let region = match region {
        Ok(region) => region,
        Err(reason) => return Status::Failed { stage: "write", command: None, line: None, kind: None, reason },
    };
    let parser = crate::parse::state::Module { imports, entries: parser_entries };
    let ilean = ilean_collector.map(|collector| super::ilean::encode_section(&collector.finish(&cx.e.m.st.names, &entries)));
    let emitted_c_file = if let Some(c_path) = emit_c_path {
        match crate::elab::lean_meta::emit_c::emit_c_source(&mut cx.e) {
            Ok(source) => Some((c_path, source)),
            Err(reason) => return Status::Failed { stage: "emit C", command: None, line: None, kind: None, reason },
        }
    } else { None };
    let emitted_ilean_file = if let (Some(ilean_path), Some(infos)) = (emit_ilean_path, ilean_infos.as_deref()) {
        let explicit_imports = super::plan::parse_explicit_imports(&text).unwrap_or_default();
        match crate::elab::lean_meta::emit_ilean::emit_ilean(&mut cx.e, &text, &explicit_imports, infos) {
            Ok(json) => Some((ilean_path, json)),
            Err(reason) => return Status::Failed { stage: "emit ilean", command: None, line: None, kind: None, reason },
        }
    } else { None };
    let s = match finish(cx, m, k, stock, start, &refs, &entries, &parser, region, ilean.as_deref(), drop_export_after_start, stages) {
        Status::Waiting { .. } => Status::Waiting { source },
        s => s,
    };
    if matches!(s, Status::Built { .. }) {
        if let Some((c_path, source)) = emitted_c_file
            && let Err(reason) = write_file_atomically(c_path, source.as_bytes())
        {
            return Status::Failed { stage: "write", command: None, line: None, kind: None, reason };
        }
        if let Some((ilean_path, json)) = emitted_ilean_file
            && let Err(reason) = write_file_atomically(ilean_path, json.as_bytes())
        {
            return Status::Failed { stage: "write", command: None, line: None, kind: None, reason };
        }
    }
    startup_phase("module finish", &mut mod_phase);
    if !drop_export_after_start && !forget_lane_state && !matches!(s, Status::Incompatible { .. }) {
        cx.export.add(m.to_string(), parser);
    }
    s
}

/// The declarations the kernel refused in the batches it answered since the last call: their messages and their
/// replacements in the module's constants (`Elab::report_kernel_refusals`).
fn kernel_refusals(e: &mut crate::elab::Elab<crate::meta::Meta>, consts: &mut Vec<crate::env::Const>) -> Result<Vec<String>, String> {
    let Some(kernel) = &mut e.m.kernel else { return Ok(Vec::new()) };
    let refusals = kernel.take_refusals();
    e.report_kernel_refusals(refusals, consts).map_err(|x| message(e, x))
}

/// Serialize extension entries in registration order. Environment queries used by the stock exporter
/// (including field defaults) see all declarations in the completed module. A congruence theorem's kinds are
/// exported with the theorem, by the module whose constant it is (`own`), as `congrKindsExt`, a
/// `MapDeclarationExtension`, takes entries only for the module's own declarations.
fn module_records(elab: &crate::elab::Elab<crate::meta::Meta>, records: Vec<crate::record::Record>,
    own: &rustc_hash::FxHashSet<crate::name::Name>) -> Vec<crate::record::Record> {
    use crate::record::Record;
    let mut last_reducibility = rustc_hash::FxHashMap::default();
    let mut last_decl_range = rustc_hash::FxHashMap::default();
    for (i, rec) in records.iter().enumerate() {
        match rec {
            Record::Reducibility { name, scope: None, .. } if own.contains(name) => {
                // Two proofs can demand the same realization. Replaying
                // its unchanged status does not move its registration.
                let first = last_reducibility.entry(*name).or_insert(i);
                if records[*first] != *rec { *first = i; }
            }
            Record::DeclRanges { name, .. } => { last_decl_range.insert(*name, i); }
            _ => {}
        }
    }
    let mut keyed_entries = rustc_hash::FxHashMap::default();
    let mut entries = Vec::with_capacity(records.len());
    for (i, mut rec) in records.into_iter().enumerate() {
        match &mut rec {
            Record::Reducibility { name, status, scope: None }
                if own.contains(name) && (last_reducibility[name] != i || status == "semireducible") => continue,
            Record::DeclRanges { name, .. } if last_decl_range[name] != i => continue,
            Record::CongrKinds { name, .. } if !own.contains(name) => continue,
            Record::Structure { fields, .. } => {
                // TermElab.emitConstant queries the completed module, including private constants.
                let auxiliary = |projection, suffix| {
                    let name = elab.m.st.names.find_str_scoped(projection, suffix)?;
                    elab.m.find(name).map(|c| c.name)
                };
                for f in fields {
                    f.default = auxiliary(f.proj_fn, "_default");
                    f.inherited_default = if f.default.is_none() { auxiliary(f.proj_fn, "_inherited_default") } else { None };
                    f.auto_param = auxiliary(f.proj_fn, "_autoParam");
                }
            }
            _ => {}
        }
        if let Some(key) = rec.declaration_key() {
            if let Some(&j) = keyed_entries.get(&key) && entries[j] == rec { continue; }
            keyed_entries.insert(key, entries.len());
        }
        entries.push(rec);
    }
    entries
}

use crate::elab::lean_meta::{HelperPhase, StockCode, lint_worker};

struct ProofCommand {
    proof: crate::elab::lean_meta::proof_worker::Pending,
    lint: DriverPendingLint,
    at: usize,
    records: Vec<crate::record::Record>,
    heap_start: usize,
    kernel: crate::shared::Shared<Vec<crate::name::Name>>,
}

/// Outstanding command work advances in source order. The same completion
/// boundary serves a parsed command and a command reached by macro expansion.
struct CommandPipeline {
    proofs: Proofs,
    pending_lints: super::completion::CommandQueue<DriverPendingLint>,
    lints: LintResults,
}

impl CommandPipeline {
    fn finish_due(
        &mut self, e: &mut crate::elab::Elab<crate::meta::Meta>, unloaded: &Option<String>, stages: &mut Stages,
        consts: &mut Vec<crate::env::Const>, first_error: &mut Option<Status>, barrier: bool,
    ) -> Result<(), Status> {
        self.proofs.finish_due(e, unloaded, stages, consts, &mut self.pending_lints, barrier)?;
        // The same reader can compile this command. Queue a captured
        // earlier lint first so the reader's published prefix only
        // grows. Only the kernel receipt has to be ready to submit.
        let submit = barrier || self.pending_lints.last_mut().is_some_and(|p| matches!(p.target, LintTarget::Reader(_)));
        while let Some((through, pending)) = self.pending_lints.pop_due(e.m.kernel.as_ref(), submit) {
            self.lints.dispatch(e, through, pending, consts, first_error, stages)?;
        }
        while self.lints.running.front_mut().is_some_and(|job| barrier || job.reply.ready()) {
            self.lints.finish_one(e, first_error)?;
        }
        Ok(())
    }
}

#[derive(Default)]
struct Proofs {
    forced: bool,
    unavailable: bool,
    width: usize,
    admission: super::completion::ProofAdmission,
    lane: Option<std::rc::Rc<crate::elab::lean_meta::Lane>>,
    slots: Vec<recovery::PoolSlot>,
    pending: std::collections::VecDeque<ProofCommand>,
    order: crate::elab::lean_meta::ExportOrder,
    window: usize,
    max_pending: usize,
    completed: usize,
    resumed: usize,
    refused_results: usize,
}

impl Proofs {
    fn new() -> Self {
        let mut proofs = Self::default();
        match std::env::var("LEAP_TEST_PROOF_WORKERS").as_deref() {
            Ok("auto") => proofs.unavailable = recovery::module_width() < 3,
            Err(_) => proofs.unavailable = true,
            Ok(n) => {
                proofs.width = n.parse().expect("LEAP_TEST_PROOF_WORKERS is auto or a reader count");
                proofs.unavailable = proofs.width == 0;
                proofs.forced = proofs.width != 0;
            }
        }
        proofs
    }

    fn admit(&mut self, start: usize, total: usize) -> bool {
        if let Some(lane) = &self.lane { return !lane.retired(); }
        if self.width != 0 { return true; }
        if !self.admission.ready(start, total) { return false; }
        let limit = recovery::module_width();
        let mut count = super::completion::proof_readers(limit, leap_sys::memory::available_memory());
        if recovery::in_lane() {
            self.slots = recovery::proof_slots(limit, count);
            count = self.slots.len();
        }
        // One reader still serializes the whole sequence of bodies.
        self.admission.attempts.published(count >= 2);
        if count < 2 {
            self.slots.clear();
            return false;
        }
        self.width = count;
        true
    }

    fn push(&mut self, command: ProofCommand) {
        self.pending.push_back(command);
        self.max_pending = self.max_pending.max(self.pending.len());
    }

    /// Proofs produce declarations and task logs. Only the owner submits
    /// checks, in source order, and attaches their receipts to command lints.
    fn finish_due(
        &mut self, e: &mut crate::elab::Elab<crate::meta::Meta>, unloaded: &Option<String>, stages: &mut Stages,
        consts: &mut Vec<crate::env::Const>, lints: &mut super::completion::CommandQueue<DriverPendingLint>,
        barrier: bool,
    ) -> Result<(), Status> {
        loop {
            let full = self.pending.len() >= self.window;
            let Some(front) = self.pending.front_mut() else {
                if self.lane.as_ref().is_some_and(|lane| lane.retired()) {
                    self.unavailable = true;
                    self.lane.take();
                    self.slots.clear();
                }
                return Ok(());
            };
            if !barrier && !full && lean_rt::obj::small_object_reserved().saturating_sub(front.heap_start) < (8 << 20)
                && !front.proof.ready() { return Ok(()); }
            let ProofCommand { proof, mut lint, at, records, heap_start, kernel } = self.pending.pop_front().unwrap();
            // The body occupies its own position in the module's extension
            // log, after its header and before the declaration attributes.
            let mut records = records.into_iter();
            e.module_records.extend(records.by_ref().take(proof.header_records));
            let mut outer = std::mem::replace(&mut e.m.kernel_pending, kernel);
            let signature = proof.index;
            let header = proof.header_revision;
            let before = crate::elab::lean_meta::record_revision();
            let finished = proof.finish(e, &mut lint.lint).map_err(|reason| lint.report.failure(reason))?;
            self.order.proof(header, before, crate::elab::lean_meta::record_revision());
            self.resumed += usize::from(finished.recycle.is_none());
            self.refused_results += usize::from(finished.refused_result);
            let mut result = finished.published;
            lint.recycle = finished.recycle;
            e.module_records.append(&mut result.records);
            e.module_records.extend(records);
            e.module_records.extend(result.no_index);
            // Realizations race with attributes and later headers. Use
            // the owner's one installation, moving its still-unsubmitted
            // check and module entry to the earliest producer's position.
            for reuse in result.reused.into_iter().rev() {
                let (name, position, from) = (reuse.name, reuse.position, reuse.check_at);
                let mut pending_check = true;
                if let Some(i) = e.m.kernel_pending.get(from..).and_then(|xs| xs.iter().position(|&n| n == name)) {
                    e.m.kernel_pending.remove(from + i);
                } else if let Some((later, i)) = self.pending.iter_mut().find_map(|later| {
                    let i = later.kernel.iter().position(|&n| n == name)?;
                    Some((later, i))
                }) {
                    if i < later.proof.kernel_position { later.proof.kernel_position -= 1; }
                    later.kernel.remove(i);
                } else if let Some(i) = outer.iter().position(|&n| n == name) {
                    outer.remove(i);
                } else {
                    pending_check = false;
                }
                let declaration = if let Some(i) = consts[at + 1..].iter().position(|c| c.name == name) {
                    let index = at + 1 + i;
                    for next in &mut self.pending {
                        if next.at > index { next.at -= 1; }
                    }
                    consts.remove(index)
                } else {
                    let Some(i) = e.effects.consts.iter().position(|c| c.name == name) else {
                        assert!(!pending_check, "pending realization");
                        continue;
                    };
                    e.effects.consts.remove(i)
                };
                if pending_check { e.m.kernel_pending.insert(from, name); }
                result.constants.insert(position, declaration);
            }
            if let Some(kernel) = &mut e.m.kernel {
                kernel.order_proof(&e.m.env, signature, &result.constants);
            }
            let added = result.constants.len() - 1;
            for next in &mut self.pending { next.at += added; }
            consts.splice(at..=at, result.constants);
            submit_declarations(&mut e.m, unloaded, stages).map_err(|reason| Status::Failed {
                stage: "check", command: None, line: None, kind: None, reason,
            })?;
            e.m.kernel_pending = outer;
            self.completed += 1;
            lints.push(e.m.kernel.as_ref(), heap_start, lint);
        }
    }
}

impl Drop for Proofs {
    fn drop(&mut self) {
        if self.forced && (self.lane.is_some() || self.completed != 0) {
            eprintln!("proof reader: completed={} resumed={} max_pending={} result_refused={}",
                self.completed.saturating_sub(self.resumed), self.resumed, self.max_pending, self.refused_results);
        }
    }
}

enum LintTarget {
    Owner,
    Reader(lint_worker::Input),
}

struct DriverPendingLint {
    lint: crate::elab::lean_meta::PendingCommandLint,
    target: LintTarget,
    report: CommandReport,
    recycle: Option<crate::elab::lean_meta::proof_worker::Recycle>,
}

struct CommandReport {
    cmd_idx: usize,
    cmd_line: usize,
    kind: Option<String>,
    from_handler: bool,
}

impl CommandReport {
    fn failure(&self, reason: String) -> Status {
        Status::Failed {
            stage: "elaborate", command: Some(self.cmd_idx), line: Some(self.cmd_line),
            kind: self.kind.clone(), reason,
        }
    }

    fn complete(
        self,
        e: &mut crate::elab::Elab<crate::meta::Meta>,
        log: crate::elab::log::RenderedLog,
        first_error: &mut Option<Status>,
    ) {
        let errors = e.record_deferred_command_messages(log);
        if first_error.is_none() && !errors.is_empty() {
            let mut reason = errors.join("\n");
            if self.from_handler {
                reason = format!("{reason} (in a deriving handler's command)");
            }
            *first_error = Some(self.failure(reason));
        }
    }
}

/// Kernel receipts are a prerequisite for dispatch. The replies advance in
/// command order even when a command has to run in the current runtime.
#[derive(Default)]
struct LintResults {
    admission: super::completion::ReaderAdmission,
    trace: bool,
    unavailable: bool,
    lane: Option<std::rc::Rc<crate::elab::lean_meta::Lane>>,
    running: std::collections::VecDeque<RunningLint>,
    completed_reader: usize,
    refused_capture: usize,
    retired_reader: usize,
    failed_reader: usize,
    start_decline: Option<lint_worker::Decline>,
    ilean: Option<super::ilean::IleanCollector>,
}

struct RunningLint {
    report: CommandReport,
    reply: lint_worker::Reply,
    fallback: crate::elab::lean_meta::PendingCommandLint,
    heap: usize,
}

impl Drop for LintResults {
    fn drop(&mut self) {
        if self.trace {
            eprintln!("command reader jobs: completed={} capture_refused={} retired={} unexpected={}",
                self.completed_reader, self.refused_capture, self.retired_reader, self.failed_reader);
        }
    }
}

impl LintResults {
    fn decline(&mut self, reason: &lint_worker::Decline) {
        match reason {
            lint_worker::Decline::Capture(_) => self.refused_capture += 1,
            lint_worker::Decline::Retired(_) => self.retired_reader += 1,
            lint_worker::Decline::Unexpected(_) => self.failed_reader += 1,
        }
    }

    /// Start one reader for the module while admission permits it.
    fn ensure_reader(&mut self, e: &mut crate::elab::Elab<crate::meta::Meta>) {
        if self.lane.as_ref().is_some_and(|lane| lane.retired()) { self.unavailable = true; }
        if self.lane.is_none() && !self.unavailable {
            match crate::elab::lean_meta::Lane::start(e) {
                Ok(lane) => self.lane = Some(std::rc::Rc::new(lane)),
                Err(reason) => {
                    self.decline(&reason);
                    if self.trace { eprintln!("command reader unavailable: {reason}"); }
                    self.unavailable = true;
                    self.start_decline = Some(reason);
                }
            }
        }
    }

    fn finish_one(
        &mut self, e: &mut crate::elab::Elab<crate::meta::Meta>, first_error: &mut Option<Status>,
    ) -> Result<(), Status> {
        let RunningLint { report, reply, fallback, .. } = self.running.pop_front().expect("an unfinished command");
        if let Some(c) = self.ilean.as_mut() {
            c.collect_command(e, &fallback.info);
        }
        let log = match reply.finish(e) {
            Ok(log) => {
                self.completed_reader += 1;
                log
            }
            Err(reason) => {
                self.decline(&reason);
                self.unavailable = true;
                if self.trace { eprintln!("linter reader declined: {reason}"); }
                if self.trace && matches!(reason, lint_worker::Decline::Unexpected(_)) {
                    return Err(report.failure(reason.to_string()));
                }
                let (messages, extra, _, _) = e.run_deferred_lint(fallback, vec![], false)
                    .map_err(|x| report.failure(message(e, x)))?;
                crate::elab::Elab::<crate::meta::Meta>::render_log(messages, extra)
            }
        };
        report.complete(e, log, first_error);
        Ok(())
    }

    fn drain(
        &mut self, e: &mut crate::elab::Elab<crate::meta::Meta>, first_error: &mut Option<Status>,
    ) -> Result<(), Status> {
        while !self.running.is_empty() { self.finish_one(e, first_error)?; }
        Ok(())
    }

    fn dispatch(
        &mut self,
        e: &mut crate::elab::Elab<crate::meta::Meta>,
        through: crate::kernel::worker::CheckId,
        pending: DriverPendingLint,
        consts: &mut Vec<crate::env::Const>,
        first_error: &mut Option<Status>,
        stages: &mut Stages,
    ) -> Result<(), Status> {
        let i0 = crate::instr::count_with_workers();
        let refusals = match &mut e.m.kernel {
            Some(kernel) => {
                if let Err(reason) = kernel.finish_through(through) {
                    stages.check += delta(crate::instr::count_with_workers(), i0);
                    self.drain(e, first_error)?;
                    return Err(Status::Failed { stage: "check", command: None, line: None, kind: None, reason });
                }
                kernel.take_refusals_of(&e.m.st, &pending.lint.frame.all)
            }
            None => Vec::new(),
        };
        stages.check += delta(crate::instr::count_with_workers(), i0);
        let refusals = e.filter_realized_kernel_refusals(refusals);
        let DriverPendingLint { lint, target, report, recycle: _recycle } = pending;
        if refusals.is_empty() && let LintTarget::Reader(input) = target {
            self.ensure_reader(e);
            if self.trace && let Some(lint_worker::Decline::Unexpected(reason)) = &self.start_decline {
                return Err(report.failure(format!("command reader failed: {reason}")));
            }
            if !self.unavailable && self.lane.is_some() {
                // The kernel window bounds speculative declarations. These commands have already passed it.
                // Allow small commands to run ahead of a slow linter until they grow the retained heap.
                const GROWTH: usize = 8 << 20;
                const MAX_REPORTS: usize = 64;
                while self.running.front_mut().is_some_and(|oldest| oldest.reply.ready()
                    || lean_rt::obj::small_object_reserved().saturating_sub(oldest.heap) >= GROWTH)
                    || self.running.len() >= MAX_REPORTS
                {
                    self.finish_one(e, first_error)?;
                }
                if self.unavailable || self.lane.as_ref().is_some_and(|lane| lane.retired()) {
                    self.unavailable = true;
                } else {
                    let lane = self.lane.as_ref().expect("a running reader");
                    match input.submit(e, lane, lint.clone()) {
                        Ok(reply) => {
                            if self.trace {
                                eprintln!("linter worker: {}:{}", e.m.st.names.display(e.module), report.cmd_idx);
                            }
                            self.running.push_back(RunningLint {
                                report, reply, fallback: lint, heap: lean_rt::obj::small_object_reserved(),
                            });
                            return Ok(());
                        }
                        Err(reason) => {
                            self.decline(&reason);
                            self.unavailable = true;
                            if self.trace { eprintln!("linter reader declined: {reason}"); }
                            if self.trace && matches!(reason, lint_worker::Decline::Unexpected(_)) {
                                return Err(report.failure(reason.to_string()));
                            }
                        }
                    }
                }
            }
        }
        self.drain(e, first_error)?;
        if !refusals.is_empty() {
            e.apply_refusal_fallbacks(&refusals, consts);
        }
        let meta0 = meta_instructions();
        let workers0 = (crate::instr::background(), crate::instr::tools());
        let i0 = crate::instr::raw();
        if let Some(c) = self.ilean.as_mut() {
            c.collect_command(e, &lint.info);
        }
        let ran = e.run_deferred_lint(lint, refusals, false);
        stages.elaborated(i0, meta0, workers0);
        let (msgs, extra, _, _) = ran.map_err(|x| report.failure(message(e, x)))?;
        report.complete(e, crate::elab::Elab::<crate::meta::Meta>::render_log(msgs, extra), first_error);
        Ok(())
    }
}

/// Run the linters of the file command synchronously, waiting for
/// the kernel checks its linters observe (`own`: all declarations of the command when `Elab.async` is
/// on, or those added without `Elab.async` when `lint_in_place` is true) BEFORE running any linter so
/// every linter sees the exact post-kernel message log on its single run. The language server waits
/// only once its kernel has finished loading imports (`kernel_ready`).
#[allow(clippy::too_many_arguments)]
pub(super) fn lint_command_sync<T>(
    e: &mut crate::elab::Elab<crate::meta::Meta>,
    unloaded: &Option<String>,
    stages: &mut Stages,
    input: crate::elab::lean_meta::LintInput<'_>,
    all: &[crate::name::Name],
    module_consts: &mut Vec<crate::env::Const>,
    lint_in_place: bool,
    kernel_ready: bool,
    finish_info: impl FnOnce(Option<crate::elab::lean_meta::CommandInfo>) -> T,
) -> Result<LintedCommand<T>, String> {
    let own: Vec<crate::name::Name> = all.iter().copied().filter(|&n| !lint_in_place || !e.declared_async(n)).collect();
    let waited = kernel_ready && !all.is_empty() && e.m.kernel.is_some();
    let mut later = Vec::new();
    let mut own_refusals = Vec::new();
    if waited {
        submit_declarations(&mut e.m, unloaded, stages)?;
        let refusals = match &mut e.m.kernel {
            Some(kernel) => {
                kernel.finish()?;
                kernel.take_refusals_of(&e.m.st, all)
            }
            None => Vec::new(),
        };
        let refusals = e.filter_realized_kernel_refusals(refusals);
        let (own_r, rest): (Vec<_>, Vec<_>) = refusals.into_iter().partition(|r| own.contains(&r.name(&mut e.m.st)));
        own_refusals = own_r;
        later = rest;
        if !own_refusals.is_empty() {
            let mut cmd_consts = std::mem::take(&mut e.effects.consts);
            e.apply_refusal_fallbacks(&own_refusals, &mut cmd_consts);
            e.apply_refusal_fallbacks(&own_refusals, module_consts);
            e.effects.consts = cmd_consts;
        }
    }
    let mut later_packed = false;
    let pre_lint = if !lint_in_place {
        e.prepare_async_linter_tasks(own_refusals)
    } else {
        let sync_res = if !own_refusals.is_empty() {
            let mut positioned: Vec<_> = own_refusals.into_iter().map(|r| {
                let name = r.name(&mut e.m.st);
                let (msg_pos, seq) = e.declared_sync_pos(name);
                (msg_pos, seq, r)
            }).collect();
            positioned.sort_by_key(|&(pos, seq, _)| (pos, seq));
            e.log_sync_kernel_refusals_at_positions(&positioned)
        } else {
            Ok(())
        };
        sync_res.and_then(|()| {
            if e.meta_loaded() {
                later_packed = true;
                e.pack_async_refusals_into_snapshot_tasks(&later)
            } else {
                Ok(())
            }
        })
    };
    // Release build-only roots before sweeping the command's pinned tactic contexts.
    let linted = pre_lint.and_then(|()| e.lint_frontend(input)).map(finish_info);
    e.clear_linted_trees();
    Ok(LintedCommand { linted, waited, later, later_packed })
}

/// What [`lint_command_sync`] leaves: the linters' result with the command's info trees as Lean's, whether the kernel
/// checked the command's declarations, and the refusals of those it checked asynchronously, which the caller reports
/// after the command's task logs (`report_kernel_refusals_in_command`) unless already packed into `snapshot_tasks`.
pub(super) struct LintedCommand<T> {
    pub(super) linted: crate::meta::R<T>,
    pub(super) waited: bool,
    pub(super) later: Vec<crate::kernel::worker::Refusal>,
    pub(super) later_packed: bool,
}

pub(super) fn submit_declarations(m: &mut crate::meta::Meta, unloaded: &Option<String>, stages: &mut Stages) -> Result<(), String> {
    m.select_kernel_branch();
    if m.kernel_pending.is_empty() && !m.kernel.as_ref().is_some_and(|kernel| kernel.has_parked()) { return Ok(()) }
    let i0 = crate::instr::count_with_workers();
    let pending: Vec<_> = m.kernel_pending.iter().filter_map(|&n| m.env.get(&m.st, n)).collect();
    let result = match &mut m.kernel {
        Some(kernel) => kernel.submit(&m.st, &m.env, &pending),
        None => Err(unloaded.clone().unwrap_or_else(|| "no kernel".into())),
    };
    stages.check += delta(crate::instr::count_with_workers(), i0);
    if result.is_ok() { m.kernel_pending.clear(); }
    result
}

/// Discard the failed build of module `m`, whose constants start at `start` in the environment: its kernel module
/// transaction, its records and its constants.
fn discard_build(cx: &mut Cx, m: &str, start: usize) {
    if let Some(kernel) = &mut cx.e.m.kernel {
        kernel.rollback_module().expect("rollback the kernel module transaction");
    }
    crate::elab::lean_meta::drop_records(m);
    forget_since(&mut cx.e.m, start);
}

/// Forget the environment's constants from the `start`-th on: a module's partial build.
pub(super) fn forget_since(meta: &mut crate::meta::Meta, start: usize) {
    let partial: Vec<crate::name::Name> = (start..meta.env.len()).map(|i| meta.env.name_at(i)).collect();
    let cur_mod = meta.modules.as_ref().and_then(|m| m.current);
    for n in partial {
        if meta.env.unseen_index_of(n).is_some_and(|i| i >= start) {
            meta.env.forget(n);
        }
        meta.env.unlist(n, |i| i < start);
        meta.env.remove_wf_for_module(n, cur_mod);
        meta.env.remove_structural_for_module(n, cur_mod);
    }
    meta.kernel_pending.clear();
}

/// Typed failure of a stock `.olean` stand-in conversion.
enum OleanError {
    /// Failed before `kernel.commit_module` succeeded and after confirmed clean `kernel.rollback_module()`
    /// (or before any kernel transaction opened): safe to roll back in-process and retry from source.
    Retryable {
        kind: Option<&'static str>,
        reason: String,
    },
    /// The kernel was lost, an installation failed after commit, or rollback itself failed:
    /// in-process worker/kernel state is not guaranteed clean, so in-process retry is forbidden.
    Irreversible {
        kind: Option<&'static str>,
        reason: String,
    },
}

impl OleanError {
    fn retryable(reason: String) -> Self {
        Self::Retryable { kind: None, reason }
    }

    fn adoption(reason: String) -> Self {
        Self::Retryable { kind: Some("adoption"), reason }
    }

    fn kernel(err: crate::kernel::worker::StandInCheckError) -> Self {
        Self::Retryable {
            kind: Some(err.kind),
            reason: format!("kernel check refused stock .olean ({}): {}", err.kind, err.message),
        }
    }

    fn irreversible(kind: Option<&'static str>, reason: String) -> Self {
        Self::Irreversible { kind, reason }
    }

    fn transaction(error: RequestError) -> Self {
        match error {
            RequestError::Refused(reason) => Self::retryable(reason),
            RequestError::Irreversible(reason) => Self::irreversible(None, reason),
        }
    }
}

/// What a stand-in installs ([`install_stand_in`]): stock's constants of the module (their terms persistent), the
/// equation infos of its functions defined by well-founded and structural recursion, its exported part
/// (`visibility.jsonl`'s line), its elaboration-data records (JSON lines), its parser entries and its extension entries
/// compacted for its artifact.
struct StandIn {
    consts: Vec<crate::env::Const>,
    wf: Vec<(Name, crate::env::WfEqnInfo)>,
    wf_packers: Vec<(Name, Vec<Vec<Name>>)>,
    structural: Vec<(Name, crate::env::StructuralEqnInfo)>,
    visibility: serde_json::Value,
    records: Records,
    parse: crate::parse::state::Module,
    regions: Option<crate::elab::lean_meta::ExportedRegions>,
}

/// A stand-in's records: stock's lines, or those its `.olean` gives once its constants are installed.
enum Records {
    Lines(Vec<String>),
    Stock(crate::elab::lean_meta::StockImages),
}

/// Enter module `m` as a stand-in for ours: stock's records, not those of a failed build of it (whose auxiliary
/// constants the stand-in does not have), and the constants a build of it added from the environment's `start`-th on
/// dropped from the index (the kernel's module transaction has been rolled back). The stand-in module
/// (`Modules::stand_in`), current.
fn enter_stand_in(cx: &mut Cx, m: &str, start: usize) -> u32 {
    crate::elab::lean_meta::drop_records(m);
    // Lightweight stand-in module entry: sets module identity, visibility, import rank, and repeated-constant pointers
    // without building the full elaboration `info.views` / `inst_trie` / `synth` state (populated lazily only when a
    // stand-in module needs `MetaM` for `no_index` simp keys or `sparse_cases_on` realization).
    cx.e.m.project_opts = Default::default();
    cx.e.project_options.clear();
    cx.e.m.set_opts(cx.e.m.project_opts);
    let name = crate::meta::discr::parse_name(&mut cx.e.m.st.names, m);
    cx.e.m.enter_module_for_stand_in(name);
    cx.e.refused_consts.clear();
    cx.e.simp_const_thms.clear();
    enter_module_lean_meta(cx);
    forget_since(&mut cx.e.m, start);
    let meta = &mut cx.e.m;
    let name = crate::meta::discr::parse_name(&mut meta.st.names, m);
    let modules = meta.modules.as_mut().expect("the build's modules");
    let ours = modules.index(name).expect("a project module");
    let stand_in_mod = modules.stand_in(ours);
    if cx.reference.is_some() { modules.mark_lossy(stand_in_mod) } else { modules.mark_converted(stand_in_mod) }
    modules.current = Some(stand_in_mod);
    meta.enter_stand_in_view();
    meta.entries_changed();
    stand_in_mod
}

/// Stand stock's export of module `m` (the `stock`-th module there, `visibility` its exported part) in for ours, which
/// failed ([`enter_stand_in`]): stock's constants checked by the kernel, its elaboration-data records, its parser entries
/// (`parse`) and the persistent extension entries of stock's `.olean` of it ([`install_stand_in`]).
fn stand_in(cx: &mut Cx, m: &str, k: usize, stock: usize, visibility: &str, start: usize, parse: crate::parse::state::Module, stages: &mut Stages) -> Result<(), String> {
    let stand_in_mod = enter_stand_in(cx, m, start);
    let meta = &mut cx.e.m;
    let name = crate::meta::discr::parse_name(&mut meta.st.names, m);
    let modules = meta.modules.as_ref().expect("the build's modules");
    let ours = modules.index(name).expect("a project module");
    let visible = modules.visible(ours);
    let renamed = imported_renames(&cx.set_renamed, &cx.renamed, |owner| visible.contains(owner));
    let meta = &mut cx.e.m;
    let pairs: Vec<_> = renamed.iter().map(|(&a, &b)| (a, b)).collect();
    let records = super::equiv::RecordRenaming::new(&meta.st.names, &pairs);
    let read = |p: std::path::PathBuf| std::fs::read(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()));
    let reference = cx.reference.as_ref().expect("a stock reference");
    let (export, meta_dir) = (reference.export.join(format!("{stock}.bin")), reference.meta.join(format!("{stock}.jsonl")));
    let st = std::mem::replace(&mut meta.st, crate::env::Store::empty());
    let (st, consts, wf, structural) = crate::ingest::read_module_persisted(st, stand_in_mod, &read(export), renamed);
    meta.st = st;
    let visibility = records.apply(serde_json::from_str(visibility).expect("visibility.jsonl"));
    // The stand-in's records are stock's, under the renaming; its Lean entries are those of stock's `.olean`.
    let stock_records = String::from_utf8(read(meta_dir)).expect("UTF-8");
    let lines = stock_records.lines().filter(|l| !l.is_empty()).map(|l| if records.is_empty() { l.to_string() } else {
        records.apply(super::equiv::record_json_value(&crate::json::J::parse(l))).to_string()
    }).collect();
    let is_module = visibility.get("module").and_then(|v| v.as_bool()).unwrap_or(false);
    let regions = crate::elab::lean_meta::export_stand_in_entries(&mut cx.e, m, is_module)?;
    // `Limits::NONE` is strictly confined to this non-CLI validation-reference stand-in path (`Inputs::Stock`);
    // all CLI stock `.olean` reuse goes through `from_olean` with the module's effective `Limits::from_options`.
    assert!(cx.reference.is_some(), "reference-only stand-in requires cx.reference");
    install_stand_in(cx, m, k, StandIn { consts, wf: wf.into_iter().collect(), wf_packers: Vec::new(), structural: structural.into_iter().collect(),
        visibility, records: Records::Lines(lines), parse, regions }, &crate::kernel::worker::Limits::NONE, stages, true, false, None)
        .map_err(|error| match error {
            OleanError::Retryable { reason, .. } => reason,
            OleanError::Irreversible { reason, .. } => {
                cx.retire_kernel(format!("irreversible stock stand-in failure for {m}: {reason}"));
                reason
            }
        })
}

/// Module `m` (the `k`-th) from its `.olean` of stock's build at `olean`, which Lake's build takes as up to date, as a
/// stand-in of it ([`enter_stand_in`], [`install_stand_in`]): its constants, records, parser entries and extension
/// entries as stock's build of it holds them (`lean_meta::stock_module`), its imports `imports`, its source `file` and Lake's
/// `settings` of it. Returns the messages stock's build of it logged ([`crate::elab::lean_meta::StockFiles`]).
/// On any pre-commit failure with confirmed clean kernel rollback (`OleanError::Retryable`), transactionally rolls back
/// all stand-in state so a subsequent source build or sibling module on the same worker starts from clean state.
/// On any post-commit or failed-rollback error (`OleanError::Irreversible`), leaves recovery/failure propagation to the caller.
fn from_olean(cx: &mut Cx, m: &str, k: usize, olean: &std::path::Path, file: &std::path::Path, untraced_olean: bool,
    imports: Vec<crate::parse::state::Import>, settings: Option<&str>, leap_built: &[LeapBuilt], start: usize, stages: &mut Stages,
    rollback_after_store: bool, is_precompile: bool, ilean_section: Option<&[u8]>)
    -> Result<(String, Vec<(std::path::PathBuf, crate::artifact::Hash)>), OleanError>
{
    let mod_name = crate::meta::discr::parse_name(&mut cx.e.m.st.names, m);
    let ours = cx.e.m.modules.as_ref().expect("the build's modules").index(mod_name).expect("a project module");
    let revision = cx.e.m.env.revision();
    let stand_in_mod = enter_stand_in(cx, m, start);
    let attempt = (|| -> Result<(String, Vec<(std::path::PathBuf, crate::artifact::Hash)>), OleanError> {
        let files = if untraced_olean {
            crate::elab::lean_meta::StockFiles::of_or_untraced(olean)
        } else {
            crate::elab::lean_meta::StockFiles::of(olean)
        }
        .map_err(OleanError::retryable)?;
        olean_fault("read", m);
        let (mut stock, regions, images, consumed) = crate::elab::lean_meta::stock_module(&mut cx.e, m, &files, stand_in_mod).map_err(OleanError::retryable)?;
        olean_fault("decode", m);
        // A plugin alone needs the order, and has a source.
        if file.extension().is_none_or(|e| e != "olean") && images.mixes_initializers() {
            return Err(OleanError::retryable("Lake's files don't tell the order of its `builtin_initialize` and `initialize` commands".into()));
        }
        // The module starts as its header starts it ([`module`]), Lake's settings and its imports' initializers included:
        // what those register (simp, simproc and grind sets, options) is what its records' Lean code finds.
        // There is none when the source is gone, and the build stands in the plan for it ([`super::plan::Headers`]).
        let text = if file.extension().is_some_and(|e| e == "olean") { String::new() } else {
            std::fs::read(file).map(|b| {
                let s = crlf_to_lf(decode_lossy_utf8(&b));
                match crate::parse::module::strip_hash_lang(&s) {
                    Ok(rest) if rest.len() != s.len() => rest.to_owned(),
                    _ => s,
                }
            }).map_err(|e| OleanError::retryable(format!("{}: {e}", file.display())))?
        };
        let name = crate::meta::discr::parse_name(&mut cx.e.m.st.names, m);
        cx.e.new_file(name, stock.visibility["module"] == true);
        let has_noindex = stock.consts.iter().any(|c| {
            matches!(c.kind, crate::env::Kind::Thm { .. }) && crate::meta::discr::contains_noindex(&cx.e.m.st, c.ty)
        });
        crate::elab::lean_meta::begin_stand_in_module(&mut cx.e, &file.to_string_lossy(), &text, settings, &images, has_noindex).map_err(OleanError::retryable)?;
        // Apply THIS module's own effective Lake options (preserving explicit zero = unlimited and avoiding any
        // option leakage from earlier modules or other targets on this worker).
        cx.e.m.project_opts = crate::meta::Opts::default();
        for (key, value) in &cx.e.project_options {
            cx.e.m.project_opts.set(key, value);
        }
        cx.e.m.set_opts(cx.e.m.project_opts);
        let limits = crate::kernel::worker::Limits::from_options(&cx.e.m.opts);
        // Over its imports, as its header has them (after `begin_stand_in_module` so `env::environment` is reused).
        if !cx.set_renamed_stock.is_empty() || !leap_built.is_empty() {
            images.populate_mixing(&mut cx.e, &mut stock).map_err(OleanError::retryable)?;
            mixing(cx, &stock, leap_built).map_err(OleanError::retryable)?;
        }
        let records = Records::Stock(images);
        let st = &mut cx.e.m.st;
        let persist = |st: &mut crate::env::Store, e: crate::expr::Expr| st.persist(e).expect("the persistent segment is full");
        let consts = stock.consts.into_iter().map(|mut c| {
            c.ty = persist(st, c.ty);
            match &mut c.kind {
                crate::env::Kind::Def { value, .. } | crate::env::Kind::Opaque { value, .. } => *value = persist(st, *value),
                crate::env::Kind::Thm { value, .. } => *value = persist(st, value.expect_ready()).into(),
                crate::env::Kind::Rec { rules, .. } => for r in rules { r.rhs = persist(st, r.rhs); },
                _ => {}
            }
            c
        }).collect();
        let parse = crate::parse::state::Module { imports, entries: stock.parser };
        install_stand_in(cx, m, k, StandIn { consts, wf: stock.wf, wf_packers: stock.wf_packers, structural: stock.structural, visibility: stock.visibility,
            records, parse, regions: Some(regions) }, &limits, stages, !recovery::in_lane(), is_precompile, ilean_section)?;
        olean_fault("install", m);
        Ok((files.messages(), consumed))
    })();
    let retryable = matches!(attempt, Err(OleanError::Retryable { .. }));
    if retryable || (attempt.is_ok() && rollback_after_store) {
        crate::elab::lean_meta::drop_records(m);
        rollback_olean(&mut cx.e.m, revision, start, stand_in_mod, ours);
        if retryable {
            enter_module(cx, m);
        }
        drop(cx.e.take_module_messages());
        cx.e.project_options.clear();
        cx.e.m.project_opts = crate::meta::Opts::default();
        cx.e.m.set_opts(cx.e.m.project_opts);
        cx.e.m.entries_changed();
    }
    attempt
}

/// A conversion may shadow a realization in an unrelated module. Restore the exact
/// index the lane inherited so the next sibling can adopt its imports' realizations.
/// `install_stand_in` restores the recursion tables separately.
fn rollback_olean(meta: &mut crate::meta::Meta, revision: usize, start: usize, stand_in: u32, ours: u32) {
    meta.env.select(revision);
    for i in start..meta.env.len() {
        let n = meta.env.name_at(i);
        meta.env.unlist(n, |j| j < start);
    }
    meta.kernel_pending.clear();
    meta.modules.as_mut().expect("the build's modules").rollback_stand_in(stand_in, ours, start);
}

fn olean_fault_matches(phase: &str, module: &str) -> bool {
    std::env::var("LEAP_TEST_OLEAN_FAULT").is_ok_and(|p| {
        p == phase || p.strip_prefix(phase).and_then(|rest| rest.strip_prefix(':')) == Some(module)
    })
}

/// The gate's fault at phase `phase` of a conversion of stock's `.olean` (`LEAP_TEST_OLEAN_FAULT`, which only its test
/// sets): the process aborts there, as a fault converting a file would end it, and the build goes on from source.
fn olean_fault(phase: &str, module: &str) {
    if olean_fault_matches(phase, module) { std::process::abort(); }
}

/// Test-only fallible error injection (`LEAP_TEST_OLEAN_FAULT`) for post-commit stand-in failures.
fn olean_error_fault(phase: &str, module: &str) -> Result<(), String> {
    if olean_fault_matches(phase, module) {
        Err(format!("injected {phase} failure"))
    } else {
        Ok(())
    }
}

/// The mixing rule: a module of stock's build stands in over imports leap built itself (`leap_built`, the toolchain's
/// apart) only where what it takes from them is the same as stock's.
///
/// Their declarations are (the compatibility contract), but an auxiliary one (`equiv::auxiliary`: `match_N`,
/// `_proof_N`, `_simp_N`, …) leap built may be named apart from stock's, and the same name may denote another
/// declaration of the same type, which the kernel accepts. Of a theorem that is any proof of its statement, which leap's
/// kernel checks the module against: the module's constants and equation infos may mention an auxiliary theorem of
/// theirs, and an auxiliary definition only when it is stock's ([`same_auxiliaries`]).
///
/// Their compiled code is leap's compiler's. A function the module's compiled code calls (its IR declarations', less
/// its own) is classified by the import whose compiled code defines it ([`crate::elab::lean_meta::ir_definer`]).
/// For a declaration and its reduced-arity and boxed forms, check the interface ([`same_interfaces`]) and any
/// auxiliary definition. For a compiler-generated helper, even the same name and interface can denote another
/// function. Require identical IR and check all its callees by the same rule. For helpers in the
/// module's LCNF and specialisation cache, check the earlier compiler phases and their dependencies too.
fn mixing(cx: &mut Cx, stock: &crate::elab::lean_meta::stock::StockModule, leap_built: &[LeapBuilt]) -> Result<(), String> {
    // The names the dependency set's own build gives apart from stock's (its recorded renames, the toolchain's among
    // them): stock's name, which the module mentions or calls, is another declaration of leap's, or none.
    if !cx.set_renamed_stock.is_empty() {
        let meta = &cx.e.m;
        let names = &meta.st.names;
        let exprs = stock.consts.iter().flat_map(|c| [Some(c.ty), c.ready_value()]).flatten()
            .chain(stock.wf.iter().flat_map(|(_, w)| [w.ty, w.value]))
            .chain(stock.structural.iter().flat_map(|(_, s)| [s.ty, s.value]));
        if let Some(n) = mentioned_in(&meta.st, exprs.collect()).into_iter().find(|n| cx.set_renamed_stock.contains(n)) {
            return Err(format!("it mentions {}, which leap's build of its imports names apart", names.display(n)));
        }
        if let Some(&f) = stock.ir_uses.iter().find(|&&f| cx.set_renamed_stock.contains(&compiled_declaration(names, f))) {
            return Err(format!("its compiled code calls {}, which leap's build of its imports names apart", names.display(f)));
        }
        if let Some(&n) = stock.compiler_uses.0.iter().chain(&stock.compiler_uses.1).find(|n| cx.set_renamed_stock.contains(n)) {
            return Err(format!("its compiler data names {}, which leap's build of its imports names apart", names.display(n)));
        }
    }
    if leap_built.is_empty() { return Ok(()) }
    let theirs: FxHashSet<Name> = leap_built.iter().map(|b| crate::meta::discr::parse_name(&mut cx.e.m.st.names, &b.module)).collect();
    // The auxiliary definitions of those the module takes, each with its import and how the module takes it: taken when
    // they are stock's ([`same_auxiliaries`]).
    let mut auxiliaries: Vec<(Name, Name, bool, String)> = Vec::new();
    // The module of declaration `i` of the environment.
    let owner = |meta: &crate::meta::Meta, i: usize| {
        let modules = meta.modules.as_ref().expect("the build's modules");
        modules.name(modules.of_const(i))
    };
    let own: FxHashSet<Name> = stock.consts.iter().map(|c| c.name).collect();
    {
        let meta = &cx.e.m;
        let names = &meta.st.names;
        let exprs = stock.consts.iter().flat_map(|c| [Some(c.ty), c.ready_value()]).flatten()
            .chain(stock.wf.iter().flat_map(|(_, w)| [w.ty, w.value]))
            .chain(stock.structural.iter().flat_map(|(_, s)| [s.ty, s.value]));
        for n in mentioned_in(&meta.st, exprs.collect()) {
            if own.contains(&n) || !super::equiv::auxiliary(names, n) { continue; }
            let Some(i) = meta.env.unseen_index_of(n) else { continue };
            let m = owner(meta, i);
            if theirs.contains(&m) && !matches!(meta.env.at(&meta.st, i).kind, crate::env::Kind::Thm { .. }) {
                auxiliaries.push((m, n, false, format!("it mentions {}", names.display(n))));
            }
        }
    }
    let own_ir: FxHashSet<Name> = stock.own_ir.iter().copied().collect();
    let sources: Sources = leap_built.iter().map(|b| (crate::meta::discr::parse_name(&mut cx.e.m.st.names, &b.module), b)).collect();
    // The gate's call of `LEAP_TEST_IR_USE` (which only its test sets): one no import defines, of no compiled code, or of
    // one stock's build has none of (`LEAP_TEST_STOCK_IR_DROP`, [`same_interfaces`]).
    let test_use = std::env::var("LEAP_TEST_IR_USE").ok().map(|f| crate::meta::discr::parse_name(&mut cx.e.m.st.names, &f));
    // The functions of imports leap built whose interface its calls need, with the import.
    let mut calls: Vec<(Name, Name)> = Vec::new();
    let mut ir: Vec<_> = stock.ir_uses.iter().chain(&test_use).copied().filter(|f| !own_ir.contains(f)).collect();
    let (bodies, keys) = &stock.compiler_uses;
    // A specialisation key also contains markers with no declaration. An unknown
    // marker cannot match. A real use takes precedence over a marker.
    let mut todo: Vec<_> = keys.iter().map(|&n| (n, true)).chain(bodies.iter().map(|&n| (n, false)))
        .filter(|(n, _)| !own.contains(n) && !own_ir.contains(n)).collect();
    let mut provider: Option<StockCode> = None;
    for phase in [HelperPhase::Lcnf, HelperPhase::Ir] {
        let compiler = phase == HelperPhase::Lcnf;
        if !compiler { todo.extend(ir.drain(..).map(|f| (f, false))); }
        let mut seen = FxHashSet::default();
        while !todo.is_empty() {
            let mut asked: FxHashMap<Name, Vec<Name>> = FxHashMap::default();
            while let Some((f, in_key)) = todo.pop() {
                if seen.contains(&f) { continue; }
                let decl = compiled_declaration(&cx.e.m.st.names, f);
                let how = if compiler { "its compiler data names" } else { "its compiled code calls" };
                if cx.set_renamed_stock.contains(&decl) || cx.set_renamed_stock.contains(&f) {
                    return Err(format!("{how} {}, which leap's build of its imports names apart", cx.e.m.st.names.display(f)));
                }
                let Some(definer) = crate::elab::lean_meta::ir_definer(&mut cx.e, f)? else {
                    if in_key { continue; }
                    return Err(format!("{how} {}, which none of its imports defines", cx.e.m.st.names.display(f)));
                };
                seen.insert(f);
                if !theirs.contains(&definer) { continue; }
                let meta = &cx.e.m;
                let names = &meta.st.names;
                if meta.env.unseen_index_of(decl).is_some_and(|i| owner(meta, i) == definer) {
                    if super::equiv::auxiliary(names, decl) {
                        auxiliaries.push((definer, decl, true, format!("{how} {}", names.display(f))));
                    }
                    // LCNF can name a declaration without compiled code.
                    if !compiler || decl != f { calls.push((definer, f)); }
                    continue;
                }
                // Follow the LCNF graph before the IR graph. Each helper the compiler
                // can inline must also agree at runtime, even if not called directly.
                if compiler { ir.push(f); }
                asked.entry(definer).or_default().push(f);
            }
            let current = provider.as_ref().and_then(|p| asked.remove_entry(&p.definer));
            for (definer, functions) in current.into_iter().chain(asked) {
                let missing: Vec<_> = functions.iter().copied().filter(|&f| !cx.stock_helpers.contains_key(&(definer, f, phase))).collect();
                if !missing.is_empty() {
                    let checked = match recorded(cx, &sources, definer) {
                        Some(differs) => crate::elab::lean_meta::helper_uses(&mut cx.e, definer, phase, &missing).map(|uses| missing.iter().zip(uses)
                            .map(|(f, uses)| if differs.helpers.contains(f) { Err("stock's is another".into()) } else { uses }).collect()),
                        None => provider_code(&mut provider, cx, &sources, definer, phase).and_then(|code| code.helpers(&mut cx.e, &missing)),
                    }.unwrap_or_else(|e| vec![Err(e); missing.len()]);
                    for (f, result) in missing.into_iter().zip(checked) {
                        cx.stock_helpers.insert((definer, f, phase), result);
                    }
                }
                for f in functions {
                    let deps = cx.stock_helpers[&(definer, f, phase)].as_ref().map_err(|e| {
                        let names = &cx.e.m.st.names;
                        format!("its compiled code calls {}, which leap's compiler made in {}: {e}", names.display(f), names.display(definer))
                    })?;
                    todo.extend(deps.iter().map(|&n| (n, false)));
                }
            }
        }
        if compiler { provider = None; }
    }
    same_auxiliaries(cx, &sources, &theirs, auxiliaries)?;
    same_interfaces(cx, &sources, &calls, provider)
}

/// Reuse the current provider for further calls in a helper chain and its interfaces.
/// Release it before reading the next provider, even if the next read fails.
fn provider_code<'a>(provider: &'a mut Option<StockCode>, cx: &Cx, sources: &Sources,
    definer: Name, phase: HelperPhase) -> Result<&'a StockCode, String>
{
    if provider.as_ref().is_none_or(|p| p.definer != definer) {
        *provider = None;
        *provider = Some(StockCode::read(&stock_files(cx, sources, definer)?, definer, phase)?);
    }
    Ok(provider.as_ref().expect("loaded provider"))
}

/// That each auxiliary definition `decl` of an import leap built (`definer`, of `theirs`) that the module takes (`how`)
/// is stock's: stock's build of the import has a definition of that name of the same kind, universe parameters, type and
/// value as leap's build has it ([`stock_differs`]), and so does each auxiliary definition of `theirs` it mentions. The
/// same name then denotes the same declaration in both builds, as a declaration that is not auxiliary does. Where the
/// module's compiled code or compiler data depends on one (`code`), its compiled code must come from what is compared: of
/// an opaque definition (a `partial def`, whose code is its `_unsafe_rec`) both builds have `_unsafe_rec`, which is
/// compared in turn, or neither, and then the definition is refused. Stock's build is read as [`same_interfaces`] reads
/// it ([`stock_olean`]); a verdict is kept for the lane ([`Cx::stock_auxiliaries`]).
fn same_auxiliaries(cx: &mut Cx, sources: &Sources, theirs: &FxHashSet<Name>,
    mut todo: Vec<(Name, Name, bool, String)>) -> Result<(), String>
{
    // The gate's auxiliary definition of `LEAP_TEST_STOCK_AUX_OTHER` (which only its test sets): stock's read as another.
    let other = std::env::var("LEAP_TEST_STOCK_AUX_OTHER").ok().map(|n| crate::meta::discr::parse_name(&mut cx.e.m.st.names, &n));
    let mut checked: FxHashSet<(Name, bool)> = FxHashSet::default();
    while !todo.is_empty() {
        todo.retain(|&(_, decl, code, _)| !checked.contains(&(decl, code)));
        // Stock's of this round's not yet read, with the `_unsafe_rec` of each opaque one, per import.
        let mut asked: FxHashMap<Name, Vec<Name>> = FxHashMap::default();
        for &(definer, decl, _, _) in &todo {
            let meta = &mut cx.e.m;
            let opaque = matches!(meta.env.at(&meta.st, meta.env.unseen_index_of(decl).expect("a declaration of the environment")).kind,
                crate::env::Kind::Opaque { .. });
            let rec = opaque.then(|| meta.st.names.str(decl, "_unsafe_rec"));
            for n in std::iter::once(decl).chain(rec) {
                if !cx.stock_auxiliaries.contains_key(&(definer, n)) { asked.entry(definer).or_default().push(n); }
            }
        }
        for (definer, mut decls) in asked {
            decls.sort_unstable();
            decls.dedup();
            let verdicts = match recorded(cx, sources, definer) {
                Some(differs) => {
                    let meta = &cx.e.m;
                    Ok(decls.iter().map(|&n| match (differs.auxiliaries.contains(&n), meta.env.unseen_index_of(n)) {
                        (true, _) => Some(Some("another".to_string())),
                        (false, Some(i)) => Some((!matches!(meta.env.at(&meta.st, i).kind, crate::env::Kind::Def { .. } | crate::env::Kind::Opaque { .. }))
                            .then(|| NOT_A_DEFINITION.to_string())),
                        (false, None) => None,
                    }).collect())
                }
                None => stock_olean(cx, sources, definer).and_then(|olean| auxiliary_verdicts(cx, &olean, &decls)),
            };
            let names = &cx.e.m.st.names;
            let verdicts: Vec<_> = verdicts.map_err(|e| format!("{}, an auxiliary definition of {}, which leap built, whose stock build is not read: {e}",
                todo.iter().find(|t| t.0 == definer).expect("asked").3, names.display(definer)))?;
            for (n, mut verdict) in decls.into_iter().zip(verdicts) {
                if other == Some(n) { verdict = Some(Some("another".to_string())); }
                cx.stock_auxiliaries.insert((definer, n), verdict);
            }
        }
        let mut next = Vec::new();
        for (definer, decl, code, how) in todo.drain(..) {
            if !checked.insert((decl, code)) { continue; }
            let meta = &mut cx.e.m;
            let refused = |d: &str, names: &crate::name::Names|
                format!("{how}, an auxiliary definition of {}, which leap built: stock's is {d}", names.display(definer));
            if let Some(Some(Some(d))) = cx.stock_auxiliaries.get(&(definer, decl)) { return Err(refused(d, &meta.st.names)); }
            let ours = meta.env.at(&meta.st, meta.env.unseen_index_of(decl).expect("a declaration of the environment"));
            let (ty, value, opaque) = match ours.kind {
                crate::env::Kind::Def { value, .. } => (ours.ty, value, false),
                crate::env::Kind::Opaque { value, .. } => (ours.ty, value, true),
                _ => unreachable!("a verdict of `stock_differs` refuses a declaration that is no definition"),
            };
            // An `@[extern]` definition's compiled code is the attribute's: its value says nothing of it.
            if code && !opaque && crate::elab::lean_meta::is_extern(&mut cx.e, decl)? {
                return Err(refused("not evidence of its compiled code: an `@[extern]` definition", &cx.e.m.st.names));
            }
            let meta = &mut cx.e.m;
            if opaque {
                let rec = meta.st.names.str(decl, "_unsafe_rec");
                match cx.stock_auxiliaries[&(definer, rec)] {
                    Some(Some(ref d)) => return Err(refused(&format!("another: its `_unsafe_rec` is {d}"), &meta.st.names)),
                    Some(None) => next.push((definer, rec, code, format!("{how}, whose code is {}", meta.st.names.display(rec)))),
                    None if code => return Err(refused("not evidence of its compiled code: an opaque definition without `_unsafe_rec`", &meta.st.names)),
                    None => {}
                }
            }
            let st = &meta.st;
            let names = &st.names;
            for n in mentioned_in(st, vec![ty, value]) {
                if n == decl || !super::equiv::auxiliary(names, n) { continue; }
                let Some(i) = meta.env.unseen_index_of(n) else { continue };
                let modules = meta.modules.as_ref().expect("the build's modules");
                let m = modules.name(modules.of_const(i));
                if theirs.contains(&m) && !matches!(meta.env.at(st, i).kind, crate::env::Kind::Thm { .. }) {
                    next.push((m, n, code, format!("{how}, whose definition mentions {}", names.display(n))));
                }
            }
        }
        todo = next;
    }
    Ok(())
}

/// Whether each auxiliary definition of `decls` is the same in stock's build `olean` of its module as in leap's: none of one that neither
/// has, else how it differs, or none when it doesn't.
fn auxiliary_verdicts(cx: &mut Cx, olean: &crate::elab::lean_meta::StockOlean, decls: &[Name]) -> Result<Vec<Option<Option<String>>>, String> {
    let consts = olean.constants(&mut cx.e, decls)?;
    let (st, env) = (&cx.e.m.st, &cx.e.m.env);
    Ok(decls.iter().zip(consts).map(|(&n, stock)| match (stock, env.unseen_index_of(n)) {
        (None, None) => None,
        (Some(stock), Some(i)) => Some(stock_differs(st, &stock, env.at(st, i))),
        (None, Some(_)) => Some(Some("not in stock's build of it".to_string())),
        (Some(_), None) => Some(Some("not in leap's build of it".to_string())),
    }).collect())
}

const NOT_A_DEFINITION: &str = "another: not a definition in both builds";

/// How stock's constant `stock` of an auxiliary definition differs from leap's `ours` of the same name, as a refusal
/// says it; none when they are the same definition: both definitions or both opaque ones, of the same universe
/// parameters, and of type and value the same up to binder names and metadata ([`first_difference`]).
fn stock_differs(st: &crate::env::Store, stock: &crate::env::Const, ours: &crate::env::Const) -> Option<String> {
    use crate::env::Kind;
    let value = |c: &crate::env::Const| match c.kind {
        Kind::Def { value, .. } => Some((false, value)),
        Kind::Opaque { value, .. } => Some((true, value)),
        _ => None,
    };
    let (Some((stock_opaque, x)), Some((opaque, y))) = (value(stock), value(ours)) else {
        return Some(NOT_A_DEFINITION.into());
    };
    if stock_opaque != opaque {
        Some(format!("another: {} where leap's is {}", if stock_opaque { "opaque" } else { "a definition" }, if opaque { "opaque" } else { "a definition" }))
    } else if stock.lparams != ours.lparams {
        Some("another: of other universe parameters".into())
    } else if let Some(d) = first_difference(st, stock.ty, ours.ty) {
        Some(format!("another: its type has {d}"))
    } else {
        first_difference(st, x, y).map(|d| format!("another: its value has {d}"))
    }
}

/// Stock's build of the import `definer` leap built: its `.olean` beside its source `sources[definer]`, whose trace
/// records the source as it is (Lake's build of the module took it as up to date with it), read once per lane.
fn stock_olean(cx: &mut Cx, sources: &Sources, definer: Name) -> Result<crate::elab::lean_meta::StockOlean, String> {
    if let Some(read) = cx.stock_oleans.get(&definer) { return read.clone(); }
    let read = stock_files(cx, sources, definer).and_then(|files| crate::elab::lean_meta::StockOlean::read(&files));
    cx.stock_oleans.insert(definer, read.clone());
    read
}

fn stock_files(cx: &Cx, sources: &Sources, definer: Name) -> Result<crate::elab::lean_meta::StockFiles, String> {
    let module = cx.e.m.st.names.module_text(definer);
    let file = &sources[&definer].source;
    match super::lsp_env::find_olean(&module, &cx.search_path, &[]) {
        Some(olean) if crate::build::plan::source_traced(&module, file, &olean) => crate::elab::lean_meta::StockFiles::of(&olean),
        Some(_) => Err("its build's trace does not record its source as it is".into()),
        None => Err(format!("stock has no build of {module}")),
    }
}

/// Where stock's term `a` and leap's `b` differ apart from their binders' names and kinds and their metadata, as Lean's
/// kernel compares terms: the first pair of subterms that differ, as a message writes them; none when they are equal.
/// Stock's, converted from its `.olean`, is not the same node as an equal one of leap's, nor are its levels and literals:
/// leaves compare by their values ([`crate::env::Store::same_leaf`]), and a pair of shared subterms once.
fn first_difference(st: &crate::env::Store, a: crate::expr::Expr, b: crate::expr::Expr) -> Option<String> {
    use crate::expr::E;
    let mut todo = vec![(a, b)];
    let mut seen: FxHashSet<(crate::expr::Expr, crate::expr::Expr)> = FxHashSet::default();
    while let Some((a, b)) = todo.pop() {
        if a == b || !seen.insert((a, b)) { continue; }
        match (st.get(a), st.get(b)) {
            (E::App(f, x), E::App(g, y)) => todo.extend([(x, y), (f, g)]),
            (E::Lam(_, _, t, x), E::Lam(_, _, u, y)) | (E::Pi(_, _, t, x), E::Pi(_, _, u, y)) => todo.extend([(x, y), (t, u)]),
            (E::Let(_, t, v, x, _), E::Let(_, u, w, y, _)) => todo.extend([(x, y), (v, w), (t, u)]),
            (E::MData(_, x), _) => todo.push((x, b)),
            (_, E::MData(_, y)) => todo.push((a, y)),
            (E::Proj(s, i, x), E::Proj(t, j, y)) if s == t && st.ex.proj_index_eq(i, j) => todo.push((x, y)),
            (x, y) if st.same_leaf(x, y) => {}
            _ => return Some(format!("{} where leap's has {}", super::equiv::show_expr(st, a, 3), super::equiv::show_expr(st, b, 3))),
        }
    }
    None
}

/// The declaration whose compiled code function `f` is: itself, or the one its boxed form (`_boxed`) boxes, or its
/// reduced-arity form (`_redArg`) reduces, or that one's boxed form.
fn compiled_declaration(names: &crate::name::Names, f: Name) -> Name {
    compiled_form(names, f).0
}

/// Function `f` of compiled code as the declaration it is the compiled code of ([`compiled_declaration`]) and whether it
/// is that declaration's reduced-arity form or its boxed form, named as Lean names them: the boxed form appends `_boxed`
/// (`mkBoxedName`, `Name.mkStr`: after a hygienic name's macro scopes), the reduced-arity form `_redArg` (`ReduceArity`,
/// `Name.append`: before them), so `h._redArg._@.M._hyg.3._boxed` is of `h._@.M._hyg.3`. A declaration no name of the
/// store has is none.
fn compiled_form(names: &crate::name::Names, f: Name) -> (Name, bool) {
    let unboxed = if names.last_str(f) == Some("_boxed") { names.prefix(f) } else { f };
    let base = names.erase_macro_scopes(unboxed);
    let (decl, reduced) = if names.last_str(base) == Some("_redArg") { (names.prefix(base), true) } else { (base, false) };
    if base == unboxed { return (decl, reduced); }
    let mut scopes = Vec::new();
    let mut n = unboxed;
    while n != base {
        scopes.push(names.part(n));
        n = names.prefix(n);
    }
    let decl = scopes.into_iter().rev().try_fold(decl, |n, p| names.find(n, p)).unwrap_or(Name::ANON);
    (decl, reduced)
}

/// A function's interface in compiled code (LeapMeta's `irSig`: its parameters' IR types and which are borrowed, and its
/// result's), and when its body applies its reduced-arity form, the positions of the parameters it passes it (`irVia`).
type Head = (String, Option<String>);

/// Whether a call stock compiled against a function of interface `stock` fits leap's build of it, of interface `leap`.
fn same_sig(leap: &Head, stock: Option<&Head>) -> bool {
    stock.is_some_and(|s| s.0 == leap.0)
}

/// Whether a reduced-arity form (`_redArg`), whose parameters are those of its declaration the compiled body still uses,
/// keeps the same ones in leap's build as in stock's: both builds' wrappers of it (heads `leap` and `stock`) are of one
/// interface and apply it, passing it their parameters at the same positions. A wrapper that applies none shows nothing,
/// and the form is refused; except a form that reads no argument ([`reads_no_argument`]): every parameter `void` or `◾`,
/// whose equal interfaces pin its arity, borrows and result, so which parameters it keeps cannot change what it reads.
fn same_mask(leap: Option<&Head>, stock: Option<&Head>) -> bool {
    match (leap, stock) {
        (Some((sig, Some(via))), Some((stock_sig, Some(stock_via)))) => sig == stock_sig && via == stock_via && !via.contains('?'),
        _ => false,
    }
}

/// Whether a function of interface `sig` takes nothing it reads: each of its parameters `void` or irrelevant (`◾`),
/// passed `◾` by every call, as a reduced-arity form that keeps no parameter or only the world token takes them.
fn reads_no_argument(sig: &str) -> bool {
    let params = sig.strip_prefix('(').and_then(|s| s.split_once(") →")).map_or("", |(p, _)| p);
    params.split(", ").filter(|p| !p.is_empty()).all(|p| matches!(p.trim_start_matches("@& "), "void" | "◾"))
}

/// A head as messages write it.
fn show(h: Option<&Head>) -> String {
    match h {
        Some((sig, Some(via))) => format!("{sig} via {via}"),
        Some((sig, None)) => sig.clone(),
        None => "none".into(),
    }
}

/// That leap's build of each import `definer` compiled each function `f` of `calls` to the interface stock's build of it
/// did ([`same_sig`]), which stock compiled the module's calls against, and of a reduced-arity form that reads an
/// argument ([`reads_no_argument`]), kept the same parameters ([`same_mask`]). Stock's build of an import is its `.olean` beside its source `sources[definer]`, whose
/// trace records the source as it is (Lake's build of the module took it as up to date with it), read once per import
/// and lane for the functions asked of it ([`StockCode::heads`]).
fn same_interfaces(cx: &mut Cx, sources: &Sources, calls: &[(Name, Name)], mut provider: Option<StockCode>) -> Result<(), String> {
    // The gate's import without stock's compiled code of `LEAP_TEST_STOCK_IR_DROP` (which only its test sets): a call of
    // it is refused.
    let dropped = std::env::var("LEAP_TEST_STOCK_IR_DROP").ok().map(|f| crate::meta::discr::parse_name(&mut cx.e.m.st.names, &f));
    let mut wanted: Vec<(Name, Called)> = Vec::new();
    for &(definer, f) in calls {
        let Some(called) = called(cx, definer, f)? else {
            let names = &cx.e.m.st.names;
            return Err(format!("its compiled code calls {}, of which leap's build of {} has no compiled code", names.display(f), names.display(definer)));
        };
        match recorded(cx, sources, definer) {
            Some(differs) if differs.interfaces.contains(&f) => {
                let names = &cx.e.m.st.names;
                return Err(format!("its compiled code calls {}, which leap's build of {} compiles to another interface than stock's", names.display(f), names.display(definer)));
            }
            Some(_) => {}
            None => wanted.push((definer, called)),
        }
    }
    // Stock's heads of those, read per import for the ones not read yet.
    let mut asked: FxHashMap<Name, Vec<Name>> = FxHashMap::default();
    for (definer, called) in &wanted {
        for n in called.names() {
            let known = cx.stock_ir_heads.get(definer).is_some_and(|h| h.as_ref().map_or(true, |h| h.contains_key(&n)));
            if !known { asked.entry(*definer).or_default().push(n); }
        }
    }
    let current = provider.as_ref().and_then(|p| asked.remove_entry(&p.definer));
    for (definer, mut names) in current.into_iter().chain(asked) {
        names.sort_unstable();
        names.dedup();
        let read = provider_code(&mut provider, cx, sources, definer, HelperPhase::Ir)
            .and_then(|code| code.heads(&mut cx.e, &names));
        match read {
            Ok(heads) => { cx.stock_ir_heads.entry(definer).or_insert_with(|| Ok(FxHashMap::default())).as_mut().expect("read").extend(names.into_iter().zip(heads)); }
            Err(e) => { cx.stock_ir_heads.insert(definer, Err(e)); }
        }
    }
    let names = &cx.e.m.st.names;
    for (definer, called) in &wanted {
        let stock = cx.stock_ir_heads[definer].as_ref()
            .map_err(|e| format!("its compiled code calls {} of {}, whose stock build is not read: {e}", names.display(called.function), names.display(*definer)))?;
        let stock_of = |n: Name| if dropped == Some(n) { None } else { stock[&n].as_ref() };
        if let Some((which, leap, stock)) = called.differs(stock_of) {
            return Err(format!("its compiled code calls {}, {which} leap's build of {} compiles to {leap}, stock's to {stock}", names.display(called.function), names.display(*definer)));
        }
    }
    Ok(())
}

/// A function of an import leap built that a module's compiled code calls, and of a reduced-arity form its wrapper, with leap's head of each.
struct Called {
    function: Name,
    head: Head,
    wrapper: Option<(Name, Option<Head>)>,
}

/// The function `f` of module `definer` as its callers see it: none when leap's build of the module has no compiled code of it.
fn called(cx: &mut Cx, definer: Name, f: Name) -> Result<Option<Called>, String> {
    let Some(head) = crate::elab::lean_meta::ir_head(&mut cx.e, definer, f, false)? else { return Ok(None) };
    let (decl, reduced) = compiled_form(&cx.e.m.st.names, f);
    let wrapper = match reduced {
        true => Some((decl, crate::elab::lean_meta::ir_head(&mut cx.e, definer, decl, true)?)),
        false => None,
    };
    Ok(Some(Called { function: f, head, wrapper }))
}

impl Called {
    fn names(&self) -> impl Iterator<Item = Name> + use<> { std::iter::once(self.function).chain(self.wrapper.as_ref().map(|(w, _)| *w)) }

    /// Which of the two a call that stock compiled does not fit, as a refusal says it, with leap's head of it and stock's: `stock_of` is
    /// stock's head of a function.
    fn differs<'a>(&self, stock_of: impl Fn(Name) -> Option<&'a Head>) -> Option<(&'static str, String, String)> {
        let stock = stock_of(self.function);
        if !same_sig(&self.head, stock) { return Some(("which", self.head.0.clone(), stock.map_or("none".into(), |h| h.0.clone()))); }
        let (w, leap) = self.wrapper.as_ref().filter(|_| !reads_no_argument(&self.head.0))?;
        let stock = stock_of(*w);
        (!same_mask(leap.as_ref(), stock)).then(|| ("whose declaration", show(leap.as_ref()), show(stock)))
    }
}

/// An import that leap built itself: its source, and what leap's package cache records of stock's build of it, when Lake's check took that in place of its files.
pub(super) struct LeapBuilt {
    module: String,
    source: std::path::PathBuf,
    record: Option<std::sync::Arc<super::stock_records::StockRecord>>,
}

type Sources<'a> = FxHashMap<Name, &'a LeapBuilt>;

/// What differs between stock's build of the import `definer` and leap's by the record of it: none where Lake's check read stock's files,
/// which tell it themselves.
fn recorded(cx: &mut Cx, sources: &Sources, definer: Name) -> Option<std::rc::Rc<super::stock_records::Differing>> {
    if let Some(known) = cx.stock_recorded.get(&definer) { return known.clone(); }
    let import = sources[&definer];
    let differs = import.record.as_ref().map(|record| std::rc::Rc::new(super::stock_records::Differing::of(&mut cx.e.m.st.names, &record.differs)));
    cx.stock_recorded.insert(definer, differs.clone());
    differs
}

/// What [`mixing`] would refuse of the import `definer` for a difference between leap's build of it and stock's, whose `.olean` is `olean`.
/// Which question is asked of a name depends on the importer: a function is a declaration of `definer` or a helper by which module's copy of a
/// constant the importer sees. So each is asked of every name here that it can be asked of. `constants` are the positions of the constants
/// that `definer` has.
pub(super) fn stock_differences(cx: &mut Cx, definer: Name, olean: &std::path::Path, constants: &[usize]) -> Result<super::stock_records::Differing, String> {
    let files = crate::elab::lean_meta::StockFiles::of(olean)?;
    let mut differing = super::stock_records::Differing::default();
    let mut auxiliaries = Vec::new();
    for &i in constants {
        let meta = &mut cx.e.m;
        let n = meta.env.name_at(i);
        if !super::equiv::auxiliary(&meta.st.names, n) { continue; }
        match meta.env.at(&meta.st, i).kind {
            crate::env::Kind::Thm { .. } => {}
            crate::env::Kind::Opaque { .. } => auxiliaries.extend([n, meta.st.names.str(n, "_unsafe_rec")]),
            _ => auxiliaries.push(n),
        }
    }
    auxiliaries.sort_unstable();
    auxiliaries.dedup();
    if !auxiliaries.is_empty() {
        let verdicts = auxiliary_verdicts(cx, &crate::elab::lean_meta::StockOlean::read(&files)?, &auxiliaries)?;
        differing.auxiliaries.extend(auxiliaries.iter().zip(verdicts).filter(|(_, v)| matches!(v, Some(Some(_)))).map(|(&n, _)| n));
    }
    let compiled = crate::elab::lean_meta::compiled_functions(&mut cx.e, definer)?;
    let mut inlinable = crate::elab::lean_meta::inlinable_functions(&mut cx.e, definer)?;
    inlinable.extend(&compiled);
    inlinable.sort_unstable();
    inlinable.dedup();
    for (phase, functions) in [(HelperPhase::Lcnf, &inlinable), (HelperPhase::Ir, &compiled)] {
        if functions.is_empty() { continue; }
        let code = StockCode::read(&files, definer, phase)?;
        let checked = code.helpers(&mut cx.e, functions)?;
        differing.helpers.extend(functions.iter().zip(checked).filter(|(_, c)| c.is_err()).map(|(&f, _)| f));
        if phase == HelperPhase::Lcnf { continue; }
        let mut calls = Vec::with_capacity(compiled.len());
        for &f in &compiled { calls.extend(called(cx, definer, f)?); }
        let mut asked: Vec<Name> = calls.iter().flat_map(Called::names).collect();
        asked.sort_unstable();
        asked.dedup();
        let heads: FxHashMap<Name, Option<Head>> = asked.iter().copied().zip(code.heads(&mut cx.e, &asked)?).collect();
        differing.interfaces.extend(calls.iter().filter(|c| c.differs(|n| heads[&n].as_ref()).is_some()).map(|c| c.function));
    }
    Ok(differing)
}

/// Install the stand-in `s` of module `m` (the `k`-th), entered ([`enter_stand_in`]): its constants checked
/// atomically by the kernel under `limits`, its records, its parser entries and its extension entries, in an
/// artifact of its own (origin `StandIn`).
fn install_stand_in(cx: &mut Cx, m: &str, k: usize, s: StandIn, limits: &crate::kernel::worker::Limits, stages: &mut Stages, keep_installed: bool, is_precompile: bool, ilean_section: Option<&[u8]>) -> Result<(), OleanError> {
    use crate::modules::Exported;
    let StandIn { consts, wf, wf_packers, structural, visibility: mut v, records, parse, regions } = s;
    let prev_rec = cx.e.install_stand_in_recursion(&wf, &wf_packers, &structural);
    let mut prev_wf: Vec<(Name, u32, Option<crate::env::WfEqnInfo>)> = Vec::with_capacity(wf.len());
    let mut prev_structural: Vec<(Name, u32, Option<crate::env::StructuralEqnInfo>)> = Vec::with_capacity(structural.len());
    let meta = &mut cx.e.m;
    for (n, mut w) in wf {
        w.ty = meta.st.persist(w.ty).expect("the persistent segment is full");
        w.value = meta.st.persist(w.value).expect("the persistent segment is full");
        let owner = w.module;
        prev_wf.push((n, owner, meta.env.insert_wf(n, w)));
    }
    for (n, mut s) in structural {
        s.ty = meta.st.persist(s.ty).expect("the persistent segment is full");
        s.value = meta.st.persist(s.value).expect("the persistent segment is full");
        let owner = s.module;
        prev_structural.push((n, owner, meta.env.insert_structural(n, s)));
    }
    let attempt = (|| -> Result<(), OleanError> {
        let meta = &mut cx.e.m;
        let mut form = rustc_hash::FxHashMap::default();
        for (key, f) in [("absent", Exported::Absent), ("axioms", Exported::Axiom)] {
            for n in v[key].as_array().into_iter().flatten() {
                form.insert(crate::info::name(&mut meta.st.names, n), f);
            }
        }
        let first = meta.env.len();
        // Reserved names stock's constants mention and our build of the modules before did not realize, realized as Lean
        // realizes them on demand: a sparse `casesOn`'s `else_eq` (and the `casesOn`, when no import has it), right after the
        // stand-in's own sparse `casesOn`.
        let has_noindex = consts.iter().any(|c| {
            matches!(c.kind, crate::env::Kind::Thm { .. }) && crate::meta::discr::contains_noindex(&cx.e.m.st, c.ty)
        });
        let own: rustc_hash::FxHashSet<crate::name::Name> = consts.iter().map(|c| c.name).collect();
        let mut after_own = rustc_hash::FxHashSet::default();
        if !cx.e.m.info.sparse_cases_on.is_empty() {
            let mut sparse_hits = Vec::new();
            {
                let st = &cx.e.m.st;
                let sparse = &cx.e.m.info.sparse_cases_on;
                let mut seen = rustc_hash::FxHashSet::default();
                let mut out = rustc_hash::FxHashSet::default();
                let mut todo: Vec<crate::expr::Expr> = consts.iter().flat_map(|c| [Some(c.ty), c.ready_value()]).flatten().collect();
                while let Some(e) = todo.pop() {
                    if !seen.insert(e) { continue; }
                    match st.ex.get(e) {
                        crate::expr::E::Const(c, _) => {
                            if st.names.last_str(c) == Some("else_eq") {
                                let s = st.names.prefix(c);
                                if sparse.contains_key(&s) && out.insert(c) {
                                    sparse_hits.push((c, s));
                                }
                            }
                        }
                        crate::expr::E::App(f, a) => todo.extend([f, a]),
                        crate::expr::E::Lam(_, _, t, b) | crate::expr::E::Pi(_, _, t, b) => todo.extend([t, b]),
                        crate::expr::E::Let(_, t, v, b, _) => todo.extend([t, v, b]),
                        crate::expr::E::Proj(_, _, x) | crate::expr::E::MData(_, x) => todo.push(x),
                        _ => {}
                    }
                }
            }
            for (n, s) in sparse_hits {
                if own.contains(&n) || cx.e.m.loaded_copy(n).is_some() {
                    continue;
                }
                if own.contains(&s) {
                    after_own.insert(s);
                    continue;
                }
                cx.e.m.ensure_stand_in_elaboration_view();
                // The sparse `casesOn` itself, when no import declares it: stock realized it where a module first needed it.
                if cx.e.m.find(s).is_none() {
                    let si = cx.e.m.info.sparse_cases_on.at(&s).to_owned();
                    let c = cx.e.sparse_cases_on_decl(s, si.ind, &si.ctors).map_err(|e| OleanError::retryable(format!("{e:?}")))?;
                    cx.e.m.add_const(c, Exported::AsIs);
                }
                let c = cx.e.sparse_cases_on_eq_decl(s).map_err(|e| OleanError::retryable(format!("{e:?}")))?;
                cx.e.m.add_const(c, Exported::AsIs);
            }
            if !after_own.is_empty() {
                cx.e.m.ensure_stand_in_elaboration_view();
            }
        }
        let mut adopted = Vec::new();
        for c in consts {
            let meta = &mut cx.e.m;
            let f = form.get(&c.name).copied().unwrap_or(Exported::AsIs);
            let name = c.name;
            // A realization or subsumed declaration from the module's import closure may be adopted only when
            // correspondence and import/export view rules hold; serialize the already-installed `k`, never unchecked `c`.
            if let Some(adoption) = meta.adopt_stand_in_const(&c, f, false).map_err(OleanError::adoption)? {
                if adoption.export == Exported::Axiom && f != Exported::Axiom && v["module"] == true {
                    let jname = crate::record::name_json(&meta.st.names, name);
                    let axioms = v.as_object_mut().expect("visibility object")
                        .entry("axioms")
                        .or_insert_with(|| serde_json::json!([]));
                    let arr = axioms.as_array_mut().expect("visibility axioms array");
                    if !arr.contains(&jname) {
                        arr.push(jname);
                    }
                }
                adopted.push(adoption.installed);
                if after_own.contains(&name) {
                    let eq = cx.e.sparse_cases_on_eq_decl(name).map_err(|e| OleanError::retryable(format!("{e:?}")))?;
                    cx.e.m.add_const(eq, Exported::AsIs);
                }
                continue;
            }
            meta.add_const(c, f);
            if after_own.contains(&name) {
                let eq = cx.e.sparse_cases_on_eq_decl(name).map_err(|e| OleanError::retryable(format!("{e:?}")))?;
                cx.e.m.add_const(eq, Exported::AsIs);
            }
        }
        let meta = &mut cx.e.m;
        meta.entries_changed();
        // Records made from stock's `.olean`, which Lean code makes with the module's constants installed.
        let records = match records {
            Records::Lines(lines) => lines,
            Records::Stock(images) => {
                olean_fault("records", m);
                if has_noindex {
                    cx.e.m.ensure_stand_in_elaboration_view();
                }
                images.records(&mut cx.e, m).map_err(OleanError::retryable)?
            }
        };
        let meta = &mut cx.e.m;
        let added = super::checkpoint::kernel_order(meta.env.since(&meta.st, first), crate::artifact::Origin::StandIn);
        let i0 = crate::instr::count_with_workers();
        // For the kernel the stand-in is the module itself, entered again after the failed build's rollback.
        let native = cx.artifacts.native(k, meta.modules.as_ref().expect("the build's modules"));
        let section = match (&mut meta.kernel, &cx.unloaded) {
            (Some(kernel), _) => {
                let res = kernel.begin_module(meta.root_kernels.sources.image_module(native))
                    .map_err(OleanError::transaction)
                    .and_then(|()| kernel.check_stand_in(&meta.st, &meta.env, &added, limits).map_err(OleanError::kernel))
                    .and_then(|()| kernel.commit_module(crate::kernel::worker::Provenance::StandIn).map_err(OleanError::transaction));
                match res {
                    Err(OleanError::Retryable { kind, reason }) => match kernel.rollback_module() {
                        Ok(()) => Err(OleanError::Retryable { kind, reason }),
                        Err(rb_err) => Err(OleanError::irreversible(kind, format!("{reason} (kernel rollback failed: {rb_err})"))),
                    },
                    other => other,
                }
            }
            (None, e) => Err(OleanError::retryable(e.clone().unwrap_or_else(|| "no kernel".into()))),
        };
        stages.stand_in_check += delta(crate::instr::count_with_workers(), i0);
        let section = section?;
        // Point of no return: the kernel worker has committed module `m`. Any failure from here on CANNOT be
        // rolled back in-process and must return `OleanError::Irreversible`.
        meta.kernel_pending.clear();
        // The stand-in's records; its Lean entries are those of stock's `.olean`.
        let mut parsed_records = Vec::new();
        for l in &records {
            let r = crate::record::Record::from_json(&mut meta.st.names, &crate::json::J::parse(l)).unwrap_or_else(|e| panic!("stock's record: {e}"));
            if keep_installed {
                meta.install_entry(&r);
            }
            parsed_records.push(r);
        }
        let consts: Vec<crate::env::Const> = cx.e.m.env.since(&cx.e.m.st, first).cloned().chain(adopted).collect();
        let const_refs: Vec<&crate::env::Const> = consts.iter().collect();
        let partial_axioms = super::artifacts::Artifacts::partial_axioms_json(&cx.e.m.st, const_refs.iter().copied(), &v);
        let entries_immutable = regions.as_ref().map(|r| !r.entries.has_mutable_cells);
        let cold_entries_immutable = regions.as_ref().and_then(|r| r.cold_entries.as_ref().map(|c| !c.has_mutable_cells));
        let cold_entries_exts = regions.as_ref().map(|r| r.cold_entries_exts.clone());
        let ir_immutable = regions.as_ref().map(|r| !r.ir.has_mutable_cells);
        let ir_exts = regions.as_ref().map(|r| r.ir_exts.clone());
        let ir_decls = regions.as_ref().map(|r| r.ir_decls.clone());
        let data = ModuleData { imports: parse.imports.clone(), parser: super::equiv::parser_entries(&cx.e.m.st.names, &parse),
            visibility: v, renames: Vec::new(), recursion: cx.e.recursion_json(first), partial_axioms, entries_immutable, ir_immutable, ir_exts: ir_exts.clone(), ir_decls: ir_decls.clone(), cold_entries_immutable, cold_entries_exts: cold_entries_exts.clone(), self_digests: None };
        let need_open_artifact = keep_installed || is_precompile;
        let artifact = olean_error_fault("post-commit-store", m)
            .and_then(|()| store_artifact_opt(cx, k, crate::artifact::Origin::StandIn, &const_refs, &parsed_records, &parse, data, regions.as_ref(), section, ilean_section, need_open_artifact))
            .map_err(|reason| OleanError::irreversible(None, reason))?;
        if regions.is_some() {
            olean_error_fault("post-commit-entries", m)
                .and_then(|()| {
                    if let Some(artifact) = &artifact {
                        crate::elab::lean_meta::install_stand_in_entries(&mut cx.e, m, artifact, cold_entries_immutable, cold_entries_exts, ir_immutable, ir_exts, ir_decls)
                    } else {
                        Ok(())
                    }
                })
                .map_err(|reason| OleanError::irreversible(None, reason))?;
            if recovery::in_lane() && is_precompile {
                crate::elab::lean_meta::warm_precompiled_module(&mut cx.e, m);
            }
        }
        if keep_installed {
            cx.export.add(m.to_string(), parse);
        }
        Ok(())
    })();
    if matches!(attempt, Err(OleanError::Retryable { .. })) || (attempt.is_ok() && !keep_installed) {
        cx.e.rollback_stand_in_recursion(prev_rec);
        let meta = &mut cx.e.m;
        for (n, owner, prev) in prev_wf.into_iter().rev() {
            match prev {
                Some(old) => { meta.env.insert_wf(n, old); }
                None => { meta.env.remove_wf_for_module(n, Some(owner)); }
            }
        }
        for (n, owner, prev) in prev_structural.into_iter().rev() {
            match prev {
                Some(old) => { meta.env.insert_structural(n, old); }
                None => { meta.env.remove_structural_for_module(n, Some(owner)); }
            }
        }
    }
    attempt
}

/// The parser state of a file build while a command runs (`Elab::parser_frontend`): the frontend, the parser tables
/// and the importers' entries, moved in for the duration of the command and returned once it finishes. It keeps the
/// effects it applied in the command, after the state they started from, so that those of the environment layers Lean
/// code drops leave it: the state goes back to that start and takes the others again.
pub(super) struct CommandParser {
    fe: Box<crate::parse::module::Frontend>,
    ps: Box<crate::parse::parsers::Parsers>,
    entries: Vec<(Option<Name>, crate::parse::state::Entry)>,
    boot: Option<std::rc::Rc<(crate::expr::Exprs, crate::env::Env)>>,
    aliases: std::sync::Arc<FxHashMap<Name, crate::parse::parsers::AliasInfo>>,
    text: std::sync::Arc<str>,
    journal: Option<ParserJournal>,
    /// Cached transient scope for pending scope-only `ParserEffect`s (e.g. `open ... in` around `#eval`)
    /// so repeated `pretty_print_category` calls inside one command do not re-apply scope activations.
    pending_scope_cache: Option<(Vec<PendingScopeOp>, std::sync::Arc<crate::parse::engine::Scope>)>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PendingScopeOp {
    Push,
    Pop,
    EndLocal(usize),
    Activate(Name),
}

/// The parser state before the first effect a command applied at once, and the effects applied since.
struct ParserJournal {
    start: crate::parse::module::Saved,
    entries: usize,
    applied: Vec<(crate::elab::command::ParserEffect, bool)>,
}

impl CommandParser {
    pub(super) fn new(
        fe: Box<crate::parse::module::Frontend>,
        ps: Box<crate::parse::parsers::Parsers>,
        entries: Vec<(Option<Name>, crate::parse::state::Entry)>,
        boot: Option<std::rc::Rc<(crate::expr::Exprs, crate::env::Env)>>,
        aliases: std::sync::Arc<FxHashMap<Name, crate::parse::parsers::AliasInfo>>,
        text: std::sync::Arc<str>,
    ) -> Self {
        Self { fe, ps, entries, boot, aliases, text, journal: None, pending_scope_cache: None }
    }
    pub(super) fn into_parts(self) -> (Box<crate::parse::module::Frontend>, Box<crate::parse::parsers::Parsers>, Vec<(Option<Name>, crate::parse::state::Entry)>) {
        (self.fe, self.ps, self.entries)
    }
    /// The parser state from the command's start with the effects of the selected environment.
    fn replay(&mut self, e: &mut crate::elab::Elab<crate::meta::Meta>) -> Result<(), String> {
        let journal = self.journal.as_ref().expect("effects were applied");
        self.fe.restore(&journal.start);
        self.entries.truncate(journal.entries);
        let selected = journal.applied.iter().filter(|(_, visible)| *visible).map(|(effect, _)| effect.clone()).collect();
        self.run(e, selected).map(|_| ())
    }
    fn run(&mut self, e: &mut crate::elab::Elab<crate::meta::Meta>, effects: Vec<crate::elab::command::ParserEffect>) -> Result<Vec<(crate::parse::state::Entry, crate::parse::module::Kind)>, String> {
        self.pending_scope_cache = None;
        let boot = self.boot.as_deref().map(|(ex, env)| (ex, env));
        let mut src = crate::parse::parsers::Src::new(e, boot);
        let registered = apply_parser_effects(&mut self.fe, &mut self.ps, &mut src, &mut self.entries, effects)?;
        e.set_parser_view(crate::elab::syntax_cmds::elab_host::ParserView { scope: self.fe.scope().clone(), aliases: self.aliases.clone(), src: self.text.clone() });
        Ok(registered)
    }
}

impl crate::elab::ParserFrontend<crate::meta::Meta> for CommandParser {
    fn apply(&mut self, e: &mut crate::elab::Elab<crate::meta::Meta>, effects: Vec<crate::elab::command::ParserEffect>) -> Result<Vec<(crate::parse::state::Entry, crate::parse::module::Kind)>, String> {
        let journal = self.journal.get_or_insert_with(|| ParserJournal { start: self.fe.save(), entries: self.entries.len(), applied: Vec::new() });
        journal.applied.extend(effects.iter().cloned().map(|effect| (effect, true)));
        self.run(e, effects)
    }

    fn select_layers(&mut self, e: &mut crate::elab::Elab<crate::meta::Meta>, visibility: &dyn Fn(crate::record::RecordLayer) -> Option<bool>) -> Result<(), String> {
        let Some(journal) = &mut self.journal else { return Ok(()) };
        if !journal.applied.iter().any(|(p, visible)| visibility(p.layer()).is_some_and(|v| v != *visible)) {
            return Ok(());
        }
        for (effect, visible) in &mut journal.applied {
            let Some(selected) = visibility(effect.layer()) else { continue };
            if *visible && !selected
                && let crate::elab::command::ParserEffect::Register(crate::parse::state::Entry::Parser { decl, .. }, ..) = effect
            {
                self.ps.forget_decl_for_owner(*decl, e.module);
            }
            *visible = selected;
        }
        self.replay(e)
    }

    fn mark(&self) -> usize {
        self.journal.as_ref().map_or(0, |journal| journal.applied.len())
    }

    fn since(&self, mark: usize) -> Vec<crate::elab::command::ParserEffect> {
        let applied = self.journal.iter().flat_map(|journal| journal.applied.iter().skip(mark));
        applied.filter(|(_, visible)| *visible).map(|(effect, _)| effect.clone()).collect()
    }

    fn restore(&mut self, e: &mut crate::elab::Elab<crate::meta::Meta>, mark: usize) -> Result<(), String> {
        if mark >= self.mark() { return Ok(()); }
        let dropped = self.since(mark);
        self.journal.as_mut().expect("effects were applied").applied.truncate(mark);
        if dropped.is_empty() { return Ok(()); }
        for effect in &dropped {
            if let crate::elab::command::ParserEffect::Register(crate::parse::state::Entry::Parser { decl, .. }, ..) = effect {
                self.ps.forget_decl_for_owner(*decl, e.module);
            }
        }
        self.replay(e)
    }

    fn pretty_print_category(
        &mut self,
        e: &mut crate::elab::Elab<crate::meta::Meta>,
        cat: Name,
        stx: &crate::parse::stx::Stx,
        mode: crate::elab::PrettyMode,
        opts: crate::elab::PrettyOpts,
        text: &str,
        allow_par: &mut dyn FnMut(Name) -> bool,
        allow_fmt: &mut dyn FnMut(Name) -> bool,
    ) -> Option<Result<crate::elab::PrettyOut, String>> {
        use crate::elab::{PrettyMode, PrettyOut};
        use crate::elab::command::ParserEffect;
        let boot = self.boot.as_deref().map(|(ex, env)| (ex, env));
        // If a forwarded Lean command already applied parser effects to `self.fe` (`journal.is_some()`),
        // `self.fe` may hold scopes from a forwarded command that a saved environment does not see; fall back to Lean.
        if self.journal.is_some() {
            return None;
        }
        let scope = if e.effects.parser.is_empty() {
            self.fe.scope().clone()
        } else {
            let mut ops = Vec::with_capacity(e.effects.parser.len());
            for p in &e.effects.parser {
                match *p {
                    ParserEffect::PushScope(_) => ops.push(PendingScopeOp::Push),
                    ParserEffect::PopScope(_) => ops.push(PendingScopeOp::Pop),
                    ParserEffect::EndLocalScope(d, _) => ops.push(PendingScopeOp::EndLocal(d)),
                    ParserEffect::Activate(ns, _) => ops.push(PendingScopeOp::Activate(ns)),
                    ParserEffect::Register(..) => return None,
                }
            }
            if let Some((cached_ops, cached_scope)) = &self.pending_scope_cache
                && *cached_ops == ops
            {
                cached_scope.clone()
            } else {
                let saved = self.fe.save();
                {
                    let mut src = crate::parse::parsers::Src::new(e, boot);
                    for &op in &ops {
                        match op {
                            PendingScopeOp::Push => self.fe.push_scope(),
                            PendingScopeOp::Pop => self.fe.pop_scope(),
                            PendingScopeOp::EndLocal(d) => self.fe.end_local_scope(d),
                            PendingScopeOp::Activate(ns) => self.fe.activate_with(&mut self.ps, &mut src, ns),
                        }
                    }
                }
                let scope = self.fe.scope().clone();
                self.fe.restore(&saved);
                self.pending_scope_cache = Some((ops, scope.clone()));
                scope
            }
        };
        let mut src = crate::parse::parsers::Src::new(e, boot);
        let tokens = &scope.tokens;
        let fmt_opts = crate::pretty::formatter::Opts { unicode: opts.pp_unicode, indent: opts.indent };
        let res = match mode {
            PrettyMode::All => {
                let sanitized = if opts.sanitize_names {
                    Some(crate::pretty::sanitize::Sanitizer::new(opts.format_unicode).sanitize_syntax(src.names_mut(), stx))
                } else {
                    None
                };
                let input = sanitized.as_ref().unwrap_or(stx);
                crate::pretty::parenthesizer::Parenthesizer::new(&mut self.ps, &mut src, opts.force_parens, allow_par)
                    .parenthesize_category(cat, input)
                    .and_then(|parenthesized| {
                        crate::pretty::formatter::Formatter::new(&mut self.ps, &mut src, tokens, fmt_opts, text, allow_fmt)
                            .format_category(cat, &parenthesized)
                            .map(PrettyOut::Format)
                    })
            }
            PrettyMode::Parenthesize => {
                crate::pretty::parenthesizer::Parenthesizer::new(&mut self.ps, &mut src, opts.force_parens, allow_par)
                    .parenthesize_category(cat, stx)
                    .map(PrettyOut::Stx)
            }
            PrettyMode::Format => {
                crate::pretty::formatter::Formatter::new(&mut self.ps, &mut src, tokens, fmt_opts, text, allow_fmt)
                    .format_category(cat, stx)
                    .map(PrettyOut::Format)
            }
        };
        Some(res)
    }

    fn into_any(self: Box<Self>) -> Box<dyn std::any::Any> {
        self
    }
}

/// The parser state changes `effects` of a command applied to the frontend `fe`: what importers see (the global and
/// scoped entries) added to `parser_entries`.
pub(super) fn apply_parser_effects(fe: &mut crate::parse::module::Frontend, ps: &mut crate::parse::parsers::Parsers, src: &mut crate::parse::parsers::Src, parser_entries: &mut Vec<(Option<crate::name::Name>, crate::parse::state::Entry)>, effects: Vec<crate::elab::command::ParserEffect>) -> Result<Vec<(crate::parse::state::Entry, crate::parse::module::Kind)>, String> {
    use crate::elab::command::ParserEffect;
    let mut registered = Vec::new();
    for p in effects {
        match p {
            ParserEffect::Register(entry, scope, _) => {
                for (entry, scope) in fe.register(ps, src, &entry, scope)? {
                    registered.push((entry.clone(), scope));
                    match scope {
                        crate::parse::module::Kind::Global => parser_entries.push((None, entry)),
                        crate::parse::module::Kind::Scoped(ns) => parser_entries.push((Some(ns), entry)),
                        crate::parse::module::Kind::Local => {}
                    }
                }
            }
            ParserEffect::PushScope(_) => fe.push_scope(),
            ParserEffect::PopScope(_) => fe.pop_scope(),
            ParserEffect::EndLocalScope(d, _) => fe.end_local_scope(d),
            ParserEffect::Activate(ns, _) => fe.activate_with(ps, src, ns),
        }
    }
    Ok(registered)
}

/// Lean's `String.crlfToLf`: each `\r\n` becomes `\n`.
fn crlf_to_lf(text: String) -> String {
    if text.contains("\r\n") { text.replace("\r\n", "\n") } else { text }
}

/// Lean's `decodeLossyUTF8` (`lean_mk_string_from_bytes`): the bytes as UTF-8, each byte that does not start a valid
/// encoding (`validate_utf8_one`) with the continuation bytes after it replaced by U+FFFD.
pub(crate) fn decode_lossy_utf8(b: &[u8]) -> String {
    // The length of the valid encoding at `i`, if there is one.
    let one = |i: usize| -> Option<usize> {
        let c = b[i] as u32;
        let cont = |k: usize| b.get(i + k).map(|&x| x as u32).filter(|x| x & 0xc0 == 0x80);
        if c & 0x80 == 0 {
            Some(1)
        } else if c & 0xe0 == 0xc0 {
            let r = ((c & 0x1f) << 6) | (cont(1)? & 0x3f);
            (r >= 0x80).then_some(2)
        } else if c & 0xf0 == 0xe0 {
            let r = ((c & 0x0f) << 12) | ((cont(1)? & 0x3f) << 6) | (cont(2)? & 0x3f);
            (r >= 0x800 && !(0xd800..=0xdfff).contains(&r)).then_some(3)
        } else if c & 0xf8 == 0xf0 {
            let r = ((c & 0x07) << 18) | ((cont(1)? & 0x3f) << 12) | ((cont(2)? & 0x3f) << 6) | (cont(3)? & 0x3f);
            (0x10000..=0x10ffff).contains(&r).then_some(4)
        } else {
            None
        }
    };
    let mut out = String::with_capacity(b.len());
    let (mut start, mut i) = (0, 0);
    while i < b.len() {
        match one(i) {
            Some(n) => i += n,
            None => {
                out.push_str(std::str::from_utf8(&b[start..i]).expect("validated"));
                out.push('\u{fffd}');
                i += 1;
                while i < b.len() && b[i] & 0xc0 == 0x80 {
                    i += 1;
                }
                start = i;
            }
        }
    }
    out.push_str(std::str::from_utf8(&b[start..]).expect("validated"));
    out
}

/// The exception `x` a command ends with as Lean has it: a spent heartbeat budget, which a step that cannot fail
/// (`whnf`) met first, is Lean's `checkSystem "whnf"`.
pub(super) fn lean_exception(e: &mut crate::elab::Elab<crate::meta::Meta>, x: crate::meta::Ex) -> crate::meta::Ex {
    match x.error_msg() {
        Some(s) if e.m.hb.timeout.is_some() && !s.formatted().is_some_and(|s| s.starts_with("(deterministic) timeout")) => e.m.limit_error("whnf"),
        _ => x,
    }
}

/// An elaboration error as the board shows it.
pub(super) fn message(e: &mut crate::elab::Elab<crate::meta::Meta>, x: crate::meta::Ex) -> String {
    if crate::stack::take_exceeded() {
        return "declined: recursion depth".to_string();
    }
    let x = lean_exception(e, x);
    e.failure_text(x)
}

/// The imported renames of a module that sees the project modules `visible` accepts: the dependency set's, agreed once,
/// and those of the visible project modules, an imported name renamed only when they agree.
pub(super) fn imported_renames(base: &FxHashMap<Name, Name>, project: &FxHashMap<u32, Vec<(Name, Name)>>,
    visible: impl Fn(u32) -> bool) -> FxHashMap<Name, Name> {
    let mut renamed = base.clone();
    for (stock, own) in visible_renames(project, visible) {
        if renamed.insert(stock, own).is_some_and(|set| set != own) {
            renamed.remove(&stock);
        }
    }
    renamed
}

/// Stock's auxiliary declarations of the modules `visible` accepts as their own (`Cx::renamed`). A declaration realized
/// in independent imports can have several owners: an imported name is renamed only when its owners agree.
/// The stock names of the checked pairs `renamed` that differ from their own: every one, whether or not the modules
/// agree on its own name.
pub(super) fn renamed_stock(renamed: &FxHashMap<u32, Vec<(Name, Name)>>) -> FxHashSet<Name> {
    renamed.values().flatten().filter(|(stock, own)| stock != own).map(|&(stock, _)| stock).collect()
}

pub(super) fn visible_renames(renamed: &FxHashMap<u32, Vec<(Name, Name)>>, visible: impl Fn(u32) -> bool) -> FxHashMap<Name, Name> {
    let mut agreed = FxHashMap::default();
    for (&owner, pairs) in renamed {
        if visible(owner) {
            for &(stock, own) in pairs {
                let target = agreed.entry(stock).or_insert(Some(own));
                if *target != Some(own) {
                    *target = None;
                }
            }
        }
    }
    agreed.into_iter().filter_map(|(a, b)| Some((a, b?))).collect()
}

/// Write module `m`'s output (its constants `consts`, its elaboration-data records `entries`, its Lean entries
/// `region`) and its artifact, install the region for the modules after it, and compare the output with stock's
/// export of it (the `stock`-th module there). `m` is module `k` of the build, whose constants start at `start` in the
/// environment.
#[allow(clippy::too_many_arguments)]
fn finish(cx: &mut Cx, m: &str, k: usize, stock: usize, start: usize, consts: &[&crate::env::Const], entries: &[crate::record::Record], parser: &crate::parse::state::Module, region: Option<crate::elab::lean_meta::ExportedRegions>, ilean_section: Option<&[u8]>, terminal_single: bool, stages: &mut Stages) -> Status {
    let our_visibility = super::equiv::visibility(&cx.e.m, consts);
    let our_parser = super::equiv::parser_entries(&cx.e.m.st.names, parser);
    let Some(reference) = &cx.reference else {
        if let Err(status) = commit_module(cx, m, k, start, consts, entries, parser, &our_parser, &our_visibility, region, ilean_section, terminal_single, stages) {
            return status;
        }
        return Status::Built { compared: None };
    };
    let jsonl: String = entries.iter().map(|e| format!("{}\n", e.to_json(&cx.e.m.st.names))).collect();
    let i0 = crate::instr::raw();
    let cur_mod = cx.e.m.modules.as_ref().and_then(|m| m.current);
    let bin = super::write::Writer::module_in(&cx.e.m.st, &cx.e.m.env, consts, cur_mod);
    output::write(cx.out.join(format!("{m}.bin")), &bin);
    output::write(cx.out.join(format!("{m}.jsonl")), &jsonl);
    stages.write += delta(crate::instr::raw(), i0);
    let i0 = crate::instr::raw();
    let read = |p: std::path::PathBuf| std::fs::read(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()));
    let stock_bin = read(reference.export.join(format!("{stock}.bin")));
    let stock_jsonl = String::from_utf8(read(reference.meta.join(format!("{stock}.jsonl")))).expect("UTF-8");
    let stock_visibility: serde_json::Value = serde_json::from_str(&reference.visibility[&stock]).expect("visibility.jsonl");
    let stock_parser = reference.parse.get(m).map_or(json!([]), |p| super::equiv::parser_entries(&cx.e.m.st.names, p));
    let header_references = reference.header_references;
    // Stock's terms name stock's auxiliary declarations of the imports: compare them as the imports' own.
    let modules = cx.e.m.modules.as_ref().expect("the build's modules");
    let visible = modules.visible(modules.current.expect("the built module"));
    let mut known: Vec<_> = imported_renames(&cx.set_renamed, &cx.renamed, |owner| visible.contains(owner)).into_iter().collect();
    use super::equiv::ModuleOutput;
    let (names, r, incompatibility) = super::equiv::module(&mut cx.e.m, consts,
        ModuleOutput { constants: &stock_bin, records: &stock_jsonl, visibility: &stock_visibility, parser: &stock_parser },
        ModuleOutput { constants: &bin, records: &jsonl, visibility: &our_visibility, parser: &our_parser }, &known);
    stages.compare += delta(crate::instr::raw(), i0);
    let display = |ns: &[crate::name::Name]| ns.iter().map(|n| names.display(*n)).collect::<Vec<_>>();
    let diff = |ir: serde_json::Value| json!({"missing": display(&r.missing), "extra": display(&r.extra), "ir": ir,
        "differ": r.differ.iter().map(|(n, f)| json!({"name": names.display(*n), "field": f})).collect::<Vec<_>>(),
        "missingRecords": r.missing_records, "extraRecords": r.extra_records,
        "renamed": r.renamed.iter().map(|(a, b)| [names.display(*a), names.display(*b)]).collect::<Vec<_>>(),
        "stockVisibility": stock_visibility, "visibility": our_visibility, "stockParser": stock_parser, "parser": our_parser});
    if let Some(first_difference) = &incompatibility && !header_references {
        // The module's kernel transaction stays open: the stand-in rolls it back.
        output::write(cx.out.join(format!("{m}.diff.json")), format!("{}\n", diff(serde_json::Value::Null)));
        return Status::Incompatible { first_difference: first_difference.clone() };
    }
    // The module stays ours: its auxiliary declarations are what importers see in place of stock's.
    if !r.matched_renames.is_empty() {
        let live = &mut cx.e.m.st.names;
        let mut intern = |n| crate::info::name(live, &crate::record::name_json(&names, n));
        let pairs: Vec<_> = r.matched_renames.iter().map(|&(a, b)| (intern(a), intern(b))).collect();
        known.extend_from_slice(&pairs);
        let owner = cx.e.m.modules.as_ref().expect("the build's modules").current.expect("the built module");
        cx.renamed.insert(owner, pairs);
    }
    if let Err(status) = commit_module(cx, m, k, start, consts, entries, parser, &our_parser, &our_visibility, region, ilean_section, false, stages) {
        return status;
    }
    let i0 = crate::instr::raw();
    // The IR the module exports, which importers' Lean code runs, against stock's `.ir`.
    let (ir_compatible, ir_difference) = compare_ir(&mut cx.e, m, &known);
    output::write(cx.out.join(format!("{m}.diff.json")), format!("{}\n", diff(ir_difference.clone())));
    stages.compare += delta(crate::instr::raw(), i0);
    Status::Built { compared: Some(Compared { compatible: incompatibility.is_none(), first_difference: incompatibility, ir_compatible, ir_difference }) }
}

/// Commit module `m` and store its artifact. Only pre-commit failures return to in-process recovery.
#[allow(clippy::too_many_arguments)]
fn commit_module(cx: &mut Cx, m: &str, k: usize, start: usize, consts: &[&crate::env::Const], records: &[crate::record::Record], parser: &crate::parse::state::Module,
    our_parser: &serde_json::Value, our_visibility: &serde_json::Value, region: Option<crate::elab::lean_meta::ExportedRegions>, ilean_section: Option<&[u8]>, terminal_single: bool, stages: &mut Stages) -> Result<(), Status> {
    if cx.artifacts.waiting[k] {
        return Err(Status::Waiting { source: None });
    }
    let i0 = crate::instr::count_with_workers();
    let section = match cx.e.m.kernel.as_mut().map(|kernel| kernel.commit_module(crate::kernel::worker::Provenance::Source)) {
        Some(Ok(section)) => section,
        Some(Err(error)) => {
            let reason = match error {
                RequestError::Refused(reason) => reason,
                RequestError::Irreversible(reason) => {
                    cx.retire_kernel(format!("irreversible kernel commit failure for {m}: {reason}"));
                    reason
                }
            };
            return Err(Status::Failed { stage: "check", command: None, line: None, kind: None, reason });
        }
        None => return Err(Status::Failed { stage: "check", command: None, line: None, kind: None, reason: cx.unloaded.clone().unwrap_or_else(|| "no kernel".into()) }),
    };
    stages.check += delta(crate::instr::count_with_workers(), i0);
    let i0 = crate::instr::raw();
    if let Err(reason) = write_artifact(cx, m, k, start, consts, records, parser, our_parser, our_visibility, region, section, ilean_section, terminal_single) {
        cx.retire_kernel(format!("writing {m} after kernel commit: {reason}"));
        return Err(Status::Failed { stage: "write", command: None, line: None, kind: None, reason });
    }
    stages.write += delta(crate::instr::raw(), i0);
    Ok(())
}

/// Store the artifact of module `m`, module `k` of the build, whose constants start at `start` in the environment, and
/// install its Lean entries from there for the modules after it.
#[allow(clippy::too_many_arguments)]
fn write_artifact(cx: &mut Cx, m: &str, k: usize, start: usize, consts: &[&crate::env::Const], records: &[crate::record::Record], module: &crate::parse::state::Module,
    parser: &serde_json::Value, visibility: &serde_json::Value, regions: Option<crate::elab::lean_meta::ExportedRegions>, kernel: (crate::artifact::Hash, crate::kernel::worker::Committed), ilean_section: Option<&[u8]>, terminal_single: bool) -> Result<(), String> {
    let names = &cx.e.m.st.names;
    let name = |n| crate::record::name_json(names, n);
    let renames = cx.renamed.get(&(k as u32)).into_iter().flatten().map(|&(stock, ours)| (name(stock), name(ours))).collect();
    let partial_axioms = super::artifacts::Artifacts::partial_axioms_json(&cx.e.m.st, consts.iter().copied(), visibility);
    let entries_immutable = regions.as_ref().map(|r| !r.entries.has_mutable_cells);
    let cold_entries_immutable = regions.as_ref().and_then(|r| r.cold_entries.as_ref().map(|c| !c.has_mutable_cells));
    let cold_entries_exts = regions.as_ref().map(|r| r.cold_entries_exts.clone());
    let ir_immutable = regions.as_ref().map(|r| !r.ir.has_mutable_cells);
    let ir_exts = regions.as_ref().map(|r| r.ir_exts.clone());
    let ir_decls = regions.as_ref().map(|r| r.ir_decls.clone());
    let data = ModuleData { imports: module.imports.clone(), parser: parser.clone(),
        visibility: visibility.clone(), renames, recursion: cx.e.recursion_json(start), partial_axioms, entries_immutable, ir_immutable, ir_exts: ir_exts.clone(), ir_decls: ir_decls.clone(), cold_entries_immutable, cold_entries_exts: cold_entries_exts.clone(), self_digests: None };
    // A terminal single-module build or forked lane without a stock comparison exits immediately; skip
    // re-opening the artifact, installing its entries, and updating root-kernel sources that die with the process.
    let terminal_lane = (recovery::in_lane() || terminal_single) && cx.reference.is_none();
    let precompiled = crate::elab::lean_meta::precompiled::is_precompiled(m);
    let artifact = store_artifact_opt(cx, k, crate::artifact::Origin::Built, consts, records, module, data, regions.as_ref(), kernel, ilean_section, !terminal_lane || precompiled)?;
    if let Some(artifact) = artifact && regions.is_some() {
        crate::elab::lean_meta::install_module_entries(&mut cx.e, m, &artifact, entries_immutable, cold_entries_immutable, cold_entries_exts, ir_immutable, ir_exts, ir_decls)?;
        if recovery::in_lane() && precompiled {
            crate::elab::lean_meta::warm_precompiled_module(&mut cx.e, m);
        }
    } else if terminal_lane {
        crate::elab::lean_meta::finish_terminal_lane_write(&mut cx.e, m);
    }
    Ok(())
}

/// Store the artifact of module `k` of the build, of origin `origin`, with the kernel's section `kernel` (its BLAKE3 and
/// bytes), and note it as the module's.
#[allow(clippy::too_many_arguments)]
fn store_artifact(cx: &mut Cx, k: usize, origin: crate::artifact::Origin, consts: &[&crate::env::Const], records: &[crate::record::Record], parser: &crate::parse::state::Module, data: ModuleData,
    regions: Option<&crate::elab::lean_meta::ExportedRegions>, kernel: (crate::artifact::Hash, crate::kernel::worker::Committed)) -> Result<crate::artifact::Artifact, String> {
    Ok(store_artifact_opt(cx, k, origin, consts, records, parser, data, regions, kernel, None, true)?.expect("opened artifact"))
}

#[allow(clippy::too_many_arguments)]
fn store_artifact_opt(cx: &mut Cx, k: usize, origin: crate::artifact::Origin, consts: &[&crate::env::Const], records: &[crate::record::Record], parser: &crate::parse::state::Module, data: ModuleData,
    regions: Option<&crate::elab::lean_meta::ExportedRegions>, kernel: (crate::artifact::Hash, crate::kernel::worker::Committed), ilean_section: Option<&[u8]>, install_for_next: bool) -> Result<Option<crate::artifact::Artifact>, String> {
    use crate::artifact::Section;
    assert!(data.self_digests.is_none(), "ModuleData passed to store_artifact_opt must not carry self_digests");
    let module_data_raw = serde_json::to_vec(&data).expect("module data");
    let cur_mod = cx.e.m.modules.as_ref().and_then(|m| m.current);
    let constants = super::write::Writer::checkpoint_in(&cx.e.m.st, consts, &cx.e.m.env, cur_mod);
    let hashed_constants = crate::artifact::Hashed::of(&constants);
    let records = &*super::interface::stored_records(&cx.e.m.st.names, records);
    let records_bytes = crate::record_bin::encode(&cx.e.m.st.names, records);
    let header = cx.artifacts.header(k, origin);
    let (self_digests, section_hashes) = super::interface::compute_self_digests_with_hashes(&super::interface::DigestInputs {
        header: &header,
        st: &cx.e.m.st,
        env: &cx.e.m.env,
        module: cur_mod,
        consts,
        records,
        parser,
        visibility: &data.visibility,
        recursion: &data.recursion,
        partial_axioms: &data.partial_axioms,
        constants: hashed_constants,
        records_bytes: &records_bytes,
        module_data_bytes: &module_data_raw,
        regions,
    });
    let is_module = data.visibility.get("module").and_then(|v| v.as_bool()).unwrap_or(false);
    let module_data = ModuleData::splice_self_digests(module_data_raw, &self_digests);
    let imports = cx.artifacts.imports(k);
    let route = if origin == crate::artifact::Origin::StandIn { crate::kernel::recorded::Route::Converted } else { crate::kernel::recorded::Route::Built };
    let checked = crate::kernel::recorded::check(&header.module, route, &constants, &kernel.1, &kernel.1.redeclared, &mut cx.artifacts.import_rows(k), &mut cx.e.m, cur_mod.expect("the built module"),
            super::checkpoint::terms_of(crate::artifact::Origin::Built, cx.reference.is_some()))?;
    let mut sections = vec![
        (Section::Records, &records_bytes[..], Some(section_hashes.records)),
        (Section::Module, &module_data[..], None),
    ];
    if let Some(regions) = regions {
        sections.push((Section::Entries, &regions.entries.bytes, section_hashes.entries));
        if let Some(cold) = &regions.cold_entries {
            sections.push((Section::ColdEntries, &cold.bytes, section_hashes.cold_entries));
        }
        sections.push((Section::Ir, &regions.ir.bytes, section_hashes.ir));
    }
    if let Some(ilean) = ilean_section {
        sections.push((Section::Ilean, ilean, None));
    }
    let hash = crate::kernel::recorded::store_module(&cx.artifacts.dir, &header, &imports, &checked, Some(&hashed_constants), &sections)
        .unwrap_or_else(|e| output::fatal(format_args!("store artifact for {} in {}", header.module, cx.artifacts.dir.display()), e));
    cx.artifacts.set(k, hash, origin);
    let compared = checked.compared;
    cx.artifacts.set_digests(k, is_module, self_digests);
    cx.artifacts.set_compared(k, compared);
    if !install_for_next {
        return Ok(None);
    }
    cx.e.m.info.order_overlaps_as_stored(records);
    let artifact = crate::artifact::Artifact::open(&cx.artifacts.dir, &hash)?;
    cx.artifacts.record_partial_axioms(k, &cx.e.m.st, consts.iter().copied(), &data.visibility);
    let unexposed = cx.artifacts.record_unexposed_defs(k, &cx.e.m.st, consts.iter().copied(), &data.visibility);
    if !unexposed.is_empty() {
        let mapped_k = cx.e.m.root_kernels.sources.image_index(k as u32);
        if let Some(kernel) = cx.e.m.kernel.as_mut() {
            kernel.register_unexposed_defs(mapped_k, unexposed)
                .unwrap_or_else(|e| panic!("registering unexposed definitions for {}: {e}", cx.artifacts.name(k)));
        }
    }
    cx.artifacts.set_kernel(k, kernel.0);
    // An import root of a later module may import this one: its kernel takes the section the module committed.
    let (offset, len, kernel_hash) = artifact.place(Section::Kernel)?;
    let at = crate::kernel::worker::SectionAt { path: artifact.path.clone(), offset: offset as u64, len: len as u64, hash: kernel_hash };
    let native = cx.artifacts.native(k, cx.e.m.modules.as_ref().expect("the build's modules"));
    let sources = &mut cx.e.m.root_kernels.sources;
    sources.imported.push((crate::kernel::worker::NativeModule { partial_axioms: Vec::new(), ..native }, at, false));
    sources.partial_axioms = cx.artifacts.partial_axioms().to_vec();
    sources.unexposed_defs = cx.artifacts.unexposed_defs().clone();
    Ok(Some(artifact))
}

/// The constants the constants `cs` mention, in their types and values.
fn mentioned(st: &crate::env::Store, cs: &[crate::env::Const]) -> Vec<crate::name::Name> {
    mentioned_in(st, cs.iter().flat_map(|c| [Some(c.ty), c.ready_value()]).flatten().collect())
}

/// The constants the expressions `todo` mention.
fn mentioned_in(st: &crate::env::Store, mut todo: Vec<crate::expr::Expr>) -> Vec<crate::name::Name> {
    use crate::expr::E;
    let mut seen = rustc_hash::FxHashSet::default();
    let mut out = rustc_hash::FxHashSet::default();
    while let Some(e) = todo.pop() {
        if !seen.insert(e) {
            continue;
        }
        match st.ex.get(e) {
            E::Const(c, _) => {
                out.insert(c);
            }
            E::App(f, a) => todo.extend([f, a]),
            E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => todo.extend([t, b]),
            E::Let(_, t, v, b, _) => todo.extend([t, v, b]),
            E::Proj(_, _, x) | E::MData(_, x) => todo.push(x),
            _ => {}
        }
    }
    out.into_iter().collect()
}

/// The executable of `--run-main`'s program (`IO.appPath`): a file that runs it (`--app-path`), or OUT/M.exe, written to
/// run, this build again with `--run-main` and the program's own arguments in an OUT of its own: its output, then its
/// exit status.
enum App {
    File(std::path::PathBuf),
    /// The build's arguments up to its OUT argument, and after it but the program's.
    Rerun((Vec<String>, Vec<String>)),
}

/// Run module `m`'s `main` with the shell arguments `args` (`--run-main`) in a child process forked from the build,
/// as its own program: its standard output and error, both, in OUT/M.run, or where the build's caller has them go
/// (`super::program_streams`); its exit status in OUT/M.run-exit (`signal N` when a signal ended it, `trap: MESSAGE` for a
/// trap of the runtime's), and what it observed outside the process in OUT/M.observed when its `main` returned
/// (`lean_meta::run_main`). The process exit, panic or crash of a program ends the child alone. The program's executable
/// (`IO.appPath`) is `app`'s.
fn run_module_main(cx: &mut Cx, m: &str, args: &[String], app: &App) {
    use std::io::Write;
    use std::os::fd::AsRawFd;
    use std::os::unix::fs::PermissionsExt;
    let exit_file = cx.out.join(format!("{m}.run-exit"));
    let output = {
        let path = cx.out.join(format!("{m}.run"));
        std::fs::File::create(&path).required("create", || path)
    };
    let app_path = match app {
        App::File(file) => file.display().to_string(),
        App::Rerun(rerun) => {
            let quote = |a: &str| format!("'{}'", a.replace('\'', "'\\''"));
            let words = |ws: &[String]| ws.iter().map(|w| quote(w)).collect::<Vec<_>>().join(" ");
            let exe = cx.out.join(format!("{m}.exe"));
            let script = format!(
                "#!/bin/sh\nout=$(mktemp -d) || exit 1\n{} \"$out\" {} --run-main \"$@\" > \"$out/build.log\" 2>&1\n\
                 cat \"$out\"/{m}.run 2> /dev/null\ncode=$(cat \"$out\"/{m}.run-exit 2> /dev/null)\nrm -rf \"$out\"\n\
                 case $code in ''|trap*) exit 1 ;; signal*) exit $((128 + ${{code#signal }})) ;; esac\nexit \"$code\"\n",
                words(&rerun.0), words(&rerun.1));
            super::output::write(&exe, script);
            std::fs::set_permissions(&exe, std::fs::Permissions::from_mode(0o755)).required("make executable", || exe.clone());
            std::path::absolute(&exe).expect("an absolute path").display().to_string()
        }
    };
    // Close any open root kernel workers and join their spawner thread before forking so neither
    // open pipes nor extra threads cross `fork()`.
    cx.e.m.root_kernels.close_workers();
    super::startup_files::assert_no_background_prefetch("run-main");
    let _ = (std::io::stdout().flush(), std::io::stderr().flush());
    let parent = std::process::id() as libc::pid_t;
    match leap_sys::process::fork_process() {
        Err(err) => panic!("fork the run of {m}'s main: {err}"),
        Ok(None) => {
            super::recovery::die_with_parent(parent);
            // Save the build's stderr before redirecting fd 1/2 into `output`, so any kernel worker
            // spawned by the running program writes diagnostics to the build log, never into `M.run`.
            use std::os::fd::AsFd;
            let build_stderr = std::io::stderr().as_fd().try_clone_to_owned().ok();
            if !super::program_streams::attach() {
                let _ = leap_sys::process::dup2(output.as_raw_fd(), 1);
                let _ = leap_sys::process::dup2(output.as_raw_fd(), 2);
            }
            if let Some(fd) = build_stderr {
                crate::kernel::worker::set_worker_stderr(fd);
            }
            let code = match crate::elab::lean_meta::run_main(&mut cx.e, args, &app_path, &cx.out.join(format!("{m}.observed"))) {
                Ok(code) => code as i32,
                Err(trap) => {
                    super::output::write(&exit_file, format!("trap: {trap}\n"));
                    1
                }
            };
            cx.e.m.root_kernels.close();
            let _ = (std::io::stdout().flush(), std::io::stderr().flush());
            leap_sys::process::exit_flushing_stdio(code)
        }
        Ok(Some(child)) => {
            let status = leap_sys::process::wait(child)
                .unwrap_or_else(|e| panic!("wait for the run of {m}'s main: {}", std::io::Error::from_raw_os_error(e)));
            if !exit_file.exists() {
                let ended = if libc::WIFSIGNALED(status) {
                    format!("signal {}\n", libc::WTERMSIG(status))
                } else {
                    format!("{}\n", libc::WEXITSTATUS(status))
                };
                super::output::write(&exit_file, ended);
            }
        }
    }
}

/// Whether this worker should reconstruct a dedicated kernel process for a module that previously lost its kernel
/// mid-request: only while the module is still owned, unblocked, and has no permanent build/stand-in failure recorded.
fn needs_dedicated_kernel(failure: Option<&recovery::Failure>, blocked: bool, theirs: bool, has_kernel: bool) -> bool {
    has_kernel
        && !blocked
        && !theirs
        && failure.is_some_and(|f| f.kernel_lost && f.build.is_none() && f.stand_in.is_none())
}

/// Seed `held.stand_in` and `held.on_stand_ins` across every non-toolchain module in a layered dependency set
/// (`layers.toolchain..layout.deps`), propagating stand-in provenance through imports within that range.
/// Unlayered sets (`layers == None`, such as toolchain sets) leave `held` cleared.
fn seed_dep_stand_ins(
    held: &mut super::checkpoint::Held,
    set: &super::deps::DependencySet,
    layout: &Layout,
) {
    let Some(layers) = set.layers else { return };
    let end = layout.deps.min(set.modules.len());
    seed_dep_stand_ins_from(
        held,
        layers.toolchain,
        end,
        |j| set.modules[j].header.origin == crate::artifact::Origin::StandIn,
        &layout.imports,
    );
}

fn seed_dep_stand_ins_from(
    held: &mut super::checkpoint::Held,
    toolchain_len: usize,
    end: usize,
    is_stand_in: impl Fn(usize) -> bool,
    imports: &[Vec<(usize, &'static str)>],
) {
    for j in toolchain_len..end {
        let si = is_stand_in(j);
        held.stand_in[j] = si;
        held.on_stand_ins[j] = si
            || imports[j]
                .iter()
                .any(|&(i, _)| i >= toolchain_len && held.on_stand_ins[i]);
    }
}

#[cfg(test)]
mod tests {
    use super::{Head, compiled_form, first_difference, reads_no_argument, same_mask, same_sig, stock_differs};
    use crate::env::{Block, Const, Hints, Kind, MapPool, Store};
    use crate::expr::{BI, Base, E, Expr, Exprs, KVal};
    use crate::level::LevelStore;
    use crate::name::{Name, Names};

    #[test]
    fn falling_checker_total_invalidates_the_module_without_wrapping() {
        crate::instr::after_fork();
        crate::instr::add_background(90, 0, [0; 2]);
        let mut stages = super::Stages::default();
        stages.check = 12;
        stages.elaborated(0, [0; 2], (100, 0));
        assert_eq!(stages.check, 12);
        assert!(!crate::instr::counters_sound());
    }

    #[test]
    fn rolling_back_a_sibling_preserves_imported_realizations() {
        use crate::modules::{Exported, Modules};
        let mut meta = crate::meta::Meta::new(Store::empty(), crate::env::Env::new(Vec::new()), Default::default());
        let provider = meta.st.names.of("Provider");
        let sibling = meta.st.names.of("Sibling");
        let consumer = meta.st.names.of("Consumer");
        let mut modules = Modules::empty();
        let base = modules.add_module(provider, &[], true);
        let ours = modules.add_module(sibling, &[], true);
        modules.add_module(consumer, &[(base, true, true, false)], true);
        meta.modules = Some(modules);

        let eq = Const { name: name(&mut meta.st, "f.eq_1"), lparams: vec![], ty: meta.st.prop(),
            kind: Kind::Thm { value: meta.st.prop().into(), all: Block::Alone }, unsafe_: false };
        meta.enter_module_for_stand_in(provider);
        meta.add_const(eq.clone(), Exported::AsIs);
        let original = meta.env.unseen_index_of(eq.name).unwrap();

        // One conversion lane processes two independent modules. Only the second imports Provider.
        let start = meta.env.len();
        let revision = meta.env.revision();
        meta.enter_module_for_stand_in(sibling);
        let stand_in = meta.modules.as_mut().unwrap().stand_in(ours);
        meta.modules.as_mut().unwrap().current = Some(stand_in);
        meta.enter_stand_in_view();
        assert!(meta.adopt_stand_in_const(&eq, Exported::AsIs, false).unwrap().is_none());
        meta.add_const(eq.clone(), Exported::AsIs);
        let local = meta.st.names.of("SiblingOnly");
        meta.add_const(Const { name: local, ..eq.clone() }, Exported::AsIs);
        assert_ne!(meta.env.unseen_index_of(eq.name), Some(original));
        super::rollback_olean(&mut meta, revision, start, stand_in, ours);
        assert!(meta.env.unseen_index_of(local).is_none());
        assert!(!meta.env.is_repeated(eq.name));

        meta.enter_module_for_stand_in(consumer);
        let adopted = meta.adopt_stand_in_const(&eq, Exported::AsIs, false).unwrap().expect("the imported realization");
        assert_eq!(adopted.index, original);
    }

    #[test]
    fn settings_share_identical_bytes_only() {
        let rows = [("A", "[]"), ("B", "[]"), ("C", "[ ]")].into_iter()
            .map(|(name, raw)| (name.to_owned(), serde_json::from_str(raw).unwrap())).collect();
        let settings = super::share_settings(rows);
        assert!(std::sync::Arc::ptr_eq(&settings["A"], &settings["B"]));
        assert!(!std::sync::Arc::ptr_eq(&settings["A"], &settings["C"]));
        assert_eq!(settings["C"].get(), "[ ]");
    }

    fn store() -> Store {
        let mut st = Store { names: Names::new(), lv: LevelStore::new(), ex: Exprs::new(Base::default(), Vec::new(), Vec::new(), Vec::new()),
            pool: MapPool::default(), fvar_alias: Default::default(), aliased_roots: Default::default(), fvar_alias_ver: 0, aliased_root_events: Vec::new() };
        st.set_checkpoint();
        st
    }

    fn name(st: &mut Store, s: &str) -> Name { crate::meta::discr::parse_name(&mut st.names, s) }

    fn constant(st: &mut Store, c: &str) -> Expr {
        let n = name(st, c);
        let none = st.lv.list(&[]);
        st.mk(E::Const(n, none))
    }

    /// Lean's names of compiled forms: `_redArg` before a hygienic name's macro scopes (`Name.append`), `_boxed` after
    /// them (`Name.mkStr`); a scoped form whose declaration the store has no name of maps to none.
    #[test]
    fn compiled_forms_are_of_their_declarations() {
        let mut st = store();
        for (form, decl, reduced) in [
            ("h", "h", false), ("h._redArg", "h", true), ("h._boxed", "h", false), ("h._redArg._boxed", "h", true),
            ("h._@.M._hyg.3", "h._@.M._hyg.3", false), ("h._redArg._@.M._hyg.3", "h._@.M._hyg.3", true),
            ("h._@.M._hyg.3._boxed", "h._@.M._hyg.3", false), ("h._redArg._@.M._hyg.3._boxed", "h._@.M._hyg.3", true),
        ] {
            let (f, d) = (name(&mut st, form), name(&mut st, decl));
            assert_eq!(compiled_form(&st.names, f), (d, reduced), "{form}");
        }
        let orphan = name(&mut st, "g._redArg._@.M._hyg.7");
        assert_eq!(compiled_form(&st.names, orphan), (Name::ANON, true));
    }

    /// Terms equal up to binder names and kinds and metadata, or as different nodes (one persisted), or as literals of
    /// one value, do not differ; a constant, a level, a literal, a bound variable or a binder's kind of node does.
    #[test]
    fn terms_differ_in_what_the_kernel_compares() {
        let mut st = store();
        let (x, y, key) = (name(&mut st, "x"), name(&mut st, "y"), name(&mut st, "k"));
        let ty = constant(&mut st, "T");
        let body = st.bvar(0);
        let lam = st.lam(x, BI::Default, ty, body);
        let renamed = st.lam(y, BI::Implicit, ty, body);
        assert_eq!(first_difference(&st, lam, renamed), None);
        let kv = st.kv(&[(key, KVal::Bool(true))]);
        let annotated = st.mdata(kv, body);
        let annotated = st.lam(x, BI::Default, ty, annotated);
        assert_eq!(first_difference(&st, lam, annotated), None);
        assert_eq!(first_difference(&st, annotated, lam), None);
        let persisted = st.persist(annotated).unwrap();
        assert_eq!(persisted, annotated, "a closed term is made persisted");
        assert_eq!(first_difference(&st, persisted, lam), None);
        let small = st.mk(E::Nat(5));
        let big = st.ex.bignats.intern(num_bigint::BigUint::from(5u32));
        let big = st.mk(E::BigNat(big));
        assert_eq!(first_difference(&st, small, big), None);
        let pi = st.mk(E::Pi(x, BI::Default, ty, body));
        assert!(first_difference(&st, lam, pi).is_some());
        let other = constant(&mut st, "U");
        let other_lam = st.lam(x, BI::Default, other, body);
        assert!(first_difference(&st, lam, other_lam).unwrap().contains('U'));
        let far = st.bvar(1);
        let far_lam = st.lam(x, BI::Default, ty, far);
        assert!(first_difference(&st, lam, far_lam).is_some());
        let (u, v) = (name(&mut st, "u"), name(&mut st, "v"));
        let (u, v) = (st.lv.param(u), st.lv.param(v));
        let (uv, vu) = (st.lv.max_raw(u, v), st.lv.max_raw(v, u));
        let (uv, vu) = (st.sort(uv), st.sort(vu));
        assert!(first_difference(&st, uv, vu).is_some());
        let (a, b) = (st.ex.strs.intern("a".into()), st.ex.strs.intern("b".into()));
        let (a, b) = (st.mk(E::Str(a)), st.mk(E::Str(b)));
        assert!(first_difference(&st, a, b).is_some());
    }

    /// Shared subterms compare once: two terms each sharing one subterm 2^60 ways, different nodes all the way down.
    #[test]
    fn shared_subterms_compare_once() {
        let mut st = store();
        let key = name(&mut st, "k");
        let leaf = constant(&mut st, "c");
        let kv = st.kv(&[(key, KVal::Bool(true))]);
        let (mut a, mut b) = (leaf, st.mdata(kv, leaf));
        for _ in 0..60 {
            a = st.mk(E::App(a, a));
            b = st.mk(E::App(b, b));
        }
        assert_eq!(first_difference(&st, a, b), None);
    }

    fn definition(st: &mut Store, lparams: &[&str], ty: Expr, value: Expr, opaque: bool) -> Const {
        let lparams = lparams.iter().map(|p| name(st, p)).collect();
        let kind = if opaque { Kind::Opaque { value, all: Block::Alone } }
            else { Kind::Def { value, hints: Hints::Abbrev, all: Block::Alone, partial: false } };
        Const { name: name(st, "aux._@.M._hyg.1"), lparams, ty, kind, unsafe_: false }
    }

    /// Stock's auxiliary definition is leap's only as a definition of the same kind, universe parameters, type and value.
    #[test]
    fn auxiliaries_are_stocks_only_when_equal() {
        let mut st = store();
        let (ty, value, other) = (constant(&mut st, "T"), constant(&mut st, "t"), constant(&mut st, "s"));
        let ours = definition(&mut st, &["u", "v"], ty, value, false);
        let same = definition(&mut st, &["u", "v"], ty, value, false);
        let differing = [
            definition(&mut st, &["u", "v"], ty, value, true),
            definition(&mut st, &["v", "u"], ty, value, false),
            definition(&mut st, &["u", "v"], other, value, false),
            definition(&mut st, &["u", "v"], ty, other, false),
        ];
        assert_eq!(stock_differs(&st, &same, &ours), None);
        for stock in &differing { assert!(stock_differs(&st, stock, &ours).is_some()); }
        let mut inductive = ours.clone();
        inductive.kind = Kind::Induct { nparams: 0, nindices: 0, all: vec![], ctors: vec![], is_rec: false, reflexive: false, nnested: 0 };
        assert!(stock_differs(&st, &inductive, &ours).is_some());
        assert!(stock_differs(&st, &ours, &inductive).is_some());
    }

    fn head(sig: &str, via: Option<&str>) -> Head { (sig.into(), via.map(Into::into)) }

    /// A call fits only leap's function of stock's interface: a borrow flag, an arity or a result apart refuses it.
    #[test]
    fn interfaces_compare_borrow_arity_and_result() {
        let leap = head("(@& tobj, @& tobj) → tobj", None);
        assert!(same_sig(&leap, Some(&head("(@& tobj, @& tobj) → tobj", Some("(1)")))));
        assert!(!same_sig(&leap, Some(&head("(tobj, @& tobj) → tobj", None))));
        assert!(!same_sig(&leap, Some(&head("(@& tobj) → tobj", None))));
        assert!(!same_sig(&leap, Some(&head("(@& tobj, @& tobj) → u8", None))));
        assert!(!same_sig(&leap, None));
    }

    /// A reduced-arity form is taken only when both wrappers show it keeps the same parameters: positions apart, a
    /// wrapper that does not apply it, or an argument that is no parameter refuse it.
    #[test]
    fn masks_need_both_wrappers_to_show_them() {
        let leap = head("(◾, @& tobj) → tobj", Some("(1)"));
        assert!(same_mask(Some(&leap), Some(&head("(◾, @& tobj) → tobj", Some("(1)")))));
        assert!(!same_mask(Some(&leap), Some(&head("(◾, @& tobj) → tobj", Some("(0)")))));
        assert!(!same_mask(Some(&leap), Some(&head("(◾, tobj) → tobj", Some("(1)")))));
        assert!(!same_mask(Some(&head("(◾, @& tobj) → tobj", None)), Some(&head("(◾, @& tobj) → tobj", None))));
        let unknown = head("(◾, @& tobj) → tobj", Some("(?)"));
        assert!(!same_mask(Some(&unknown), Some(&unknown)));
        assert!(!same_mask(None, Some(&leap)));
    }

    /// A reduced-arity form that keeps no parameter (its `void` dummy) or only the world token reads no argument, so
    /// which parameters it keeps cannot matter; one with an object or scalar parameter does.
    #[test]
    fn forms_of_irrelevant_parameters_read_no_argument() {
        assert!(reads_no_argument("(void) → obj"));
        assert!(reads_no_argument("(◾, void) → tobj"));
        assert!(reads_no_argument("() → tobj"));
        assert!(!reads_no_argument("(@& tobj) → tobj"));
        assert!(!reads_no_argument("(void, u8) → obj"));
    }

    /// A module's artifact or messages hold its checkout's path in either spelling; an unreadable artifact is an error.
    #[test]
    fn embedded_source_paths_are_found_in_both_spellings() {
        use crate::artifact::{Header, Origin, Section};
        use std::os::unix::fs::symlink;

        let root = std::env::temp_dir().join(format!("leap-driver-links-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let store = root.join("store");
        let checkout = root.join("checkout");
        let alias = root.join("alias");
        std::fs::create_dir_all(&checkout).unwrap();
        symlink(&checkout, &alias).unwrap();
        let outside = root.join("Other.lean");
        std::fs::write(&outside, "def x := 1\n").unwrap();
        symlink(&outside, checkout.join("Mod.lean")).unwrap();

        // The resolved file is outside both spellings of the workspace.
        let file = alias.join("Mod.lean");
        let hdr = Header { module: "Mod".into(), origin: Origin::Built, base: [1; 32], direct: Vec::new() };
        let artifact = |bytes: &[u8]| crate::kernel::recorded::store_for_test(&store, &hdr, &[], &[(Section::Constants, bytes)]).unwrap();
        let embeds = |hash, messages: &str| super::embeds_source_path(&store, &hash, messages, &file, &alias, "Mod");
        let pure = artifact(b"pure body");
        assert_eq!(embeds(pure, ""), Ok(false));
        for path in [&alias, &checkout.canonicalize().unwrap(), &outside.canonicalize().unwrap()] {
            let text = format!("prefix {} suffix", path.display());
            assert_eq!(embeds(artifact(text.as_bytes()), ""), Ok(true), "{text}");
            assert_eq!(embeds(pure, &text), Ok(true), "{text}");
        }
        assert!(embeds([0xAA; 32], "").is_err());
        std::fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn a_partial_artifact_is_not_searched_for_paths() {
        use crate::build::partial::tests;

        tests::in_home("build::driver::tests::a_partial_artifact_is_not_searched_for_paths", 0, &[], || {
            let cache = crate::artifact::user_cache();
            let store = cache.join("artifacts");
            let hash = tests::artifact(&store, b"records");
            let embeds = || super::embeds_source_path(&store, &hash, "", &cache.join("P.lean"), &cache, "P");
            assert_eq!(embeds(), Ok(false));
            tests::install(&cache, &hash, "http://127.0.0.1:1/none", false);
            assert!(crate::artifact::Artifact::open(&store, &hash).unwrap().is_partial());
            assert!(embeds().is_err());
        });
    }

    #[test]
    fn needs_dedicated_kernel_only_for_active_unfailed_owned_retry() {
        use super::super::recovery::{Cause, Failure};
        assert!(!super::needs_dedicated_kernel(None, false, false, true));
        let mut f = Failure::default();
        assert!(!super::needs_dedicated_kernel(Some(&f), false, false, true));
        f.kernel_lost = true;
        assert!(super::needs_dedicated_kernel(Some(&f), false, false, true));
        assert!(!super::needs_dedicated_kernel(Some(&f), true, false, true));
        assert!(!super::needs_dedicated_kernel(Some(&f), false, true, true));
        assert!(!super::needs_dedicated_kernel(Some(&f), false, false, false));
        // Once a build or stand-in failure is recorded (including a failed dedicated reconstruction),
        // skip reconstruction on the final replay that emits the failed status row.
        f.build = Some(Cause::Panic("bootstrap EOF".into()));
        assert!(!super::needs_dedicated_kernel(Some(&f), false, false, true));
        f.build = None;
        f.stand_in = Some(Cause::Panic("stand-in failed".into()));
        assert!(!super::needs_dedicated_kernel(Some(&f), false, false, true));
    }

    #[test]
    fn visibility_lines_require_string_or_unsigned_name_components() {
        use super::validate_visibility_line;
        assert!(validate_visibility_line(r#"{"module":false}"#));
        assert!(validate_visibility_line(r#"{"module":true,"absent":[["α","\u0061",0]],"axioms":[[18446744073709551615]]}"#));
        for component in ["-1", "1.5", "18446744073709551616", "true", "null", "[]", "{}"] {
            for field in ["absent", "axioms"] {
                let line = format!(r#"{{"module":true,"{field}":[["A",{component}]]}}"#);
                assert!(!validate_visibility_line(&line), "{line}");
            }
        }
    }

    #[test]
    fn base_prefix_extension_matches_full_snapshot_and_parser_export() {
        use crate::artifact::{DirectImport, Header, Origin, Section};
        use crate::build::const_section;
        use crate::build::deps::{DependencySet, Layers, BUILTIN_PARSER};
        use crate::env::{Const, Env, Kind, Store};
        use crate::record::{Record, Tag};

        let nonce = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap_or_default()
            .as_nanos();
        let unique_base: crate::artifact::Hash =
            *blake3::hash(format!("base-ext-{}-{nonce}", std::process::id()).as_bytes()).as_bytes();
        let root = std::env::temp_dir().join(format!("leap-driver-base-ext-{}-{nonce}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let store = root.join("store");
        std::fs::create_dir_all(&store).unwrap();
        let head = root.join("head.jsonl");
        let parse = root.join("parse.jsonl");
        std::fs::write(&head, "").unwrap();
        std::fs::write(&parse, "{\"builtin\":{\"tokens\":[\"t0\"],\"inits\":[],\"kinds\":[]}}\n").unwrap();

        let make_art = |mod_name: &str, direct: Vec<DirectImport>, const_names: &[&str], recs: &[Record], parser_entries: serde_json::Value, renames: serde_json::Value, partial_axioms: serde_json::Value| {
            let mut st = Store::empty();
            let prop = st.prop();
            let mut cs = Vec::new();
            for &cn in const_names {
                let n = st.names.of(cn);
                cs.push(Const { name: n, lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false });
            }
            let refs: Vec<&Const> = cs.iter().collect();
            let const_bytes = const_section::write(&st, &refs, &Env::new(Vec::new()));
            let rec_bytes = crate::record_bin::encode(&st.names, recs);
            let imports_json: Vec<serde_json::Value> = direct.iter().map(|d| {
                serde_json::json!({ "module": d.module, "exported": d.public, "all": d.all })
            }).collect();
            let mod_json = serde_json::json!({
                "renames": renames,
                "recursion": {},
                "visibility": { "module": false, "defs": [] },
                "partial_axioms": partial_axioms,
                "imports": imports_json,
                "parser": parser_entries,
            });
            let mod_bytes = serde_json::to_vec(&mod_json).unwrap();
            let hdr = Header { module: mod_name.into(), origin: Origin::Built, base: unique_base, direct };
            crate::kernel::recorded::store_for_test(
                &store,
                &hdr,
                &[],
                &[
                    (Section::Constants, &const_bytes),
                    (Section::Records, &rec_bytes),
                    (Section::Module, &mod_bytes),
                ],
            )
            .unwrap()
        };

        // Base module M0: declares A and Dup, adds Protected(A) + Reducibility(A) + parser token/kind.
        let mut st_rec = Store::empty();
        let n_a = st_rec.names.of("M0.A");
        let n_b = st_rec.names.of("M1.B");
        let h0 = {
            let mut st = Store::empty();
            let prop = st.prop();
            let a = st.names.of("M0.A");
            let dup = st.names.of("Shared.Dup");
            let hidden = st.names.of("M0.hidden");
            let left = st.names.of("M0.left");
            let right = st.names.of("M0.right");
            let mutual = |name| Const {
                name, lparams: vec![], ty: prop, unsafe_: true,
                kind: Kind::Def { value: prop, hints: crate::env::Hints::Regular(1),
                    all: crate::env::Block::Mutual(vec![left, right]), partial: false },
            };
            let cs = vec![
                mutual(left), mutual(right),
                Const { name: hidden, lparams: vec![], ty: prop, unsafe_: false,
                    kind: Kind::Def { value: prop, hints: crate::env::Hints::Regular(1), all: crate::env::Block::Alone, partial: false } },
                Const { name: a, lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false },
                Const { name: dup, lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false },
            ];
            let refs: Vec<&Const> = cs.iter().collect();
            let const_bytes = const_section::write(&st, &refs, &Env::new(Vec::new()));
            let rec_bytes = crate::record_bin::encode(&st.names, &[
                Record::Tag(Tag::Protected, a),
                Record::Reducibility { name: a, status: "reducible".into(), scope: None },
            ]);
            let mod_bytes = serde_json::to_vec(&serde_json::json!({
                "renames": [],
                "recursion": {},
                "visibility": { "module": true, "axioms": [["M0", "hidden"], ["Shared", "Dup"]] },
                "partial_axioms": [["M0", "PA"]],
                "imports": [],
                "parser": [
                    { "token": "tok0" },
                    { "kind": ["M0", "Kind0"] }
                ],
            })).unwrap();
            let hdr = Header { module: "M0".into(), origin: Origin::Built, base: unique_base, direct: vec![] };
            crate::kernel::recorded::store_for_test(&store, &hdr, &[], &[
                (Section::Constants, &const_bytes),
                (Section::Records, &rec_bytes),
                (Section::Module, &mod_bytes),
            ]).unwrap()
        };
        let _ = (n_a, n_b);

        // Suffix module M1: imports M0, declares M1.B and repeats Shared.Dup, overrides Reducibility(M0.A).
        let h1 = {
            let mut st = Store::empty();
            let prop = st.prop();
            let b = st.names.of("M1.B");
            let a = st.names.of("M0.A");
            let dup = st.names.of("Shared.Dup");
            let hidden = st.names.of("M1.hidden");
            let cs = vec![
                Const { name: hidden, lparams: vec![], ty: prop, unsafe_: true,
                    kind: Kind::Def { value: prop, hints: crate::env::Hints::Regular(1), all: crate::env::Block::Alone, partial: false } },
                Const { name: b, lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false },
                Const { name: dup, lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false },
            ];
            let refs: Vec<&Const> = cs.iter().collect();
            let const_bytes = const_section::write(&st, &refs, &Env::new(Vec::new()));
            let rec_bytes = crate::record_bin::encode(&st.names, &[
                Record::Tag(Tag::Protected, b),
                Record::Reducibility { name: a, status: "irreducible".into(), scope: None },
            ]);
            let mod_bytes = serde_json::to_vec(&serde_json::json!({
                "renames": [],
                "recursion": {},
                "visibility": { "module": true, "axioms": [["M1", "hidden"], ["Shared", "Dup"]] },
                "partial_axioms": [["M1", "PA"]],
                "imports": [{ "module": "M0", "exported": true, "all": false }],
                "parser": [
                    { "token": "tok1" },
                    { "kind": ["M1", "Kind1"] }
                ],
            })).unwrap();
            let hdr = Header {
                module: "M1".into(),
                origin: Origin::Built,
                base: unique_base,
                direct: vec![DirectImport { module: "M0".into(), public: true, all: false, meta: false }],
            };
            crate::kernel::recorded::store_for_test(&store, &hdr, &[], &[
                (Section::Constants, &const_bytes),
                (Section::Records, &rec_bytes),
                (Section::Module, &mod_bytes),
            ]).unwrap()
        };

        // Suffix module M1_renamed with non-empty renames: must fall back to full build (no BASE_PREFIX_META).
        let h1_ren = make_art(
            "M1",
            vec![DirectImport { module: "M0".into(), public: true, all: false, meta: false }],
            &["M1.B"],
            &[],
            serde_json::json!([]),
            serde_json::json!([[["Old", "Aux"], ["New", "Aux"]]]),
            serde_json::json!([]),
        );

        let empty_dir = root.join("empty-set");
        crate::build::deps::empty(&head, &parse, &empty_dir);
        let empty_set = DependencySet::load(&empty_dir);

        let base_dir = root.join("base-set");
        DependencySet::write(&base_dir, &empty_set, &store, &[("M0".into(), h0)], &head, None).unwrap();
        let base_set = DependencySet::load(&base_dir);

        let ext_set_dir = root.join("ext-set");
        DependencySet::write(
            &ext_set_dir,
            &base_set,
            &store,
            &[("M1".into(), h1)],
            &head,
            Some(Layers { toolchain: 1, base: 1 }),
        ).unwrap();
        let ext_set = DependencySet::load(&ext_set_dir);

        let full_set_dir = root.join("full-set");
        DependencySet::write(&full_set_dir, &base_set, &store, &[("M1".into(), h1)], &head, None).unwrap();
        let full_set = DependencySet::load(&full_set_dir);

        let ren_set_dir = root.join("ren-set");
        DependencySet::write(
            &ren_set_dir,
            &base_set,
            &store,
            &[("M1".into(), h1_ren)],
            &head,
            Some(Layers { toolchain: 1, base: 1 }),
        ).unwrap();
        let ren_set = DependencySet::load(&ren_set_dir);

        // Cache roots: cache_ext has base snapshot pre-populated; cache_full is fresh.
        let cache_ext = root.join("cache-ext");
        std::fs::create_dir_all(&cache_ext).unwrap();

        // 1. Build the full (non-extended) snapshot FIRST before any base snapshot exists in the cache,
        // copy it to an isolated directory, and remove the cached copy so even with `LEAP_BUILD_CACHE` set
        // the subsequent extended build cannot reuse the full snapshot.
        let snap_full_link = root.join("snap-full-link");
        let snap_full = root.join("snap-full");
        std::fs::create_dir_all(&snap_full).unwrap();
        {
            let lease_full = super::deps_snapshot(&full_set, &snap_full_link, &cache_ext).unwrap();
            assert!(
                !lease_full.path.join(super::BASE_PREFIX_META).is_file(),
                "full snapshot built without base must not record base-prefix.bin"
            );
            for entry in std::fs::read_dir(&lease_full.path).unwrap() {
                let entry = entry.unwrap();
                if entry.file_type().unwrap().is_file() {
                    std::fs::copy(entry.path(), snap_full.join(entry.file_name())).unwrap();
                }
            }
            let cached_full_dir = lease_full.path.clone();
            drop(lease_full);
            let _ = std::fs::remove_dir_all(&cached_full_dir);
            let _ = std::fs::remove_file(cached_full_dir.with_extension("lease"));
            let _ = std::fs::remove_file(cached_full_dir.with_extension("build"));
        }

        // 2. Publish base snapshot and populate its parser-plan-*.bin (just like build_with).
        let snap_base = root.join("snap-base");
        let lease_base = super::deps_snapshot(&base_set, &snap_base, &cache_ext).unwrap();
        {
            let mut bm = crate::load_with_artifacts(snap_base.to_str().unwrap(), &base_set.dir.join("artifacts"));
            let _mods = crate::modules::Modules::load_cached(&snap_base, &mut bm.st.names, &bm.env);
            let first = bm.st.names.len();
            let base_plan = bincode::serialize(&("plan-v1", base_set.key())).unwrap();
            let base_parse = base_set.dir.join(BUILTIN_PARSER);
            let base_ek = crate::build::cache::parser_plan(&base_parse, &base_plan);
            let mut ex = crate::parse::state::Export::load(base_parse.to_str().unwrap(), &mut bm.st.names);
            for (name, module) in base_set.parser_modules(&mut bm.st.names) {
                ex.add(name, module);
            }
            let _ = crate::parse::cache::save_export(&snap_base.join(format!("parser-plan-{base_ek}.bin")), &bm.st.names, first, ex);
        }

        // 3. Build extended snapshot (must hit base-prefix extension) and verify distinct physical dirs.
        let snap_ext = root.join("snap-ext");
        let lease_ext = super::deps_snapshot(&ext_set, &snap_ext, &cache_ext).unwrap();
        assert_ne!(std::fs::canonicalize(&snap_ext).unwrap(), std::fs::canonicalize(&snap_full).unwrap());
        assert!(snap_ext.join(super::BASE_PREFIX_META).is_file(), "layered snapshot must record base-prefix.bin");
        assert!(!snap_full.join(super::BASE_PREFIX_META).is_file(), "full snapshot copy must not have base-prefix.bin");

        let hidden = |path: &std::path::Path| -> crate::kernel::worker::HiddenByModule {
            bincode::deserialize(&std::fs::read(path.join(super::SET_UNEXPOSED_DEFS)).unwrap()).unwrap()
        };
        let defs = hidden(&snap_ext);
        assert_eq!(defs, hidden(&snap_full));
        assert_eq!(defs.len(), 2);
        for (i, module) in [(0, "M0"), (1, "M1")] {
            use crate::kernel::worker::Component::Str;
            assert_eq!(defs[&i], crate::kernel::worker::HiddenNames::from(vec![vec![Str(module.into()), Str("hidden".into())]]));
        }

        // The image-load request hides the singleton, neither member of the unsafe mutual block.
        let sources = crate::kernel::worker::KernelSources::default();
        assert_eq!(sources.image_hidden(&defs, &[(0, h0)]), vec![(0, defs[&0].clone())]);

        // 4. Compare loaded environments and infos.
        let mut me = crate::load_with_artifacts(snap_ext.to_str().unwrap(), &ext_set.dir.join("artifacts"));
        let mut mf = crate::load_with_artifacts(snap_full.to_str().unwrap(), &full_set.dir.join("artifacts"));
        assert_eq!(me.env.len(), mf.env.len());
        let ea = me.st.names.of("M0.A");
        let fa = mf.st.names.of("M0.A");
        let eb = me.st.names.of("M1.B");
        let fb = mf.st.names.of("M1.B");
        let ed = me.st.names.of("Shared.Dup");
        let fd = mf.st.names.of("Shared.Dup");
        assert_eq!(ea, fa);
        assert_eq!(eb, fb);
        assert_eq!(ed, fd);
        assert_eq!(me.env.unseen_index_of(ea), mf.env.unseen_index_of(fa));
        assert_eq!(me.env.unseen_index_of(eb), mf.env.unseen_index_of(fb));
        assert_eq!(me.env.unseen_index_of(ed), mf.env.unseen_index_of(fd));
        assert_eq!(me.env.repeated().find(|&(n, _)| n == ed).map(|(_, xs)| xs), mf.env.repeated().find(|&(n, _)| n == fd).map(|(_, xs)| xs));
        assert_eq!(me.info.red(ea), mf.info.red(fa));
        assert_eq!(me.info.protected.contains(&ea), mf.info.protected.contains(&fa));
        assert_eq!(me.info.protected.contains(&eb), mf.info.protected.contains(&fb));
        assert_eq!(
            std::fs::read(snap_ext.join(super::SET_PARTIAL_AXIOMS)).unwrap(),
            std::fs::read(snap_full.join(super::SET_PARTIAL_AXIOMS)).unwrap(),
        );
        assert_eq!(
            std::fs::read(snap_ext.join(super::SET_DATA)).unwrap(),
            std::fs::read(snap_full.join(super::SET_DATA)).unwrap(),
        );
        assert_eq!(
            std::fs::read(snap_ext.join("visibility.jsonl")).unwrap(),
            std::fs::read(snap_full.join("visibility.jsonl")).unwrap(),
        );

        // 5. Compare complete parser exports: builtin, imports+flags, and every entry resolved to display strings.
        let _mods_e = crate::modules::Modules::load_cached(&snap_ext, &mut me.st.names, &me.env);
        let _mods_f = crate::modules::Modules::load_cached(&snap_full, &mut mf.st.names, &mf.env);
        let ext_parse = ext_set.dir.join(BUILTIN_PARSER);
        let empty_renames = rustc_hash::FxHashMap::default();
        let first_e = me.st.names.len();
        let first_f = mf.st.names.len();
        let p_ext_mem = super::try_extend_parser_export(&snap_ext, &cache_ext, &ext_parse, &ext_set, &empty_renames, &mut me.st.names)
            .expect("parser-plan base extension must hit");
        let mut p_full_mem = crate::parse::state::Export::load(ext_parse.to_str().unwrap(), &mut mf.st.names);
        for (name, module) in full_set.parser_modules(&mut mf.st.names) {
            p_full_mem.add(name, module);
        }
        let plan_bytes = bincode::serialize(&("plan-v1", ext_set.key())).unwrap();
        let export_key = crate::build::cache::parser_plan(&ext_parse, &plan_bytes);
        let p_ext = crate::parse::cache::save_export(&snap_ext.join(format!("parser-plan-{export_key}.bin")), &me.st.names, first_e, p_ext_mem);
        let p_full = crate::parse::cache::save_export(&snap_full.join(format!("parser-plan-{export_key}.bin")), &mf.st.names, first_f, p_full_mem);

        let normalize_mod = |ex: &crate::parse::state::Export, names: &crate::name::Names, mod_name: &str| {
            let m = ex.materialize_module(mod_name).expect("module in parser export");
            let imps: Vec<(String, bool, bool)> = m.imports.iter().map(|i| (i.module.clone(), i.exported, i.all)).collect();
            let ents: Vec<(Option<String>, String)> = m.entries.iter().map(|(ns, e)| {
                let ns_s = ns.map(|n| names.display(n));
                let e_s = match e {
                    crate::parse::state::Entry::Token(t) => format!("tok:{t}"),
                    crate::parse::state::Entry::Kind(k) => format!("kind:{}", names.display(*k)),
                    crate::parse::state::Entry::Category { cat, decl, behavior } => {
                        format!("cat:{}:{}:{behavior:?}", names.display(*cat), names.display(*decl))
                    }
                    crate::parse::state::Entry::Parser { cat, decl, prio } => {
                        format!("parser:{}:{}:{prio}", names.display(*cat), names.display(*decl))
                    }
                };
                (ns_s, e_s)
            }).collect();
            (imps, ents)
        };
        assert_eq!(*p_ext.builtin(), *p_full.builtin());
        for mod_name in ["M0", "M1"] {
            assert_eq!(normalize_mod(&p_ext, &me.st.names, mod_name), normalize_mod(&p_full, &mf.st.names, mod_name));
        }

        // 6. Exercise CLI <-> LSP `parsers-base` cache reuse in both directions via the shared production key helper.
        {
            // CLI builds & saves `parsers-base`, LSP reloads it via `load_export` + `cache::base_parsers`.
            let first_cli = me.st.names.len();
            let cli_key = crate::build::cache::base_parsers(&export_key, &p_ext);
            let cli_path = snap_ext.join(format!("parsers-base-{cli_key}.bin"));
            let mut ps_cli = crate::parse::parsers::Parsers::empty(&mut me.st.names);
            ps_cli.dependencies(&p_ext);
            let _ = crate::parse::cache::save(&cli_path, &me.st, first_cli, ps_cli);

            let mut m_lsp = crate::load_with_artifacts(snap_ext.to_str().unwrap(), &ext_set.dir.join("artifacts"));
            let _mods_lsp = crate::modules::Modules::load_cached(&snap_ext, &mut m_lsp.st.names, &m_lsp.env);
            let p_lsp = crate::parse::cache::load_export(&snap_ext.join(format!("parser-plan-{export_key}.bin")), &mut m_lsp.st.names)
                .expect("LSP loads CLI parser-plan");
            let lsp_key = crate::build::cache::base_parsers(&export_key, &p_lsp);
            assert_eq!(cli_key, lsp_key, "CLI and LSP parsers-base keys must match");
            let loaded_by_lsp = crate::parse::cache::load(&snap_ext.join(format!("parsers-base-{lsp_key}.bin")), &mut m_lsp.st);
            assert!(loaded_by_lsp.is_some(), "LSP must hit CLI-saved parsers-base");

            // Reverse direction: LSP saves `parsers-base` on snap_full, CLI loads it.
            let first_lsp2 = mf.st.names.len();
            let lsp2_key = crate::build::cache::base_parsers(&export_key, &p_full);
            let lsp2_path = snap_full.join(format!("parsers-base-{lsp2_key}.bin"));
            let mut ps_lsp2 = crate::parse::parsers::Parsers::empty(&mut mf.st.names);
            ps_lsp2.dependencies(&p_full);
            let _ = crate::parse::cache::save(&lsp2_path, &mf.st, first_lsp2, ps_lsp2);

            let mut m_cli2 = crate::load_with_artifacts(snap_full.to_str().unwrap(), &full_set.dir.join("artifacts"));
            let _mods_cli2 = crate::modules::Modules::load_cached(&snap_full, &mut m_cli2.st.names, &m_cli2.env);
            let p_cli2 = crate::parse::cache::load_export(&snap_full.join(format!("parser-plan-{export_key}.bin")), &mut m_cli2.st.names)
                .expect("CLI loads LSP parser-plan");
            let cli2_key = crate::build::cache::base_parsers(&export_key, &p_cli2);
            assert_eq!(lsp2_key, cli2_key);
            assert!(crate::parse::cache::load(&snap_full.join(format!("parsers-base-{cli2_key}.bin")), &mut m_cli2.st).is_some(),
                "CLI must hit LSP-saved parsers-base");
        }

        // 7. Corrupt visibility.jsonl or out-of-range partial-axioms owner in base snapshot must be rejected cleanly.
        {
            let bad_base = root.join("bad-base");
            std::fs::create_dir_all(&bad_base).unwrap();
            for entry in std::fs::read_dir(&lease_base.path).unwrap() {
                let entry = entry.unwrap();
                if entry.file_type().unwrap().is_file() {
                    std::fs::copy(entry.path(), bad_base.join(entry.file_name())).unwrap();
                }
            }
            assert!(super::try_load_base_snapshot(&bad_base, &base_set.modules).is_some());
            let orig_vis = std::fs::read(bad_base.join("visibility.jsonl")).unwrap();
            std::fs::write(bad_base.join("visibility.jsonl"), b"{not valid json\n").unwrap();
            assert!(super::try_load_base_snapshot(&bad_base, &base_set.modules).is_none());
            std::fs::write(bad_base.join("visibility.jsonl"), &orig_vis).unwrap();

            let orig_pa = std::fs::read(bad_base.join(super::SET_PARTIAL_AXIOMS)).unwrap();
            let bad_pa: Vec<(u32, crate::kernel::worker::WireName)> = vec![(999, vec![])];
            std::fs::write(bad_base.join(super::SET_PARTIAL_AXIOMS), bincode::serialize(&bad_pa).unwrap()).unwrap();
            assert!(super::try_load_base_snapshot(&bad_base, &base_set.modules).is_none());
            std::fs::write(bad_base.join(super::SET_PARTIAL_AXIOMS), &orig_pa).unwrap();

            let names_path = bad_base.join(super::SET_UNEXPOSED_DEFS);
            let mut hidden = hidden(&bad_base);
            hidden.insert(999, hidden[&0].clone());
            std::fs::write(&names_path, bincode::serialize(&hidden).unwrap()).unwrap();
            assert!(super::try_load_base_snapshot(&bad_base, &base_set.modules).is_none());
            std::fs::remove_file(names_path).unwrap();
            assert!(super::try_load_base_snapshot(&bad_base, &base_set.modules).is_none());
        }
        let remove_cached = |dir: std::path::PathBuf| {
            let _ = std::fs::remove_dir_all(&dir);
            let _ = std::fs::remove_file(dir.with_extension("lease"));
            let _ = std::fs::remove_file(dir.with_extension("build"));
        };
        let ext_cached_dir = lease_ext.path.clone();
        let base_cached_dir = lease_base.path.clone();

        // 8. Suffix with non-empty renames must skip base-prefix extension cleanly.
        let snap_ren = root.join("snap-ren");
        let lease_ren = super::deps_snapshot(&ren_set, &snap_ren, &cache_ext).unwrap();
        let ren_cached_dir = lease_ren.path.clone();
        assert!(!snap_ren.join(super::BASE_PREFIX_META).is_file(), "suffix renames must fall back to full snapshot");

        drop((lease_ren, lease_ext, lease_base));
        remove_cached(ren_cached_dir);
        remove_cached(ext_cached_dir);
        remove_cached(base_cached_dir);
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn ws_kernel_projection_rejects_an_installed_importer_of_a_missing_module() {
        let imports = vec![vec![], vec![(0, "")], vec![(1, "p")], vec![(2, "")], vec![(0, "")]];
        assert!(!super::projection_is_closed(&imports, 1, &[1, 3]));
        assert!(!super::projection_is_closed(&imports, 1, &[2]));
        assert!(super::projection_is_closed(&imports, 1, &[2, 3]));
        assert!(super::projection_is_closed(&imports, 1, &[3, 4]));
    }

    #[test]
    fn ws_kernel_projection_replays_only_missing_modules_after_sparse_slots() {
        use crate::build::checkpoint::WsKernelManifestEntry;
        let entries = [
            WsKernelManifestEntry { index: 2, name: "B".into(), artifact: [2; 32], kernel_hash: [12; 32] },
            WsKernelManifestEntry { index: 4, name: "A".into(), artifact: [1; 32], kernel_hash: [11; 32] },
            WsKernelManifestEntry { index: 7, name: "Extra".into(), artifact: [3; 32], kernel_hash: [13; 32] },
        ];
        let wanted = [("A", [1; 32], [11; 32]), ("Leaf", [4; 32], [14; 32]),
                      ("B", [2; 32], [12; 32]), ("Root", [5; 32], [15; 32])];
        let plan = super::project_kernel_slots(2, 8, &entries, wanted.into_iter()).unwrap();
        assert_eq!(plan, (vec![0, 1, 4, 8, 2, 9], 10, vec![3, 5]));
        for bad in [("A", [9; 32], [11; 32]), ("B", [2; 32], [0; 32])] {
            assert!(super::project_kernel_slots(2, 8, &entries, [bad].into_iter()).is_none());
        }
    }

    #[test]
    fn next_image_slot_handles_sparse_indices() {
        let h = [0u8; 32];
        assert_eq!(super::next_image_slot(&[]), 0);
        assert_eq!(super::next_image_slot(&[(0, h), (1, h), (2, h)]), 3);
        assert_eq!(super::next_image_slot(&[(0, h), (1, h), (3, h)]), 4);
        assert_eq!(super::next_image_slot(&[(5, h), (2, h)]), 6);
    }

    #[test]
    fn merge_base_dep_order_preserves_base_replay_order_and_appends_suffix() {
        let mk = |b: u8| crate::kernel::worker::SectionAt {
            path: std::path::PathBuf::new(),
            offset: 0,
            len: 1,
            hash: [b; 32],
        };
        let placed = vec![mk(1), mk(2), mk(3), mk(4)];
        // Base image replayed index 1 before index 0; suffix 2, 3 follow sequentially.
        let base_secs = vec![(1, [2; 32]), (0, [1; 32])];
        assert_eq!(
            super::merge_base_dep_order(&placed, Some(&base_secs)),
            vec![(1, [2; 32]), (0, [1; 32]), (2, [3; 32]), (3, [4; 32])]
        );
        // Without a base image, order is sequential 0..n.
        assert_eq!(
            super::merge_base_dep_order(&placed, None),
            vec![(0, [1; 32]), (1, [2; 32]), (2, [3; 32]), (3, [4; 32])]
        );
    }

    #[test]
    fn dep_kernel_save_skip_policy_covers_small_and_large_dep_sets() {
        // Cold builds (no cached dependencies yet) always save the initial dependency image.
        assert!(!super::should_skip_dep_kernel_save(1, 0, 10));
        assert!(!super::should_skip_dep_kernel_save(1, 0, 61));
        assert!(!super::should_skip_dep_kernel_save(1, 0, 64));
        // Incremental dependency edits with < 16 dirty modules skip rewriting the ~500 MiB image,
        // both above and below the 16/64-module range.
        assert!(super::should_skip_dep_kernel_save(1, 9, 1));
        assert!(super::should_skip_dep_kernel_save(1, 12, 3));
        assert!(super::should_skip_dep_kernel_save(1, 58, 3));
        assert!(super::should_skip_dep_kernel_save(1, 71, 1));
        assert!(super::should_skip_dep_kernel_save(1, 5047, 3));
        // Adding >= 16 new dependency modules still materializes an image once.
        assert!(!super::should_skip_dep_kernel_save(1, 64, 16));
        assert!(!super::should_skip_dep_kernel_save(1, 71, 21));
        // Workspaces with >= 16 own modules still materialize an exact dependency image.
        assert!(!super::should_skip_dep_kernel_save(16, 58, 3));
        assert!(!super::should_skip_dep_kernel_save(16, 71, 1));
    }

    #[test]
    fn live_ws_restage_threshold_ignores_short_page_cache_hiccups() {
        let ms = std::time::Duration::from_millis;
        // Small workspace suffix with a brief ~370ms cold-page-cache await does not trigger a 600MB write.
        assert!(!super::should_start_live_ws_restage(true, 92, ms(370)));
        assert!(!super::should_start_live_ws_restage(true, 255, ms(1999)));
        // Large suffix or multi-second replay stall triggers background restaging when allowed.
        assert!(super::should_start_live_ws_restage(true, 256, ms(10)));
        assert!(super::should_start_live_ws_restage(true, 92, ms(2000)));
        // Startup-only / disallowed builds never restage.
        assert!(!super::should_start_live_ws_restage(false, 512, ms(5000)));
    }

    #[test]
    fn detached_dep_write_skips_publication_on_writer_lock_contention_and_cleans_staging() {
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let test_name = format!("leap-dep-write-contend-{}-{nanos}", std::process::id());
        let root = std::env::temp_dir().join(&test_name);
        let source = root.join("source");
        std::fs::create_dir_all(&source).unwrap();
        let cache_root = crate::build::cache::cache_root(&source);
        std::fs::create_dir_all(&cache_root).unwrap();
        let key = format!("contended-dep-key-{}-{nanos}", std::process::id());

        // Hold the writer lock (`{key}.build`) as a concurrent build would.
        let writer_lock_path = cache_root.join(format!("{key}.build"));
        let held_writer = std::fs::File::options()
            .read(true)
            .write(true)
            .create(true)
            .truncate(false)
            .open(&writer_lock_path)
            .unwrap();
        held_writer.try_lock().unwrap();

        let staging = crate::build::cache::WsDepStaging::create(&source).unwrap();
        let staging_dir = staging.dir.clone();
        let image = staging_dir.join("kernel.image");
        std::fs::write(&image, b"dummy-image").unwrap();
        let sections = vec![(0u32, [1u8; 32])];

        // Optional publication must return immediately with Ok(false) and leave no partial snapshot.
        let t0 = std::time::Instant::now();
        let published = super::publish_staged_dep_kernel_image(&source, &key, &image, &sections, None).unwrap();
        assert!(!published, "contention on writer lock must skip optional publication");
        assert!(t0.elapsed() < std::time::Duration::from_secs(1), "publication must not block on held writer lock");
        assert!(!cache_root.join(&key).exists(), "contended publication must not leave a partial snapshot dir");
        assert!(!cache_root.join(format!("{key}.tmp")).exists(), "contended publication must not leave a temp dir");

        // Dropping the staging handle after skipping cleans up the staging directory.
        drop(staging);
        assert!(!staging_dir.exists(), "staging dir must be cleaned up on drop");

        // A parallel test can fork while the lock is held. Model the inherited descriptor
        // and release the lock on the shared open file description before retrying.
        let inherited = held_writer.try_clone().unwrap();
        held_writer.unlock().unwrap();
        drop(held_writer);
        let staging2 = crate::build::cache::WsDepStaging::create(&source).unwrap();
        let image2 = staging2.dir.join("kernel.image");
        std::fs::write(&image2, b"dummy-image").unwrap();
        assert!(super::publish_staged_dep_kernel_image(&source, &key, &image2, &sections, None).unwrap());
        assert!(crate::build::cache::snapshot_complete(&cache_root.join(&key), &key));
        drop(inherited);
        drop(staging2);

        let _ = std::fs::remove_dir_all(cache_root.join(&key));
        let _ = std::fs::remove_file(cache_root.join(format!("{key}.lease")));
        let _ = std::fs::remove_file(cache_root.join(format!("{key}.build")));
        if cache_root
            .file_name()
            .and_then(|n| n.to_str())
            .is_some_and(|n| n.starts_with(&test_name))
        {
            let _ = std::fs::remove_dir_all(&cache_root);
        }
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn detached_dep_write_waits_for_growth_and_cleans_staging_on_drop() {
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let test_name = format!("leap-dep-write-delay-{}-{nanos}", std::process::id());
        let root = std::env::temp_dir().join(&test_name);
        let source = root.join("source");
        std::fs::create_dir_all(&source).unwrap();
        let cache_root = crate::build::cache::cache_root(&source);
        std::fs::create_dir_all(&cache_root).unwrap();
        let key = format!("delayed-dep-key-{}-{nanos}", std::process::id());

        let staging = crate::build::cache::WsDepStaging::create(&source).unwrap();
        let staging_dir = staging.dir.clone();
        let staging_lock = staging_dir.with_file_name(format!(
            "{}.lock",
            staging_dir.file_name().unwrap().to_str().unwrap()
        ));
        let image = staging_dir.join("kernel.image");
        let write = super::DetachedDepKernelWrite {
            worker_pid: std::process::id(),
            _staging: staging,
            image,
            source: source.clone(),
            key: key.clone(),
            sections: vec![(0u32, [2u8; 32])],
            manifest_meta: None,
        };

        let tmp = staging_dir.join(format!("kernel.image.{}.tmp", std::process::id()));
        // Slow encoding, several idle limits of streaming, then a long sync before rename.
        let mut seconds = 0;
        assert!(write.progress().wait_while_growing(|w| w.is_done_with_alive(true), || {
            seconds += 5;
            if seconds == 100 {
                std::fs::rename(&tmp, &write.image).unwrap();
            } else if (20..=80).contains(&seconds) {
                std::fs::write(&tmp, vec![0; seconds as usize]).unwrap();
            }
            std::time::Duration::from_secs(seconds)
        }));
        assert_eq!(seconds, 100);
        std::fs::remove_file(&write.image).unwrap();

        // A live but stalled writer cannot hold up exit. Rewriting the same length is not growth.
        seconds = 0;
        assert!(!write.progress().wait_while_growing(|w| w.is_done_with_alive(true), || {
            seconds += 1;
            assert!(seconds <= 31);
            std::fs::write(&tmp, b"x").unwrap();
            std::time::Duration::from_secs(seconds)
        }));
        assert_eq!(seconds, 31);
        assert!(write.progress().wait_while_growing(|w| w.is_done_with_alive(false), || unreachable!()));
        std::fs::write(write.image.with_extension("err"), b"write failed").unwrap();
        assert!(write.progress().wait_while_growing(|w| w.is_done_with_alive(true), || unreachable!()));
        assert!(staging_dir.exists(), "staging dir stays alive until caller shuts down kernel worker");
        assert!(!cache_root.join(&key).exists(), "delayed write must not publish partial snapshot");
        assert!(!cache_root.join(format!("{key}.tmp")).exists(), "delayed write must not leave temp snapshot");

        // Dropping the unsettled handle after kernel shutdown removes the staging directory and its lock file.
        drop(write);
        assert!(!staging_dir.exists(), "staging dir must be removed after shutdown drop");
        assert!(!staging_lock.exists(), "staging lock file must be removed after shutdown drop");

        if cache_root
            .file_name()
            .and_then(|n| n.to_str())
            .is_some_and(|n| n.starts_with(&test_name))
        {
            let _ = std::fs::remove_dir_all(&cache_root);
        }
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn compiled_parsers_base_persists_compiled_module_for_scope_once_reuse() {
        let dir = std::env::temp_dir().join(format!("leap-compiled-parsers-base-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();

        let mut st = crate::env::Store::empty();
        let env = crate::env::Env::new(Vec::new());
        let ns = st.names.of("MyScopedNs");
        let mut export = crate::parse::state::Export::default();
        let mut m = crate::parse::state::Module::default();
        m.entries.push((None, crate::parse::state::Entry::Token("my_ws_tok".into())));
        m.entries.push((Some(ns), crate::parse::state::Entry::Token("my_scoped_tok".into())));
        export.add("WsMod".into(), m);
        export.omit_empty_dependencies(&["WsMod".to_owned()]);

        let first_name = st.names.len();
        let path = dir.join("parsers-base-test.bin");
        {
            let mut tables = crate::parse::parsers::PlainStore {
                st: &mut st,
                env: &env,
                ns: &crate::parse::parsers::TopScope,
            };
            let mut src = crate::parse::parsers::Src::new(&mut tables, None);
            let mut ps = crate::parse::parsers::Parsers::empty(src.names_mut());
            ps.dependencies(&export);
            ps.compile_modules(&mut src, &export);
            assert!(ps.has_compiled_module("WsMod"));
            let saved = crate::parse::cache::save(&path, &st, first_name, ps);
            assert!(saved.has_compiled_module("WsMod"));
        }

        let mut fresh_st = crate::env::Store::empty();
        let ns_fresh = fresh_st.names.of("MyScopedNs");
        assert_eq!(ns, ns_fresh);
        let mut loaded = crate::parse::cache::load(&path, &mut fresh_st).expect("load compiled parsers-base");
        assert!(loaded.has_compiled_module("WsMod"), "reloaded parsers-base must retain compiled modules");

        let mut tables = crate::parse::parsers::PlainStore {
            st: &mut fresh_st,
            env: &env,
            ns: &crate::parse::parsers::TopScope,
        };
        let mut src = crate::parse::parsers::Src::new(&mut tables, None);
        let mut fe = crate::parse::module::Frontend::for_test(
            "",
            vec![crate::parse::state::Import { module: "WsMod".into(), exported: true, all: false }],
            false,
        );
        fe.start_once(&mut loaded, &mut src, &export);
        assert!(fe.scope().tokens.contains("my_ws_tok"), "scope_once must apply precompiled flat global entries");
        assert!(!fe.scope().tokens.contains("my_scoped_tok"), "scoped token must remain inactive before open");
        assert!(fe.scope().deferred_scoped.contains_key(&ns_fresh), "scope_once must defer flat scoped entries");
        assert!(!fe.scope().scoped.contains_key(&ns_fresh), "scope_once must not eagerly decode unopened flat scoped entries");
        fe.activate_with(&mut loaded, &mut src, ns_fresh);
        assert!(fe.scope().tokens.contains("my_scoped_tok"), "activate_with must materialize deferred flat scoped entries");
        assert!(!fe.scope().deferred_scoped.contains_key(&ns_fresh));

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn seed_dep_stand_ins_covers_layered_deps_and_ws_sets() {
        // Layout:
        // 0: Init (toolchain; even if marked StandIn in a reference set, must not taint non-toolchain modules)
        // 1: Dep.Seed (external dep, Origin::StandIn)
        // 2: Dep.Mid (external dep, Origin::Built, imports Dep.Seed)
        // 3: Dep.Clean (external dep, Origin::Built, imports Init)
        // 4: Ws.OnDep (ws-prefix module, Origin::Built, imports Dep.Mid)
        // 5: Ws.Clean (ws-prefix module, Origin::Built, imports Dep.Clean)
        let imports = vec![
            vec![],
            vec![(0, "p")],
            vec![(1, "p")],
            vec![(0, "p")],
            vec![(2, "p")],
            vec![(3, "p")],
        ];
        let is_si = |j: usize| j == 0 || j == 1;

        // Layered dep_set (layers.toolchain = 1, deps = 4): Dep.Seed and transitive Dep.Mid are marked;
        // toolchain module 0 and Dep.Clean stay false.
        let mut held = super::super::checkpoint::Held::new(6);
        super::seed_dep_stand_ins_from(&mut held, 1, 4, is_si, &imports);
        assert_eq!(held.stand_in, vec![false, true, false, false, false, false]);
        assert_eq!(held.on_stand_ins, vec![false, true, true, false, false, false]);

        // Layered ws_set over dep_set (layers.toolchain = 1, layers.base = 4, deps = 6):
        // Ws.OnDep inherits provenance from Dep.Mid (which got it from Dep.Seed); Ws.Clean stays false.
        let mut held_ws = super::super::checkpoint::Held::new(6);
        super::seed_dep_stand_ins_from(&mut held_ws, 1, 6, is_si, &imports);
        assert_eq!(held_ws.stand_in, vec![false, true, false, false, false, false]);
        assert_eq!(held_ws.on_stand_ins, vec![false, true, true, false, true, false]);
    }

    #[test]
    fn replay_notice_guard_writes_count_and_removes_on_drop() {
        let dir = crate::cli::TempDir::new("leap-replay-guard");
        let path = dir.path().join(super::REPLAY_NOTICE_FILE);
        {
            let _guard = super::ReplayNoticeGuard::arm(Some(path.clone()), 517);
            assert_eq!(std::fs::read_to_string(&path).unwrap(), "517\n");
        }
        assert!(!path.exists());
    }

    #[test]
    fn update_alike_repeated_incremental_invalidation_and_untouched_names() {
        use crate::env::{Block, Const, Env, Kind, Store};
        let mut st = Store::empty();
        let na = st.names.of("A");
        let nb = st.names.of("B");
        let nc = st.names.of("C");
        let nd = st.names.of("D");
        let ne = st.names.of("E");
        let u = st.names.of("u");
        let bn_a = st.names.of("a");
        let bn_b = st.names.of("b");
        let prop = st.prop();
        let ty1 = st.pi(bn_a, crate::expr::BI::Default, prop, prop);
        let ty1_b = st.pi(bn_b, crate::expr::BI::Implicit, prop, prop);
        let b0 = st.bvar(0);
        let ty_diff = st.pi(bn_a, crate::expr::BI::Default, prop, b0);
        let p1_n = st.names.of("P1");
        let p2_n = st.names.of("P2");
        let p1 = st.cnst(p1_n, &[]);
        let p2 = st.cnst(p2_n, &[]);
        let mk_thm = |name, ty, prf: crate::expr::Expr| Const {
            name, lparams: vec![u], ty, kind: Kind::Thm { value: prf.into(), all: Block::Alone }, unsafe_: false,
        };
        let mk_ax = |name, ty| Const { name, lparams: vec![u], ty, kind: Kind::Axiom, unsafe_: false };

        let dir = crate::cli::TempDir::new("leap-alike-incr");
        let store = dir.path().join("artifacts");
        let mut hashes = Vec::new();
        let store_mod = |hashes: &mut Vec<crate::artifact::Hash>, mname: &str, cs: &[Const]| -> u32 {
            let refs: Vec<&Const> = cs.iter().collect();
            let bytes = crate::build::const_section::write(&st, &refs, &Env::new(vec![]));
            let header = crate::artifact::Header {
                module: mname.into(), origin: crate::artifact::Origin::Built, base: [0; 32], direct: vec![],
            };
            let hash = crate::kernel::recorded::store_for_test(&store, &header, &[], &[(crate::artifact::Section::Constants, &bytes)]).unwrap();
            let id = hashes.len() as u32;
            hashes.push(hash);
            id
        };

        // Base snapshot: A and B have two alike theorem slots (B in its own modules); C differs in type; D is theorem vs axiom.
        let m0 = store_mod(&mut hashes, "M0", &[mk_thm(na, ty1, p1), mk_thm(nc, ty1, p1), mk_thm(nd, ty1, p1)]);
        let m1 = store_mod(&mut hashes, "M1", &[mk_thm(na, ty1_b, p2), mk_thm(nc, ty_diff, p2), mk_ax(nd, ty1)]);
        let mb0 = store_mod(&mut hashes, "MB0", &[mk_thm(nb, ty1, p1)]);
        let mb1 = store_mod(&mut hashes, "MB1", &[mk_thm(nb, ty1_b, p2)]);
        let mut lazy_consts = vec![
            (na, m0, 0, 1), (nc, m0, 1, 1), (nd, m0, 2, 1),
            (na, m1, 0, 1), (nc, m1, 1, 1), (nd, m1, 2, 1),
            (nb, mb0, 0, 1), (nb, mb1, 0, 1),
        ];
        let mut repeated = vec![[0, 3], [1, 4], [2, 5], [6, 7]];
        let mut alike = rustc_hash::FxHashSet::default();
        super::update_alike_repeated(
            &mut alike,
            |m| crate::artifact::Artifact::open(&store, &hashes[m as usize]).unwrap(),
            &lazy_consts,
            &repeated,
            0,
        );
        assert!(alike.contains(&na) && alike.contains(&nb), "expected A and B alike: {alike:?}");
        assert!(!alike.contains(&nc) && !alike.contains(&nd), "C and D must not be alike: {alike:?}");

        // Incremental extension: A gets a conflicting third slot, E gets two alike slots, B is untouched.
        let m2 = store_mod(&mut hashes, "M2", &[mk_thm(na, ty_diff, p1), mk_thm(ne, ty1, p1)]);
        let m3 = store_mod(&mut hashes, "M3", &[mk_thm(ne, ty1_b, p2)]);
        let base_repeated_len = repeated.len();
        lazy_consts.extend([(na, m2, 0, 1), (ne, m2, 1, 1), (ne, m3, 0, 1)]);
        repeated.extend([[3, 8], [9, 10]]);
        let opened_mods = std::cell::RefCell::new(rustc_hash::FxHashSet::default());
        super::update_alike_repeated(
            &mut alike,
            |m| {
                opened_mods.borrow_mut().insert(m);
                crate::artifact::Artifact::open(&store, &hashes[m as usize]).unwrap()
            },
            &lazy_consts,
            &repeated,
            base_repeated_len,
        );
        assert!(!alike.contains(&na), "conflicting third slot must invalidate A: {alike:?}");
        assert!(alike.contains(&nb), "untouched alike name B must remain listed: {alike:?}");
        assert!(alike.contains(&ne), "new alike name E must be listed: {alike:?}");
        assert!(!alike.contains(&nc) && !alike.contains(&nd));
        assert!(!opened_mods.borrow().contains(&mb0) && !opened_mods.borrow().contains(&mb1), "untouched B's modules should not be reopened");
    }

    #[test]
    fn update_alike_repeated_handles_many_modules_without_holding_fds() {
        use crate::env::{Block, Const, Env, Kind, Store};
        let mut st = Store::empty();
        let name = st.names.of("ManyRep");
        let prop = st.prop();
        let dir = crate::cli::TempDir::new("leap-alike-many-fds");
        let store = dir.path().join("artifacts");
        // Exceeds the standard Linux 1024 soft RLIMIT_NOFILE when a single repeated theorem appears across modules.
        const MODS: usize = 1100;
        let mut hashes = Vec::with_capacity(MODS);
        let mut lazy_consts = Vec::with_capacity(MODS);
        let mut repeated = Vec::with_capacity(MODS - 1);
        for m in 0..MODS {
            let prf_n = st.names.of(&format!("Prf{m}"));
            let prf = st.cnst(prf_n, &[]);
            let c = Const {
                name, lparams: vec![], ty: prop, kind: Kind::Thm { value: prf.into(), all: Block::Alone }, unsafe_: false,
            };
            let bytes = crate::build::const_section::write(&st, &[&c], &Env::new(vec![]));
            let header = crate::artifact::Header {
                module: format!("Mod{m}"), origin: crate::artifact::Origin::Built, base: [0; 32], direct: vec![],
            };
            let hash = crate::kernel::recorded::store_for_test(&store, &header, &[], &[(crate::artifact::Section::Constants, &bytes)]).unwrap();
            hashes.push(hash);
            lazy_consts.push((name, m as u32, 0, 0));
            if m > 0 {
                repeated.push([(m - 1) as u32, m as u32]);
            }
        }
        let mut alike = rustc_hash::FxHashSet::default();
        super::update_alike_repeated(
            &mut alike,
            |m| crate::artifact::Artifact::open(&store, &hashes[m as usize]).unwrap(),
            &lazy_consts,
            &repeated,
            0,
        );
        assert!(alike.contains(&name));
    }
}
