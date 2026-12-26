//! Check Lake's actual native inputs, including objects supplied by external targets.
#![forbid(unsafe_code)]
mod kit;

use super::{BuildCfg, Plan, Workspace, fail, load_manifest, lock_file, log_warn, transitive_module_closure};
use crate::artifact::{Hash, hex};
use crate::build::{
    executable::{Slot, Slots},
    plan::Exe,
    user_cache::UserCache,
};
use rustc_hash::FxHashMap;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;

const LOADERS: &[&str] = &[
    "lean_compacted_region_free",
    "lean_compacted_region_save",
    "lean_compacted_region_read",
    "lean_load_dynlib",
    "lean_load_plugin",
    "lean_dynlib_load",
    "lean_dynlib_get",
    "lean_dynlib_symbol_run_as_init",
];

#[derive(serde::Deserialize)]
struct Inputs {
    objects: Vec<PathBuf>,
    libraries: Vec<PathBuf>,
    args: Vec<String>,
    kit: PathBuf,
}

#[derive(Default)]
struct Differences {
    symbols: BTreeMap<String, String>,
    initializers: FxHashMap<String, String>,
}

fn mismatches(kit: &Path) -> Result<Differences, String> {
    let path = kit.join("abi.tsv");
    let records = std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut bad = Differences::default();
    for row in records.lines() {
        let mut fields = row.split('\t');
        let (Some(owner), Some(symbol), Some(reason), None) =
            (fields.next(), fields.next(), fields.next(), fields.next())
        else {
            return Err(format!("invalid native ABI record in {}", path.display()));
        };
        if reason == "module-init" {
            bad.initializers.insert(
                owner.to_owned(),
                format!("{owner} has different initializers from stock Lean"),
            );
        }
        bad.symbols.insert(
            symbol.to_owned(),
            format!("{owner}: {symbol} differs from stock Lean ({reason})"),
        );
    }
    Ok(bad)
}

fn check_symbols(output: &str, bad: &BTreeMap<String, String>) -> Option<String> {
    for line in output.lines() {
        let name = line.split_once('@').map_or(line, |(name, _)| name);
        if LOADERS.contains(&name) {
            return Some(format!("external code requires Lean's runtime loader ({name})"));
        }
        if let Some(reason) = bad
            .get(name)
            .or_else(|| name.strip_prefix("_init_").and_then(|s| bad.get(s)))
        {
            return Some(reason.clone());
        }
    }
    None
}

fn inspect(mut inputs: Inputs) -> Result<Option<String>, String> {
    let bad = mismatches(&inputs.kit)?;
    inputs.objects.extend(inputs.libraries);
    for arg in &inputs.args {
        // Lake supplies the resolved paths of declared libraries. A raw
        // linker search, script or response file can add arbitrary objects
        // whose undefined symbols are invisible to this check.
        let opaque = |s: &str| {
            s.starts_with('@')
                || s.starts_with("-T")
                || s.starts_with("-l")
                || s.starts_with("--library")
                || s.starts_with("--script")
        };
        if opaque(arg)
            || arg == "-Xlinker"
            || arg
                .strip_prefix("-Wl,")
                .is_some_and(|options| options.split(',').any(|s| opaque(s) || Path::new(s).is_file()))
        {
            return Ok(Some(format!("cannot inspect linker inputs from {arg}")));
        }
        if !arg.starts_with('-') && Path::new(arg).is_file() {
            inputs.objects.push(arg.into());
        }
    }
    let root = super::exe_root().ok_or("no distribution root")?;
    let lib = root.join(format!(
        "sysroot/lib/rustlib/{}-unknown-linux-gnu/lib",
        std::env::consts::ARCH
    ));
    // llvm-nm takes response files and options anywhere in its argument
    // list. Absolute paths are unambiguous. For shared objects inspect the
    // dynamic table, which survives stripping.
    let mut objects = Vec::new();
    let mut shared = Vec::new();
    for file in inputs.objects {
        use std::io::Read;
        let path = std::path::absolute(&file).map_err(|e| e.to_string())?;
        let mut header = [0; 18];
        if let Err(e) = std::fs::File::open(&path).and_then(|mut f| f.read_exact(&mut header)) {
            return Ok(Some(format!("cannot inspect {}: {e}", path.display())));
        }
        if header.starts_with(b"\x7fELF") && header[16..] == [3, 0] {
            shared.push(path);
        } else {
            objects.push(path);
        }
    }
    for (files, dynamic) in objects
        .chunks(256)
        .map(|xs| (xs, false))
        .chain(shared.chunks(256).map(|xs| (xs, true)))
    {
        let mut cmd = Command::new(inputs.kit.join("bin/llvm-nm"));
        cmd.env("LD_LIBRARY_PATH", &lib);
        if dynamic {
            cmd.arg("--dynamic");
        }
        let out = cmd
            .args(["--undefined-only", "--just-symbol-name"])
            .args(files)
            .output()
            .map_err(|e| format!("reading undefined symbols: {e}"))?;
        if !out.status.success() || !out.stderr.is_empty() {
            return Ok(Some(format!(
                "cannot inspect link inputs: {}",
                String::from_utf8_lossy(&out.stderr).trim()
            )));
        }
        let Ok(text) = std::str::from_utf8(&out.stdout) else {
            return Ok(Some("cannot read native symbol names".into()));
        };
        if let Some(reason) = check_symbols(text, &bad.symbols) {
            return Ok(Some(reason));
        }
    }
    Ok(None)
}

/// Called by Lake after fetching all the jobs, before invoking the linker.
pub(crate) fn check_inputs(path: &Path) {
    let data = std::fs::read(path).unwrap_or_else(|e| super::fail(&format!("{}: {e}", path.display())));
    let inputs = serde_json::from_slice(&data).unwrap_or_else(|e| super::fail(&format!("{}: {e}", path.display())));
    match inspect(inputs) {
        Ok(Some(reason)) => println!("{reason}"),
        Ok(None) => {}
        Err(reason) => super::fail(&reason),
    }
}

// Both lists are in import order. A module initializer calls the initializers
// of its direct imports, even when no declaration in the import is referenced.
fn propagate(ws: &Workspace, plan: &Plan, reasons: &mut FxHashMap<String, String>) {
    for m in &super::load_set(&ws.base).modules {
        if let Some(reason) = m.header.direct.iter().find_map(|i| reasons.get(&i.module).cloned()) {
            reasons.entry(m.header.module.clone()).or_insert(reason);
        }
    }
    for m in &plan.modules {
        if let Some(reason) = m.imports.iter().find_map(|i| reasons.get(&i.module).cloned()) {
            reasons.entry(m.name.clone()).or_insert(reason);
        }
    }
}

// Setup options override exact -D keys. Keep weak keys distinct until Lean
// reparses them, and decline native compilation if either requests postponement.
fn postponed(row: &str) -> bool {
    if !row.contains("postponeCompile") {
        return false;
    }
    let opts: serde_json::Value = serde_json::from_str(row).expect("module settings");
    ["compiler.postponeCompile", "weak.compiler.postponeCompile"]
        .iter()
        .any(|&key| {
            let setup = opts["settings"]
                .as_array()
                .into_iter()
                .flatten()
                .find(|e| e["name"] == key)
                .map(|e| &e["value"]);
            let value = setup.or_else(|| {
                opts["cliDefines"]
                    .as_array()?
                    .iter()
                    .rev()
                    .find(|d| d[0] == key)
                    .map(|d| &d[1])
            });
            value.is_some_and(|v| v == true || v == "true")
        })
}

pub(super) struct Programs {
    _lock: std::fs::File,
    kit: Option<PathBuf>,
    pub slots: Slots,
    symbols: BTreeMap<String, String>,
    // The CLI releases the plan's modules while its build worker runs.
    closures: FxHashMap<String, Vec<String>>,
    sources: FxHashMap<String, (PathBuf, blake3::Hash)>,
    refused: FxHashMap<String, String>,
}

pub(super) fn program_dir(ws: &Workspace, file: &Path) -> PathBuf {
    let id = hex(blake3::hash(file.as_os_str().as_encoded_bytes()).as_bytes());
    // Identical C can still link to a different runtime after a patch change.
    ws.state
        .join("executables")
        .join(lean_rt::patches::active().version)
        .join(id)
}

impl Programs {
    pub fn prepare(
        ws: &Workspace,
        plan: &Plan,
        roots: &[String],
        native_keys: &std::collections::HashMap<String, String>,
        cfg: BuildCfg,
        check: bool,
    ) -> Self {
        let dir = ws.state.join("executables");
        let lock =
            lock_file(&dir.join("lock"), true).unwrap_or_else(|e| fail(&format!("locking {}: {e}", dir.display())));
        let mut this = Self {
            _lock: lock,
            slots: Slots::default(),
            symbols: BTreeMap::new(),
            closures: FxHashMap::default(),
            sources: FxHashMap::default(),
            refused: FxHashMap::default(),
            kit: None,
        };
        let mut reasons = FxHashMap::default();
        for name in ["Lean.CompactedRegion", "Lean.LoadDynlib"] {
            reasons.insert(
                name.to_owned(),
                format!("imports {name}, which may load modules at run time"),
            );
        }
        let candidates = transitive_module_closure(plan, roots);
        let settings = plan.settings_for(&candidates);
        for m in &plan.modules {
            if m.module && settings.get(&m.name).is_some_and(|row| postponed(row.get())) {
                reasons.insert(m.name.clone(), format!("{} requests compiler.postponeCompile", m.name));
            }
        }
        propagate(ws, plan, &mut reasons);
        let mut eligible = Vec::new();
        for root in roots {
            if let Some(reason) = reasons.get(root) {
                this.refused.insert(root.clone(), reason.clone());
            } else {
                eligible.push(root.clone());
            }
        }
        if eligible.is_empty() {
            return this;
        }
        let base = load_manifest(&ws.base).key();
        let kit = match kit::obtain(&base, cfg.no_cache || check) {
            Ok(kit) => kit,
            Err(reason) => {
                for root in eligible {
                    this.refused.insert(root, reason.clone());
                }
                return this;
            }
        };
        let Differences {
            symbols,
            mut initializers,
        } = mismatches(&kit).unwrap_or_else(|e| fail(&e));
        this.symbols = symbols;
        if !initializers.is_empty() {
            propagate(ws, plan, &mut initializers);
        }
        let mut selected = rustc_hash::FxHashSet::default();
        for root in eligible {
            if let Some(reason) = initializers.get(&root) {
                this.refused.insert(root, reason.clone());
                continue;
            }
            let needed = transitive_module_closure(plan, std::slice::from_ref(&root));
            if needed.is_empty() {
                this.refused.insert(root, "no current native build plan".into());
                continue;
            }
            selected.extend(needed.iter().copied());
            let mut names: Vec<_> = needed.into_iter().map(str::to_owned).collect();
            names.sort_unstable();
            this.closures.insert(root, names);
        }
        for m in plan.modules.iter().filter(|m| selected.contains(m.name.as_str())) {
            let path = ws.dir.join(&m.file);
            let source = std::fs::read(&path).unwrap_or_else(|e| fail(&format!("{}: {e}", path.display())));
            this.sources.insert(m.name.clone(), (path, blake3::hash(&source)));
            let key = UserCache::module_key_with_natives(
                &base,
                &m.name,
                &source,
                settings.get(&m.name).map_or("", |v| v.get()),
                native_keys.get(&m.name).map(String::as_str),
            );
            let imports: Vec<_> = m
                .imports
                .iter()
                .filter_map(|i| this.slots.get(&i.module).map(|s| s.inputs))
                .collect();
            let inputs = UserCache::key(&key, &imports);
            this.slots
                .insert(m.name.clone(), Slot::new(&dir.join("sources"), &m.name, inputs));
        }
        this.kit = Some(kit);
        this
    }

    fn program(&self, ws: &Workspace, exe: &Exe, cfg: BuildCfg, check: bool) -> Result<PathBuf, String> {
        if let Some(reason) = self.refused.get(&exe.root) {
            return Err(reason.clone());
        }
        let kit = self.kit.as_ref().ok_or("no native kit")?;
        let needed = &self.closures[&exe.root];
        let manifest = crate::build::deps::SetManifest::load(&ws.set());
        let installed: FxHashMap<_, _> = manifest.modules.iter().map(|(n, h)| (n.as_str(), h)).collect();
        let mut files = Vec::new();
        for name in needed {
            let slot = self.slots.get(name).ok_or_else(|| format!("{name}: no C input"))?;
            let Some(record) = slot.read() else {
                return Err(format!("{name}: no current C output"));
            };
            if installed.get(name.as_str()).copied() != Some(&record.artifact) {
                return Err(format!("{name}: the checked artifact changed"));
            }
            let Some(refs) = record.references else {
                return Err(format!("{name} has declarations deferred by compiler.postponeCompile"));
            };
            for symbol in refs {
                if let Some(reason) = self.symbols.get(&symbol) {
                    return Err(format!("{name} references {reason}"));
                }
            }
            files.push((name, slot.path()));
        }
        drop(manifest);
        let file = ws.exe_path(exe);
        let dir = program_dir(ws, &file);
        let program = dir.join("program");
        if check && (!program.is_file() || !file.is_file()) {
            return Err("no native build".into());
        }
        let input = dir.join("request.json");
        let output = dir.join("result.json");
        let me = std::env::current_exe().expect("this executable");
        let jobs = cfg
            .jobs
            .unwrap_or_else(|| std::thread::available_parallelism().map_or(1, usize::from))
            .max(1);
        let request = serde_json::json!({"root":exe.root,"file":file,"dir":dir,"sources":files,
            "jobs":jobs,"checkOnly":check,"checker":me});
        super::write_output(&input, request.to_string());
        let _ = std::fs::remove_file(&output);
        let resolver = super::resolver(&ws.base);
        let args = [
            "executable".to_owned(),
            input.display().to_string(),
            output.display().to_string(),
            ws.prefix.display().to_string(),
            kit.display().to_string(),
        ];
        let env = super::resolver_given(&resolver, &ws.base);
        let (status, _, log) = super::run_resolver(&resolver, &args, &me, &ws.dir, &env);
        if status != 0 {
            if check {
                return Err("native inputs need rebuilding".into());
            }
            fail(&format!(
                "building {}: {}",
                file.display(),
                String::from_utf8_lossy(&log)
            ));
        }
        let result: serde_json::Value = serde_json::from_slice(
            &std::fs::read(&output).unwrap_or_else(|e| fail(&format!("{}: {e}", output.display()))),
        )
        .unwrap_or_else(|e| fail(&e.to_string()));
        if let Some(reason) = result["reason"].as_str() {
            return Err(reason.to_owned());
        }
        if result["program"].as_str().map(Path::new) != Some(program.as_path()) {
            fail("unexpected Lake executable path");
        }
        // The build driver releases its plan while the lanes run. An edit
        // during elaboration or linking must not publish the old program
        // under the new source, or bind new code to an old cache key.
        for name in needed {
            let (path, hash) = &self.sources[name];
            if !std::fs::read(path).is_ok_and(|bytes| blake3::hash(&bytes) == *hash) {
                fail(&format!(
                    "{} changed during the build. Run leap build again",
                    path.display()
                ));
            }
        }
        Ok(program)
    }

    pub fn publish(&self, ws: &Workspace, exe: &Exe, cfg: BuildCfg, check: bool) -> bool {
        let file = ws.exe_path(exe);
        match self.program(ws, exe, cfg, check) {
            Ok(program) => {
                if !identical(&program, &file) {
                    if check {
                        ws.launcher(exe);
                        return false;
                    }
                    std::fs::create_dir_all(file.parent().expect("executable parent"))
                        .unwrap_or_else(|e| fail(&e.to_string()));
                    super::publish_file(&file, |tmp| {
                        let mut input = std::fs::File::open(&program)?;
                        let mut output = std::fs::File::create_new(tmp)?;
                        std::io::copy(&mut input, &mut output)?;
                        output.set_permissions(input.metadata()?.permissions())?;
                        output.sync_all()
                    })
                    .unwrap_or_else(|e| fail(&format!("{}: {e}", file.display())));
                }
                true
            }
            Err(reason) => {
                if !check {
                    log_warn(
                        cfg,
                        &format!("warning: {}: using the launcher because {reason}", exe.root),
                    );
                }
                ws.launcher(exe);
                false
            }
        }
    }
}

fn identical(a: &Path, b: &Path) -> bool {
    use std::os::unix::fs::PermissionsExt;
    let Ok(meta) = b.symlink_metadata() else {
        return false;
    };
    if !meta.is_file() || meta.permissions().mode() & 0o111 == 0 {
        return false;
    }
    let digest = |file: &Path| -> std::io::Result<Hash> {
        let mut hasher = blake3::Hasher::new();
        std::io::copy(&mut std::fs::File::open(file)?, &mut hasher)?;
        Ok(hasher.finalize().into())
    };
    matches!((digest(a),digest(b)), (Ok(x),Ok(y)) if x == y)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn postpone_before_requesting_c() {
        assert!(postponed(
            r#"{"settings":[{"name":"compiler.postponeCompile","value":true}]}"#
        ));
        assert!(postponed(
            r#"{"settings":[],"cliDefines":[["compiler.postponeCompile","true"]]}"#
        ));
        assert!(!postponed(
            r#"{"settings":[{"name":"compiler.postponeCompile","value":false}],"cliDefines":[["compiler.postponeCompile","true"]]}"#
        ));
    }

    #[test]
    fn undefined_symbols_in_archives_and_initializers() {
        let bad = BTreeMap::from([("l_Lib_f".into(), "signature".into())]);
        assert_eq!(
            check_symbols("lib.a(member.o):\n_init_l_Lib_f\n", &bad).as_deref(),
            Some("signature")
        );
        for name in ["lean_load_dynlib", "lean_load_plugin"] {
            assert!(check_symbols(name, &bad).unwrap().contains(name));
        }
        for name in LOADERS {
            assert!(check_symbols(&format!("{name}@LEAN"), &bad).unwrap().contains(name));
        }
        assert_eq!(check_symbols("l_Lib_f2\nlean_dynlib_get_other\n", &bad), None);
    }
}
