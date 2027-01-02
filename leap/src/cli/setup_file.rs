//! `lake setup-file` / `leap setup-file` and `lean --setup`: stock-compatible single-file setup JSON
//! generation and verified setup-driven elaboration (`#1004`).
//!
//! - `setup-file` matches stock `Lake/CLI/Main.lean:1171-1184`, `Lake/CLI/Serve.lean:43-87`, and
//!   `Lake/Build/Module.lean:1689-1804` (exit code 2 when no lakefile exists, `lakefile` JSON before
//!   `LAKE_INVALID_CONFIG`, `--no-build` exit code 3, compact single-line JSON on stdout with all build logs
//!   on stderr, and `importArts` covering the full transitive workspace import closure including private
//!   imports). Each `importArts` entry names the verified `.oleap` artifact in `.lake/leap/set/artifacts/`
//!   that `lean --setup` loads.
//! - `lean --setup <setup.json>` matches stock `Lean/Setup.lean` and `Lean/Elab/Frontend.lean:295-307`
//!   (`setup.options` overrides CLI `-D`, `isModule = setup.isModule || header.is_module`,
//!   `imports = setup.imports.unwrap_or(header.imports)`). Every `importArts` path must resolve to a member
//!   of one verified [`DependencySet`] over the active toolchain with matching hash, complete import closure,
//!   and built over the others given ([`crate::artifact::Imports`]); loose files and entries spanning multiple sets are refused. The child runs
//!   with `--no-user-cache` over an ephemeral `write_part` view (symlinked artifact store containing only the
//!   active toolchain plus the verified `importArts`), so built target modules are still elaborated and no
//!   built modules, artifacts, or workspace set updates are written (loading a set only takes a reader lease
//!   and may update its cached set index).
#![forbid(unsafe_code)]

use super::{
    BuildCfg, CliOptions, LeanFile, LeanShimInvocation, LogStream, NO_TARGETS_SPEC,
    OutputMode, PlanError, ProjectWork, STDIN_DISPLAY_NAME, StdinSource, TempDir, Workspace,
    clean_lexical_path, fail, fail_usage, file_module, file_plan, format_resolver_output,
    init_lean_patch_for_dir, load_manifest, print_leap_help, resolve_lean_file, stdin_module_name,
    toolchain_set, use_toolchain_as_elan, ws_imports_up_to_date,
};
use crate::artifact::{Artifact, Hash};
use crate::build::deps::{DependencySet, SetManifest};
use crate::build::load_order::Load;
use crate::build::plan::{Import, Plan};
use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, VecDeque};
use std::io::BufRead;
use std::path::{Path, PathBuf};

/// Exit code when `setup-file` cannot find a Lake configuration file (`Lake.noConfigFileCode`).
pub(super) const NO_CONFIG_FILE_CODE: i32 = 2;
/// Exit code when `--no-build` finds stale or missing dependencies (`Lake.noBuildCode`).
pub(super) const NO_BUILD_CODE: i32 = 3;
/// Environment variable set by `lake serve` on config errors (`Lake.invalidConfigEnvVar`).
const INVALID_CONFIG_ENV_VAR: &str = "LAKE_INVALID_CONFIG";

fn default_true() -> bool {
    true
}

/// Stock `Lean.Import` JSON representation (`Lean/Setup.lean:24-31`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub(super) struct SetupImport {
    pub(super) module: String,
    #[serde(default, rename = "importAll")]
    pub(super) import_all: bool,
    #[serde(default = "default_true", rename = "isExported")]
    pub(super) is_exported: bool,
    #[serde(default, rename = "isMeta")]
    pub(super) is_meta: bool,
}

impl From<SetupImport> for Import {
    fn from(s: SetupImport) -> Self {
        Import {
            module: s.module,
            import_all: s.import_all,
            is_exported: s.is_exported,
            is_meta: s.is_meta,
        }
    }
}

/// Stock `Lean.ModuleHeader` JSON representation (`Lean/Setup.lean:58-63`).
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
pub(super) struct ModuleHeader {
    pub(super) imports: Vec<SetupImport>,
    #[serde(rename = "isModule")]
    pub(super) is_module: bool,
}

/// Stock `Lean.Plugin` JSON representation (`Lean/Setup.lean:145-169`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub(super) struct SetupPlugin {
    pub(super) path: PathBuf,
    #[serde(skip_serializing_if = "Option::is_none", rename = "initFn")]
    pub(super) init_fn: Option<String>,
}

impl<'de> Deserialize<'de> for SetupPlugin {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        #[derive(Deserialize)]
        #[serde(untagged)]
        enum RawPlugin {
            Path(PathBuf),
            Obj {
                path: PathBuf,
                #[serde(default, rename = "initFn")]
                init_fn: Option<String>,
            },
        }
        match RawPlugin::deserialize(deserializer)? {
            RawPlugin::Path(path) => Ok(SetupPlugin { path, init_fn: None }),
            RawPlugin::Obj { path, init_fn } => Ok(SetupPlugin { path, init_fn }),
        }
    }
}

/// Stock `Lean.ModuleSetup` JSON representation (`Lean/Setup.lean:180-213`), fields ordered alphabetically
/// to match Lean's `ToJson` output.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub(super) struct ModuleSetup {
    #[serde(default)]
    pub(super) dynlibs: Vec<PathBuf>,
    #[serde(default, rename = "importArts")]
    pub(super) import_arts: BTreeMap<String, Vec<Vec<PathBuf>>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(super) imports: Option<Vec<SetupImport>>,
    #[serde(default, rename = "isModule")]
    pub(super) is_module: bool,
    pub(super) name: String,
    #[serde(default)]
    pub(super) options: BTreeMap<String, serde_json::Value>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(super) package: Option<String>,
    #[serde(default)]
    pub(super) plugins: Vec<SetupPlugin>,
}

/// Canonical Lake config file in `ws_dir` (`lakefile.lean` before `lakefile.toml`, matching
/// `Lake.realConfigFile` in `Lake/Load/Package.lean:78-85`).
fn real_config_file(ws_dir: &Path) -> Option<PathBuf> {
    std::fs::canonicalize(ws_dir.join("lakefile.lean"))
        .ok()
        .or_else(|| std::fs::canonicalize(ws_dir.join("lakefile.toml")).ok())
}

/// Convert Leap's `settings`/`serverOptions` raw JSON array (`[{"name": ..., "value": ..., "frontend": ...}]`)
/// into stock `LeanOptions` JSON map (`{"k": v}`).
fn settings_raw_to_options_map(raw: Option<&serde_json::value::RawValue>) -> BTreeMap<String, serde_json::Value> {
    let mut out = BTreeMap::new();
    let Some(raw) = raw else { return out };
    let Ok(entries) = serde_json::from_str::<Vec<serde_json::Value>>(raw.get()) else {
        return out;
    };
    for entry in entries {
        if let (Some(name), Some(val)) = (
            entry.get("name").and_then(serde_json::Value::as_str),
            entry.get("value"),
        ) {
            out.insert(name.to_owned(), val.clone());
        }
    }
    out
}

/// Convert stock `LeanOptions` JSON map (`{"k": v}`) into Leap's `Module.settings` array with
/// `"frontend": null` so `elab::lean_meta::options::resolve_cli_defines` fills each option's frontend flag
/// from the active toolchain's `OptionDecls`.
fn options_map_to_settings_raw(
    options: &BTreeMap<String, serde_json::Value>,
) -> Result<Box<serde_json::value::RawValue>, String> {
    let mut arr = Vec::with_capacity(options.len());
    for (k, v) in options {
        let valid = v.is_string() || v.is_boolean() || v.as_u64().is_some();
        if !valid {
            return Err(format!("invalid LeanOptionValue type for option `{k}`"));
        }
        arr.push(serde_json::json!({
            "name": k,
            "value": v,
            "frontend": serde_json::Value::Null,
        }));
    }
    let json = serde_json::to_string(&arr).map_err(|e| e.to_string())?;
    serde_json::value::RawValue::from_string(json).map_err(|e| e.to_string())
}

/// `lake setup-file` / `leap setup-file` (`Lake/CLI/Main.lean:1171-1184`, `Lake/CLI/Serve.lean:43-87`).
pub(super) fn run_setup_file(args: &[String], opts: &mut CliOptions, i: &mut usize) -> i32 {
    let (mut positionals, extra) = match opts.parse_all(args, i) {
        Ok(parsed) => parsed,
        Err(e) => fail_usage(&e),
    };
    if opts.wants_help {
        print_leap_help();
        return 0;
    }
    positionals.extend(extra);
    if positionals.is_empty() {
        eprintln!("error: missing file path");
        return 1;
    }
    if positionals.len() > 2 {
        eprintln!("error: unexpected arguments: {}", positionals[2..].join(" "));
        return 1;
    }
    let file_arg = &positionals[0];
    // Parse header JSON before touching any workspace or config file (`Lake/CLI/Main.lean:1178-1183`).
    let header_override: Option<ModuleHeader> = if let Some(raw_header) = positionals.get(1) {
        let header_str = if raw_header == "-" {
            let mut line = String::new();
            if let Err(e) = std::io::stdin().lock().read_line(&mut line) {
                eprintln!("error: failed to read header from stdin: {e}");
                return 1;
            }
            line
        } else {
            raw_header.clone()
        };
        match serde_json::from_str::<ModuleHeader>(&header_str) {
            Ok(h) => Some(h),
            Err(e) => {
                eprintln!("error: failed to parse header JSON: {e}");
                return 1;
            }
        }
    } else {
        None
    };

    // Order of first checks (`Lake/CLI/Serve.lean:47-62`):
    // 1. No config file -> silent exit 2.
    // 2. Target file is the config file -> print lakefile setup JSON, exit 0 (even if LAKE_INVALID_CONFIG is set).
    // 3. LAKE_INVALID_CONFIG set -> print env var + failure line to stderr, exit 1.
    let (ws_dir, ws_explicit) = opts.workspace_dir();
    let Some(config_file) = real_config_file(&ws_dir) else {
        return NO_CONFIG_FILE_CODE;
    };
    let resolved_file = resolve_lean_file(file_arg, &ws_dir, ws_explicit);
    if let Ok(file_canon) = std::fs::canonicalize(&resolved_file)
        && file_canon == config_file
    {
        // Stock emits `libLake_shared.so` unconditionally; leap has no shared Lake library, so `plugins` is empty.
        let setup = ModuleSetup {
            dynlibs: Vec::new(),
            import_arts: BTreeMap::new(),
            imports: None,
            is_module: false,
            name: "lakefile".to_owned(),
            options: BTreeMap::new(),
            package: None,
            plugins: Vec::new(),
        };
        println!("{}", serde_json::to_string(&setup).expect("serialize lakefile setup"));
        return 0;
    }
    if let Ok(err_log) = std::env::var(INVALID_CONFIG_ENV_VAR) {
        eprint!("{err_log}");
        eprint!("Failed to configure the Lake workspace. Please restart the server after fixing the error above.\n");
        return 1;
    }

    let ws_lex = clean_lexical_path(&ws_dir);
    let ws_abs = match std::fs::canonicalize(&ws_dir) {
        Ok(p) => p,
        Err(e) => {
            eprintln!("error: {}: {e}", ws_dir.display());
            eprint!("Failed to load the Lake workspace.\n");
            return 1;
        }
    };
    if let Err(e) = init_lean_patch_for_dir(&ws_abs) {
        eprintln!("error: {e}");
        eprint!("Failed to load the Lake workspace.\n");
        return 1;
    }

    let cfg = BuildCfg {
        output: OutputMode::LakeThenRun,
        ..BuildCfg::new(LogStream::Other, opts)
    };
    let ws = Workspace::new(ws_abs.clone());
    ws.allow(ProjectWork::None);
    let mut announced_resolving = false;

    // Load workspace metadata (never building yet) so a broken lakefile reports "Failed to load the Lake workspace."
    let root_plan = match ws
        .try_cached_plan(&[], cfg)
        .filter(|plan| Workspace::check_git_checkouts(&plan.git_checkouts, cfg))
    {
        Some(plan) => plan,
        None => match ws.try_plan_inner(&[String::from(NO_TARGETS_SPEC)], cfg, &mut announced_resolving, false) {
            Ok(plan) => plan,
            Err(PlanError::Failed(output) | PlanError::Update(output)) => {
                let formatted = format_resolver_output(&output);
                let _ = std::io::Write::write_all(&mut std::io::stderr(), formatted.as_bytes());
                eprint!("Failed to load the Lake workspace.\n");
                return 1;
            }
            Err(PlanError::UnknownTarget) => {
                eprint!("Failed to load the Lake workspace.\n");
                return 1;
            }
        },
    };

    let file_lex = clean_lexical_path(&resolved_file);
    let file_in_ws = file_lex
        .strip_prefix(&ws_lex)
        .map(|rel| ws_abs.join(rel))
        .unwrap_or_else(|_| file_lex.clone());

    // Resolve the header from the explicit JSON override or by reading and parsing the file (`Serve.lean:72`,
    // `Module.lean:1794`): an unreadable file fails inside the build with "Failed to build module dependencies.".
    let (is_module, header_imports): (bool, Vec<Import>) = match header_override {
        Some(h) => (h.is_module, h.imports.into_iter().map(Import::from).collect()),
        None => {
            let source = match std::fs::read_to_string(&file_in_ws) {
                Ok(s) => s,
                Err(e) => {
                    eprintln!("error: {file_arg}: {e}");
                    eprint!("Failed to build module dependencies.\n");
                    return 1;
                }
            };
            match crate::build::plan::lake_imports(&source) {
                Ok(parsed) => parsed,
                Err((pos, msg)) => {
                    let (line, col) = crate::build::plan::line_col(&source, pos);
                    eprintln!("error: {file_arg}:{line}:{col}: {msg}");
                    eprint!("Failed to build module dependencies.\n");
                    return 1;
                }
            }
        }
    };

    // Identify whether `file_in_ws` belongs to a declared workspace library/exe (`Workspace.findModuleBySrc?`).
    let identified = root_plan.workspace.find_module_by_src(&file_in_ws, &ws.dir);
    let (module_name, package, options) = if let Some(ref matched) = identified {
        let mut mod_row = root_plan
            .modules
            .iter()
            .find(|m| m.name == matched.module && m.by_src_owner)
            .cloned();
        if mod_row.is_none() {
            // Non-default library or `--no-targets` plan: query the module's exact package and `serverOptions`.
            let query_spec = if file_in_ws.is_file() {
                file_in_ws.display().to_string()
            } else {
                matched.module.clone()
            };
            if let Ok(mplan) = ws.try_plan_inner(&[query_spec], cfg, &mut announced_resolving, false) {
                mod_row = mplan.modules.into_iter().find(|m| m.name == matched.module);
            }
        }
        match mod_row {
            Some(m) => {
                let opts_raw = m.server_options.as_deref().unwrap_or(&m.settings);
                (m.name, m.package, settings_raw_to_options_map(Some(opts_raw)))
            }
            None => (
                matched.module.clone(),
                None,
                settings_raw_to_options_map(root_plan.root_server_options.as_deref()),
            ),
        }
    } else {
        (
            "_unknown".to_owned(),
            None,
            settings_raw_to_options_map(root_plan.root_server_options.as_deref()),
        )
    };

    // Collect direct non-core workspace imports (including private imports, matching `inServer := true`).
    let base_manifest = load_manifest(&ws.base);
    let base_names: FxHashSet<&str> = base_manifest.names().collect();
    let mut direct_ws_imports: Vec<String> = Vec::new();
    let mut seen_direct: FxHashSet<&str> = Default::default();
    for imp in &header_imports {
        if !base_names.contains(imp.module.as_str()) && seen_direct.insert(imp.module.as_str()) {
            direct_ws_imports.push(imp.module.clone());
        }
    }

    if identified.is_some() && direct_ws_imports.iter().any(|m| m == &module_name) {
        eprintln!("error: {file_arg}: module '{module_name}' cannot import itself");
        eprint!("Failed to build module dependencies.\n");
        return 1;
    }

    let mut import_arts: BTreeMap<String, Vec<Vec<PathBuf>>> = BTreeMap::new();
    let mut dynlibs: Vec<PathBuf> = Vec::new();

    // What the file's library or executable loads for it, whatever it imports.
    let library = identified.as_ref().map(|m| m.library);
    let mut own_plan = Plan { modules: Vec::new(), natives: Vec::new(), ..root_plan.clone() };
    own_plan.set_file_imports(&module_name, library, &[], &ws.dir);
    own_plan.add_file_natives(&module_name, library);
    let loads = !own_plan.lists(&[]).of(&module_name).is_empty();

    if !direct_ws_imports.is_empty() || loads {
        let planned = if direct_ws_imports.is_empty() { Ok(own_plan) } else { ws.try_plan_inner(&direct_ws_imports, cfg, &mut announced_resolving, false) };
        let mut dep_plan = match planned {
            Ok(plan) => plan,
            Err(PlanError::UnknownTarget) => {
                for imp in &direct_ws_imports {
                    if ws
                        .try_plan_inner(std::slice::from_ref(imp), cfg, &mut announced_resolving, false)
                        .is_err()
                    {
                        eprintln!("error: {file_arg}: unknown module '{imp}'");
                    }
                }
                eprint!("Failed to build module dependencies.\n");
                return 1;
            }
            Err(PlanError::Failed(output) | PlanError::Update(output)) => {
                let formatted = format_resolver_output(&output);
                let _ = std::io::Write::write_all(&mut std::io::stderr(), formatted.as_bytes());
                eprint!("Failed to build module dependencies.\n");
                return 1;
            }
        };

        dep_plan.set_file_imports(&module_name, library, &direct_ws_imports, &ws.dir);
        dep_plan.add_file_natives(&module_name, library);

        // Full transitive workspace import closure (both public and private imports, matching `inServer := true`).
        let plan_by_name: FxHashMap<&str, &crate::build::plan::Module> =
            dep_plan.modules.iter().map(|m| (m.name.as_str(), m)).collect();
        let mut trans_ws_set: FxHashSet<String> = Default::default();
        let mut trans_ws_order: Vec<String> = Vec::new();
        let mut queue: VecDeque<String> = direct_ws_imports.iter().cloned().collect();
        while let Some(name) = queue.pop_front() {
            if !trans_ws_set.insert(name.clone()) {
                continue;
            }
            let Some(pm) = plan_by_name.get(name.as_str()) else {
                eprintln!("error: {file_arg}: unknown module '{name}'");
                eprint!("Failed to build module dependencies.\n");
                return 1;
            };
            trans_ws_order.push(name);
            for imp in &pm.imports {
                if !base_names.contains(imp.module.as_str()) {
                    queue.push_back(imp.module.clone());
                }
            }
        }

        // The jobs of the native parts say whether these are up to date, also where nothing is built.
        ws.allow(ProjectWork::Jobs);
        let natives = if opts.no_build {
            let (native_rows, verified_natives) = ws.available_natives(&dep_plan);
            let native_keys = dep_plan.native_fingerprints(&native_rows, &verified_natives);
            let imports_are_built = direct_ws_imports.is_empty()
                || ws_imports_up_to_date(&ws, &dep_plan, &trans_ws_set, &verified_natives, &native_keys, true, false);
            if !imports_are_built || dep_plan.lists(&native_rows).is_incomplete(&module_name) { return NO_BUILD_CODE; }
            native_rows
        } else {
            if !direct_ws_imports.is_empty() && ws.build_into_set(&mut dep_plan, &direct_ws_imports, cfg) {
                eprint!("Failed to build module dependencies.\n");
                return 1;
            }
            let (natives, _) = ws.available_natives(&dep_plan);
            if dep_plan.lists(&natives).is_incomplete(&module_name) { ws.natives(&dep_plan, cfg) } else { natives }
        };
        for file in dep_plan.lists(&natives).of(&module_name).iter().filter_map(Load::file) {
            if !dynlibs.contains(&file.path) { dynlibs.push(file.path.clone()); }
        }
        if !direct_ws_imports.is_empty() {
            let ws_set_dir = ws.set();
            if !DependencySet::is_complete(&ws_set_dir) {
                eprintln!("error: {}: workspace dependency set is incomplete", ws_set_dir.display());
                eprint!("Failed to build module dependencies.\n");
                return 1;
            }
            let ws_manifest = SetManifest::load(&ws_set_dir);
            let ws_hashes: FxHashMap<&str, Hash> = ws_manifest
                .modules
                .iter()
                .map(|(name, hash)| (name.as_str(), *hash))
                .collect();
            let ws_artifacts = std::fs::canonicalize(ws_set_dir.join("artifacts"))
                .unwrap_or_else(|_| ws_set_dir.join("artifacts"));

            for mod_name in &trans_ws_order {
                let Some(hash) = ws_hashes.get(mod_name.as_str()) else {
                    eprintln!("error: {file_arg}: missing built artifact for import '{mod_name}'");
                    eprint!("Failed to build module dependencies.\n");
                    return 1;
                };
                let art_path = crate::artifact::path(&ws_artifacts, hash);
                import_arts.insert(mod_name.clone(), vec![vec![art_path]]);
            }
        }
    }

    let setup = ModuleSetup {
        dynlibs,
        import_arts,
        imports: None,
        is_module,
        name: module_name,
        options,
        package,
        plugins: Vec::new(),
    };
    println!("{}", serde_json::to_string(&setup).expect("serialize module setup"));
    0
}

/// Verified artifact entry extracted from `setup.importArts` via a complete [`DependencySet`].
struct VerifiedImportArt {
    module: String,
    hash: Hash,
    stand_in: bool,
    direct: Vec<crate::artifact::DirectImport>,
    imports: crate::artifact::Imports,
}

/// Validate every `importArts` entry against one complete [`DependencySet`] over `base_set`, verify every
/// artifact's content/section hashes and import-closure chaining, and return the selected modules in the set's
/// order plus the verified source set (if any; its reader lease stays live until elaboration finishes).
fn verify_setup_import_arts(
    base_set: &DependencySet,
    import_arts: &BTreeMap<String, Vec<Vec<PathBuf>>>,
) -> Result<(Vec<(String, Hash)>, Option<DependencySet>), String> {
    let base_hashes: FxHashMap<&str, Hash> = base_set
        .modules
        .iter()
        .map(|m| (m.header.module.as_str(), m.hash))
        .collect();

    let mut source_set: Option<(PathBuf, DependencySet)> = None;
    let mut selected: FxHashMap<String, VerifiedImportArt> = Default::default();

    for (mod_name, arrays) in import_arts {
        let Some(raw_path) = arrays.first().and_then(|a| a.first()) else {
            return Err(format!("importArts entry for `{mod_name}` has no artifact path"));
        };
        let canon = std::fs::canonicalize(raw_path)
            .map_err(|e| format!("importArts `{mod_name}` ({}): {e}", raw_path.display()))?;
        if canon.extension().and_then(|e| e.to_str()) != Some("oleap") {
            return Err(format!(
                "importArts `{mod_name}` ({}): expected a verified leap `.oleap` artifact in a dependency set",
                raw_path.display()
            ));
        }
        let stem = canon
            .file_stem()
            .and_then(|s| s.to_str())
            .ok_or_else(|| format!("importArts `{mod_name}`: invalid artifact filename"))?;
        let hash = crate::artifact::of_hex(stem)
            .map_err(|e| format!("importArts `{mod_name}` ({}): invalid artifact hash: {e}", canon.display()))?;

        let artifacts_dir = canon
            .parent()
            .filter(|p| p.file_name().and_then(|n| n.to_str()) == Some("artifacts"))
            .ok_or_else(|| {
                format!(
                    "importArts `{mod_name}` ({}): refusing loose artifact outside a dependency set",
                    canon.display()
                )
            })?;
        let set_dir = artifacts_dir.parent().ok_or_else(|| {
            format!(
                "importArts `{mod_name}` ({}): refusing loose artifact outside a dependency set",
                canon.display()
            )
        })?;
        if !DependencySet::is_complete(set_dir) {
            return Err(format!(
                "importArts `{mod_name}` ({}): dependency set {} is incomplete or of another format",
                canon.display(),
                set_dir.display()
            ));
        }

        let set_dir_buf = set_dir.to_path_buf();
        if let Some(&base_hash) = base_hashes.get(mod_name.as_str()) {
            if base_hash != hash {
                return Err(format!(
                    "importArts `{mod_name}` conflicts with the active toolchain's `{mod_name}`"
                ));
            }
            let base_entry = base_set
                .modules
                .iter()
                .find(|m| m.header.module == *mod_name && m.hash == hash)
                .ok_or_else(|| format!("importArts `{mod_name}`: missing from active toolchain set"))?;
            let art = Artifact::remap(&base_entry.path, &base_entry.hash, &base_entry.header, &base_entry.directory)
                .map_err(|e| format!("importArts `{mod_name}`: {e}"))?;
            crate::build::partial::verify(&art)
                .map_err(|e| format!("importArts `{mod_name}` failed integrity verification: {e}"))?;
            continue;
        }

        let dep_set = match &mut source_set {
            Some((existing_dir, ds)) => {
                if *existing_dir != set_dir_buf {
                    return Err(format!(
                        "importArts `{mod_name}` ({}) belongs to a different dependency set than earlier entries ({}); all non-toolchain importArts must come from one verified set",
                        set_dir_buf.display(),
                        existing_dir.display()
                    ));
                }
                ds
            }
            None => {
                let ds = DependencySet::load(&set_dir_buf);
                let over_base = ds.modules.len() >= base_set.modules.len()
                    && ds
                        .modules
                        .iter()
                        .zip(&base_set.modules)
                        .all(|(a, b)| a.header.module == b.header.module && a.hash == b.hash);
                if !over_base {
                    return Err(format!(
                        "importArts `{mod_name}` ({}): dependency set is not built over the active toolchain",
                        set_dir_buf.display()
                    ));
                }
                source_set = Some((set_dir_buf.clone(), ds));
                &mut source_set.as_mut().unwrap().1
            }
        };

        let mod_entry = dep_set
            .modules
            .iter()
            .find(|m| m.header.module == *mod_name && m.hash == hash)
            .ok_or_else(|| {
                format!(
                    "importArts `{mod_name}` ({}): artifact is not listed for `{mod_name}` in verified set {}",
                    canon.display(),
                    set_dir_buf.display()
                )
            })?;

        let art = Artifact::remap(&mod_entry.path, &mod_entry.hash, &mod_entry.header, &mod_entry.directory)
            .map_err(|e| format!("importArts `{mod_name}`: {e}"))?;
        crate::build::partial::verify(&art)
            .map_err(|e| format!("importArts `{mod_name}` failed integrity verification: {e}"))?;
        let imports = art.imports().map_err(|e| format!("importArts `{mod_name}` does not say what it was built over: {e}"))?;
        let direct = mod_entry.header.direct.clone();
        let stand_in = mod_entry.header.origin == crate::artifact::Origin::StandIn;
        selected.insert(
            mod_name.clone(),
            VerifiedImportArt { module: mod_name.clone(), hash, stand_in, direct, imports },
        );
    }

    // Each was built over the others: over all of its import closure outside the toolchain, with these artifacts.
    let given: Vec<&VerifiedImportArt> = selected.values().collect();
    let nodes = given.iter()
        .map(|i| crate::build::import_closure::Node { module: &i.module, hash: i.hash, stand_in: i.stand_in, direct: &i.direct }).collect();
    let closures = crate::build::import_closure::Closures::of(nodes, 0..given.len(), |m| base_hashes.contains_key(m))
        .map_err(|e| format!("importArts closure is incomplete or has a cycle: {e}"))?;
    for (k, item) in given.iter().enumerate() {
        let is = closures.imports(k);
        if item.imports == is { continue; }
        let other = item.imports.direct().iter().find(|i| !is.direct().contains(i))
            .map_or_else(|| "one of the modules below it".to_owned(), |i| format!("`{}`", i.module));
        return Err(format!("importArts digest mismatch: `{}` was built over a different artifact for {other}", item.module));
    }

    // Preserve the verified source set's build order for `DependencySet::write_part`.
    let ordered: Vec<(String, Hash)> = match &source_set {
        Some((_, ds)) => ds
            .modules
            .iter()
            .filter_map(|m| selected.get(&m.header.module).map(|item| (item.module.clone(), item.hash)))
            .collect(),
        None => Vec::new(),
    };
    Ok((ordered, source_set.map(|(_, ds)| ds)))
}

/// Outcome of resolving `LEAN_PATH` fallback `.olean` modules for `lean --setup`.
#[derive(Debug)]
enum FallbackError {
    /// A module could not be found on `search_path` (formatted like stock Lean's `findOLean` / `readModuleDataPartsOfMod`).
    Missing(String),
    /// A cycle or unreadable `.olean` file.
    Other(String),
}

/// Resolve imports absent from `available` (`base_set ∪ setup.importArts`) by searching `search_path`
/// (`LEAN_PATH` followed by `<toolchain>/lib/lean`, matching `Lean/Environment.lean:2633-2645`) for
/// stock `.olean` files, recursively resolving their transitive `.olean` imports in topological order
/// so `leap build` converts and kernel-checks each fallback `.olean` before elaborating the target file.
fn resolve_lean_path_fallback_oleans(
    root_imports: &[Import],
    available: &FxHashSet<&str>,
    search_path: &[String],
) -> Result<Vec<crate::build::plan::Module>, FallbackError> {
    fn visit(
        name: &str,
        available: &FxHashSet<&str>,
        search_path: &[String],
        visiting: &mut FxHashSet<String>,
        visited: &mut FxHashSet<String>,
        out: &mut Vec<crate::build::plan::Module>,
    ) -> Result<(), FallbackError> {
        if available.contains(name) || visited.contains(name) {
            return Ok(());
        }
        if !visiting.insert(name.to_owned()) {
            return Err(FallbackError::Other(format!(
                "cyclic import involving `{name}` while resolving LEAN_PATH fallback"
            )));
        }
        let olean = crate::build::lsp_env::find_olean(name, search_path, &[])
            .filter(|p| p.is_file())
            .ok_or_else(|| FallbackError::Missing(name.to_owned()))?;
        let (is_module, imports) = crate::elab::lean_meta::stock_header_or_untraced(&olean)
            .map_err(|e| FallbackError::Other(format!("failed to read LEAN_PATH fallback `{}` ({}): {e}", name, olean.display())))?;
        for imp in &imports {
            visit(&imp.module, available, search_path, visiting, visited, out)?;
        }
        visiting.remove(name);
        visited.insert(name.to_owned());
        let mut m = file_module(name, &olean, is_module, imports);
        m.olean = Some(olean.clone());
        m.olean_as_is = Some(olean);
        m.untraced_olean = true;
        out.push(m);
        Ok(())
    }

    let mut visiting = FxHashSet::default();
    let mut visited = FxHashSet::default();
    let mut out = Vec::new();
    for imp in root_imports {
        visit(&imp.module, available, search_path, &mut visiting, &mut visited, &mut out)?;
    }
    Ok(out)
}

/// `bin/lean --setup <setup.json> [--load-dynlib ...] [--plugin ...] [--stdin] [--json] [-D ...] [file]`.
pub(super) fn run_lean_with_setup(args: &LeanShimInvocation, lake_env: &[(String, Option<String>)], stdin_src: Option<&StdinSource>, cwd: &Path) -> i32 {
    if let Err(e) = crate::elab::lean_meta::prepare_script_cache() {
        eprintln!("error: {e}");
        return 1;
    }
    if !args.plugins.is_empty() {
        eprintln!(
            "error: `--plugin` ({}) is not supported by leap (leap compiles precompiled Lean modules against its own runtime)",
            args.plugins[0].display()
        );
        return 1;
    }

    let path = args.setup.as_deref().expect("run_lean_with_setup requires --setup");
    let text = match std::fs::read_to_string(path) {
        Ok(t) => t,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            eprintln!("no such file or directory (error code: 2)\n  file: {}", path.display());
            return 1;
        }
        Err(e) => {
            eprintln!("failed to load header from {}: {e}", path.display());
            return 1;
        }
    };
    let setup: ModuleSetup = match serde_json::from_str(&text) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("failed to load header from {}: {e}", path.display());
            return 1;
        }
    };
    if !setup.plugins.is_empty() {
        eprintln!(
            "error: setup plugin `{}` is not supported by leap (leap compiles precompiled Lean modules against its own runtime)",
            setup.plugins[0].path.display()
        );
        return 1;
    }

    let settings_raw = match options_map_to_settings_raw(&setup.options) {
        Ok(raw) => raw,
        Err(e) => {
            eprintln!("error: {e}");
            return 1;
        }
    };

    // Option precedence (`Lean/Elab/Frontend.lean:306`): CLI `-D` first, overridden by `setup.options`.
    let (mut raw_max_errors, mut include_end_pos) = match super::parse_raw_lean_define_flags(&args.defines) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("{e}");
            return 1;
        }
    };
    if let Some(v) = setup.options.get("printMessageEndPos").and_then(serde_json::Value::as_bool) {
        include_end_pos = v;
    }
    if let Some(v) = setup.options.get("maxErrors") {
        if let Some(u) = v.as_u64() {
            raw_max_errors = usize::try_from(u).unwrap_or(usize::MAX);
        } else if let Some(s) = v.as_str()
            && let Some(n) = crate::elab::log::parse_max_errors(s)
        {
            raw_max_errors = n;
        }
    }

    let is_stdin = stdin_src.is_some();
    let (file_lex, lean_name, patch_dir) = if let Some(src) = stdin_src {
        let lex = clean_lexical_path(&src.path);
        let name = args.file.as_deref().unwrap_or(STDIN_DISPLAY_NAME).to_owned();
        (lex, name, cwd.to_path_buf())
    } else {
        let file = args.file.as_deref().expect("file path when not reading stdin");
        let resolved = resolve_lean_file(file, cwd, false);
        if !resolved.is_file() {
            fail(&format!("{file}: No such file or directory"));
        }
        let lex = clean_lexical_path(&resolved);
        let pdir = super::lean_start(cwd, lex.to_str());
        (lex, file.to_owned(), pdir)
    };
    if let Err(e) = init_lean_patch_for_dir(&patch_dir) {
        fail(&e);
    }

    let (header_is_module, header_imports) =
        match super::parse_raw_lean_file_header(&file_lex, &lean_name, raw_max_errors, include_end_pos, args.json) {
            Ok(p) => p,
            Err(code) => return code,
        };

    let is_module = setup.is_module || header_is_module;
    let given_imports = setup.imports.is_some();
    let imports: Vec<Import> = match setup.imports {
        Some(override_imps) => override_imps.into_iter().map(Import::from).collect(),
        None => header_imports,
    };

    let base_dir = toolchain_set();
    use_toolchain_as_elan(&base_dir);
    let base_set = DependencySet::load(&base_dir);

    let (ordered_extra, verified_source_set) = match verify_setup_import_arts(&base_set, &setup.import_arts) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("error: {e}");
            return 1;
        }
    };

    // Imports present in `base_set ∪ ordered_extra` are loaded from the verified setup set; any
    // remaining imports fall back to stock `.olean` files on `LEAN_PATH` (matching stock Lean's
    // `Lean/Environment.lean:2633-2645`), which `leap build` converts and checks through Leap's kernel.
    let available: FxHashSet<&str> = base_set
        .names()
        .chain(ordered_extra.iter().map(|(n, _)| n.as_str()))
        .collect();
    let fallback_modules = if imports.iter().any(|imp| !available.contains(imp.module.as_str())) {
        let search_path = super::olean_search_path(Some(lake_env), None);
        match resolve_lean_path_fallback_oleans(&imports, &available, &search_path) {
            Ok(mods) => mods,
            Err(FallbackError::Missing(missing)) => {
                let source = std::fs::read(&file_lex)
                    .map(|b| crate::lsp::file_map::crlf_to_lf(&crate::build::driver::decode_lossy_utf8(&b)))
                    .unwrap_or_default();
                let source = crate::parse::module::strip_hash_lang(&source).unwrap_or(&source);
                let (pos, message) = crate::build::lsp_env::unknown_imports(source, &search_path, None, vec![missing]);
                let (line, col) = crate::build::plan::line_col(source, pos);
                println!("{lean_name}:{line}:{col}: error: {message}");
                return 1;
            }
            Err(FallbackError::Other(e)) => {
                eprintln!("error: {e}");
                return 1;
            }
        }
    } else {
        Vec::new()
    };
    let all_available: FxHashSet<&str> = available
        .iter()
        .copied()
        .chain(fallback_modules.iter().map(|m| m.name.as_str()))
        .collect();

    let root_dir_abs = args.root_dir.as_deref().map(|r| {
        std::path::absolute(Path::new(r)).unwrap_or_else(|e| fail(&format!("{r}: {e}")))
    });
    let emit_c_abs = args.emit_c.as_deref().map(|p| {
        std::path::absolute(Path::new(p)).unwrap_or_else(|e| fail(&format!("{p}: {e}")))
    });
    let emit_ilean_abs = args.emit_ilean.as_deref().map(|p| {
        std::path::absolute(Path::new(p)).unwrap_or_else(|e| fail(&format!("{p}: {e}")))
    });

    let module_name = if setup.name.is_empty() {
        if is_stdin {
            stdin_module_name(args.file.as_deref(), root_dir_abs.as_deref(), |n| all_available.contains(n))
        } else {
            super::raw_lean_module_name(&file_lex, |n| all_available.contains(n))
        }
    } else {
        if all_available.contains(setup.name.as_str()) {
            eprintln!("error: setup module `{}` cannot also appear in its own imports", setup.name);
            return 1;
        }
        setup.name
    };

    let part_temp = TempDir::new("leap-setup-part");
    let effective_set_dir = match verified_source_set.as_ref() {
        Some(ds) if !ordered_extra.is_empty() => {
            let part = part_temp.path().join("set");
            if let Err(e) = ds.write_part(&part, &base_set, &ordered_extra) {
                eprintln!("error: failed to prepare verified setup dependency set: {e}");
                return 1;
            }
            part
        }
        _ => base_dir.clone(),
    };

    let mut module = file_module(&module_name, &file_lex, is_module, imports);
    module.package = setup.package;
    module.settings = settings_raw;
    module.cli_defines = args.defines.clone();
    module.raw_lean = false;
    (module.given_imports, module.given_module) = (given_imports, setup.is_module);
    module.skip_stock_olean = true;

    let mut plan: Plan = file_plan(module, false, false);
    if !fallback_modules.is_empty() {
        let target = plan.modules.pop().expect("target module");
        plan.modules = fallback_modules;
        plan.modules.push(target);
    }
    let mut all_dynlibs: Vec<PathBuf> = args.dynlibs.clone();
    for d in setup.dynlibs {
        if !all_dynlibs.contains(&d) {
            all_dynlibs.push(d);
        }
    }

    let opts = CliOptions::default();
    let mut cfg = BuildCfg::new(LogStream::Other, &opts);
    if let Some(j) = args.threads {
        cfg.jobs = Some((j as usize).max(1));
    }
    cfg.replay_deps = false;
    cfg.use_ansi = false;
    cfg.output = OutputMode::RawLean;
    let lean_file = Some(LeanFile {
        name: &lean_name,
        include_end_pos,
        json: args.json,
        file_name_override: is_stdin.then_some(lean_name.as_str()),
        emit_c: emit_c_abs.as_deref(),
        emit_ilean: emit_ilean_abs.as_deref(),
        root_dir: root_dir_abs.as_deref(),
        env: lake_env,
    });
    super::run_standalone_plan_build(
        &effective_set_dir,
        &plan,
        &file_lex,
        cwd,
        &module_name,
        lean_file,
        cfg,
        true,
        &all_dynlibs,
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parse_lean_shim_args_handles_setup_dynlib_plugin_and_defines() {
        let a: Vec<String> = [
            "-DautoImplicit=false",
            "--setup",
            "s.json",
            "--load-dynlib=libfoo.so",
            "-D",
            "pp.all=true",
            "Foo.lean",
        ]
        .iter()
        .map(|s| s.to_string())
        .collect();
        let Some(super::super::LeanShimAction::Check(parsed)) = super::super::parse_lean_shim_args(&a).unwrap() else {
            panic!("expected Check action");
        };
        assert_eq!(parsed.setup, Some(PathBuf::from("s.json")));
        assert_eq!(parsed.dynlibs, vec![PathBuf::from("libfoo.so")]);
        assert!(parsed.plugins.is_empty());
        assert_eq!(
            parsed.defines,
            vec![
                ("autoImplicit".to_owned(), "false".to_owned()),
                ("pp.all".to_owned(), "true".to_owned()),
            ]
        );
        assert_eq!(parsed.file.as_deref(), Some("Foo.lean"));

        let shim_bad: Vec<String> = ["-Dfoo", "Foo.lean"].into_iter().map(String::from).collect();
        assert_eq!(
            super::super::parse_lean_shim_args(&shim_bad).unwrap_err(),
            "invalid -D parameter, argument must contain '='"
        );
    }

    #[test]
    fn module_setup_json_round_trip_matches_stock_shape() {
        let raw = r#"{"dynlibs":[],"importArts":{"Pkg.A":[["/tmp/a.oleap"]]},"isModule":true,"name":"Pkg.B","options":{"autoImplicit":false,"maxHeartbeats":400000},"package":"pkg","plugins":[{"path":"/tmp/p.so"}]}"#;
        let parsed: ModuleSetup = serde_json::from_str(raw).unwrap();
        assert_eq!(parsed.name, "Pkg.B");
        assert_eq!(parsed.package.as_deref(), Some("pkg"));
        assert!(parsed.is_module);
        assert_eq!(parsed.plugins.len(), 1);
        assert_eq!(parsed.plugins[0].path, PathBuf::from("/tmp/p.so"));
        assert_eq!(serde_json::to_string(&parsed).unwrap(), raw);
    }

    #[test]
    fn module_header_defaults_match_stock_import() {
        let raw = r#"{"imports":[{"module":"Init"},{"module":"Pkg.A","importAll":true,"isExported":false}],"isModule":true}"#;
        let h: ModuleHeader = serde_json::from_str(raw).unwrap();
        assert!(h.is_module);
        assert_eq!(h.imports.len(), 2);
        assert!(!h.imports[0].import_all && h.imports[0].is_exported && !h.imports[0].is_meta);
        assert!(h.imports[1].import_all && !h.imports[1].is_exported && !h.imports[1].is_meta);
    }

    #[test]
    fn lean_path_fallback_reports_unknown_module_when_absent() {
        let imps = vec![Import {
            module: "Missing.Mod".into(),
            import_all: false,
            is_exported: true,
            is_meta: false,
        }];
        let avail: FxHashSet<&str> = ["Init"].into_iter().collect();
        let search_path = vec!["/nonexistent/lib/lean".to_owned()];
        let err = match resolve_lean_path_fallback_oleans(&imps, &avail, &search_path) {
            Err(FallbackError::Missing(m)) => m,
            Err(FallbackError::Other(e)) => panic!("expected Missing error, got Other({e})"),
            Ok(_) => panic!("expected Missing error, got Ok"),
        };
        assert_eq!(err, "Missing.Mod");
        let msg = crate::build::lsp_env::format_unknown_import(&err, &search_path, None);
        assert!(msg.contains("unknown module prefix 'Missing'"), "{msg}");
        assert!(msg.contains("/nonexistent/lib/lean"), "{msg}");
    }
}
