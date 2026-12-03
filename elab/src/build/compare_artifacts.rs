//! Compare a workspace build's published artifacts against an external stock export.
use super::deps::{self, DependencySet};
use super::driver::{deps_snapshot, imported_renames, visible_renames};
use super::equiv::{self, ModuleOutput};
use super::module_data::ModuleData;
use crate::artifact::{self, Hash, Origin, Section};
use crate::env::Store;
use crate::modules::Modules;
use rustc_hash::{FxHashMap, FxHashSet};
use serde_json::{Value, json};
use std::fs;
use std::io::{BufWriter, Write};
use std::path::Path;

/// Compare each built module in `status` to stock, using the exact artifacts in `set` for both its output and imports:
/// its declarations, records and parser entries, and the elaboration data its importers read, which `meta-export`
/// writes from its artifact ([`importer_records`]), against stock's records. A module converted from stock's `.olean`
/// (its row's `olean`) is compared as a built one; the set holds no other stand-in.
pub(crate) fn compare(set_dir: &Path, status: &Path, export: &Path, records: &Path, parser: &Path, out: &Path) {
    let (targets, converted) = built_artifacts(status);
    let set = DependencySet::load(set_dir);
    for m in &set.modules {
        let name = m.header.module.as_str();
        assert!(m.header.origin == Origin::Built || converted.contains(name), "{name}: the workspace set has a stock stand-in of it");
    }
    let mut seen = FxHashSet::default();
    let indices: Vec<_> = set.names().enumerate().filter_map(|(k, name)| {
        assert!(seen.insert(name), "{name}: duplicate module in workspace set");
        let hash = targets.get(name)?;
        assert_eq!(&set.modules[k].hash, hash, "{name}: the set and build status disagree about the artifact");
        Some(k)
    }).collect();
    assert_eq!(targets.len(), indices.len(), "the set lacks artifacts named in the build status");

    let names = read(&export.join("modules.txt"));
    assert_eq!(read(&records.join("modules.txt")), names, "stock's declarations and records have different module orders");
    let stock_index: FxHashMap<_, _> = names.lines().enumerate().map(|(k, name)| (name, k)).collect();
    let stock_visibility = read(&export.join("visibility.jsonl"));
    let stock_visibility: Vec<_> = stock_visibility.lines().collect();
    assert_eq!(stock_visibility.len(), stock_index.len(), "stock visibility covers a different module list");

    fs::create_dir_all(out).expect("create comparison directory");
    let importer = importer_records(set_dir, &set, &indices, &out.join("importer-meta"));
    let snap = out.join("snap");
    let _lease = deps_snapshot(&set, &snap, &set.dir);
    let mut meta = crate::load(snap.to_str().expect("snapshot path"));
    let modules = Modules::load_cached(&snap, &mut meta.st.names, &meta.env);
    meta.info.cache_views(&snap);
    meta.info.plan_views(&modules, indices.iter().map(|&k| k as u32));
    meta.modules = Some(modules);
    let parse = crate::parse::state::Export::load(parser.to_str().expect("parser export path"), &mut meta.st.names);
    // Base modules supply their recorded pairs. Each workspace module supplies pairs from this comparison.
    let base_pairs: FxHashMap<_, _> = deps::renames(&set.module_data(), &mut meta.st.names).into_iter().enumerate()
        .filter(|(k, pairs)| !pairs.is_empty() && !targets.contains_key(set.modules[*k].header.module.as_str()))
        .map(|(k, pairs)| (k as u32, pairs)).collect();
    let base = visible_renames(&base_pairs, |_| true);
    let mut renamed = FxHashMap::default();
    let mut rows = BufWriter::new(fs::File::create(out.join("status.jsonl")).expect("create comparison status"));
    for k in indices {
        let module = &set.modules[k];
        let name = module.header.module.as_str();
        let stock = *stock_index.get(name).unwrap_or_else(|| panic!("{name}: missing from stock declarations"));
        let stock_bin = fs::read(export.join(format!("{stock}.bin"))).unwrap_or_else(|e| panic!("{name}: stock declarations: {e}"));
        let stock_records = read(&records.join(format!("{stock}.jsonl")));
        let stock_visibility: Value = serde_json::from_str(stock_visibility[stock]).expect("stock visibility");
        let stock_parser = equiv::parser_entries(&meta.st.names,
            parse.modules.get(name).unwrap_or_else(|| panic!("{name}: missing from stock parser export")));

        meta.reset();
        meta.begin_heartbeats();
        let native_name = meta.modules.as_ref().expect("artifact modules").name(k as u32);
        meta.enter_module(native_name);
        let visible = meta.modules.as_ref().expect("artifact modules").visible(k as u32);
        let known: Vec<_> = imported_renames(&base, &renamed, |owner| visible.contains(owner)).into_iter().collect();
        let artifact = module.open();
        let section = |kind| artifact.section(kind).unwrap_or_else(|e| panic!("{name}: {e}"));
        let constants = section(Section::Constants);
        let data: ModuleData = crate::json::from_slice_deep(section(Section::Module)).expect("artifact module data");
        let raw_records = section(Section::Records);
        let decoded_records;
        let records: &str = if crate::record_bin::is_binary(raw_records) {
            let mut tmp_names = crate::name::Names::new();
            let recs = crate::record_bin::decode(&mut tmp_names, raw_records).expect("artifact binary records");
            decoded_records = recs.iter().map(|r| format!("{}\n", r.to_json(&tmp_names))).collect::<String>();
            &decoded_records
        } else {
            std::str::from_utf8(raw_records).expect("UTF-8 artifact records")
        };
        let (store, consts) = crate::ingest::read_module(std::mem::replace(&mut meta.st, Store::empty()), constants);
        meta.st = store;
        let consts: Vec<_> = consts.iter().collect();
        let (names, report, difference) = equiv::module(&mut meta, &consts,
            ModuleOutput { constants: &stock_bin, records: &stock_records, visibility: &stock_visibility, parser: &stock_parser },
            ModuleOutput { constants, records, visibility: &data.visibility, parser: &data.parser }, &known);
        if !report.matched_renames.is_empty() {
            let mut intern = |n| crate::info::name(&mut meta.st.names, &crate::record::name_json(&names, n));
            renamed.insert(k as u32, report.matched_renames.iter().map(|&(a, b)| (intern(a), intern(b))).collect());
        }
        let mut entries = equiv::Report { renamed: report.renamed.clone(), one_sided: report.one_sided.clone(),
            aux_namespaces: report.aux_namespaces.clone(), ..Default::default() };
        equiv::records(&names, &stock_records, importer.get(name).map_or("", String::as_str), &mut entries);
        let by_kind = |records: &[String]| {
            let mut counts: std::collections::BTreeMap<&str, usize> = Default::default();
            for r in records { *counts.entry(entries.record_kinds.get(r).map_or("", String::as_str)).or_default() += 1; }
            counts
        };
        // Compatible: the module's own output and the data its importers read are stock's.
        let difference = difference.or_else(|| entries.first_difference(&names));
        let row = json!({"module": name, "artifact": artifact::hex(&module.hash),
            "compatible": difference.is_none(), "firstDifference": difference,
            "entryDifferences": {"missing": by_kind(&entries.missing_records), "extra": by_kind(&entries.extra_records)}});
        writeln!(rows, "{row}").expect("write comparison status");
    }
    rows.flush().expect("flush comparison status");
}

/// The elaboration data the importers of each of the modules `indices` of `set` read, by module: `meta-export`'s records
/// of the modules from their artifacts in the set at `set_dir` (stock's metadata format, as `TermElab.lean meta` writes
/// stock's), written under `dir`. An executable's root (a module compiling `main`) is exported alone: every one defines
/// `main`, so no two can be imported together; the other modules are exported together.
fn importer_records(set_dir: &Path, set: &DependencySet, indices: &[usize], dir: &Path) -> FxHashMap<String, String> {
    #[derive(serde::Deserialize)]
    struct Compiled {
        #[serde(default)]
        ir_decls: Option<Vec<String>>,
    }
    let _ = fs::remove_dir_all(dir);
    let (mut joint, mut groups) = (Vec::new(), Vec::new());
    for &k in indices {
        let module = &set.modules[k];
        let name = module.header.module.as_str();
        let a = module.open();
        let data: Compiled = serde_json::from_slice(a.section(Section::Module).unwrap_or_else(|e| panic!("{name}: {e}")))
            .expect("artifact module data");
        if data.ir_decls.is_some_and(|decls| decls.iter().any(|d| d == "main")) {
            groups.push(vec![name]);
        } else {
            joint.push(name);
        }
    }
    groups.push(joint);
    let mut records = FxHashMap::default();
    for (g, modules) in groups.iter().enumerate().filter(|(_, m)| !m.is_empty()) {
        let dir = dir.join(g.to_string());
        let status = std::process::Command::new(std::env::current_exe().expect("this executable"))
            .arg("meta-export").arg(set_dir).arg(&dir).args(modules).arg("--").args(modules)
            // Its builds' caches are the user's, apart from the comparison's own (`LEAP_BUILD_CACHE`), whose dependency
            // snapshot of the set is the comparison's.
            .env_remove("LEAP_BUILD_CACHE")
            .stdin(std::process::Stdio::null()).status().expect("run meta-export");
        assert!(status.success(), "meta-export of the compared modules {modules:?} ended with {status}");
        records.extend(read(&dir.join("modules.txt")).lines().enumerate().filter_map(|(i, name)| {
            let file = dir.join(format!("{i}.jsonl"));
            file.is_file().then(|| (name.to_owned(), read(&file)))
        }));
    }
    records
}

fn read(path: &Path) -> String {
    fs::read_to_string(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
}

/// The built rows name the artifacts to compare, and which of them are conversions of stock's `.olean` files. Failed and
/// blocked modules have no output.
fn built_artifacts(status: &Path) -> (FxHashMap<String, Hash>, FxHashSet<String>) {
    let mut seen = FxHashSet::default();
    let mut targets = FxHashMap::default();
    let mut converted = FxHashSet::default();
    for line in read(status).lines() {
        let row: Value = serde_json::from_str(line).expect("build status row");
        let name = row["module"].as_str().expect("build status module");
        assert!(seen.insert(name.to_owned()), "{name}: duplicate build status");
        // No stand-in of a stock reference's export: a module built over stand-ins is over conversions, which the set's
        // check in `compare` finds are its only stand-ins.
        assert!(row["standIn"] != true, "{name}: a stock stand-in");
        if row["olean"] == true { converted.insert(name.to_owned()); }
        if row["status"] == "built" {
            let hash = row["artifact"].as_str().expect("built module's artifact");
            targets.insert(name.to_owned(), artifact::of_hex(hash).expect("artifact hash"));
        }
    }
    (targets, converted)
}
