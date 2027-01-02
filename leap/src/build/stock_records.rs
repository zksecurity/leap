#![forbid(unsafe_code)]
//! Records of stock Lean's builds of modules, which leap's package cache has beside leap's own builds of them ([`StockRecord`]).
//!
//! Stock's build of a module can stand in over imports that leap built only when Lake would take it over stock's builds of those
//! imports, and when what it takes from them is the same in both builds ([`super::driver`]'s `mixing`). Both are told by stock's
//! files of the imports. Where they aren't there, as over a Mathlib from leap's cache, the records tell it: each has the hashes
//! that Lake's check takes of the files, and what differs between the two builds.
use super::driver::Cx;
use crate::name::Name;
use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};
use std::path::PathBuf;
use std::sync::Arc;

/// Stock's build of a module, beside leap's build of the same inputs. The hashes are Lake's, in hex, as `LakeOptions`'
/// `StockRecord` reads them.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq)]
#[serde(rename_all = "camelCase")]
pub(crate) struct StockRecord {
    pub module: String,
    /// The hash of Lake's inputs of stock's build.
    pub dep_hash: String,
    /// Those of its `.olean` parts, and of its `.ir.sig` and `.ir`.
    pub oleans: Vec<String>,
    pub irs: Vec<String>,
    pub differs: Differences,
}

/// What is not the same in leap's build of a module and stock's, as [`super::driver`]'s `mixing` asks of an import, by name
/// ([`crate::record::name_json`]). Each list answers for every name of leap's build that its question can be asked of.
#[derive(Serialize, Deserialize, Clone, Default, Debug, PartialEq)]
pub(crate) struct Differences {
    /// The auxiliary definitions that are others, or in one of the builds alone.
    pub auxiliaries: Vec<serde_json::Value>,
    /// The functions that stock compiled to another interface, or not at all.
    pub interfaces: Vec<serde_json::Value>,
    /// The functions whose compiled bodies, or whose definitions for an importer's compiler, differ.
    pub helpers: Vec<serde_json::Value>,
}

/// [`Differences`] with the names of a build.
#[derive(Default)]
pub(super) struct Differing {
    pub auxiliaries: FxHashSet<Name>,
    pub interfaces: FxHashSet<Name>,
    pub helpers: FxHashSet<Name>,
}

impl Differing {
    pub(super) fn of(names: &mut crate::name::Names, recorded: &Differences) -> Self {
        let mut read = |list: &[serde_json::Value]| list.iter().map(|n| crate::info::name(names, n)).collect();
        Differing { auxiliaries: read(&recorded.auxiliaries), interfaces: read(&recorded.interfaces), helpers: read(&recorded.helpers) }
    }

    fn record(&self, names: &crate::name::Names) -> Differences {
        let write = |set: &FxHashSet<Name>| {
            let mut list: Vec<serde_json::Value> = set.iter().map(|&n| crate::record::name_json(names, n)).collect();
            list.sort_by_key(|n| n.to_string());
            list
        };
        Differences { auxiliaries: write(&self.auxiliaries), interfaces: write(&self.interfaces), helpers: write(&self.helpers) }
    }
}

/// The records of a build, by the artifact of leap's build of the module.
pub(crate) type Records = FxHashMap<crate::artifact::Hash, Arc<StockRecord>>;

/// The records that a check of stock's builds takes in place of their files, by module, each with leap's artifact that it is of.
#[derive(Default, Clone)]
pub(crate) struct Recorded(pub std::collections::BTreeMap<String, (crate::artifact::Hash, Arc<StockRecord>)>);

impl Recorded {
    /// As `LakeOptions`' `stock` reads them.
    pub(crate) fn json(&self) -> Vec<u8> {
        let records: std::collections::BTreeMap<&str, &StockRecord> = self.0.iter().map(|(m, (_, record))| (m.as_str(), &**record)).collect();
        serde_json::to_vec(&records).expect("records")
    }

    pub(crate) fn artifacts(&self) -> std::collections::HashMap<String, crate::artifact::Hash> {
        self.0.iter().map(|(m, (artifact, _))| (m.clone(), *artifact)).collect()
    }
}

/// The comparison that the variable [`REQUEST`] asks of a build: of each of `modules`, which the built module imports, with its
/// stock `.olean`, what differs, written to the file `out`, a JSON object by module, or why one can't be compared.
#[derive(Serialize, Deserialize)]
pub(crate) struct Request {
    pub modules: Vec<(String, PathBuf)>,
    pub out: PathBuf,
}

/// Names the file of a [`Request`] for the build that the process starts.
pub(crate) const REQUEST: &str = "LEAP_STOCK_DIFFERENCES";

/// What a [`Request`]'s `out` has of a module.
#[derive(Serialize, Deserialize)]
pub(crate) enum Compared { Differs(Differences), Not(String) }

/// The comparison this process's build was asked for.
pub(super) fn request() -> Option<Request> {
    let path = std::env::var_os(REQUEST)?;
    let text = std::fs::read(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    Some(serde_json::from_slice(&text).unwrap_or_else(|e| panic!("{}: {e}", path.display())))
}

/// Answer `request` in the lane `cx`, whose module imports what it asks for.
pub(super) fn answer(cx: &mut Cx, request: &Request) {
    // The constants each module has in its build, its own and those of other modules that it has too.
    let modules = cx.e.m.modules.as_ref().expect("the build's modules");
    let wanted: FxHashMap<u32, usize> = request.modules.iter().enumerate()
        .filter_map(|(k, (m, _))| Some((modules.index(super::checkpoint::find_module_name(&cx.e.m.st.names, m)?)?, k))).collect();
    let mut constants: Vec<Vec<usize>> = vec![Vec::new(); request.modules.len()];
    for i in 0..cx.e.m.env.len() {
        for m in modules.holders(None, i) { if let Some(&k) = wanted.get(&m) { constants[k].push(i); } }
    }
    let mut answers = serde_json::Map::new();
    for ((module, olean), constants) in request.modules.iter().zip(constants) {
        let definer = crate::meta::discr::parse_name(&mut cx.e.m.st.names, module);
        let compared = match super::driver::stock_differences(cx, definer, olean, &constants) {
            Ok(differs) => Compared::Differs(differs.record(&cx.e.m.st.names)),
            Err(why) => Compared::Not(why),
        };
        answers.insert(module.clone(), serde_json::to_value(compared).expect("an answer"));
    }
    std::fs::write(&request.out, serde_json::Value::Object(answers).to_string()).unwrap_or_else(|e| panic!("{}: {e}", request.out.display()));
}
