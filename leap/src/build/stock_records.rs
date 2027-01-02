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
    /// The auxiliary definitions and the compiled functions that are not the same in both builds ([`differences`]), by name
    /// ([`crate::record::name_json`]).
    pub differs: Vec<serde_json::Value>,
}

/// The records of a build, by the artifact of leap's build of the module.
pub(crate) type Records = FxHashMap<crate::artifact::Hash, Arc<StockRecord>>;

/// The comparison that the variable [`REQUEST`] asks of a build: of each of `modules`, which the built module imports, with its
/// stock `.olean`, what differs, written to the file `out`, a JSON object of the names by module, or why one can't be compared.
#[derive(Serialize, Deserialize)]
pub(crate) struct Request {
    pub modules: Vec<(String, PathBuf)>,
    pub out: PathBuf,
}

/// Names the file of a [`Request`] for the build that the process starts.
pub(crate) const REQUEST: &str = "LEAP_STOCK_DIFFERENCES";

/// What a [`Request`]'s `out` has of a module.
#[derive(Serialize, Deserialize)]
pub(crate) enum Compared { Differs(Vec<serde_json::Value>), Not(String) }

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
            Ok(differs) => {
                let mut names: Vec<serde_json::Value> = differs.into_iter().map(|n| crate::record::name_json(&cx.e.m.st.names, n)).collect();
                names.sort_by_key(|n| n.to_string());
                Compared::Differs(names)
            }
            Err(why) => Compared::Not(why),
        };
        answers.insert(module.clone(), serde_json::to_value(compared).expect("an answer"));
    }
    std::fs::write(&request.out, serde_json::Value::Object(answers).to_string()).unwrap_or_else(|e| panic!("{}: {e}", request.out.display()));
}

/// The names that `record` says differ.
pub(super) fn differs(names: &mut crate::name::Names, record: &StockRecord) -> FxHashSet<Name> {
    record.differs.iter().map(|n| crate::info::name(names, n)).collect()
}
