//! Release-time comparison of the toolchain a program is elaborated against with
//! the one its C code will link to. Compare by owner and exact Lean name. A jump
//! has no callers outside its function, but a lifted lambda does, so its capture
//! slots must stay in order even when their representations agree.
#![forbid(unsafe_code)]
use super::super::{Meta, core_module, env::SPEC_CACHE_EXT, runtime_search_path, set_imports, toolchain_images};
use super::{Role, Sym, decl_name, objects, same};
use lean_rt::images::Images;
use lean_rt::obj::{Obj, Ref};
use lean_rt::region::{Region, module_data};
use lean_rt::views::LcnfSignature;
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::BTreeSet;

type Entries = FxHashMap<String, Vec<Ref<'static>>>;

fn entries(private: Region, cold: Option<Region>, ir: Region) -> Entries {
    let mut result = Entries::default();
    for part in [Some(private), cold, Some(ir)].into_iter().flatten() {
        for (ext, rows) in Images::index_entries(part.root().field(module_data::ENTRIES)) {
            result.entry(ext).or_default().push(rows);
        }
    }
    result
}

fn by_name(entries: &Entries, ext: &str, field: usize) -> FxHashMap<Sym<'static>, Ref<'static>> {
    let mut result = FxHashMap::default();
    for &xs in entries.get(ext).into_iter().flatten() {
        for i in 0..xs.array_size() {
            let item = xs.array_get(i);
            let name = Sym::of(item.field(field));
            // LCNF.findExtEntry? gives entries in the IR priority over
            // private entries of the same name. The two can differ.
            result.insert(name, item);
        }
    }
    result
}

// InitAttr preserves declaration order. The private and IR entries may
// overlap, so compare each exported sequence without sorting or deduplication.
fn same_initializers(left: &[Ref<'_>], right: &[Ref<'_>]) -> bool {
    let mut a = left.iter().filter(|xs| xs.array_size() != 0);
    let mut b = right.iter().filter(|xs| xs.array_size() != 0);
    loop {
        match (a.next(), b.next()) {
            (None, None) => return true,
            (Some(x), Some(y)) if same(*x, *y) => {}
            _ => return false,
        }
    }
}

fn symbols<'a>(stem: &'a str, exports: [Option<&'a str>; 2]) -> impl Iterator<Item = &'a str> {
    // Keep the declaration key even when the export itself was added,
    // removed or renamed. Objects may have been built against either side.
    std::iter::once(stem).chain(exports.into_iter().flatten())
}

/// A closure may pass its captures through identical code in several modules
/// before one function reads them in a different order. Stop at stock Lean
/// constants: callers supply their declared arguments. Lambda lifting creates
/// compiler declarations only, so this includes every lifted helper and wrapper
/// regardless of its name, macro scopes or subsequent specialization.
#[derive(Default)]
pub(super) struct Forwarders<'a> {
    callers: FxHashMap<Sym<'a>, Vec<Sym<'a>>>,
    origins: Vec<(Sym<'a>, usize, [Option<&'a str>; 2])>,
}

impl<'a> Forwarders<'a> {
    pub(super) fn module(
        &mut self,
        owner: usize,
        constants: Ref<'a>,
        decls: impl Iterator<Item = Ref<'a>>,
        aliases: impl Fn(Sym<'a>) -> [Option<&'a str>; 2],
    ) {
        let declared: FxHashSet<_> = (0..constants.array_size())
            .map(|i| Sym::of(constants.array_get(i)))
            .collect();
        for d in decls {
            let caller = decl_name(d);
            if declared.contains(&caller) {
                continue;
            }
            self.origins.push((caller, owner, aliases(caller)));
            objects(
                d,
                d,
                Role::Decl,
                false,
                &mut FxHashSet::default(),
                &mut |role, name, _| {
                    if matches!(role, Role::DirectCall | Role::Symbol) {
                        self.callers.entry(name).or_default().push(caller);
                    }
                    true
                },
            );
        }
    }

    pub(super) fn affected(
        &self,
        changed: FxHashSet<Sym<'a>>,
        mut record: impl FnMut(Sym<'a>, usize, [Option<&'a str>; 2]),
    ) {
        let mut forwarded = FxHashSet::default();
        let mut todo: Vec<_> = changed.iter().copied().collect();
        while let Some(name) = todo.pop() {
            for &caller in self.callers.get(&name).into_iter().flatten() {
                if !changed.contains(&caller) && forwarded.insert(caller) {
                    todo.push(caller);
                }
            }
        }
        for &(name, owner, aliases) in &self.origins {
            if forwarded.contains(&name) {
                record(name, owner, aliases);
            }
        }
    }
}

fn same_signature(a: Ref<'_>, b: Ref<'_>) -> bool {
    let a = a.downcast::<LcnfSignature>().expect("impure signature");
    let b = b.downcast::<LcnfSignature>().expect("impure signature");
    same(a.type_().erase(), b.type_().erase())
        && a.params().len() == b.params().len()
        && a.params()
            .iter()
            .zip(b.params().iter())
            .all(|(x, y)| x.borrow() == y.borrow() && same(x.type_().erase(), y.type_().erase()))
}

const RUNTIME_LOADER_ROOTS: &[&str] = &[
    "Lean.Dynlib.load",
    "Lean.Dynlib.get?",
    "Lean.Dynlib.Symbol.runAsInit",
    "Lean.loadDynlib",
    "Lean.loadPlugin",
    "Lean.importModules",
    "Lean.importModulesCore",
    "Lean.findOLean",
];

/// Reverse call graph over all stock core IR declarations used to identify every core
/// symbol that can transitively invoke runtime module or dynamic library loading.
/// Bridges `@[extern "sym"]` declarations to matching `@[export sym]` definitions.
#[derive(Default)]
struct LoaderGraph<'a> {
    callers: FxHashMap<Sym<'a>, Vec<Sym<'a>>>,
    origins: FxHashMap<Sym<'a>, (usize, Option<&'a str>)>,
    exports_by_c_name: FxHashMap<&'a str, Vec<Sym<'a>>>,
    extern_targets: Vec<(Sym<'a>, &'a str)>,
    roots: Vec<Sym<'a>>,
    found_roots: FxHashSet<&'static str>,
}

impl<'a> LoaderGraph<'a> {
    fn module(
        &mut self,
        owner: usize,
        decls: impl Iterator<Item = Ref<'a>>,
        export_alias: impl Fn(Sym<'a>) -> Option<&'a str>,
    ) {
        for d in decls {
            let caller = decl_name(d);
            let alias = export_alias(caller);
            self.origins.insert(caller, (owner, alias));
            if let Some(c_name) = alias {
                self.exports_by_c_name.entry(c_name).or_default().push(caller);
            }
            let full = lean_rt::name::to_string(caller.0);
            if let Some(&root_name) = RUNTIME_LOADER_ROOTS.iter().find(|&&r| r == full) {
                self.roots.push(caller);
                self.found_roots.insert(root_name);
            }
            // Decl.extern (tag 1): field 3 is ExternAttrData (unboxed List ExternEntry).
            if matches!(d.object_kind(), lean_rt::obj::ObjKind::Ctor(1)) {
                let mut cur = d.field(3);
                while !cur.is_scalar() && matches!(cur.object_kind(), lean_rt::obj::ObjKind::Ctor(1)) {
                    let entry = cur.field(0);
                    // ExternEntry.standard (tag 2): (backend : Name) (fn : String).
                    if !entry.is_scalar() && matches!(entry.object_kind(), lean_rt::obj::ObjKind::Ctor(2)) {
                        self.extern_targets.push((caller, entry.field(1).str()));
                    }
                    cur = cur.field(1);
                }
            }
            objects(
                d,
                d,
                Role::Decl,
                false,
                &mut FxHashSet::default(),
                &mut |role, name, _| {
                    if matches!(role, Role::DirectCall | Role::Symbol) {
                        self.callers.entry(name).or_default().push(caller);
                    }
                    true
                },
            );
        }
    }

    fn missing_roots(&self) -> Vec<&'static str> {
        RUNTIME_LOADER_ROOTS
            .iter()
            .copied()
            .filter(|r| !self.found_roots.contains(r))
            .collect()
    }

    fn reached(&mut self, mut record: impl FnMut(Sym<'a>, usize, Option<&'a str>)) {
        for &(caller, c_name) in &self.extern_targets {
            if let Some(callees) = self.exports_by_c_name.get(c_name) {
                for &callee in callees {
                    self.callers.entry(callee).or_default().push(caller);
                }
            }
        }
        let mut seen = FxHashSet::default();
        let mut todo = Vec::new();
        for &root in &self.roots {
            if seen.insert(root) {
                todo.push(root);
            }
        }
        while let Some(name) = todo.pop() {
            for &caller in self.callers.get(&name).into_iter().flatten() {
                if seen.insert(caller) {
                    todo.push(caller);
                }
            }
        }
        for name in seen {
            if let Some(&(owner, alias)) = self.origins.get(&name) {
                record(name, owner, alias);
            }
        }
    }
}

pub fn compare(stock: &std::path::Path, loaders_out: &std::path::Path) {
    let path = runtime_search_path().expect("LEAP_TOOLCHAIN");
    let names: Vec<_> = toolchain_images(&path).into_iter().map(|(name, _)| name).collect();
    set_imports(&names);
    // Expression equality can consult the elaborator for universe levels.
    let mut elab = crate::elab::Elab::new(crate::meta::Meta::new(
        crate::env::Store::empty(),
        crate::env::Env::new(Vec::new()),
        crate::info::Info::default(),
    ));
    let mut layer = Meta::enter(&mut elab).expect("compiler");
    let rt = &mut layer.rt;
    let images = rt.host.im.clone();
    let kit = Images::new(vec![stock.join("lib/lean")]);
    let canon = rt.find_str("Leap.canonIRDecl").expect("Leap.canonIRDecl");
    let mangle = rt.find_str("Lean.Name.mangle").expect("Lean.Name.mangle");
    let mut mismatches = BTreeSet::new();
    let mut checked = 0;
    let mut graph = Forwarders::default();
    let mut loader_graph = LoaderGraph::default();
    let mut stock_inits: FxHashSet<Sym<'static>> = FxHashSet::default();
    let mut changed = FxHashSet::default();
    for (i, module) in images.modules().iter().enumerate() {
        let owner = lean_rt::name::to_string(module.name);
        if !core_module(&owner) {
            continue;
        }
        let private = images.olean(i).unwrap()[2];
        let ours = entries(private, images.cold_olean(i).map(|p| p[2]), module.ir);
        let private = kit
            .find_olean(&owner)
            .unwrap()
            .unwrap_or_else(|| panic!("no stock module {owner}"))[2];
        let stock = entries(private, None, kit.find_ir(&owner).unwrap().unwrap_or(private));
        let exports = [&ours, &stock].map(|es| by_name(es, "Lean.exportAttr", 0));
        for ext in ["Lean.regularInitAttr", "Lean.builtinInitAttr"] {
            for &xs in stock.get(ext).into_iter().flatten() {
                for j in 0..xs.array_size() {
                    let item = xs.array_get(j);
                    stock_inits.insert(Sym::of(item.field(0)));
                    let init_fn = Sym::of(item.field(1));
                    if !matches!(init_fn.view(), lean_rt::views::NameView::Anonymous) {
                        stock_inits.insert(init_fn);
                    }
                }
            }
            if !same_initializers(
                ours.get(ext).map_or(&[], Vec::as_slice),
                stock.get(ext).map_or(&[], Vec::as_slice),
            ) {
                let stem = rt
                    .call_objs(mangle, vec![module.name.erase().to_owned(), Obj::string("")])
                    .expect("module name");
                for prefix in ["", "runtime_", "meta_"] {
                    mismatches.insert(format!(
                        "{owner}\t{prefix}initialize_{}\tmodule-init",
                        stem.borrow().str()
                    ));
                }
            }
        }
        for (ext, reason, field) in [
            ("Lean.Compiler.LCNF.impureSigExt", "signature", 0),
            ("Lean.IR.declMapExt", "body", 0),
            (SPEC_CACHE_EXT, "specialization", 1),
            ("Lean.regularInitAttr", "init", 0),
            ("Lean.builtinInitAttr", "builtin-init", 0),
            ("Lean.exportAttr", "export", 0),
            ("Lean.externAttr", "extern", 0),
        ] {
            let left = by_name(&ours, ext, field);
            let right = by_name(&stock, ext, field);
            if reason == "signature" {
                checked += left.len();
            }
            let aliases = |name: Sym<'static>| {
                exports.each_ref().map(|side| {
                    side.get(&name)
                        .map(|p| Sym::of(p.field(1)).last_str().expect("exported C identifier"))
                })
            };
            let mut record = |name: Sym<'static>, stem: &str, reason: &str| {
                for symbol in symbols(stem, aliases(name)) {
                    mismatches.insert(format!("{owner}\t{symbol}\t{reason}"));
                }
            };
            for &name in right.keys().filter(|n| !left.contains_key(*n)) {
                let symbol = rt
                    .call_objs(mangle, vec![name.0.erase().to_owned(), Obj::string("l_")])
                    .expect("symbol");
                record(name, symbol.borrow().str(), &format!("stock-only-{reason}"));
                if reason == "body" {
                    changed.insert(name);
                }
            }
            for (&name, &a) in &left {
                let why = if let Some(&b) = right.get(&name) {
                    if reason == "signature" {
                        if same_signature(a, b) {
                            continue;
                        }
                    } else if ext == SPEC_CACHE_EXT {
                        // Specialize.Cache uses Lean's BEq Expr. Binder labels
                        // and binder info are not part of a specialization key.
                        let key = |entry: Ref<'static>| entry.field(0).downcast().expect("specialization key");
                        if super::super::terms::expr_eq(rt, key(a), key(b), false).expect("compare keys") {
                            continue;
                        }
                    } else if same(a, b) {
                        continue;
                    } else if reason == "body" {
                        let mut normalize = |d: Ref<'_>| rt.call_objs(canon, vec![d.to_owned()]).expect("canonical IR");
                        if same(normalize(a).borrow(), normalize(b).borrow()) {
                            continue;
                        }
                    }
                    reason.to_owned()
                } else {
                    format!("missing-{reason}")
                };
                let symbol = rt
                    .call_objs(mangle, vec![name.0.erase().to_owned(), Obj::string("l_")])
                    .expect("symbol");
                record(name, symbol.borrow().str(), &why);
                if reason == "body" {
                    changed.insert(name);
                }
            }
            if reason == "body" {
                // Both producers have the same edges at every unchanged caller.
                // Changed and one-sided bodies already seed the traversal.
                graph.module(
                    i,
                    private.root().field(module_data::CONST_NAMES),
                    left.values().copied(),
                    aliases,
                );
                let stock_alias = |name: Sym<'static>| {
                    exports[1]
                        .get(&name)
                        .map(|p| Sym::of(p.field(1)).last_str().expect("exported C identifier"))
                };
                loader_graph.module(i, right.values().copied(), stock_alias);
            }
        }
    }
    graph.affected(changed, |name, i, aliases| {
        let owner = lean_rt::name::to_string(images.modules()[i].name);
        let stem = rt
            .call_objs(mangle, vec![name.0.erase().to_owned(), Obj::string("l_")])
            .expect("symbol");
        for symbol in symbols(stem.borrow().str(), aliases) {
            mismatches.insert(format!("{owner}\t{symbol}\tforwards-captures"));
        }
    });
    assert!(checked > 0, "no core signatures");
    let missing_roots = loader_graph.missing_roots();
    assert!(
        missing_roots.is_empty(),
        "missing runtime-loader roots in stock IR: {missing_roots:?}"
    );
    let mut loaders = BTreeSet::new();
    let mut reached_inits = Vec::new();
    let mut reached_exports = BTreeSet::new();
    loader_graph.reached(|name, i, alias| {
        let owner = lean_rt::name::to_string(images.modules()[i].name);
        if stock_inits.contains(&name) {
            reached_inits.push(format!("{owner}: {}", lean_rt::name::to_string(name.0)));
        }
        if let Some(exp) = alias {
            reached_exports.insert(format!("{owner}\t{exp}\t{}", lean_rt::name::to_string(name.0)));
        }
        let stem = rt
            .call_objs(mangle, vec![name.0.erase().to_owned(), Obj::string("l_")])
            .expect("symbol");
        for symbol in symbols(stem.borrow().str(), [alias, None]) {
            loaders.insert(format!("{owner}\t{symbol}\truntime-loader"));
        }
    });
    assert!(
        reached_inits.is_empty(),
        "runtime-loader call graph reaches core initializers (refuse these modules by import): {reached_inits:?}"
    );
    assert!(!loaders.is_empty(), "no runtime loader symbols found in stock IR");
    let mut loaders_text = String::new();
    for row in &loaders {
        loaders_text.push_str(row);
        loaders_text.push('\n');
    }
    std::fs::write(loaders_out, loaders_text)
        .unwrap_or_else(|e| panic!("writing {}: {e}", loaders_out.display()));
    eprintln!(
        "checked {checked} signatures, {} runtime-loader symbols ({} exported)",
        loaders.len(),
        reached_exports.len()
    );
    for exp in &reached_exports {
        eprintln!("  runtime-loader export: {exp}");
    }
    for row in mismatches {
        println!("{row}");
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_rt::view::{Array, List};
    use lean_rt::views::{Expr, LcnfParam, Name};

    #[test]
    fn init_order_and_exported_names() {
        let sequence =
            |names: [&str; 2]| Obj::<Array<Name>>::array_of(names.into_iter().map(Obj::<Name>::of_str)).erase();
        let a = sequence(["first", "second"]);
        let b = sequence(["second", "first"]);
        assert!(same_initializers(&[a.borrow()], &[a.borrow()]));
        assert!(!same_initializers(&[a.borrow()], &[b.borrow()]));
        assert!(!same_initializers(&[a.borrow()], &[]));
        assert_eq!(
            symbols("l_f", [Some("new_f"), Some("old_f")]).collect::<Vec<_>>(),
            ["l_f", "new_f", "old_f"]
        );
    }

    #[test]
    fn a_borrow_bit_is_part_of_the_calling_convention() {
        let signature = |borrow| {
            let name = Obj::<Name>::of_str("value");
            let ty = Obj::<Expr>::const_impl(
                0,
                Obj::<Name>::of_str("object"),
                Obj::<List<_>>::list_of(std::iter::empty()),
            );
            let param = Obj::<LcnfParam>::new(name.clone(), name.clone(), ty.clone(), borrow);
            Obj::<LcnfSignature>::new(
                name,
                Obj::<List<_>>::list_of(std::iter::empty()),
                ty,
                Obj::<Array<_>>::array_of(std::iter::once(param)),
                true,
            )
            .erase()
        };
        let owned = signature(false);
        assert!(same_signature(owned.borrow(), signature(false).borrow()));
        assert!(!same_signature(owned.borrow(), signature(true).borrow()));
    }
}
