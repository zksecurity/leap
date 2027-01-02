//! Release-time comparison of the toolchain a program is elaborated against with
//! the one its C code will link to. Compare by owner and exact Lean name. A jump
//! has no callers outside its function, but a lifted lambda does, so its capture
//! slots must stay in order even when their representations agree.
#![forbid(unsafe_code)]
use super::super::{META_EXT, Meta, core_module, env::SPEC_CACHE_EXT, runtime_search_path, set_imports, toolchain_images};
use super::{Role, Sym, decl_name, objects, same};
use lean_rt::images::Images;
use lean_rt::obj::{Any, Obj, Ref};
use lean_rt::region::Region;
use lean_rt::view::Prod;
use lean_rt::views::{Expr, IrDecl, IrDeclView, LcnfSignature, ModuleData, Name as LeanName, NameView};
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::BTreeSet;
use std::hash::{Hash, Hasher};

type Entries = FxHashMap<String, Vec<Ref<'static>>>;

fn entries(private: Region, cold: Option<Region>, ir: Region) -> Entries {
    let mut result = Entries::default();
    for part in [Some(private), cold, Some(ir)].into_iter().flatten() {
        let md = part.root().downcast::<ModuleData>().expect("ModuleData");
        for (ext, rows) in Images::index_entries(md.entries().erase()) {
            result.entry(ext).or_default().push(rows);
        }
    }
    result
}

#[derive(Clone, Copy)]
enum EntryKey {
    IrDecl,
    LcnfSig,
    PairFst,
    SpecSnd,
}

impl EntryKey {
    fn of(self, item: Ref<'static>) -> Sym<'static> {
        match self {
            Self::IrDecl => decl_name(item),
            Self::LcnfSig => Sym(item.downcast::<LcnfSignature>().expect("impure signature").name()),
            Self::PairFst => Sym(item.downcast::<Prod<LeanName, Any>>().expect("named entry").fst()),
            Self::SpecSnd => Sym(item.downcast::<Prod<Expr, LeanName>>().expect("specialization entry").snd()),
        }
    }
}

fn by_name(entries: &Entries, ext: &str, key: EntryKey) -> FxHashMap<Sym<'static>, Ref<'static>> {
    let mut result = FxHashMap::default();
    for &xs in entries.get(ext).into_iter().flatten() {
        for i in 0..xs.array_size() {
            let item = xs.array_get(i);
            let name = key.of(item);
            // LCNF.findExtEntry? gives entries in the IR priority over
            // private entries of the same name. The two can differ.
            result.insert(name, item);
        }
    }
    result
}

/// Owned `Lean.Name` key compared and hashed structurally like [`Sym`], so maps can be queried
/// with names borrowed from freshly canonicalized declarations.
#[derive(Clone)]
struct OwnedSym(Obj<LeanName>);

impl OwnedSym {
    fn from_sym(s: Sym<'_>) -> Self {
        Self(s.0.to_owned())
    }
    fn of(n: Ref<'_>) -> Self {
        Self::from_sym(Sym::of(n))
    }
    fn sym(&self) -> Sym<'_> {
        Sym(self.0.borrow())
    }
}

impl Hash for OwnedSym {
    fn hash<H: Hasher>(&self, h: &mut H) {
        self.sym().hash(h);
    }
}
impl PartialEq for OwnedSym {
    fn eq(&self, other: &Self) -> bool {
        self.sym() == other.sym()
    }
}
impl Eq for OwnedSym {}

/// Matches `Lean.isPrivateName`: root component is `_private`.
fn is_private_name(mut name: Sym<'_>) -> bool {
    loop {
        match name.view() {
            NameView::Str(x) => {
                let pre = Sym(x.pre());
                if matches!(pre.view(), NameView::Anonymous) {
                    return x.str().as_str() == "_private";
                }
                name = pre;
            }
            NameView::Num(x) => name = Sym(x.pre()),
            NameView::Anonymous => return false,
        }
    }
}

fn by_owned_name(entries: &Entries, ext: &str, key: EntryKey) -> FxHashMap<OwnedSym, Ref<'static>> {
    by_name(entries, ext, key)
        .into_iter()
        .map(|(k, v)| (OwnedSym::from_sym(k), v))
        .collect()
}

fn tagged_names(entries: &Entries, ext: &str) -> FxHashSet<OwnedSym> {
    let mut out = FxHashSet::default();
    for &xs in entries.get(ext).into_iter().flatten() {
        for i in 0..xs.array_size() {
            out.insert(OwnedSym::of(xs.array_get(i)));
        }
    }
    out
}

/// Declarations initialized into C globals (`initFn != Name.anonymous`) by `Lean.regularInitAttr`
/// or `Lean.builtinInitAttr` (`EmitC.emitDeclInit`).
fn init_globals(entries: &Entries) -> FxHashSet<OwnedSym> {
    let mut out = FxHashSet::default();
    for ext in ["Lean.regularInitAttr", "Lean.builtinInitAttr"] {
        for &xs in entries.get(ext).into_iter().flatten() {
            for i in 0..xs.array_size() {
                if let Ok(pair) = xs.array_get(i).downcast::<Prod<LeanName, LeanName>>()
                    && !matches!(pair.snd().view(), NameView::Anonymous)
                {
                    out.insert(OwnedSym(pair.fst().to_owned()));
                }
            }
        }
    }
    out
}

struct InitChecker<'a> {
    ours_decls: FxHashMap<OwnedSym, Ref<'a>>,
    stock_decls: FxHashMap<OwnedSym, Ref<'a>>,
    ours_meta: FxHashSet<OwnedSym>,
    stock_meta: FxHashSet<OwnedSym>,
    ours_exports: FxHashMap<OwnedSym, Ref<'a>>,
    stock_exports: FxHashMap<OwnedSym, Ref<'a>>,
    ours_externs: FxHashMap<OwnedSym, Ref<'a>>,
    stock_externs: FxHashMap<OwnedSym, Ref<'a>>,
    ours_init_globals: FxHashSet<OwnedSym>,
    stock_init_globals: FxHashSet<OwnedSym>,
}

impl InitChecker<'static> {
    fn from_entries(ours: &Entries, stock: &Entries) -> Self {
        Self {
            ours_decls: by_owned_name(ours, "Lean.IR.declMapExt", EntryKey::IrDecl),
            stock_decls: by_owned_name(stock, "Lean.IR.declMapExt", EntryKey::IrDecl),
            ours_meta: tagged_names(ours, META_EXT),
            stock_meta: tagged_names(stock, META_EXT),
            ours_exports: by_owned_name(ours, "Lean.exportAttr", EntryKey::PairFst),
            stock_exports: by_owned_name(stock, "Lean.exportAttr", EntryKey::PairFst),
            ours_externs: by_owned_name(ours, "Lean.externAttr", EntryKey::PairFst),
            stock_externs: by_owned_name(stock, "Lean.externAttr", EntryKey::PairFst),
            ours_init_globals: init_globals(ours),
            stock_init_globals: init_globals(stock),
        }
    }
}

impl<'a> InitChecker<'a> {
    fn can_rename_local(&self, oa: &OwnedSym, ob: &OwnedSym) -> bool {
        is_private_name(oa.sym())
            && is_private_name(ob.sym())
            && !self.ours_exports.contains_key(oa)
            && !self.stock_exports.contains_key(ob)
            && !self.ours_externs.contains_key(oa)
            && !self.stock_externs.contains_key(ob)
            && !self.ours_init_globals.contains(oa)
            && !self.stock_init_globals.contains(ob)
            && self.ours_meta.contains(oa) == self.stock_meta.contains(ob)
    }

    fn match_decls(&self, a: Ref<'_>, b: Ref<'_>, step_pairs: &mut Vec<(OwnedSym, OwnedSym)>) -> bool {
        step_pairs.clear();
        objects(a, b, Role::Decl, false, &mut FxHashSet::default(), &mut |role, sa, sb| {
            if matches!(role, Role::DefName) {
                return true;
            }
            let oa = OwnedSym::from_sym(sa);
            let ob = OwnedSym::from_sym(sb);
            let in_ours = self.ours_decls.contains_key(&oa);
            let in_stock = self.stock_decls.contains_key(&ob);
            if !in_ours && !in_stock {
                return sa == sb;
            }
            if in_ours != in_stock {
                return false;
            }
            if sa == sb {
                let same_opt = |x: Option<&Ref<'a>>, y: Option<&Ref<'a>>| match (x, y) {
                    (None, None) => true,
                    (Some(x), Some(y)) => same(*x, *y),
                    _ => false,
                };
                if !same_opt(self.ours_exports.get(&oa), self.stock_exports.get(&ob))
                    || !same_opt(self.ours_externs.get(&oa), self.stock_externs.get(&ob))
                    || self.ours_init_globals.contains(&oa) != self.stock_init_globals.contains(&ob)
                    || self.ours_meta.contains(&oa) != self.stock_meta.contains(&ob)
                {
                    return false;
                }
                let du = self.ours_decls[&oa];
                let dv = self.stock_decls[&ob];
                if !matches!(du.downcast::<IrDecl>().map(|d| d.view()), Ok(IrDeclView::Fdecl(_)))
                    || !matches!(dv.downcast::<IrDecl>().map(|d| d.view()), Ok(IrDeclView::Fdecl(_)))
                    || self.ours_init_globals.contains(&oa)
                    || self.ours_externs.contains_key(&oa)
                {
                    return same(du, dv);
                }
                step_pairs.push((oa, ob));
                true
            } else if self.can_rename_local(&oa, &ob) {
                step_pairs.push((oa, ob));
                true
            } else {
                false
            }
        })
    }

    /// Two private `IO Unit` initializer entries (`initFn == Name.anonymous`, e.g. `declareBuiltin`
    /// with a shifted hygiene index) have the same effect in `initialize_<Module>` when they share
    /// their `meta` phase and their reachable module-local IR graphs are isomorphic. The entries'
    /// own symbols stay in `abi.tsv` so any direct reference from outside still fails the check.
    fn same_io_unit_entry(
        &self,
        a: Ref<'_>,
        b: Ref<'_>,
        canon: &mut impl FnMut(Ref<'_>) -> Obj,
    ) -> bool {
        let (Ok(pa), Ok(pb)) = (
            a.downcast::<Prod<LeanName, LeanName>>(),
            b.downcast::<Prod<LeanName, LeanName>>(),
        ) else {
            return false;
        };
        if !matches!(pa.snd().view(), NameView::Anonymous)
            || !matches!(pb.snd().view(), NameView::Anonymous)
        {
            return false;
        }
        let decl_a = OwnedSym(pa.fst().to_owned());
        let decl_b = OwnedSym(pb.fst().to_owned());
        if !self.ours_decls.contains_key(&decl_a)
            || !self.stock_decls.contains_key(&decl_b)
            || !self.can_rename_local(&decl_a, &decl_b)
        {
            return false;
        }
        let mut fwd: FxHashMap<OwnedSym, OwnedSym> = FxHashMap::default();
        let mut rev: FxHashMap<OwnedSym, OwnedSym> = FxHashMap::default();
        let mut pending = vec![(decl_a.clone(), decl_b.clone())];
        fwd.insert(decl_a.clone(), decl_b.clone());
        rev.insert(decl_b, decl_a);
        let mut step_pairs = Vec::new();
        while let Some((u, v)) = pending.pop() {
            let (Some(&du), Some(&dv)) = (self.ours_decls.get(&u), self.stock_decls.get(&v)) else {
                return false;
            };
            if !matches!(du.downcast::<IrDecl>().map(|d| d.view()), Ok(IrDeclView::Fdecl(_)))
                || !matches!(dv.downcast::<IrDecl>().map(|d| d.view()), Ok(IrDeclView::Fdecl(_)))
            {
                return false;
            }
            let commit = |pairs: &[(OwnedSym, OwnedSym)],
                          fwd: &mut FxHashMap<OwnedSym, OwnedSym>,
                          rev: &mut FxHashMap<OwnedSym, OwnedSym>,
                          pending: &mut Vec<(OwnedSym, OwnedSym)>|
             -> bool {
                let mut added = Vec::new();
                for (oa, ob) in pairs {
                    if let Some(prev) = fwd.get(oa) {
                        if prev != ob {
                            for (a, b) in added {
                                fwd.remove(&a);
                                rev.remove(&b);
                            }
                            return false;
                        }
                        continue;
                    }
                    if rev.contains_key(ob) {
                        for (a, b) in added {
                            fwd.remove(&a);
                            rev.remove(&b);
                        }
                        return false;
                    }
                    fwd.insert(oa.clone(), ob.clone());
                    rev.insert(ob.clone(), oa.clone());
                    added.push((oa.clone(), ob.clone()));
                }
                pending.extend(added);
                true
            };
            let matched = (self.match_decls(du, dv, &mut step_pairs)
                && commit(&step_pairs, &mut fwd, &mut rev, &mut pending))
                || ({
                    let ca = canon(du);
                    let cb = canon(dv);
                    self.match_decls(ca.borrow(), cb.borrow(), &mut step_pairs)
                        && commit(&step_pairs, &mut fwd, &mut rev, &mut pending)
                });
            if !matched {
                return false;
            }
        }
        true
    }
}

// InitAttr preserves declaration order. The private and IR entries may
// overlap, so compare each exported sequence without sorting or deduplication.
fn same_initializers(
    left: &[Ref<'_>],
    right: &[Ref<'_>],
    mut same_entry: impl FnMut(Ref<'_>, Ref<'_>) -> bool,
) -> bool {
    let mut a = left.iter().filter(|xs| xs.array_size() != 0);
    let mut b = right.iter().filter(|xs| xs.array_size() != 0);
    loop {
        match (a.next(), b.next()) {
            (None, None) => return true,
            (Some(x), Some(y)) if same(*x, *y) => {}
            (Some(x), Some(y)) if x.array_size() == y.array_size() => {
                for i in 0..x.array_size() {
                    let (xi, yi) = (x.array_get(i), y.array_get(i));
                    if !same(xi, yi) && !same_entry(xi, yi) {
                        return false;
                    }
                }
            }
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
            // Decl.extern: ext is ExternAttrData (unboxed List ExternEntry).
            if let Ok(IrDeclView::Extern(ext)) = d.downcast::<IrDecl>().map(|d| d.view()) {
                let mut cur = ext.ext();
                while let Some((entry, tail)) = cur.uncons() {
                    // ExternEntry.standard (tag 2): (backend : Name) (fn : String).
                    if !entry.is_scalar() && matches!(entry.object_kind(), lean_rt::obj::ObjKind::Ctor(2)) {
                        self.extern_targets.push((caller, entry.field(1).str()));
                    }
                    cur = tail;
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
        let ours = entries(private, images.cold_olean(i).map(|p| p[2]), images.ir(i));
        let private = kit
            .find_olean(&owner)
            .unwrap()
            .unwrap_or_else(|| panic!("no stock module {owner}"))[2];
        let stock = entries(private, None, kit.find_ir(&owner).unwrap().unwrap_or(private));
        let exports = [&ours, &stock].map(|es| by_name(es, "Lean.exportAttr", EntryKey::PairFst));
        let mut init_checker = None;
        for ext in ["Lean.regularInitAttr", "Lean.builtinInitAttr"] {
            for &xs in stock.get(ext).into_iter().flatten() {
                for j in 0..xs.array_size() {
                    let pair = xs.array_get(j).downcast::<Prod<LeanName, LeanName>>().expect("init entry");
                    stock_inits.insert(Sym(pair.fst()));
                    let init_fn = Sym(pair.snd());
                    if !matches!(init_fn.view(), lean_rt::views::NameView::Anonymous) {
                        stock_inits.insert(init_fn);
                    }
                }
            }
            if !same_initializers(
                ours.get(ext).map_or(&[], Vec::as_slice),
                stock.get(ext).map_or(&[], Vec::as_slice),
                |a, b| {
                    let checker = init_checker.get_or_insert_with(|| InitChecker::from_entries(&ours, &stock));
                    checker.same_io_unit_entry(a, b, &mut |d| {
                        rt.call_objs(canon, vec![d.to_owned()]).expect("canonical IR")
                    })
                },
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
        for (ext, reason, key) in [
            ("Lean.Compiler.LCNF.impureSigExt", "signature", EntryKey::LcnfSig),
            ("Lean.IR.declMapExt", "body", EntryKey::IrDecl),
            (SPEC_CACHE_EXT, "specialization", EntryKey::SpecSnd),
            ("Lean.regularInitAttr", "init", EntryKey::PairFst),
            ("Lean.builtinInitAttr", "builtin-init", EntryKey::PairFst),
            ("Lean.exportAttr", "export", EntryKey::PairFst),
            ("Lean.externAttr", "extern", EntryKey::PairFst),
        ] {
            let left = by_name(&ours, ext, key);
            let right = by_name(&stock, ext, key);
            if reason == "signature" {
                checked += left.len();
            }
            let aliases = |name: Sym<'static>| {
                exports.each_ref().map(|side| {
                    side.get(&name)
                        .map(|p| Sym(p.downcast::<Prod<LeanName, LeanName>>().expect("export entry").snd()).last_str().expect("exported C identifier"))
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
                        let key = |entry: Ref<'static>| entry.downcast::<Prod<Expr, LeanName>>().expect("specialization entry").fst();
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
                    private.root().downcast::<ModuleData>().expect("ModuleData").const_names().erase(),
                    left.values().copied(),
                    aliases,
                );
                let stock_alias = |name: Sym<'static>| {
                    exports[1]
                        .get(&name)
                        .map(|p| Sym(p.downcast::<Prod<LeanName, LeanName>>().expect("export entry").snd()).last_str().expect("exported C identifier"))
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
    use lean_rt::view::{Array, List, Nat, Opt, Str};
    use lean_rt::views::{
        Expr, IrArg, IrDecl, IrDeclInfo, IrExpr, IrFnBody, IrLitVal, IrParam, IrType, LcnfParam,
        Name,
    };

    #[test]
    fn init_order_and_exported_names() {
        let sequence =
            |names: [&str; 2]| Obj::<Array<Name>>::array_of(names.into_iter().map(Obj::<Name>::of_str)).erase();
        let a = sequence(["first", "second"]);
        let b = sequence(["second", "first"]);
        assert!(same_initializers(&[a.borrow()], &[a.borrow()], |_, _| false));
        assert!(!same_initializers(&[a.borrow()], &[b.borrow()], |_, _| false));
        assert!(!same_initializers(&[a.borrow()], &[], |_, _| false));
        assert_eq!(
            symbols("l_f", [Some("new_f"), Some("old_f")]).collect::<Vec<_>>(),
            ["l_f", "new_f", "old_f"]
        );
    }

    #[test]
    fn io_unit_init_isomorphism_handles_private_renames_and_rejects_mismatches() {
        let mk_name = |s: &str| {
            if s.is_empty() {
                Obj::<Name>::anonymous_impl()
            } else {
                Obj::<Name>::of_str(s)
            }
        };
        let mk_pair = |a: &str, b: &str| Obj::<Prod<Name, Name>>::pair(mk_name(a), mk_name(b)).erase();
        let mk_decl_info = || Obj::<IrDeclInfo>::new(Obj::<Opt<Name>>::none(), Obj::<Nat>::small(0), Obj::<Nat>::small(0));
        let mk_call_decl = |name: &str, callee: &str, str_lit: &str| {
            let empty_args = || Obj::<Array<IrArg>>::array_of(std::iter::empty());
            let expr_lit = Obj::<IrExpr>::lit(Obj::<IrLitVal>::str_(Obj::<Str>::string_of(str_lit)));
            let expr_fap = Obj::<IrExpr>::fap(mk_name(callee), empty_args());
            let ret = Obj::<IrFnBody>::ret(Obj::<IrArg>::var(Obj::<Nat>::small(1)));
            let vdecl2 = Obj::<IrFnBody>::vdecl(Obj::<Nat>::small(1), Obj::<IrType>::float(), expr_fap, ret);
            let vdecl1 = Obj::<IrFnBody>::vdecl(Obj::<Nat>::small(0), Obj::<IrType>::float(), expr_lit, vdecl2);
            Obj::<IrDecl>::fdecl(
                mk_name(name),
                Obj::<Array<IrParam>>::array_of(std::iter::empty()),
                Obj::<IrType>::float(),
                vdecl1,
                mk_decl_info(),
            )
            .erase()
        };
        let mk_two_call_decl = |name: &str, callee1: &str, callee2: &str| {
            let empty_args = || Obj::<Array<IrArg>>::array_of(std::iter::empty());
            let fap1 = Obj::<IrExpr>::fap(mk_name(callee1), empty_args());
            let fap2 = Obj::<IrExpr>::fap(mk_name(callee2), empty_args());
            let ret = Obj::<IrFnBody>::ret(Obj::<IrArg>::var(Obj::<Nat>::small(1)));
            let vdecl2 = Obj::<IrFnBody>::vdecl(Obj::<Nat>::small(1), Obj::<IrType>::float(), fap2, ret);
            let vdecl1 = Obj::<IrFnBody>::vdecl(Obj::<Nat>::small(0), Obj::<IrType>::float(), fap1, vdecl2);
            Obj::<IrDecl>::fdecl(
                mk_name(name),
                Obj::<Array<IrParam>>::array_of(std::iter::empty()),
                Obj::<IrType>::float(),
                vdecl1,
                mk_decl_info(),
            )
            .erase()
        };
        let priv_a = "_private.M.0._regBuiltin.hyg_30";
        let priv_b = "_private.M.0._regBuiltin.hyg_33";
        let helper_a = "_private.M.0._regBuiltin.hyg_30._closed_0";
        let helper_a2 = "_private.M.0._regBuiltin.hyg_30._closed_1";
        let helper_b = "_private.M.0._regBuiltin.hyg_33._closed_0";
        let nonbij_a = "_private.M.0._regBuiltin.nonbij_a";
        let nonbij_b = "_private.M.0._regBuiltin.nonbij_b";
        let shared_local = "M.sharedLocal";
        let calls_shared_a = "_private.M.0._regBuiltin.shared_a";
        let calls_shared_b = "_private.M.0._regBuiltin.shared_b";
        let pub_a = "M.initA";
        let pub_b = "M.initB";

        let da = mk_call_decl(priv_a, helper_a, "k");
        let db = mk_call_decl(priv_b, helper_b, "k");
        let ha = mk_call_decl(helper_a, "Lean.registerBuiltinDSimproc", "BitVec.reduceGetElem");
        let ha2 = mk_call_decl(helper_a2, "Lean.registerBuiltinDSimproc", "BitVec.reduceGetElem");
        let hb = mk_call_decl(helper_b, "Lean.registerBuiltinDSimproc", "BitVec.reduceGetElem");
        let hb_diff = mk_call_decl(helper_b, "Lean.registerBuiltinDSimproc", "BitVec.other");
        let d_nonbij_a = mk_two_call_decl(nonbij_a, helper_a, helper_a2);
        let d_nonbij_b = mk_two_call_decl(nonbij_b, helper_b, helper_b);
        let d_shared_call_a = mk_call_decl(calls_shared_a, shared_local, "k");
        let d_shared_call_b = mk_call_decl(calls_shared_b, shared_local, "k");
        let d_shared_ours = mk_call_decl(shared_local, "Lean.registerBuiltinDSimproc", "v1");
        let d_shared_stock_same = mk_call_decl(shared_local, "Lean.registerBuiltinDSimproc", "v1");
        let d_shared_stock_diff = mk_call_decl(shared_local, "Lean.registerBuiltinDSimproc", "v2");
        let pa = mk_call_decl(pub_a, "Lean.registerBuiltinDSimproc", "x");
        let pb = mk_call_decl(pub_b, "Lean.registerBuiltinDSimproc", "x");

        let make_checker = |use_diff: bool, stock_meta_extra: Option<&str>| {
            let mut ours_decls = FxHashMap::default();
            ours_decls.insert(OwnedSym(mk_name(priv_a)), da.borrow());
            ours_decls.insert(OwnedSym(mk_name(helper_a)), ha.borrow());
            ours_decls.insert(OwnedSym(mk_name(helper_a2)), ha2.borrow());
            ours_decls.insert(OwnedSym(mk_name(nonbij_a)), d_nonbij_a.borrow());
            ours_decls.insert(OwnedSym(mk_name(calls_shared_a)), d_shared_call_a.borrow());
            ours_decls.insert(OwnedSym(mk_name(shared_local)), d_shared_ours.borrow());
            ours_decls.insert(OwnedSym(mk_name(pub_a)), pa.borrow());
            let mut stock_decls = FxHashMap::default();
            stock_decls.insert(OwnedSym(mk_name(priv_b)), db.borrow());
            stock_decls.insert(
                OwnedSym(mk_name(helper_b)),
                if use_diff { hb_diff.borrow() } else { hb.borrow() },
            );
            stock_decls.insert(OwnedSym(mk_name(nonbij_b)), d_nonbij_b.borrow());
            stock_decls.insert(OwnedSym(mk_name(calls_shared_b)), d_shared_call_b.borrow());
            stock_decls.insert(
                OwnedSym(mk_name(shared_local)),
                if use_diff {
                    d_shared_stock_diff.borrow()
                } else {
                    d_shared_stock_same.borrow()
                },
            );
            stock_decls.insert(OwnedSym(mk_name(pub_b)), pb.borrow());
            let mut stock_meta = FxHashSet::default();
            if let Some(m) = stock_meta_extra {
                stock_meta.insert(OwnedSym(mk_name(m)));
            }
            InitChecker {
                ours_decls,
                stock_decls,
                ours_meta: FxHashSet::default(),
                stock_meta,
                ours_exports: FxHashMap::default(),
                stock_exports: FxHashMap::default(),
                ours_externs: FxHashMap::default(),
                stock_externs: FxHashMap::default(),
                ours_init_globals: FxHashSet::default(),
                stock_init_globals: FxHashSet::default(),
            }
        };

        let entry_a = mk_pair(priv_a, "");
        let entry_b = mk_pair(priv_b, "");
        let mut id = |d: Ref<'_>| d.to_owned();

        // 1. Isomorphic private IO Unit initializers with renamed private helper match.
        let checker = make_checker(false, None);
        assert!(checker.same_io_unit_entry(entry_a.borrow(), entry_b.borrow(), &mut id));

        // 2. Different literal inside reachable helper is rejected.
        let checker_diff = make_checker(true, None);
        assert!(!checker_diff.same_io_unit_entry(entry_a.borrow(), entry_b.borrow(), &mut id));

        // 3. Phase mismatch (meta vs runtime) is rejected.
        let checker_meta = make_checker(false, Some(priv_b));
        assert!(!checker_meta.same_io_unit_entry(entry_a.borrow(), entry_b.borrow(), &mut id));

        // 4. Value-initializing global (initFn != Name.anonymous) is rejected.
        let val_a = mk_pair(priv_a, "M.initFn");
        let val_b = mk_pair(priv_b, "M.initFn");
        assert!(!checker.same_io_unit_entry(val_a.borrow(), val_b.borrow(), &mut id));

        // 5. Non-private renamed initializer is rejected.
        let pub_entry_a = mk_pair(pub_a, "");
        let pub_entry_b = mk_pair(pub_b, "");
        assert!(!checker.same_io_unit_entry(pub_entry_a.borrow(), pub_entry_b.borrow(), &mut id));

        // 6. Non-bijective pairing (two distinct ours helpers onto one stock helper) is rejected.
        let nb_entry_a = mk_pair(nonbij_a, "");
        let nb_entry_b = mk_pair(nonbij_b, "");
        assert!(!checker.same_io_unit_entry(nb_entry_a.borrow(), nb_entry_b.borrow(), &mut id));

        // 7. Same-named local helper is followed: passes when bodies match, fails when they differ.
        let sh_entry_a = mk_pair(calls_shared_a, "");
        let sh_entry_b = mk_pair(calls_shared_b, "");
        assert!(checker.same_io_unit_entry(sh_entry_a.borrow(), sh_entry_b.borrow(), &mut id));
        assert!(!checker_diff.same_io_unit_entry(sh_entry_a.borrow(), sh_entry_b.borrow(), &mut id));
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
