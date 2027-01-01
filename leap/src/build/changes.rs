//! The declarations in which a module's artifact differs from an earlier one of the same module, as an importer sees
//! them that has it at a [`Level`]. If the two differ in nothing else there, such an importer sees both modules alike but
//! for these names.
//!
//! A declaration may be added, of any kind, with its entries in the tables that are asked by a declaration's name: nothing
//! that ran could call it or have found it. Of the declarations that were there, theorems, definitions and axioms may have
//! another type or value or be gone, and code may be another: what looks one of them up or runs it asks for its name. An
//! added declaration that does something when it is imported is refused.
use crate::artifact::{Artifact, Section};
use crate::env::{Const, Kind, LazyExpr, Store};
use crate::expr::{E, Expr};
use crate::name::{Name, Names};
use crate::record::{Record, Tag};
use lean_rt::obj::Ref;
use rustc_hash::{FxHashMap, FxHashSet};
use serde_json::Value;
use std::collections::BTreeSet;
use std::fmt::Debug;
use std::path::Path;

/// The extensions in which a theorem has an entry: its name, or a pair of it and the data. The last two are for a theorem
/// that holds by `rfl`.
const THEOREM_EXTS: [&str; 6] = [
    "Lean.declRangeExt", "Lean.docStringExt", "_private.Lean.OriginalConstKind.0.Lean.privateConstKindsExt",
    AXIOMS, "Lean.defeqAttr", "Lean.backwardDefeqAttr",
];
/// The extension of the axioms that a declaration depends on, by name. Lean code that gets its state gets all of them.
pub(crate) const AXIOMS: &str = "_private.Lean.Util.CollectAxioms.0.Lean.exportedAxiomsExt";
/// The extension in which a module lists the modules it uses. Only tools that check imports read it.
pub(crate) const MODULE_USES: &str = "_private.Lean.ExtraModUses.0.Lean.extraModUses";
/// The extension of a module's documentation, whose entries hold their places in the source file.
pub(crate) const MODULE_DOCS: &str = "_private.Lean.DocString.Extension.0.Lean.moduleDocExt";
const RANGES: &str = "Lean.declRangeExt";
/// The extension of the namespaces, by name. Lean code that gets its state gets all of them.
pub(crate) const NAMESPACES: &str = "_private.Lean.Namespace.0.Lean.namespacesExt";
/// Extensions of the compiler that hold the code of declarations and what follows from it, under the name of the code.
const CODE: [&str; 6] = ["Lean.IR.declMapExt", "Lean.Compiler.LCNF.baseExt", "Lean.Compiler.LCNF.monoExt", "Lean.Compiler.LCNF.impureSigExt",
    "Lean.Compiler.LCNF.specExtension", "Lean.Compiler.LCNF.UnreachableBranches.functionSummariesExt"];
/// The extension of the matchers, by name. Lean code that gets its state gets all of them.
pub(crate) const MATCHERS: &str = "Lean.Meta.Match.Extension.extension";
/// The extensions of the functions defined by recursion, by name.
const RECURSION: [&str; 4] = ["Lean.Elab.Structural.eqnInfoExt", "Lean.Meta.structuralRecArgPosExt", "Lean.Elab.WF.eqnInfoExt", "Lean.Elab.PartialFixpoint.eqnInfoExt"];
/// Extensions whose entries are kept apart, each as a whole: they may differ in any way for a module that got none of them.
const APART: [&str; 1] = [crate::elab::lean_meta::SPEC_CACHE_EXT];
/// Extensions by whose entries a declaration does something in every importer.
const EFFECTS: [&str; 3] = ["Lean.regularInitAttr", "Lean.builtinInitAttr", "Lean.exportAttr"];

/// The other extensions that have entries of declarations, each found by its declaration's name. The lists of a module as a whole are not
/// among them: its documentation, what linters say of it, the modules it uses, its package and what it has postponed.
const BY_NAME: [&str; 49] = [
    "Lean.declRangeExt", "Lean.docStringExt", "Lean.versoDocStringExt", "Lean.Linter.deprecatedAttr", "Lean.IR.declMapExt",
    "Lean.Compiler.LCNF.baseExt", "Lean.Compiler.LCNF.monoExt", "Lean.Compiler.LCNF.impureSigExt",
    "Lean.Compiler.LCNF.UnreachableBranches.functionSummariesExt",
    "_private.Lean.Compiler.LCNF.MonoTypes.0.Lean.Compiler.LCNF.trivialStructureInfoExt", "Lean.Compiler.LCNF.monoTypeExt",
    "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.impureTypeExt",
    "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.impureTrivialStructureInfoExt", "Lean.Compiler.LCNF.specExtension",
    "Lean.Compiler.LCNF.ctorLayoutExt", "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.ctorLayoutExt", "Lean.Compiler.inlineAttrs",
    "Lean.Compiler.specializeAttr", "Lean.externAttr", "Lean.Compiler.implementedByAttr", "Lean.exportAttr", "Lean.regularInitAttr",
    "Lean.builtinInitAttr", "Lean.Server.userRpcProcedures", "Lean.Meta.completionBlackListExt", "Lean.Meta.congrKindsExt", "Lean.Meta.funIndInfoExt",
    "Lean.Meta.eqnOptionsExt", "Lean.Meta.structuralRecArgPosExt", "_private.Lean.Meta.MethodSpecs.0.Lean.methodSpecsAttr", "recExt",
    "Lean.Meta.recursorAttribute", "reducibilityCore", "Lean.projectionFnInfoExt", "Lean.auxParentProjInfoExt",
    "_private.Lean.OriginalConstKind.0.Lean.privateConstKindsExt", "Lean.protectedExt", "_private.Lean.Structure.0.Lean.structureExt",
    "Lean.auxRecExt", "Lean.noConfusionExt", "_private.Lean.AuxRecursor.0.Lean.sparseCasesOnExt",
    "_private.Lean.Meta.Constructions.SparseCasesOn.0.Lean.Meta.sparseCasesOnInfoExt", "_private.Lean.Compiler.MetaAttr.0.Lean.metaExt",
    "_private.Lean.Compiler.MetaAttr.0.Lean.declMetaExt", "Lean.noncomputableExt", "Lean.Meta.matcherLikeExt", "Lean.Elab.Structural.eqnInfoExt",
    "Lean.Elab.WF.eqnInfoExt", "Lean.Elab.PartialFixpoint.eqnInfoExt",
];

/// Whether the entries of extension `ext` are those of declarations or namespaces and are only asked for by their names, unless Lean
/// code gets them whole.
pub(crate) fn is_by_name(ext: &str) -> bool {
    matches!(ext, NAMESPACES | MATCHERS) || THEOREM_EXTS.contains(&ext) || BY_NAME.contains(&ext)
}

/// What an importer has of a module: what the module exports, with all of its code, or everything (`import all`, and a file outside the
/// module system). The code is there for an importer without `meta import` too: leap finds a module's code by its name whatever the
/// import, and Lean code that asks for the code of a module that exports none gets all of it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Level { Exported, All }

/// The declarations in which two artifacts differ.
pub(crate) struct Changes {
    pub(crate) names: Names,
    /// Those that only the new one has, with the names of their code and new namespaces.
    pub(crate) added: Vec<Name>,
    /// The declarations that both have, with another type or value, or other code, and those that only the old one has.
    pub(crate) changed: Vec<Name>,
    /// The theorems that both have, with another proof and nothing else, each with the node of its old proof in the old artifact.
    pub(crate) proofs: Vec<(Name, u32)>,
    /// A declaration that both have lies elsewhere in the source file, or the module's documentation is another.
    pub(crate) moved: bool,
    /// The modules that it uses are listed otherwise.
    pub(crate) uses: bool,
    /// It has other direct imports. What an importer gets by them is its view's ([`super::views`]), and Lean code can get the list itself.
    pub(crate) imports: bool,
    /// The extensions whose entries differ.
    pub(crate) tables: BTreeSet<String>,
}

/// Whether two values of one store are the same: their terms and names are interned, so that equal ones have equal
/// numbers.
fn same(a: &impl Debug, b: &impl Debug) -> bool { format!("{a:?}") == format!("{b:?}") }

fn elements(array: Ref<'static>) -> impl Iterator<Item = Ref<'static>> { (0..array.array_size()).map(move |i| array.array_get(i)) }

/// `o` as a name, if all of it is one: a type may have constructors of a name's layout, as `Level.max` has.
fn as_name(o: Ref<'static>) -> Option<Ref<'static, lean_rt::views::Name>> {
    use lean_rt::obj::ObjKind;
    let mut at = o;
    loop {
        let (tag, [prefix, part]) = (at.object_kind(), at.ctor_fields()?) else { return None };
        let is_part = match tag {
            ObjKind::Ctor(1) => part.object_kind() == ObjKind::String,
            ObjKind::Ctor(2) => matches!(part.object_kind(), ObjKind::Scalar | ObjKind::BigNum),
            _ => false,
        };
        if !is_part { return None; }
        if prefix.is_scalar() { return if prefix.unbox() == 0 { o.downcast().ok() } else { None }; }
        at = *prefix;
    }
}

/// The declaration that an entry of a table by name is of: the entry, the first field of it, or that field's.
fn key(entry: Ref<'static>) -> Option<Ref<'static, lean_rt::views::Name>> {
    let mut at = entry;
    for _ in 0..3 {
        if let Some(name) = as_name(at) { return Some(name); }
        at = *at.ctor_fields()?.first()?;
    }
    None
}

/// `name` as one of `names`.
fn intern(names: &mut Names, name: Ref<'static, lean_rt::views::Name>) -> Name {
    lean_rt::name::name_components(name).into_iter().fold(Name::ANON, |at, part| match part {
        lean_rt::name::Comp::Str(s) => names.str(at, s),
        lean_rt::name::Comp::Num(k) => names.num(at, k),
    })
}

/// The entries that `tables` has for extension `ext`.
fn table(tables: &Tables, ext: &str) -> Option<Ref<'static>> { tables.iter().find(|(e, _)| e == ext).map(|e| e.1) }

/// The entries of a table with the names of their declarations.
fn keyed(names: &mut Names, entries: Option<Ref<'static>>) -> Vec<(Option<Name>, Ref<'static>)> {
    entries.into_iter().flat_map(elements).map(|e| (key(e).map(|name| intern(names, name)), e)).collect()
}

/// The entries of the table of extension `ext` by the names of their declarations. A table that has an entry without one, or
/// two of a name, is not by name after all.
fn by_name(names: &mut Names, ext: &str, entries: Option<Ref<'static>>) -> Result<FxHashMap<Name, Ref<'static>>, String> {
    let mut found = FxHashMap::default();
    for (name, entry) in keyed(names, entries) {
        let name = name.ok_or_else(|| format!("an entry without a name of {ext}"))?;
        if found.insert(name, entry).is_some() { return Err(format!("two entries of a name of {ext}")); }
    }
    Ok(found)
}

/// The declaration that a record is of, for the records that are only asked for by a declaration's name.
fn record_name(r: &Record) -> Option<Name> {
    match r {
        Record::Tag(_, name) | Record::Reducibility { name, scope: None, .. } | Record::Class { name, .. } | Record::Structure { name, .. }
        | Record::AuxParentProjection { name, .. } | Record::Projection { name, .. } | Record::NoConfusion { name, .. }
        | Record::SparseCasesOn { name, .. } | Record::Matcher { name, .. } | Record::CongrKinds { name, .. } | Record::FunIndInfo { name, .. }
        | Record::StructuralRec { name, .. } | Record::MethodSpecs { name, .. } | Record::DeclRanges { name, .. } => Some(*name),
        _ => None,
    }
}

/// The tables of a region of entries: each extension's, without the empty ones.
type Tables = Vec<(String, Ref<'static>)>;

fn tables(array: Ref<'static>) -> Tables {
    elements(array).map(|e| (crate::name::lean_module_text(e.field(0).downcast().expect("an extension's name")), e.field(1)))
        .filter(|(_, entries)| entries.array_size() != 0).collect()
}

/// A build of a module, opened.
pub(crate) struct Build {
    artifact: Artifact,
    header: crate::artifact::Header,
    /// The tables of its code, then those of `.olean`, `.olean.server` and `.olean.private` in both sections of entries.
    tables: Vec<Tables>,
}

impl Build {
    /// The artifact at `path`, which is named by its hash.
    pub(crate) fn open(path: &Path) -> Result<Build, String> {
        let hash = crate::artifact::of_hex(&path.file_name().and_then(|f| f.to_str()).unwrap_or_default().chars().take(64).collect::<String>())?;
        let (header, artifact) = (Artifact::header(path, &hash)?.0, Artifact::map(path, &hash)?);
        let mut found = Vec::new();
        for (section, parts) in [(Section::Ir, 1), (Section::Entries, 3), (Section::ColdEntries, 3)] {
            if !artifact.has_section(section) { found.extend((0..parts).map(|_| Vec::new())); continue; }
            let (offset, len, hash) = artifact.place(section)?;
            let root = lean_rt::region::map_section(&artifact.path, &artifact.file, offset, len, &hash).map_err(|e| format!("{e:?}"))?.root();
            if section == Section::Ir { found.push(tables(root)); } else { found.extend((0..parts).map(|part| tables(root.field(part)))); }
        }
        Ok(Build { artifact, header, tables: found })
    }

    /// The tables that an importer has at `level`. One that it doesn't have is empty.
    fn seen(&self, level: Level) -> Vec<Tables> {
        self.tables.iter().enumerate().map(|(k, t)| if level == Level::All || matches!(k, 0 | 1 | 4) { t.clone() } else { Vec::new() }).collect()
    }
}

/// How a module's constants are seen by importers without `import all`.
struct Forms { absent: FxHashSet<Name>, axioms: FxHashSet<Name> }

impl Forms {
    /// Of the module data `module`, or `None` for a module that every importer sees whole.
    fn of(names: &Names, module: &serde_json::Map<String, Value>) -> Option<Forms> {
        let visibility = &module["visibility"];
        if visibility["module"] != true || visibility["unknown"].as_array().is_some_and(|unknown| !unknown.is_empty()) { return None; }
        let named = |key: &str| visibility[key].as_array().into_iter().flatten().filter_map(|n| super::interface::lookup_name_json(names, n)).collect();
        Some(Forms { absent: named("absent"), axioms: named("axioms") })
    }
}

/// What an importer has of an artifact, but for its manifest and its kernel section.
struct Seen {
    consts: Vec<Const>,
    /// Of each constant, the kind it was declared with, and the node of its proof where the importer has that.
    declared: Vec<(u8, Option<u32>)>,
    wf: FxHashMap<Name, crate::env::WfEqnInfo>,
    structural: FxHashMap<Name, crate::env::StructuralEqnInfo>,
    records: Vec<Record>,
    entries: Vec<Tables>,
    module: serde_json::Map<String, Value>,
    is_whole: bool,
}

impl Seen {
    fn of(st: &mut Store, build: &Build, level: Level) -> Result<Seen, String> {
        let a = &build.artifact;
        let (mut consts, mut wf, mut structural) = super::const_section::read_all(st, 0, a.section(Section::Constants)?, &FxHashMap::default(), false);
        let mut declared: Vec<(u8, Option<u32>)> = consts.iter().map(|c| c.kind.tag()).zip(super::const_section::proof_nodes(a.section(Section::Constants)?)).collect();
        let mut records = crate::record_bin::decode(&mut st.names, a.section(Section::Records)?)?;
        let mut module: serde_json::Map<String, Value> = serde_json::from_slice(a.section(Section::Module)?).map_err(|e| e.to_string())?;
        let forms = if level == Level::All { None } else { Forms::of(&st.names, &module) };
        let is_whole = forms.is_none();
        if let Some(Forms { absent, axioms }) = forms {
            let mut keep = consts.iter().map(|c| !absent.contains(&c.name));
            declared.retain(|_| keep.next().expect("a constant"));
            consts.retain(|c| !absent.contains(&c.name));
            for (c, (_, proof)) in consts.iter_mut().zip(&mut declared) {
                if axioms.contains(&c.name) { c.kind = Kind::Axiom; *proof = None; }
            }
            let exported: FxHashSet<Name> = consts.iter().map(|c| c.name).collect();
            let is_as_is = |n: &Name| exported.contains(n) && !axioms.contains(n);
            wf.retain(|n, _| is_as_is(n));
            structural.retain(|n, _| is_as_is(n));
            // Lean exports none of the modules that a module uses.
            records.retain(|r| r.module_use().is_none() && !super::interface::record_is_private_only(&st.names, r, &exported));
            if let Some(visibility) = module.get_mut("visibility").and_then(Value::as_object_mut) { visibility.remove("absent"); }
            if let Some(groups) = module.get_mut("recursion").and_then(Value::as_array_mut) {
                groups.retain(|group| group.get("structural").or(group.get("wf")).and_then(Value::as_array)
                    .is_none_or(|names| names.iter().any(|n| super::interface::lookup_name_json(&st.names, n).is_some_and(|n| is_as_is(&n)))));
            }
        }
        Ok(Seen { consts, declared, wf, structural, records, entries: build.seen(if is_whole { Level::All } else { level }), module, is_whole })
    }
}

/// Compare the builds `old` and `new` of a module as an importer sees them at `level`, but for their manifests and kernel sections.
/// An error says in what else they differ.
pub(crate) fn changes(old: &Build, new: &Build, level: Level) -> Result<Changes, String> {
    let whose = |header: &crate::artifact::Header| (header.module.clone(), header.origin, header.base);
    if whose(&old.header) != whose(&new.header) { return Err("header".into()); }
    let states = |a: &Artifact| if a.has_section(Section::States) { a.section(Section::States).map(<[u8]>::to_vec) } else { Ok(Vec::new()) };
    if states(&old.artifact)? != states(&new.artifact)? { return Err("extension states".into()); }

    let mut st = Store::empty();
    let Seen { consts: old_consts, declared: old_declared, wf: old_wf, structural: old_structural, records: old_records, entries: old_entries, module: old_module, is_whole } = Seen::of(&mut st, old, level)?;
    let Seen { consts: new_consts, declared: new_declared, wf: new_wf, structural: new_structural, records: new_records, entries: new_entries, module: new_module, is_whole: is_new_whole } = Seen::of(&mut st, new, level)?;
    if is_whole != is_new_whole { return Err("whether it is in the module system".into()); }
    // Who asks a module for its code gets what it exports of it, or, if that is nothing, all of it.
    let exports_code = |entries: &[Tables]| [1, 4].map(|k| table(&entries[k], CODE[0]).is_some());
    if exports_code(&old_entries) != exports_code(&new_entries) { return Err("whether it exports code".into()); }
    let had: FxHashSet<Name> = old_consts.iter().map(|c| c.name).collect();
    let has: FxHashSet<Name> = new_consts.iter().map(|c| c.name).collect();
    let mut added: FxHashSet<Name> = has.difference(&had).copied().collect();
    let may_change = |c: &Const| matches!(c.kind, Kind::Thm { .. } | Kind::Def { .. } | Kind::Opaque { .. } | Kind::Axiom);
    let mut changed: FxHashSet<Name> = FxHashSet::default();
    let mut proofs: FxHashMap<Name, u32> = FxHashMap::default();
    for c in old_consts.iter().filter(|c| !has.contains(&c.name)) {
        if !may_change(c) { return Err(format!("a declaration is gone: {}", st.names.display(c.name))); }
        changed.insert(c.name);
    }
    let old_kept = old_consts.iter().zip(&old_declared).filter(|(c, _)| has.contains(&c.name));
    for ((a, (a_kind, node)), (b, (b_kind, _))) in old_kept.zip(new_consts.iter().zip(&new_declared).filter(|(c, _)| had.contains(&c.name))) {
        if same(a, b) && a_kind == b_kind { continue; }
        if a.name != b.name || !may_change(a) || !may_change(b) { return Err(format!("declarations, first {}", st.names.display(a.name))); }
        if let (Kind::Thm { all: a_all, .. }, Kind::Thm { all: b_all, .. }) = (&a.kind, &b.kind)
            && a.ty == b.ty && a.lparams == b.lparams && a.unsafe_ == b.unsafe_ && a_all == b_all {
            proofs.insert(a.name, node.expect("a theorem's proof"));
        } else { changed.insert(a.name); }
    }
    // A function defined by recursion can be the same term as before with another body as it was written, which is asked for by its name.
    let shown = |n: &Name| [format!("{:?} {:?}", old_wf.get(n), old_structural.get(n)), format!("{:?} {:?}", new_wf.get(n), new_structural.get(n))];
    let recursive: FxHashSet<Name> = old_wf.keys().chain(old_structural.keys()).chain(new_wf.keys()).chain(new_structural.keys()).copied().collect();
    changed.extend(recursive.into_iter().filter(|n| !added.contains(n) && { let [a, b] = shown(n); a != b }));

    let mut names = st.names;
    let mut equal = FxHashSet::default();
    let mut same_data = |a: Ref<'static>, b: Ref<'static>| a.same_plain_data(b, &mut equal);
    // The code of a declaration has names of its own too, which no constant has.
    for (old, new) in old_entries.iter().zip(&new_entries) {
        for ext in CODE {
            let (old, new) = (table(old, ext), table(new, ext));
            if old.zip(new).is_some_and(|(a, b)| same_data(a, b)) { continue; }
            let (old, new) = (by_name(&mut names, ext, old)?, by_name(&mut names, ext, new)?);
            for &name in old.keys().filter(|name| !new.contains_key(name)).chain(new.keys()) {
                if old.get(&name).zip(new.get(&name)).is_some_and(|(a, b)| same_data(*a, *b)) { continue; }
                if !old.contains_key(&name) && !had.contains(&name) { added.insert(name); } else if !added.contains(&name) { changed.insert(name); }
            }
        }
    }

    // Every importer reads how many universe parameters each instance has.
    let instances: FxHashSet<Name> = new_records.iter().filter_map(|r| if let Record::Instance { name, .. } = r { Some(*name) } else { None }).collect();
    let params = |consts: &[Const]| consts.iter().filter(|c| changed.contains(&c.name) && instances.contains(&c.name)).map(|c| (c.name, c.lparams.len())).collect::<FxHashMap<_, _>>();
    if params(&old_consts) != params(&new_consts) { return Err("an instance's universe parameters".into()); }
    // A namespace that a module opens is asked for by its name.
    let namespaces = |records: &[Record]| records.iter().filter_map(|r| if let Record::Tag(Tag::Namespace, n) = r { Some(*n) } else { None }).collect::<FxHashSet<Name>>();
    let (old_namespaces, new_namespaces) = (namespaces(&old_records), namespaces(&new_records));
    for &n in old_namespaces.symmetric_difference(&new_namespaces) {
        if had.contains(&n) || old_records.iter().any(|r| record_name(r) == Some(n)) { changed.insert(n); } else { added.insert(n); }
    }
    // A theorem whose proof alone is another, unless a table by name says something else of it: that it holds by `rfl`, or its axioms.
    let tags = |records: &[Record]| records.iter().filter_map(|r| if let Record::Tag(t @ (Tag::Defeq | Tag::BackwardDefeq), n) = r { Some((*n, *t as u8)) } else { None }).collect::<FxHashSet<_>>();
    changed.extend(tags(&old_records).symmetric_difference(&tags(&new_records)).map(|(n, _)| *n).filter(|n| proofs.contains_key(n)));
    for (old, new) in old_entries.iter().zip(&new_entries) {
        for ext in THEOREM_EXTS.iter().filter(|ext| **ext != RANGES) {
            let (old, new) = (table(old, ext), table(new, ext));
            if old.zip(new).is_some_and(|(a, b)| same_data(a, b)) { continue; }
            let (old, new) = (by_name(&mut names, ext, old)?, by_name(&mut names, ext, new)?);
            // A declaration's documentation can change without it, and its axioms with what it uses.
            changed.extend(old.keys().chain(new.keys()).filter(|n| !added.contains(n)).filter(|n| match (old.get(n), new.get(n)) {
                (Some(a), Some(b)) => !same_data(*a, *b),
                (a, b) => a.is_some() != b.is_some(),
            }));
        }
    }
    proofs.retain(|n, _| !changed.contains(n));
    let uses = |records: &[Record]| records.iter().filter(|r| r.module_use().is_some()).cloned().collect::<Vec<_>>();
    let mut other_uses = uses(&old_records) != uses(&new_records);
    let mut moved = false;
    let other = |records: Vec<Record>| records.into_iter().filter(|r| r.module_use().is_none() && !record_name(r).is_some_and(|n| added.contains(&n)
        || changed.contains(&n) && matches!(r, Record::DeclRanges { .. } | Record::Matcher { .. } | Record::Tag(Tag::Defeq | Tag::BackwardDefeq | Tag::Namespace, _)))).collect::<Vec<_>>();
    let (old_records, new_records) = (other(old_records), other(new_records));
    if old_records.len() != new_records.len() {
        let kinds = |of: &[Record], other: &[Record]| {
            let other: FxHashSet<String> = other.iter().map(|r| format!("{r:?}")).collect();
            of.iter().map(|r| (r, format!("{r:?}"))).filter(|(_, shown)| !other.contains(shown)).map(|(r, shown)| {
                let kind = shown.split([' ', '{', ',']).next().unwrap_or_default().to_owned();
                match r { Record::DeclRanges { .. } => kind, _ => record_name(r).map_or(kind.clone(), |n| format!("{kind} {}", names.display(n))) }
            }).collect::<BTreeSet<_>>()
        };
        return Err(format!("records, gone {:?}, new {:?}", kinds(&old_records, &new_records), kinds(&new_records, &old_records)));
    }
    for (a, b) in old_records.iter().zip(&new_records) {
        match (a, b) {
            (a, b) if a == b => {}
            (Record::DeclRanges { name: a, .. }, Record::DeclRanges { name: b, .. }) if a == b => moved = true,
            (a, _) => return Err(format!("records, {}", format!("{a:?}").split([' ', '{']).next().unwrap_or_default())),
        }
    }

    let other_names: FxHashSet<String> = added.iter().chain(&changed).map(|&n| crate::record::name_json(&names, n).to_string()).collect();
    // Whether a list has the same elements, in one order, but for those of declarations that differ.
    let same_list = |a: Option<&Value>, b: Option<&Value>| {
        let left = |v: Option<&Value>| v.and_then(Value::as_array).into_iter().flatten().filter(|n| !other_names.contains(&n.to_string())).cloned().collect::<Vec<_>>();
        left(a) == left(b)
    };
    // The printed names of the module's code, in the order of the table that has it, which is compared below.
    for (module, entries) in [(&old_module, &old_entries), (&new_module, &new_entries)] {
        let printed: Vec<Value> = table(&entries[0], CODE[0]).into_iter().flat_map(elements).filter_map(key).map(|name| Value::String(lean_rt::name::to_string(name))).collect();
        if module.get("ir_decls").and_then(Value::as_array).map_or(&[][..], Vec::as_slice) != printed { return Err("the list of the module's code".into()); }
    }
    for field in old_module.keys().chain(new_module.keys()).collect::<BTreeSet<_>>() {
        // Digests and summaries of what is compared here, and the header's imports.
        if field == "imports" || field == "self_digests" || field == "ir_decls" || field.ends_with("_exts") || field.ends_with("_immutable") { continue; }
        let (a, b) = (old_module.get(field), new_module.get(field));
        let equal = a == b || match field.as_str() {
            "visibility" => match (a.and_then(Value::as_object), b.and_then(Value::as_object)) {
                (Some(a), Some(b)) => a.keys().eq(b.keys()) && a.iter().all(|(k, v)| v == &b[k] || matches!(k.as_str(), "absent" | "axioms") && same_list(Some(v), b.get(k))),
                _ => false,
            },
            "partial_axioms" => same_list(a, b),
            // Groups of declarations that recurse into each other, which are asked for by the name of one.
            "recursion" => {
                let left = |v: Option<&Value>| v.and_then(Value::as_array).into_iter().flatten().filter(|group| {
                    let names = group.get("structural").or(group.get("wf")).and_then(Value::as_array);
                    !names.is_some_and(|names| names.iter().all(|n| other_names.contains(&n.to_string())))
                }).cloned().collect::<Vec<_>>();
                left(a) == left(b)
            }
            _ => false,
        };
        if !equal { return Err(format!("the module's {field}")); }
    }

    let mut differing = BTreeSet::new();
    for (old, new) in old_entries.iter().zip(&new_entries) {
        let order = |t: &Tables| t.iter().map(|(ext, _)| ext.clone()).filter(|ext| !is_by_name(ext) && ext != MODULE_USES && ext != MODULE_DOCS && !APART.contains(&ext.as_str())).collect::<Vec<_>>();
        if order(old) != order(new) { return Err("the extensions with entries".into()); }
        for ext in old.iter().chain(new).map(|(ext, _)| ext.as_str()).collect::<BTreeSet<_>>() {
            let (a, b) = (table(old, ext), table(new, ext));
            if let (Some(a), Some(b)) = (a, b) && same_data(a, b) { continue; }
            differing.insert(ext.to_owned());
            if ext == MODULE_USES { other_uses = true; continue; }
            // An entry is a text and its place. Who reads one leaves the mark of a source range.
            if ext == MODULE_DOCS { moved = true; continue; }
            if APART.contains(&ext) { continue; }
            if !is_by_name(ext) { return Err(format!("entries of {ext}")); }
            by_name(&mut names, ext, a)?;
            by_name(&mut names, ext, b)?;
            let (a, b) = (keyed(&mut names, a), keyed(&mut names, b));
            if EFFECTS.contains(&ext) && b.iter().any(|(name, _)| name.is_some_and(|n| added.contains(&n))) {
                return Err(format!("an added declaration that acts on import: {ext}"));
            }
            let may_change = ext == MATCHERS || RECURSION.contains(&ext) || THEOREM_EXTS.contains(&ext) || CODE.contains(&ext);
            let left = |t: Vec<(Option<Name>, Ref<'static>)>| t.into_iter().filter(|(name, _)| !name.is_some_and(|n| added.contains(&n) || may_change && changed.contains(&n)))
                .map(|(_, e)| e).collect::<Vec<_>>();
            let (a, b) = (left(a), left(b));
            if a.len() != b.len() { return Err(format!("entries of {ext}")); }
            for (x, y) in a.iter().zip(&b) {
                if same_data(*x, *y) { continue; }
                if ext == RANGES && same_data(x.field(0), y.field(0)) { moved = true; continue; }
                return Err(format!("entries of {ext}"));
            }
        }
    }
    let sorted = |of: FxHashSet<Name>| { let mut of: Vec<Name> = of.into_iter().collect(); of.sort_unstable_by_key(|n| n.0); of };
    let mut proofs: Vec<(Name, u32)> = proofs.into_iter().collect();
    proofs.sort_unstable_by_key(|(n, _)| n.0);
    Ok(Changes { added: sorted(added), changed: sorted(changed), proofs, names, moved, uses: other_uses, imports: old.header.direct != new.header.direct, tables: differing })
}

/// What [`changes`] says of two builds, as JSON: the declarations that were added, those that changed or are gone, the theorems with
/// another proof alone, whether something moved in the source, or the modules in use or the direct imports are others, and the
/// extensions whose entries differ; or what else differs.
pub(crate) fn shown(old: &Build, new: &Build, level: Level) -> Value {
    match changes(old, new, level) {
        Ok(c) => {
            let shown = |of: &[Name]| of.iter().map(|&n| c.names.display(n)).collect::<Vec<_>>();
            serde_json::json!({"added": shown(&c.added), "changed": shown(&c.changed), "proofs": c.proofs.iter().map(|(n, _)| c.names.display(*n)).collect::<Vec<_>>(),
                "moved": c.moved, "uses": c.uses, "imports": c.imports, "tables": c.tables})
        }
        Err(e) => serde_json::json!({"differs": e}),
    }
}

/// Whether two terms are equal but for the numbers of hidden binder names, which the digests leave out too.
fn equal_but_numbers(st: &Store, a: Expr, b: Expr, known: &mut FxHashSet<(Expr, Expr)>) -> bool {
    if a == b || known.contains(&(a, b)) { return true; }
    let hidden = |n: Name| st.names.has_macro_scopes(n).then(|| st.names.erase_macro_scopes(n));
    let name = |n: Name, m: Name| n == m || hidden(n).is_some_and(|n| hidden(m) == Some(n));
    let mut eq = |x, y| equal_but_numbers(st, x, y, known);
    let equal = match (st.get(a), st.get(b)) {
        (E::App(f, x), E::App(g, y)) => eq(f, g) && eq(x, y),
        (E::Lam(n, i, t, x), E::Lam(m, j, u, y)) | (E::Pi(n, i, t, x), E::Pi(m, j, u, y)) => name(n, m) && i == j && eq(t, u) && eq(x, y),
        (E::Let(n, t, v, x, d), E::Let(m, u, w, y, e)) => name(n, m) && d == e && eq(t, u) && eq(v, w) && eq(x, y),
        (E::Proj(n, i, x), E::Proj(m, j, y)) => n == m && i == j && eq(x, y),
        (E::MData(k, x), E::MData(l, y)) => k == l && eq(x, y),
        _ => false,
    };
    if equal { known.insert((a, b)); }
    equal
}

/// Where two terms first differ in more than the numbers of hidden binders: the functions and binders on the way there, and both subterms' heads.
fn first_difference(st: &Store, a: Expr, b: Expr, known: &mut FxHashSet<(Expr, Expr)>, path: &mut String) -> Option<String> {
    if equal_but_numbers(st, a, b, known) { return None; }
    let hidden = |n: Name| st.names.has_macro_scopes(n).then(|| st.names.erase_macro_scopes(n));
    let name = |n: Name, m: Name| n == m || hidden(n).is_some_and(|n| hidden(m) == Some(n));
    let show = |e: Expr| {
        let (head, args) = st.app_args(e);
        let head = match st.get(head) {
            E::Const(n, us) => format!("{}.{{{}}}", st.names.display(n), st.lv.list_get(us).len()),
            E::Lam(n, i, ..) => format!("fun {} {i:?}", st.names.display(n)),
            E::Pi(n, i, ..) => format!("forall {} {i:?}", st.names.display(n)),
            E::Let(n, ..) => format!("let {}", st.names.display(n)),
            E::MData(kv, _) => format!("mdata {:?}", st.kv_entries(kv).iter().map(|(k, _)| st.names.display(*k).to_string()).collect::<Vec<_>>()),
            other => format!("{other:?}"),
        };
        format!("{head} /{}", args.len())
    };
    let depth = path.len();
    let ((f, xs), (g, ys)) = (st.app_args(a), st.app_args(b));
    let mut below: Vec<(String, Expr, Expr)> = Vec::new();
    if !xs.is_empty() && xs.len() == ys.len() && equal_but_numbers(st, f, g, known) {
        let head = show(f);
        let head = head.split(['.', ' ']).filter(|part| !part.starts_with(['{', '/'])).next_back().unwrap_or_default().to_owned();
        below.extend(xs.iter().zip(&ys).enumerate().map(|(i, (x, y))| (format!("{head}#{i} "), *x, *y)));
    }
    match (st.get(a), st.get(b)) {
        (E::Lam(n, i, t, x), E::Lam(m, j, u, y)) | (E::Pi(n, i, t, x), E::Pi(m, j, u, y)) if name(n, m) && i == j => below.extend([("type ".into(), t, u), ("body ".into(), x, y)]),
        (E::Let(n, t, v, x, d), E::Let(m, u, w, y, e)) if name(n, m) && d == e => below.extend([("type ".into(), t, u), ("value ".into(), v, w), ("body ".into(), x, y)]),
        (E::MData(k, x), E::MData(l, y)) if k == l => below.push(("mdata ".into(), x, y)),
        (E::Proj(n, i, x), E::Proj(m, j, y)) if n == m && i == j => below.push(("proj ".into(), x, y)),
        _ => {}
    }
    for (step, x, y) in below {
        path.push_str(&step);
        let found = first_difference(st, x, y, known, path);
        path.truncate(depth);
        if found.is_some() { return found; }
    }
    Some(format!("{path}: {} || {}", show(a), show(b)))
}

/// An entry as text of limited length: names, strings and numbers as they are, other objects as their constructor's number and fields.
fn entry_text(entry: Ref<'static>) -> String {
    use lean_rt::obj::ObjKind;
    use std::fmt::Write;
    fn go(o: Ref<'static>, depth: usize, out: &mut String) {
        if out.len() > 2000 || depth == 0 { return out.push('…'); }
        if o.is_scalar() { return write!(out, "{}", o.unbox()).expect("a string"); }
        if let Some(name) = as_name(o) { return out.push_str(&lean_rt::name::to_string(name)); }
        match o.object_kind() {
            ObjKind::Ctor(tag) => {
                write!(out, "({tag}").expect("a string");
                for field in o.ctor_fields().unwrap_or_default() { out.push(' '); go(*field, depth - 1, out); }
                out.push(')');
            }
            ObjKind::Array => {
                out.push('[');
                for (i, e) in elements(o).enumerate() { if i > 0 { out.push(' '); } go(e, depth - 1, out); }
                out.push(']');
            }
            ObjKind::String => write!(out, "{:?}", o.str()).expect("a string"),
            other => write!(out, "<{other:?}>").expect("a string"),
        }
    }
    let mut out = String::new();
    go(entry, 24, &mut out);
    out
}

/// What importers without `import all` see otherwise in the build `new` than in `old`, for finding out why the public digests of two
/// builds of one source differ ([`super::interface::SelfDigests`]): each constant with the part of it and the first place, and the kinds of records
/// (of each simp or `grind` set), the tables and leap's own lists with their first entries that differ.
/// Orders that the digests leave out are no difference.
fn seen_otherwise(old: &Build, new: &Build) -> Result<Value, String> {
    let mut st = Store::empty();
    let (old, new) = (Seen::of(&mut st, old, Level::Exported)?, Seen::of(&mut st, new, Level::Exported)?);
    let has: FxHashMap<Name, (&Const, u8)> = new.consts.iter().zip(&new.declared).map(|(c, (kind, _))| (c.name, (c, *kind))).collect();
    let had: FxHashSet<Name> = old.consts.iter().map(|c| c.name).collect();
    let mut known = FxHashSet::default();
    let group = |k: &Kind| match k { Kind::Thm { all, .. } | Kind::Def { all, .. } | Kind::Opaque { all, .. } => format!("{all:?}"), _ => String::new() };
    let mut constants: std::collections::BTreeMap<String, String> = new.consts.iter().filter(|c| !had.contains(&c.name)).map(|c| (st.names.display(c.name).to_string(), "added".into())).collect();
    for (c, (declared, _)) in old.consts.iter().zip(&old.declared) {
        let mut equal = |a, b| equal_but_numbers(&st, a, b, &mut known);
        let part = match has.get(&c.name) {
            None => "gone",
            Some((_, kind)) if declared != kind => "kind",
            Some((d, _)) if group(&c.kind) != group(&d.kind) => "group",
            Some((d, _)) if c.lparams != d.lparams || c.unsafe_ != d.unsafe_ || !equal(c.ty, d.ty) => "statement",
            Some((d, _)) => match (&c.kind, &d.kind) {
                (Kind::Thm { value: LazyExpr::Ready(v), .. }, Kind::Thm { value: LazyExpr::Ready(w), .. }) => if equal(*v, *w) { continue } else { "proof" },
                (Kind::Def { value: v, hints, partial, .. }, Kind::Def { value: w, hints: i, partial: q, .. }) if same(hints, i) && partial == q && equal(*v, *w) => continue,
                (Kind::Opaque { value: v, .. }, Kind::Opaque { value: w, .. }) if equal(*v, *w) => continue,
                (Kind::Rec { rules: r, .. }, Kind::Rec { rules: s, .. })
                    if r.len() == s.len() && r.iter().zip(s).all(|(x, y)| x.ctor == y.ctor && x.nfields == y.nfields && equal(x.rhs, y.rhs)) => continue,
                (k, l) if same(k, l) => continue,
                _ => "value",
            },
        };
        let terms = |c: &Const| [Some(c.ty), match &c.kind {
            Kind::Thm { value: LazyExpr::Ready(v), .. } | Kind::Def { value: v, .. } | Kind::Opaque { value: v, .. } => Some(*v),
            _ => None,
        }];
        let place = has.get(&c.name).and_then(|(d, _)| terms(c).into_iter().zip(terms(d)).find_map(|(a, b)| first_difference(&st, a?, b?, &mut known, &mut String::new())));
        constants.insert(st.names.display(c.name).to_string(), format!("{part} {}", place.unwrap_or_default()));
    }
    // What the equations of a recursive function are made of.
    for name in old.wf.keys().chain(new.wf.keys()) {
        let mut equal = |a, b| equal_but_numbers(&st, a, b, &mut known);
        let rest = |i: &crate::env::WfEqnInfo| format!("{:?}", (&i.lparams, &i.decl_names, i.non_rec, i.num_fixed, &i.perms, &i.rev_deps));
        if !old.wf.get(name).zip(new.wf.get(name)).is_some_and(|(a, b)| equal(a.ty, b.ty) && equal(a.value, b.value) && rest(a) == rest(b)) {
            constants.entry(st.names.display(*name).to_string()).or_insert_with(|| "equations".into());
        }
    }
    for name in old.structural.keys().chain(new.structural.keys()) {
        let mut equal = |a, b| equal_but_numbers(&st, a, b, &mut known);
        let rest = |i: &crate::env::StructuralEqnInfo| format!("{:?}", (&i.lparams, &i.decl_names, i.rec_arg_pos, i.num_fixed, &i.perms, &i.rev_deps));
        if !old.structural.get(name).zip(new.structural.get(name)).is_some_and(|(a, b)| equal(a.ty, b.ty) && equal(a.value, b.value) && rest(a) == rest(b)) {
            constants.entry(st.names.display(*name).to_string()).or_insert_with(|| "equations".into());
        }
    }
    let names = &st.names;
    let of_kind = |records: &[Record]| {
        let mut kinds: std::collections::BTreeMap<String, (bool, Vec<String>)> = Default::default();
        for r in records {
            let kind = format!("{r:?}");
            let kind = kind.split([' ', '(']).next().unwrap_or_default();
            let set = super::interface::record_set(r).map(|set| names.display(set).to_string());
            let is_ordered = super::interface::is_ordered(r);
            kinds.entry(set.map_or(kind.to_owned(), |set| format!("{kind} {set}"))).or_insert((is_ordered, Vec::new())).1.push(r.to_json(names).to_string());
        }
        for (_, texts) in kinds.values_mut().filter(|(is_ordered, _)| !is_ordered) { texts.sort_unstable(); texts.dedup(); }
        kinds
    };
    let (had, has) = (of_kind(&old.records), of_kind(&new.records));
    let mut records = std::collections::BTreeMap::new();
    for kind in had.keys().chain(has.keys()) {
        let [a, b] = [&had, &has].map(|kinds| kinds.get(kind).map_or(&[][..], |(_, texts)| texts));
        let k = a.iter().zip(b).position(|(a, b)| a != b).unwrap_or(a.len().min(b.len()));
        if k < a.len().max(b.len()) { records.insert(kind, [a.get(k), b.get(k)]); }
    }
    let mut equal = FxHashSet::default();
    let mut tables = std::collections::BTreeMap::new();
    for (old, new) in old.entries.iter().zip(&new.entries).skip(1) {
        for ext in old.iter().chain(new).map(|(ext, _)| ext) {
            // The digests have the kinds of the constants in its place.
            if *ext == crate::name::module_text(super::interface::PRIVATE_CONST_KINDS_EXT) { continue; }
            let entries = [old, new].map(|tables| table(tables, ext).into_iter().flat_map(elements).collect::<Vec<_>>());
            let [old, new] = &entries;
            let k = old.iter().zip(new).position(|(a, b)| !a.same_plain_data(*b, &mut equal)).unwrap_or(old.len().min(new.len()));
            if k < old.len().max(new.len()) { tables.insert(ext.clone(), entries.map(|e| e.get(k).map(|e| entry_text(*e)))); }
        }
    }
    // leap's own lists: the parser entries, the groups of recursive functions, the partial functions.
    let mut lists = std::collections::BTreeMap::new();
    for list in ["parser", "recursion", "partial_axioms"] {
        let [a, b] = [&old, &new].map(|build| {
            let mut entries: Vec<String> = build.module.get(list).and_then(Value::as_array).into_iter().flatten().map(Value::to_string).collect();
            if list != "parser" { entries.sort_unstable(); }
            entries
        });
        let k = a.iter().zip(&b).position(|(a, b)| a != b).unwrap_or(a.len().min(b.len()));
        if k < a.len().max(b.len()) { lists.insert(list, [a.get(k).cloned(), b.get(k).cloned()]); }
    }
    Ok(serde_json::json!({"constants": constants, "records": records, "tables": tables, "lists": lists}))
}

/// `artifact-interface`: for each line `OLD NEW` of the input, two artifacts of a module, a line of JSON: whether their public digests are the
/// same, what importers see otherwise ([`seen_otherwise`]), which regions of tables have other digests (alone, if they have the same big numbers
/// in other numbers of copies), and which modules (whether exported, whether for code) only one of them says it uses.
pub(crate) fn interface_command() {
    for pair in std::io::stdin().lines().map(|l| l.expect("a line")) {
        let (old, new) = pair.split_once(' ').expect("two artifacts");
        let [old, new] = [old, new].map(|path| Build::open(Path::new(path)).expect("an artifact"));
        let digest = |build: &Build| {
            let module: super::module_data::ModuleData = crate::json::from_slice_deep(build.artifact.section(Section::Module).expect("module data")).expect("module data");
            module.self_digests.expect("digests").pub_hash
        };
        let uses = |build: &Build| -> BTreeSet<(String, bool, bool)> {
            let mut names = crate::name::Names::new();
            let records = crate::record_bin::decode(&mut names, build.artifact.section(Section::Records).expect("records")).expect("records");
            records.iter().filter_map(Record::module_use).map(|(module, exported, meta)| (names.display(module).to_string(), exported, meta)).collect()
        };
        let (had, has) = (uses(&old), uses(&new));
        // By the digest's own functions, for what the comparison doesn't show.
        let tables = |build: &Build, section| build.artifact.has_section(section)
            .then(|| super::interface::exported_entries_hash(build.artifact.section(section).expect("tables")).expect("tables"));
        let parts: Vec<&str> = [("tables", Section::Entries), ("cold tables", Section::ColdEntries)].into_iter()
            .filter(|(_, section)| tables(&old, *section) != tables(&new, *section)).map(|(part, _)| part).collect();
        let differs = seen_otherwise(&old, &new).unwrap_or_else(|e| serde_json::json!({"error": e}));
        println!("{}", serde_json::json!({"module": new.header.module, "same": digest(&old) == digest(&new), "differs": differs, "parts": parts, "uses": had.symmetric_difference(&has).collect::<Vec<_>>()}));
    }
}

/// `artifact-changes`: for each line `OLD NEW` of the input, two artifacts of a module, a line of JSON: at each [`Level`] what differs
/// ([`shown`]). `interface` says whether the artifacts name the same digest of that level ([`super::interface::SelfDigests`]).
pub(crate) fn command() {
    let digests = |build: &Build| {
        let module: super::module_data::ModuleData = crate::json::from_slice_deep(build.artifact.section(Section::Module).expect("module data")).expect("module data");
        let digests = module.self_digests.expect("digests");
        [digests.meta_hash, digests.all_hash]
    };
    for pair in std::io::stdin().lines().map(|l| l.expect("a line")) {
        let (old, new) = pair.split_once(' ').expect("two artifacts");
        let [old, new] = [old, new].map(|path| Build::open(Path::new(path)).expect("an artifact"));
        let same = digests(&old).into_iter().zip(digests(&new)).map(|(a, b)| a == b).collect::<Vec<_>>();
        let at = |level| { let mut at = shown(&old, &new, level); at["interface"] = same[level as usize].into(); at };
        println!("{}", serde_json::json!({"exported": at(Level::Exported), "all": at(Level::All)}));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_rt::obj::{Any, Obj};

    #[test]
    fn an_entry_of_another_shape_has_no_name() {
        let name = || lean_rt::name::mk_str(lean_rt::name::mk_str(Obj::<Any>::scalar(0).downcast().expect("the anonymous name"), "a"), "b").erase();
        let shown = |entry: &Obj| {
            // The entries of an artifact live as long as the process.
            let entry: Ref<'static> = Box::leak(Box::new(entry.clone())).borrow();
            key(entry).map(lean_rt::name::to_string)
        };
        assert_eq!(shown(&name()).as_deref(), Some("a.b"));
        assert_eq!(shown(&Obj::ctor(0, [Obj::ctor(0, [name()], 0), Obj::scalar(0)], 0)).as_deref(), Some("a.b"));
        // A Verso module's documentation begins with an array.
        for other in [Obj::scalar(3), Obj::string("a").erase(), Obj::ctor(0, [Obj::array([name()].into_iter())], 0), Obj::array([name()].into_iter())] {
            assert_eq!(shown(&other), None);
        }
    }

    #[test]
    fn whole_lists_are_not_by_name() {
        for ext in BY_NAME { assert!(crate::elab::lean_meta::ignores_imported_entries(ext), "{ext}"); }
        for ext in [MODULE_DOCS, MODULE_USES, "Lean.Linter.lintLogExt", "_private.Lean.DocString.Extension.0.Lean.versoModuleDocExt"] { assert!(!is_by_name(ext), "{ext}"); }
    }
}
