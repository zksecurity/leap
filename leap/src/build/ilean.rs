//! Pure-Rust `.ilean` v6 collector, serializer, and artifact section codec for `leap build`.
//!
//! Mirrors Lean 4.37's `Lean.Server.findModuleRefs (localVars := false)`, `toLspModuleRefs`, and
//! `Lean.Server.Ilean` (`Lean/Server/References.lean`, `Lean/Data/Lsp/Internal.lean`, and
//! `Lean.Elab.Frontend.runFrontend` in `Lean/Elab/Frontend.lean`). Each command's references and
//! `FVarAliasInfo` pairs are extracted from its completed `CommandInfo` right before it is dropped,
//! so no `InfoTree`s are retained across commands.
#![forbid(unsafe_code)]

use crate::artifact::{Artifact, Hash, Section};
use crate::elab::Elab;
use crate::elab::lean_meta::{CommandInfo, expr_handle_with_tag, expr_tags};
use crate::expr::E;
use crate::lsp::file_map::FileMap;
use crate::lsp::protocol::Position;
use crate::meta::Meta;
use crate::parse::stx::Stx;
use crate::record::Record;
use lean_rt::name::Comp;
use lean_rt::obj::{Any, Ref};
use lean_rt::views::{self as lean, InfoTreeView, InfoView, PartialContextInfoView, PersistentArrayNodeView, SourceInfoView, SyntaxView};
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::BTreeMap;
use std::path::Path;
use std::rc::Rc;

/// Half-open UTF-16 LSP range (`(start_line, start_char, end_line, end_char)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct LspRange {
    start_line: u32,
    start_char: u32,
    end_line: u32,
    end_char: u32,
}

impl LspRange {
    fn from_bytes(fm: &FileMap, (start, end): (usize, usize)) -> Self {
        let Position { line: start_line, character: start_char } = fm.utf8_to_lsp(start);
        let Position { line: end_line, character: end_char } = fm.utf8_to_lsp(end);
        Self { start_line, start_char, end_line, end_char }
    }
}

/// The text of a name, which many references share.
type Text = Rc<str>;

/// The name of a free variable. Only which ones are the same matters: none is written.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum FVarName {
    /// `_uniq.N`, as nearly all are.
    Unique(u64),
    Other(Text),
}

impl FVarName {
    fn of(name: Ref<'_, lean::Name>) -> Self {
        if let lean::NameView::Num(n) = name.view()
            && let lean::NameView::Str(s) = n.pre().view()
            && s.str().as_str() == "_uniq"
            && matches!(s.pre().view(), lean::NameView::Anonymous)
            && let Some(i) = n.i().small()
        {
            return Self::Unique(i as u64);
        }
        Self::Other(lean_name_to_string(name).into())
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum RawIdent {
    /// By its number in [`Constants`].
    Const(u32),
    FVar(FVarName),
}

/// The constants referred to, each once: its module and its name.
#[derive(Default)]
struct Constants {
    texts: Vec<(Text, Text)>,
    numbers: FxHashMap<(Text, Text), u32>,
}

impl Constants {
    fn number(&mut self, module: Text, name: Text) -> RawIdent {
        let texts = &mut self.texts;
        RawIdent::Const(*self.numbers.entry((module, name)).or_insert_with_key(|key| {
            texts.push(key.clone());
            texts.len() as u32 - 1
        }))
    }
}

/// The bytes of the file that a reference's syntax takes, from the start to the end, each where a character starts or at the end of the file:
/// so they are the same, and order, as their [`LspRange`]s.
type ByteRange = (usize, usize);

#[derive(Clone, Debug)]
struct RawRef {
    ident: RawIdent,
    range: ByteRange,
    parent_decl: Option<Text>,
    is_binder: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct RefLoc {
    range: ByteRange,
    parent_decl: Option<Text>,
}

#[derive(Clone, Debug, Default)]
struct RefInfo {
    definition: Option<RefLoc>,
    usages: Vec<RefLoc>,
}

impl RefInfo {
    fn add_ref(&mut self, loc: RefLoc, is_binder: bool) {
        if is_binder {
            if self.definition.is_none() {
                self.definition = Some(loc);
            }
        } else {
            self.usages.push(loc);
        }
    }
}

/// One explicit import statement from a module header (`Lean.Lsp.ImportInfo`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct DirectImport {
    pub(crate) module: String,
    pub(crate) is_private: bool,
    pub(crate) is_all: bool,
    pub(crate) is_meta: bool,
}

/// Extract `directImports` from a parsed module header matching `headerToImports (includeInit := false)`.
pub(crate) fn collect_header_imports(names: &crate::name::Names, header: &Stx) -> Vec<DirectImport> {
    let a = header.args();
    let is_module = a.first().is_some_and(|m| !m.args().is_empty());
    let mut out = Vec::new();
    for i in a.get(2).map(Stx::args).unwrap_or_default() {
        if let Some(m) = i.args().iter().find_map(|x| if let Stx::Ident(_, _, m, _) = x { Some(*m) } else { None }) {
            let present = |index: usize| i.args().get(index).is_some_and(|p: &Stx| !p.args().is_empty());
            let is_exported = !is_module || present(0);
            out.push(DirectImport {
                module: native_name_to_string(names, m),
                is_private: !is_exported,
                is_all: present(3),
                is_meta: present(1),
            });
        }
    }
    out
}

/// Streaming per-module `.ilean` v6 reference collector.
pub(crate) struct IleanCollector {
    module_name: Text,
    file_map: FileMap,
    direct_imports: Vec<DirectImport>,
    raw_refs: Vec<RawRef>,
    fvar_aliases: Vec<(FVarName, FVarName)>,
    constants: Constants,
    /// Those that the command at hand refers to. The next command can give a name another number.
    of_command: FxHashMap<crate::name::Name, RawIdent>,
    /// The names of the modules that declare constants referred to, by their numbers.
    modules: FxHashMap<u32, Text>,
}

impl IleanCollector {
    pub(crate) fn new(module_name: String, source_text: &str, direct_imports: Vec<DirectImport>) -> Self {
        Self {
            module_name: module_name.into(),
            file_map: FileMap::new(source_text),
            direct_imports,
            raw_refs: Vec::new(),
            fvar_aliases: Vec::new(),
            constants: Constants::default(),
            of_command: FxHashMap::default(),
            modules: FxHashMap::default(),
        }
    }

    /// Extract all references and `FVarAliasInfo` pairs from one command's `CommandInfo`.
    pub(crate) fn collect_command(&mut self, elab: &Elab<Meta>, info: &CommandInfo) {
        self.of_command.clear();
        let trees = info.complete();
        for tree in trees.borrow().iter() {
            self.visit_tree(elab, tree, None);
        }
    }

    fn visit_tree(&mut self, elab: &Elab<Meta>, tree: Ref<'_, lean::InfoTree>, parent_decl: Option<&Text>) {
        match tree.view() {
            InfoTreeView::Context(ctx) => {
                match ctx.i().view() {
                    PartialContextInfoView::CommandCtx(_) | PartialContextInfoView::AutoImplicitCtx(_) => {
                        self.visit_tree(elab, ctx.t(), parent_decl);
                    }
                    PartialContextInfoView::ParentDeclCtx(p) => {
                        let name = lean_name_to_string(p.parent_decl()).into();
                        self.visit_tree(elab, ctx.t(), Some(&name));
                    }
                }
            }
            InfoTreeView::Node(node) => {
                let children = node.children();
                self.visit_pa_node(elab, children.root(), parent_decl);
                for child in children.tail().iter() {
                    self.visit_tree(elab, child, parent_decl);
                }
                self.visit_info(elab, node.i(), parent_decl);
            }
            InfoTreeView::Hole(_) => {}
        }
    }

    fn visit_pa_node(
        &mut self,
        elab: &Elab<Meta>,
        node: Ref<'_, lean::PersistentArrayNode<lean::InfoTree>>,
        parent_decl: Option<&Text>,
    ) {
        match node.view() {
            PersistentArrayNodeView::Node(n) => {
                for child in n.cs().iter() {
                    self.visit_pa_node(elab, child, parent_decl);
                }
            }
            PersistentArrayNodeView::Leaf(l) => {
                for child in l.vs().iter() {
                    self.visit_tree(elab, child, parent_decl);
                }
            }
        }
    }

    fn visit_info(&mut self, elab: &Elab<Meta>, info: Ref<'_, lean::Info>, parent_decl: Option<&Text>) {
        match info.view() {
            InfoView::OfFVarAliasInfo(ai) => {
                self.fvar_aliases.push((FVarName::of(ai.i().id_()), FVarName::of(ai.i().base_id())));
            }
            InfoView::OfTermInfo(ti) => {
                let ti = ti.i();
                let Some(range) = original_canonical_range(ti.to_elab_info().stx()) else {
                    return;
                };
                let Some(ident) = self.expr_ident(elab, ti.expr()) else {
                    return;
                };
                self.raw_refs.push(RawRef {
                    ident,
                    range: self.within_text(range),
                    parent_decl: parent_decl.cloned(),
                    is_binder: ti.is_binder(),
                });
            }
            InfoView::OfFieldInfo(fi) => {
                let fi = fi.i();
                let Some(range) = original_canonical_range(fi.stx()) else {
                    return;
                };
                let ident = self.const_ident_from_lean_name(elab, fi.proj_name());
                self.raw_refs.push(RawRef {
                    ident,
                    range: self.within_text(range),
                    parent_decl: parent_decl.cloned(),
                    is_binder: false,
                });
            }
            InfoView::OfOptionInfo(oi) => {
                let o: Ref<'_, Any> = oi.i();
                let Ok(stx) = o.field(0).downcast::<lean::Syntax>() else { return };
                let Some(range) = original_canonical_range(stx) else { return };
                let Ok(decl_name) = o.field(2).downcast::<lean::Name>() else { return };
                let ident = self.const_ident_from_lean_name(elab, decl_name);
                self.raw_refs.push(RawRef {
                    ident,
                    range: self.within_text(range),
                    parent_decl: parent_decl.cloned(),
                    is_binder: false,
                });
            }
            InfoView::OfDocElabInfo(dei) => {
                let o: Ref<'_, Any> = dei.i();
                let Ok(stx) = o.field(0).field(1).downcast::<lean::Syntax>() else { return };
                let Some(range) = original_canonical_range(stx) else { return };
                let Ok(decl_name) = o.field(1).downcast::<lean::Name>() else { return };
                let ident = self.const_ident_from_lean_name(elab, decl_name);
                self.raw_refs.push(RawRef {
                    ident,
                    range: self.within_text(range),
                    parent_decl: parent_decl.cloned(),
                    is_binder: false,
                });
            }
            _ => {}
        }
    }

    /// An elaborator can give any position to its syntax: one in the middle of a character or past the end is the one before it in the
    /// file, as in an [`LspRange`].
    fn within_text(&self, (start, end): (usize, usize)) -> ByteRange {
        let text = self.file_map.text();
        (text.floor_char_boundary(start), text.floor_char_boundary(end))
    }

    fn expr_ident(&mut self, elab: &Elab<Meta>, expr: Ref<'_, lean::Expr>) -> Option<RawIdent> {
        let raw = expr.erase();
        if raw.is_scalar() {
            return None;
        }
        if let Some(id) = expr_handle_with_tag(raw, expr_tags::CONST) {
            return match elab.m.st.get(id) {
                E::Const(n, _) => Some(self.const_ident_from_native_name(elab, n)),
                _ => None,
            };
        }
        // `CommandInfo` is always frozen (`info::Conv::stable_expr` only keeps `K_EXPR` handles with
        // `!has_any_mvar && !has_fvar`), so every fvar is already a materialized Lean `Expr.fvar`
        // whose name matches `FVarAliasInfo` in the same conversion.
        debug_assert!(
            expr_handle_with_tag(raw, expr_tags::FVAR).is_none(),
            "frozen CommandInfo must not retain K_EXPR fvar handles"
        );
        if raw.is_external() {
            return None;
        }
        match raw.obj_tag() {
            expr_tags::CONST => {
                let name = raw.field(0).downcast::<lean::Name>().ok()?;
                Some(self.const_ident_from_lean_name(elab, name))
            }
            expr_tags::FVAR => {
                let id = raw.field(0).downcast::<lean::Name>().ok()?;
                Some(RawIdent::FVar(FVarName::of(id)))
            }
            _ => None,
        }
    }

    fn const_ident_from_lean_name(&mut self, elab: &Elab<Meta>, name: Ref<'_, lean::Name>) -> RawIdent {
        match lookup_native_name(&elab.m.st.names, name) {
            Some(native) => self.const_ident_from_native_name(elab, native),
            None => self.constants.number(self.module_name.clone(), lean_name_to_string(name).into()),
        }
    }

    fn const_ident_from_native_name(&mut self, elab: &Elab<Meta>, name: crate::name::Name) -> RawIdent {
        if let Some(ident) = self.of_command.get(&name) { return ident.clone(); }
        let names = &elab.m.st.names;
        let module = match declaring_module(elab, name) {
            Some((modules, m)) => self.modules.entry(m).or_insert_with(|| native_name_to_string(names, modules.name(m)).into()).clone(),
            None => self.module_name.clone(),
        };
        let ident = self.constants.number(module, native_name_to_string(names, name).into());
        self.of_command.insert(name, ident.clone());
        ident
    }

    /// Finalize references (`combineIdents` + `dedupReferences` + drop local `fvar`s), attach
    /// `DeclRanges` for referenced parent declarations, and serialize as `.ilean` v6 JSON bytes.
    pub(crate) fn finish(self, names: &crate::name::Names, entries: &[Record]) -> Vec<u8> {
        let mut decl_ranges: FxHashMap<String, [u32; 8]> = FxHashMap::default();
        for rec in entries {
            if let Record::DeclRanges { name, range: r, selection: s } = rec {
                decl_ranges.insert(
                    native_name_to_string(names, *name),
                    [
                        r[0].saturating_sub(1),
                        r[2],
                        r[3].saturating_sub(1),
                        r[5],
                        s[0].saturating_sub(1),
                        s[2],
                        s[3].saturating_sub(1),
                        s[5],
                    ],
                );
            }
        }
        build_ilean_json(&self.module_name, &self.direct_imports, &self.constants.texts, self.raw_refs, self.fvar_aliases, &decl_ranges, |range| LspRange::from_bytes(&self.file_map, range))
    }
}

/// The imported module that declares `name` (`Lean.Server.getModuleContainingDecl?`), if one does.
fn declaring_module(elab: &Elab<Meta>, name: crate::name::Name) -> Option<(&crate::modules::Modules, u32)> {
    let modules = elab.m.modules.as_ref()?;
    let idx = match elab.m.resolve(name) {
        Some(crate::meta::Resolved::Aux(_)) => return None,
        Some(crate::meta::Resolved::Indexed { i, .. }) => i,
        None => elab.m.env.unseen_index_of(name)?,
    };
    let loaded = modules.current.map(|cur| modules.loaded(cur));
    let owner = modules
        .holders(loaded.as_ref(), idx)
        .find(|&m| m != crate::info::ALWAYS && Some(m) != modules.current)?;
    Some((modules, owner))
}

/// Non-mutating lookup of a Lean `Name` in Leap's `Names` interner.
fn lookup_native_name(names: &crate::name::Names, name: Ref<'_, lean::Name>) -> Option<crate::name::Name> {
    let mut parts: smallvec::SmallVec<[lean::NameView<'_>; 8]> = smallvec::SmallVec::new();
    let mut cur = name;
    loop {
        match cur.view() {
            lean::NameView::Anonymous => break,
            v @ lean::NameView::Str(s) => {
                parts.push(v);
                cur = s.pre();
            }
            v @ lean::NameView::Num(n) => {
                parts.push(v);
                cur = n.pre();
            }
        }
    }
    let mut acc = crate::name::Name::ANON;
    for part in parts.into_iter().rev() {
        acc = match part {
            lean::NameView::Str(s) => names.find_str(acc, s.str().as_str())?,
            lean::NameView::Num(n) => names.find(acc, crate::name::Part::Num(n.i().small()? as u64))?,
            lean::NameView::Anonymous => acc,
        };
    }
    Some(acc)
}

/// Lean's `Name.toString` of the name with these components.
fn name_text(parts: &[Comp<'_>]) -> String {
    if parts.is_empty() { return "[anonymous]".into(); }
    // An inaccessible name, one with macro scopes and the delaborator's pseudo-syntax are never escaped.
    let last = parts.iter().rev().find_map(|p| if let Comp::Str(s) = p { Some(*s) } else { None });
    let plain = last.is_some_and(|s| s.contains('✝') || s == "_inaccessible" || s == "_hyg")
        || matches!(parts, [Comp::Str("_")]) || matches!(parts[0], Comp::Str(s) if s.starts_with(['#', '?']));
    let parts: Vec<String> = parts.iter().map(|p| match p {
        Comp::Num(n) => n.to_string(),
        Comp::Str(s) => if plain { None } else { crate::elab::syntax_cmds::quot::escape_part(s) }.unwrap_or_else(|| (*s).to_owned()),
    }).collect();
    parts.join(".")
}

fn lean_name_to_string(name: Ref<'_, lean::Name>) -> String {
    name_text(&lean_rt::name::name_components(name))
}

fn native_name_to_string(names: &crate::name::Names, name: crate::name::Name) -> String {
    let parts: Vec<Comp<'_>> = names.parts(name).into_iter().map(|p| match p {
        crate::name::Part::Str(s) => Comp::Str(names.sym_str(s)),
        crate::name::Part::Num(n) => Comp::Num(n),
    }).collect();
    name_text(&parts)
}

/// Return `(start_byte, end_byte)` iff `stx.getHeadInfo` is `.original` and `stx.getTailPos? (canonicalOnly := true)`
/// returns `Some(end)` — matching `Lean.Server.findReferences` in `Lean/Server/References.lean`.
fn original_canonical_range(stx: Ref<'_, lean::Syntax>) -> Option<(usize, usize)> {
    let head = syntax_head_info(stx)?;
    let SourceInfoView::Original(orig) = head.view() else {
        return None;
    };
    let start = orig.pos().small()?;
    let end = syntax_tail_pos_canonical(stx)?;
    Some((start, end))
}

fn syntax_head_info(stx: Ref<'_, lean::Syntax>) -> Option<Ref<'_, lean::SourceInfo>> {
    match stx.view() {
        SyntaxView::Atom(a) => Some(a.info()),
        SyntaxView::Ident(id) => Some(id.info()),
        SyntaxView::Node(n) => {
            let info = n.info();
            if !matches!(info.view(), SourceInfoView::None) {
                return Some(info);
            }
            for child in n.args().iter() {
                if let Some(found) = syntax_head_info(child) {
                    return Some(found);
                }
            }
            None
        }
        SyntaxView::Missing => None,
    }
}

fn syntax_tail_pos_canonical(stx: Ref<'_, lean::Syntax>) -> Option<usize> {
    let info_end = |info: Ref<'_, lean::SourceInfo>| -> Option<usize> {
        match info.view() {
            SourceInfoView::Original(orig) => orig.end_pos().small(),
            SourceInfoView::Synthetic(syn) if syn.canonical() != 0 => syn.end_pos().small(),
            _ => None,
        }
    };
    match stx.view() {
        SyntaxView::Atom(a) => info_end(a.info()),
        SyntaxView::Ident(id) => info_end(id.info()),
        SyntaxView::Node(n) => {
            if let Some(pos) = info_end(n.info()) {
                return Some(pos);
            }
            let args = n.args();
            for i in (0..args.len()).rev() {
                if let Some(child) = args.get(i)
                    && let Some(pos) = syntax_tail_pos_canonical(child)
                {
                    return Some(pos);
                }
            }
            None
        }
        SyntaxView::Missing => None,
    }
}

fn find_canonical<'a>(id_map: &'a FxHashMap<RawIdent, RawIdent>, mut id: &'a RawIdent) -> &'a RawIdent {
    while let Some(next) = id_map.get(id) {
        id = next;
    }
    id
}

fn insert_union(id_map: &mut FxHashMap<RawIdent, RawIdent>, id: RawIdent, base_id: RawIdent) {
    let id = find_canonical(id_map, &id).clone();
    let base_id = find_canonical(id_map, &base_id).clone();
    if base_id != id {
        id_map.insert(id, base_id);
    }
}

fn combine_idents(constants: &[(Text, Text)], refs: Vec<RawRef>, fvar_aliases: Vec<(FVarName, FVarName)>) -> Vec<RawRef> {
    let mut pos_map: FxHashMap<ByteRange, RawIdent> = FxHashMap::default();
    for r in &refs {
        if r.is_binder {
            pos_map.insert(r.range, r.ident.clone());
        }
    }

    let mut raw_map: FxHashMap<RawIdent, RawIdent> = FxHashMap::default();
    for r in &refs {
        if let Some(id) = pos_map.get(&r.range)
            && *id != r.ident
        {
            insert_union(&mut raw_map, id.clone(), r.ident.clone());
        }
    }
    for (id, base_id) in fvar_aliases {
        insert_union(&mut raw_map, RawIdent::FVar(id), RawIdent::FVar(base_id));
    }

    // `useConstRepresentatives`: collect equivalence classes and prefer a `Const` representative.
    let mut classes: FxHashMap<RawIdent, Vec<RawIdent>> = FxHashMap::default();
    let mut seen_in_classes: FxHashSet<RawIdent> = FxHashSet::default();
    for (id, base_id) in &raw_map {
        for member in [id, base_id] {
            if seen_in_classes.insert(member.clone()) {
                let rep = find_canonical(&raw_map, member).clone();
                classes.entry(rep).or_default().push(member.clone());
            }
        }
    }
    let mut id_map: FxHashMap<RawIdent, RawIdent> = FxHashMap::default();
    for (rep, members) in classes {
        // The first constant by its text stands for a class that has no constant as its root, whatever order the map gives the members in.
        let first = members.iter().filter_map(|m| if let RawIdent::Const(c) = m { Some(*c) } else { None }).min_by_key(|&c| &constants[c as usize]);
        let best = match (&rep, first) { (RawIdent::FVar(_), Some(c)) => RawIdent::Const(c), _ => rep };
        for m in members {
            if m != best {
                id_map.insert(m, best.clone());
            }
        }
    }

    refs.into_iter()
        .map(|mut r| {
            if let Some(canon) = id_map.get(&r.ident) {
                r.ident = canon.clone();
            }
            r
        })
        .collect()
}

fn build_ilean_json(
    module_name: &str,
    direct_imports: &[DirectImport],
    constants: &[(Text, Text)],
    raw_refs: Vec<RawRef>,
    fvar_aliases: Vec<(FVarName, FVarName)>,
    decl_ranges: &FxHashMap<String, [u32; 8]>,
    lsp_range: impl Fn(ByteRange) -> LspRange,
) -> Vec<u8> {
    // `dedupReferences (allowSimultaneousBinderUse := false)` + `localVars := false`: of the references to a constant at one place the first counts.
    let mut references: Vec<(u32, RawRef)> = combine_idents(constants, raw_refs, fvar_aliases).into_iter()
        .filter_map(|r| if let RawIdent::Const(c) = r.ident { Some((c, r)) } else { None }).collect();
    references.sort_by_key(|(c, r)| (*c, r.range));
    references.dedup_by_key(|(c, r)| (*c, r.range));
    // Each constant's, in the order of its module and its name.
    let mut module_refs: Vec<(u32, RefInfo)> = Vec::new();
    for (c, r) in references {
        if module_refs.last().is_none_or(|(last, _)| *last != c) { module_refs.push((c, RefInfo::default())); }
        module_refs.last_mut().unwrap().1.add_ref(RefLoc { range: r.range, parent_decl: r.parent_decl }, r.is_binder);
    }
    module_refs.sort_unstable_by_key(|(c, _)| &constants[*c as usize]);

    let mut used_decls: BTreeMap<&str, [u32; 8]> = BTreeMap::new();
    // References that follow one another are mostly in the same declaration.
    let mut last: Option<&Text> = None;
    for loc in module_refs.iter().flat_map(|(_, info)| info.definition.iter().chain(&info.usages)) {
        let Some(parent) = &loc.parent_decl else { continue };
        if last.is_some_and(|l| Rc::ptr_eq(l, parent)) { continue; }
        last = Some(parent);
        if let Some((decl, &ranges)) = decl_ranges.get_key_value(&**parent) { used_decls.insert(decl.as_str(), ranges); }
    }

    // Serialize `.ilean` v6 JSON directly with keys sorted lexicographically (`decls`, `directImports`,
    // `module`, `references`, `version`), matching Lean's `Json.compress` (`Std.TreeMap String Json`).
    let mut buf = Vec::with_capacity(256 + module_refs.len() * 96 + used_decls.len() * 48);
    buf.extend_from_slice(b"{\"decls\":{");
    for (idx, (decl, a)) in used_decls.iter().enumerate() {
        if idx > 0 {
            buf.push(b',');
        }
        write_json_str(&mut buf, decl);
        buf.push(b':');
        write_numbers(&mut buf, a);
        buf.push(b']');
    }
    buf.extend_from_slice(b"},\"directImports\":[");
    for (idx, imp) in direct_imports.iter().enumerate() {
        if idx > 0 {
            buf.push(b',');
        }
        buf.push(b'[');
        write_json_str(&mut buf, &imp.module);
        buf.push(b',');
        buf.extend_from_slice(if imp.is_private { b"true" } else { b"false" });
        buf.push(b',');
        buf.extend_from_slice(if imp.is_all { b"true" } else { b"false" });
        buf.push(b',');
        buf.extend_from_slice(if imp.is_meta { b"true" } else { b"false" });
        buf.push(b']');
    }
    buf.extend_from_slice(b"],\"module\":");
    write_json_str(&mut buf, module_name);
    buf.extend_from_slice(b",\"references\":[");
    for (idx, (c, info)) in module_refs.iter().enumerate() {
        let (m, n) = &constants[*c as usize];
        if idx > 0 {
            buf.push(b',');
        }
        buf.extend_from_slice(b"[0,");
        write_json_str(&mut buf, m);
        buf.push(b',');
        write_json_str(&mut buf, n);
        buf.extend_from_slice(b"],{\"definition\":");
        match &info.definition {
            Some(loc) => write_loc(&mut buf, loc, lsp_range(loc.range)),
            None => buf.extend_from_slice(b"null"),
        }
        buf.extend_from_slice(b",\"usages\":[");
        for (u_idx, loc) in info.usages.iter().enumerate() {
            if u_idx > 0 {
                buf.push(b',');
            }
            write_loc(&mut buf, loc, lsp_range(loc.range));
        }
        buf.extend_from_slice(b"]}");
    }
    buf.extend_from_slice(b"],\"version\":6}");
    buf
}

/// The `Section::Ilean` of the `.ilean` JSON `json`: a zstd frame of it.
pub(crate) fn encode_section(json: &[u8]) -> Vec<u8> {
    zstd::encode_all(json, 3).expect("compress a module's references")
}

/// The references of an artifact ([`read_section`]).
pub(crate) enum Stored {
    /// The `.ilean` JSON.
    Json(Vec<u8>),
    /// The artifact has none that can be read.
    None,
    /// The artifact is partial (`build::partial`): they come with the rest of it, which this does not fetch.
    Deferred,
}

/// The references of the artifact `hash` in the store `store`, or in the user's when the file in `store` is partial, as an artifact is
/// completed there and `store`'s link stays as it is, or when `store` has none, as a set's of a build that it has lost.
pub(crate) fn read_section(store: &Path, hash: &Hash) -> Stored {
    let read = |store: &Path| -> Option<Stored> {
        let (_, directory, file) = Artifact::header_file(&crate::artifact::path(store, hash), hash).ok()?;
        let (offset, len, _) = directory.place(Section::Ilean).ok()?;
        if !directory.within(Section::Ilean, file.metadata().ok()?.len() as usize) { return Some(Stored::Deferred); }
        let mut section = vec![0; len];
        std::os::unix::fs::FileExt::read_exact_at(&file, &mut section, offset as u64).ok()?;
        zstd::decode_all(&section[..]).ok().map(Stored::Json)
    };
    match read(store) {
        Some(stored @ (Stored::Json(_) | Stored::None)) => stored,
        other => read(&crate::artifact::user_cache().join("artifacts")).or(other).unwrap_or(Stored::None),
    }
}

fn write_json_str(out: &mut Vec<u8>, s: &str) {
    serde_json::to_writer(&mut *out, s).expect("json string serialization");
}

fn write_loc(out: &mut Vec<u8>, loc: &RefLoc, r: LspRange) {
    write_numbers(out, &[r.start_line, r.start_char, r.end_line, r.end_char]);
    if let Some(parent) = &loc.parent_decl
        && !parent.is_empty()
    {
        out.push(b',');
        write_json_str(out, parent);
    }
    out.push(b']');
}

/// `[` and the numbers, with a comma between two.
fn write_numbers(out: &mut Vec<u8>, numbers: &[u32]) {
    for (k, &number) in numbers.iter().enumerate() {
        out.push(if k == 0 { b'[' } else { b',' });
        let (mut digits, mut at, mut rest) = ([0; 10], 10, number);
        loop {
            at -= 1;
            digits[at] = b'0' + (rest % 10) as u8;
            rest /= 10;
            if rest == 0 { break; }
        }
        out.extend_from_slice(&digits[at..]);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A partial artifact has its references once it is completed in the user's store, also for a store whose link stays partial.
    #[test]
    fn references_of_a_partial_artifact_come_with_the_rest_of_it() {
        use super::super::partial::tests::{artifact, in_home, install};
        let name = "build::ilean::tests::references_of_a_partial_artifact_come_with_the_rest_of_it";
        in_home(name, 0, &[], || {
            let cache = crate::artifact::user_cache();
            let (store, set) = (cache.join("artifacts"), cache.join("set/artifacts"));
            let hash = artifact(&store, b"records");
            assert!(matches!(read_section(&store, &hash), Stored::Json(json) if json == b"{}"));
            let (path, whole, _) = install(&cache, &hash, "unused", false);
            let linked = crate::artifact::path(&set, &hash);
            std::fs::create_dir_all(linked.parent().unwrap()).unwrap();
            std::fs::hard_link(&path, &linked).unwrap();
            for store in [&store, &set] { assert!(matches!(read_section(store, &hash), Stored::Deferred), "{}", store.display()); }
            let completed = cache.join("completed");
            std::fs::write(&completed, &whole).unwrap();
            std::fs::rename(&completed, &path).unwrap();
            assert!((std::fs::metadata(&linked).unwrap().len() as usize) < whole.len());
            for store in [&store, &set] { assert!(matches!(read_section(store, &hash), Stored::Json(json) if json == b"{}"), "{}", store.display()); }
            assert!(matches!(read_section(&store, &[7; 32]), Stored::None));
        });
    }

    #[test]
    fn names_are_written_as_lean_writes_them() {
        for (parts, text) in [
            (&[Comp::Str("Lean"), Comp::Str("tactic_<;>_")][..], "Lean.«tactic_<;>_»"), (&[Comp::Str("a"), Comp::Str("b'"), Comp::Num(1)], "a.b'.1"),
            (&[Comp::Str("x y"), Comp::Str("_hyg"), Comp::Num(3)], "x y._hyg.3"), (&[Comp::Str("n✝")], "n✝"), (&[], "[anonymous]"), (&[Comp::Str("a»")], "a»"),
        ] {
            assert_eq!(super::name_text(parts), text);
        }
    }

    /// The references of a constant come in the order of the file, the first of two at one place counts, and constants are ordered by their
    /// texts, not by their numbers.
    #[test]
    fn references_are_ordered_and_each_place_counts_once() {
        let constants: [(Text, Text); 3] = [("B".into(), "b".into()), ("A".into(), "z".into()), ("A".into(), "a".into())];
        let at = |c: u32, start: usize, parent: &str, is_binder: bool| RawRef { ident: RawIdent::Const(c), range: (start, start + 1), parent_decl: Some(parent.into()), is_binder };
        let refs = vec![at(0, 7, "p", false), at(1, 9, "q", false), at(0, 2, "p", false), at(2, 4, "p", true), at(0, 7, "other", true), at(2, 1, "q", false), at(2, 6, "q", true)];
        let json = build_ilean_json("M", &[], &constants, refs, Vec::new(), &FxHashMap::default(), |(start, end)| LspRange { start_line: 0, start_char: start as u32, end_line: 1234567890, end_char: end as u32 });
        assert_eq!(std::str::from_utf8(&json).unwrap(), concat!(r#"{"decls":{},"directImports":[],"module":"M","references":["#,
            r#"[0,"A","a"],{"definition":[0,4,1234567890,5,"p"],"usages":[[0,1,1234567890,2,"q"]]},"#,
            r#"[0,"A","z"],{"definition":null,"usages":[[0,9,1234567890,10,"q"]]},"#,
            r#"[0,"B","b"],{"definition":null,"usages":[[0,2,1234567890,3,"p"],[0,7,1234567890,8,"p"]]}],"version":6}"#));
    }

    /// Two free variables that stand for one place each are the same as two constants: the first by its text stands for all.
    #[test]
    fn the_first_constant_by_its_text_stands_for_a_class() {
        let constants: [(Text, Text); 2] = [("M".into(), "b".into()), ("M".into(), "a".into())];
        let fvar = |i| RawIdent::FVar(FVarName::Unique(i));
        let r = |ident: RawIdent, start: usize, is_binder| RawRef { ident, range: (start, start + 1), parent_decl: None, is_binder };
        // The binders at 1 and 3 are variables; constants are used there; the alias joins them.
        let refs = vec![r(fvar(1), 1, true), r(RawIdent::Const(0), 1, false), r(fvar(2), 3, true), r(RawIdent::Const(1), 3, false), r(fvar(1), 5, false)];
        let combined = combine_idents(&constants, refs, vec![(FVarName::Unique(1), FVarName::Unique(2))]);
        let distinct: FxHashSet<&RawIdent> = combined.iter().map(|r| &r.ident).collect();
        assert_eq!(distinct.len(), 1, "{combined:?}");
    }

    #[test]
    fn positions_within_a_character_are_those_of_its_start() {
        let c = IleanCollector::new("M".into(), "𝕜x", Vec::new());
        for (range, within) in [((0, 4), (0, 4)), ((1, 4), (0, 4)), ((3, 5), (0, 5)), ((4, 6), (4, 5)), ((9, 9), (5, 5))] {
            assert_eq!(c.within_text(range), within);
            assert_eq!(LspRange::from_bytes(&c.file_map, range), LspRange::from_bytes(&c.file_map, within));
        }
    }

    #[test]
    fn ilean_v6_combines_fvar_aliases_drops_locals_and_round_trips() {
        let source = "\n\n\ndef helper where\ndef caller := helper -- a use\n  𝕜 local\n";
        let at = |text: &str, nth: usize| { let (start, _) = source.match_indices(text).nth(nth).unwrap(); (start, start + text.len()) };
        let (range_def, range_use1, range_use2) = (at("helper", 0), at("helper", 1), at("local", 0));
        let raw_refs = vec![
            // Local `where`-style definition with both FVar and Const binder at the same range.
            RawRef {
                ident: RawIdent::FVar(FVarName::Unique(1)),
                range: range_def,
                parent_decl: Some("App.Dep.helper".into()),
                is_binder: true,
            },
            RawRef {
                ident: RawIdent::Const(0),
                range: range_def,
                parent_decl: Some("App.Dep.helper".into()),
                is_binder: true,
            },
            // Usage via aliased FVar should collapse onto `App.Dep.helper` via `FVarAliasInfo`!
            RawRef {
                ident: RawIdent::FVar(FVarName::Unique(2)),
                range: range_use1,
                parent_decl: Some("App.Dep.caller".into()),
                is_binder: false,
            },
            // Purely local FVar should be dropped (`localVars := false`).
            RawRef {
                ident: RawIdent::FVar(FVarName::Unique(99)),
                range: range_use2,
                parent_decl: Some("App.Dep.caller".into()),
                is_binder: false,
            },
        ];
        let aliases = vec![(FVarName::Unique(2), FVarName::Unique(1))];
        let mut decl_ranges = FxHashMap::default();
        decl_ranges.insert("App.Dep.helper".to_owned(), [3, 0, 3, 25, 3, 4, 3, 10]);
        decl_ranges.insert("App.Dep.caller".to_owned(), [4, 0, 4, 30, 4, 4, 4, 10]);
        decl_ranges.insert("App.Dep.unreferenced".to_owned(), [10, 0, 10, 15, 10, 4, 10, 14]);
        let imports = vec![DirectImport {
            module: "Init".into(),
            is_private: false,
            is_all: false,
            is_meta: false,
        }];

        let bytes = { let map = FileMap::new(source); build_ilean_json("App.Dep", &imports, &[("App.Dep".into(), "App.Dep.helper".into())], raw_refs, aliases, &decl_ranges, |range| LspRange::from_bytes(&map, range)) };
        // Verify exact sorted key order matching stock Lean's `Json.compress`.
        let text = std::str::from_utf8(&bytes).expect("utf-8");
        assert!(text.starts_with("{\"decls\":{"));
        assert!(text.ends_with(",\"version\":6}"));
        let parsed: serde_json::Value = serde_json::from_slice(&bytes).expect("valid JSON");
        assert_eq!(parsed["version"], 6);
        assert_eq!(parsed["module"], "App.Dep");
        assert_eq!(parsed["directImports"], serde_json::json!([["Init", false, false, false]]));
        assert_eq!(
            parsed["references"],
            serde_json::json!([
                [0, "App.Dep", "App.Dep.helper"],
                {
                    "definition": [3, 4, 3, 10, "App.Dep.helper"],
                    "usages": [[4, 14, 4, 20, "App.Dep.caller"]]
                }
            ])
        );
        // Only referenced parent declarations appear in `decls`.
        assert!(parsed["decls"].get("App.Dep.helper").is_some());
        assert!(parsed["decls"].get("App.Dep.caller").is_some());
        assert!(parsed["decls"].get("App.Dep.unreferenced").is_none());

        // Round-trip through the zstd-compressed `Section::Ilean` codec.
        assert_eq!(zstd::decode_all(&encode_section(&bytes)[..]).unwrap(), bytes);

        // Round-trip through the watchdog's `.ilean` v6 parser.
        let tmp = std::env::temp_dir().join(format!("leap-ilean-test-{}.ilean", std::process::id()));
        std::fs::write(&tmp, &bytes).unwrap();
        let loaded = crate::lsp::refs::parse_ilean_file(&tmp).expect("watchdog parses emitted ilean");
        let _ = std::fs::remove_file(&tmp);
        assert_eq!(loaded.module, "App.Dep");
    }
}
