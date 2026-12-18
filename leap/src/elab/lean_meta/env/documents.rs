//! Declaration documentation is stored on the environment branch that
//! elaborated it. Only the checked view joins all the branches.
#![forbid(unsafe_code)]
use super::*;
use super::super::{Meta, file_build, proof_graph::BranchLeanGraph};
use crate::expr::syntax_value::SyntaxName;
use std::sync::{Arc, Mutex};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Map { Markdown, Verso, Inherited }

const MAPS: [Map; 3] = [Map::Markdown, Map::Verso, Map::Inherited];

impl Map {
    fn name(self) -> &'static str {
        match self {
            Self::Markdown => "Lean.docStringExt",
            Self::Verso => "Lean.versoDocStringExt",
            Self::Inherited => "_private.Lean.DocString.Extension.0.Lean.inheritDocStringExt",
        }
    }
}

#[derive(Clone, Copy)]
pub(super) struct Indices([usize; 3]);

fn indices<C: Core>(rt: &mut Rt<H<C>>) -> R<Indices> {
    if let Some(indices) = rt.host.exts.doc_extensions { return Ok(indices); }
    let mut ids = [0; 3];
    for (id, map) in ids.iter_mut().zip(MAPS) {
        *id = pext_idx_by_name(rt, map.name())?
            .ok_or_else(|| Trap(format!("missing {}", map.name())))?;
    }
    let result = Indices(ids);
    rt.host.exts.doc_extensions = Some(result);
    Ok(result)
}

/// Keep Lean's processed text, resolved aliases and structured Verso
/// values. A custom Verso element can contain native expression handles.
enum Value {
    Markdown(Box<str>),
    Verso(Mutex<BranchLeanGraph>),
    Inherited(SyntaxName),
}

impl Value {
    fn map(&self) -> Map {
        match self {
            Self::Markdown(_) => Map::Markdown,
            Self::Verso(_) => Map::Verso,
            Self::Inherited(_) => Map::Inherited,
        }
    }

    fn replay<C: Core>(&self, rt: &mut Rt<H<C>>) -> Obj {
        match self {
            Self::Markdown(text) => Obj::string(text),
            Self::Verso(graph) => graph.lock().expect("proof documentation")
                .replay(rt, &mut FxHashMap::default()).pop().expect("one Verso document"),
            Self::Inherited(target) => {
                let target = target.intern(&mut rt.elab().m.st().names);
                super::super::syntax::lean_name_owned(&mut rt.host, target).erase()
            }
        }
    }
}

pub(crate) struct Documentation {
    owner: SyntaxName,
    entries: Vec<(SyntaxName, Value)>,
}

impl std::fmt::Debug for Documentation {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Documentation").field("owner", &self.owner)
            .field("entries", &self.entries.len()).finish()
    }
}

pub(super) fn has_entries(docs: &[Arc<Documentation>], name: &str) -> bool {
    !docs.is_empty() && MAPS.into_iter().any(|map| {
        map.name() == name && docs.iter().any(|d| d.entries.iter().any(|(_, v)| v.map() == map))
    })
}

/// The persistent NameMap shares its untouched subtrees with the fork.
/// Rotations can change the root of a subtree, so look up the old node by key.
fn capture<C: Core>(
    rt: &mut Rt<H<C>>, map: Map, mark: &ProofExtensionMark, state: &State,
    entries: &mut Vec<(SyntaxName, Value)>,
) -> Result<(), String> {
    let old = mark.state.as_ref().map(|s| s.ref_handle().field(1));
    let mut stack = vec![state.ref_handle().field(1)];
    while let Some(node) = stack.pop() {
        if node.is_scalar() { continue; }
        let key = node.field(1);
        let before = old.and_then(|tree| name_tree_node(tree, key));
        if before.is_some_and(|prev| prev.same(node)) { continue; }
        stack.extend([node.field(3), node.field(4)]);
        let value = node.field(2);
        if before.is_some_and(|prev| prev.field(2).same(value)) { continue; }
        let name = native_name_ref(&mut rt.host, key);
        let name = SyntaxName::capture(&rt.host.elab_ref().m.st_ref().names, name);
        let doc = match map {
            Map::Markdown => Value::Markdown(value.downcast::<lean_rt::view::Str>()?.as_str().into()),
            Map::Verso => Value::Verso(Mutex::new(BranchLeanGraph::capture(rt, &[value])?)),
            Map::Inherited => {
                let target = native_name_ref(&mut rt.host, value);
                Value::Inherited(SyntaxName::capture(&rt.host.elab_ref().m.st_ref().names, target))
            }
        };
        entries.push((name, doc));
    }
    Ok(())
}

pub(in crate::elab) struct ProofMarks {
    aux: ProofExtensionMark,
    docs: Option<[ProofExtensionMark; 3]>,
}

impl<C: Core> crate::elab::Elab<C> {
    pub(in crate::elab) fn proof_extension_marks(&mut self) -> Option<ProofMarks> {
        if !Meta::<C>::loaded() { return None; }
        let mut meta = Meta::enter(self)?;
        let rt = &mut meta.rt;
        let aux = aux_lemmas_ext_index(rt).expect("auxLemmasExt");
        let maps = file_build().then(|| indices(rt).expect("documentation extensions"));
        let mark = |index| ProofExtensionMark { index, state: rt.host.exts.base.get(&index).cloned() };
        Some(ProofMarks { aux: mark(aux), docs: maps.map(|ids| ids.0.map(mark)) })
    }

    /// The branch includes tactic and attribute writes as well as the
    /// declarations' own docstrings. An abandoned proof publishes none.
    pub(in crate::elab) fn finish_proof_extensions(
        &mut self, marks: ProofMarks, owner: Name, commit: bool,
    ) -> crate::meta::R<Option<Arc<Documentation>>> {
        self.restore_proof_extension(marks.aux);
        let Some(marks) = marks.docs else { return Ok(None) };
        let Some(mut meta) = Meta::enter(self) else { return Ok(None) };
        let rt = &mut meta.rt;
        let mut entries = Vec::new();
        let mut captured = Ok(());
        for (map, mark) in MAPS.into_iter().zip(marks) {
            let Some(state) = rt.host.exts.base.get(&mark.index).cloned() else { continue };
            if mark.state.as_ref().is_some_and(|old| old.addr() == state.addr()) { continue; }
            if commit && captured.is_ok() {
                captured = capture(rt, map, &mark, &state, &mut entries);
            }
            // The saved state already belongs to this module's map.
            if let Some(old) = mark.state {
                rt.host.exts.base.insert(mark.index, old);
            } else {
                rt.host.exts.base.remove(&mark.index);
            }
        }
        captured.map_err(crate::meta::Ex::error)?;
        if entries.is_empty() { return Ok(None); }
        let owner = SyntaxName::capture(&rt.host.elab_ref().m.st_ref().names, owner);
        Ok(Some(Arc::new(Documentation { owner, entries })))
    }
}

/// A local read sees no writes from sibling branches. The main view of
/// a nested helper uses its parent's extension state. At a top-level
/// theorem only the async view selects the proof. A checked read, as
/// used by module export, joins every visible producer.
pub(super) fn proof_doc_state<C: Core>(
    rt: &mut Rt<H<C>>, ext: Ref<'_>, env: Env<'_>, mode: Ref<'_>, decl: Ref<'_>,
) -> R<Option<State>> {
    if !rt.host.has_elab() || !env.engine() || mode.is_scalar() && mode.unbox() != 0 { return Ok(None); }
    let e = rt.host.elab_ref();
    if e.proof_docs.is_empty() && e.m.env().proof_branches.is_empty() { return Ok(None); }
    let index = ext_idx(ext);
    let Some(i) = indices(rt)?.0.iter().position(|&id| id == index) else { return Ok(None) };
    let map = MAPS[i];
    let selected = if mode.is_scalar() { None } else {
        let n = native_name_ref(&mut rt.host, decl);
        if n.is_anon() { return Err(Trap("called on async extension without asyncDecl".into())); }
        Some((n, mode.scalar_field::<u8>(0, 0) != 0))
    };
    let entries = realize::with_environment(rt, env, |rt| {
        let e = rt.host.elab_ref();
        let m = &e.m;
        let pending = &m.env().proof_branches;
        let mut docs = Vec::new();
        for owner in pending.names() {
            if hidden_binding(rt, env, owner) { continue; }
            if let Some((n, async_env)) = selected {
                if n == owner {
                    if !async_env { continue; }
                } else if pending.owner_name(m.env(), m.st_ref(), n) != Some(owner) || m.find(n).is_none() {
                    continue;
                }
            }
            if let Some(proof) = m.env().index_of(owner).and_then(|i| m.env().proof_at(i))
                && let Some(d) = proof.documentation().map_err(Trap)?
            {
                docs.push(d.clone());
            }
        }
        let branch = selected.and_then(|(n, _)| e.proof_branches.owner(n));
        for i in 0..e.proof_docs.len() {
            let doc = rt.host.elab_ref().proof_docs[i].clone();
            let owner = doc.owner.intern(&mut rt.elab().m.st().names);
            if let Some((n, async_env)) = selected {
                if n == owner {
                    if !async_env { continue; }
                } else if branch != Some(owner) { continue; }
            }
            if hidden_binding(rt, env, owner) || rt.host.elab_ref().m.env().index_of(owner).is_none() { continue; }
            docs.push(doc);
        }
        Ok(docs)
    })?;
    if !entries.iter().any(|d| d.entries.iter().any(|(_, v)| v.map() == map)) { return Ok(None); }
    let descriptor = persistent_ext(rt, index)?.ok_or_else(|| Trap(format!("missing {} descriptor", map.name())))?;
    let v = if mode.is_scalar() { checked_exts_version(rt, env.get())? } else { exts_version(env.exts())? };
    let initial = env_state(rt, ext, v, env)?;
    let mut payload = initial.ref_handle().field(1).to_owned();
    for doc in entries {
        for (key, value) in &doc.entries {
            if value.map() != map { continue; }
            let n = key.intern(&mut rt.elab().m.st().names);
            let name = super::super::syntax::lean_name_owned(&mut rt.host, n).erase();
            let pair = Obj::ctor(0, [name, value.replay(rt)], 0);
            payload = rt.apply_obj(descriptor.ref_handle().field(3).to_owned(), [payload, pair])?;
        }
    }
    Ok(Some(State::from(replace_field(initial.ref_handle(), 1, payload))))
}
