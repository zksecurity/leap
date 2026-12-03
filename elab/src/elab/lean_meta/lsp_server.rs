//! Rust <-> `LeapServer.lean` bridge for LSP interactive requests (hover, go-to-definition,
//! plainGoal / plainTermGoal, completion, and `$/lean/rpc/*`).
use super::lend::Lend as _;
use super::{MetaHost, env, fun, syntax};
use crate::core::Core;
use crate::elab::info_tree::LeanTree;
use crate::name::Name;
use lean_rt::interp::{Rt, Trap};
use lean_rt::obj::{O, Obj, Ref, alloc_ctor, array_get, array_size, bx, ctor_get, ctor_set, inc, mk_string};
use lean_rt::prims::array::mk_array;
use lean_rt::typed::Erased;
use rustc_hash::{FxHashMap, FxHashSet};

type H<C> = MetaHost<C>;

enum Arg {
    Obj(O),
    Scalar(u64),
}

fn pass_arg<C: Core>(rt: &Rt<H<C>>, f: u32, idx: usize, arg: Arg) -> u64 {
    match arg {
        Arg::Obj(o) => env::borrowed_argument(rt, f, idx, o),
        Arg::Scalar(v) => v,
    }
}

fn call_pure<C: Core>(rt: &mut Rt<H<C>>, name: &str, args: &[Arg]) -> Result<Obj, String> {
    let f = fun(rt, name);
    let raw: Vec<u64> = args
        .iter()
        .enumerate()
        .map(|(i, a)| match a {
            Arg::Obj(o) => pass_arg(rt, f, i, Arg::Obj(*o)),
            Arg::Scalar(v) => *v,
        })
        .collect();
    let out = rt.call(f, &raw).map_err(|Trap(t)| format!("{name}: {t}"))?;
    Ok(unsafe { Obj::from_raw(out as O) })
}

fn call_io<C: Core>(rt: &mut Rt<H<C>>, name: &str, args: &[Arg]) -> Result<Obj, String> {
    let saved = if rt.host.sync.versions.is_empty() {
        let m_saved = rt.elab().m.save();
        let env_saved = rt.elab().m.environment_checkpoint();
        let aux_len = rt.elab().aux_decls.len();
        let compile_len = rt.elab().compile_queue.len();
        let entries_len = rt.elab().new_entries.len();
        let _ = super::state::record_base(rt).map_err(|Trap(t)| format!("{name}: {t}"))?;
        Some((m_saved, env_saved, aux_len, compile_len, entries_len))
    } else {
        None
    };
    let res = (|| {
        let f = fun(rt, name);
        let mut raw: Vec<u64> = args
            .iter()
            .enumerate()
            .map(|(i, a)| match a {
                Arg::Obj(o) => pass_arg(rt, f, i, Arg::Obj(*o)),
                Arg::Scalar(v) => *v,
            })
            .collect();
        raw.push(bx(0) as u64);
        let out = rt.call(f, &raw).map_err(|Trap(t)| format!("{name}: {t}"))?;
        let out = unsafe { Obj::from_raw(out as O) };
        if out.borrow().tag() != 0 {
            let error = out.borrow().field(0).to_owned();
            let msg = rt
                .call(rt.host.fns.io_error_to_string, &[error.into_raw() as u64])
                .map_err(|Trap(t)| format!("{name} error format: {t}"))?;
            let msg = unsafe { Obj::from_raw(msg as O) };
            return Err(msg.borrow().str().to_owned());
        }
        Ok(out.borrow().field(0).to_owned())
    })();
    if let Some((m_saved, env_saved, aux_len, compile_len, entries_len)) = saved {
        rt.host.sync.clear();
        let elab = rt.elab();
        for d in &elab.aux_decls[aux_len.min(elab.aux_decls.len())..] {
            elab.branch_decls.remove(&d.name);
        }
        elab.aux_decls.truncate(aux_len);
        elab.compile_queue.truncate(compile_len);
        elab.new_entries.truncate(entries_len);
        elab.m.restore_environment(&env_saved);
        elab.m.restore(m_saved);
    }
    res
}

pub(crate) fn mk_file_map<C: Core>(rt: &mut Rt<H<C>>, src: &str) -> Result<Obj, String> {
    let s = unsafe { Obj::from_raw(mk_string(src)) };
    call_pure(rt, "LeapServer.mkFileMap", &[Arg::Obj(s.borrow().raw())])
}

pub(crate) fn parse_init_params<C: Core>(rt: &mut Rt<H<C>>, json: &str) -> Result<Obj, String> {
    let s = unsafe { Obj::from_raw(mk_string(json)) };
    call_io(rt, "LeapServer.parseInitParams", &[Arg::Obj(s.borrow().raw())])
}

pub(crate) fn msg_to_interactive_diag<C: Core>(
    rt: &mut Rt<H<C>>,
    file_map: O,
    msg: O,
    has_widgets: bool,
) -> Result<Obj, String> {
    call_io(
        rt,
        "LeapServer.msgToInteractiveDiag",
        &[Arg::Obj(file_map), Arg::Obj(msg), Arg::Scalar(has_widgets as u64)],
    )
}

pub(crate) fn mk_snap_input<C: Core>(
    rt: &mut Rt<H<C>>,
    stx: O,
    end_pos: usize,
    env_obj: O,
    trees: &[LeanTree],
) -> Result<Obj, String> {
    let raw_trees: Vec<O> = trees
        .iter()
        .map(|t| {
            inc(t.0);
            t.0
        })
        .collect();
    let arr = unsafe { Obj::from_raw(mk_array(&raw_trees)) };
    call_pure(
        rt,
        "LeapServer.mkSnapInput",
        &[
            Arg::Obj(stx),
            Arg::Obj(bx(end_pos)),
            Arg::Obj(env_obj),
            Arg::Obj(arr.borrow().raw()),
        ],
    )
}

pub(crate) fn mk_sticky_diag<C: Core>(
    rt: &mut Rt<H<C>>,
    file_map: O,
    msg: &str,
) -> Result<Obj, String> {
    let s = unsafe { Obj::from_raw(mk_string(msg)) };
    call_pure(rt, "LeapServer.mkStickyDiag", &[Arg::Obj(file_map), Arg::Obj(s.borrow().raw())])
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn build_document<C: Core>(
    rt: &mut Rt<H<C>>,
    uri: &str,
    mod_name: &str,
    version: i64,
    file_map: O,
    header: O,
    snaps: &[O],
    diags: &[O],
    sticky_diags: &[O],
) -> Result<Obj, String> {
    let uri_obj = unsafe { Obj::from_raw(mk_string(uri)) };
    let mod_obj = unsafe { Obj::from_raw(lean_rt::images::mk_name(mod_name)) };
    let snap_raw: Vec<O> = snaps
        .iter()
        .map(|&o| {
            inc(o);
            o
        })
        .collect();
    let snaps_arr = unsafe { Obj::from_raw(mk_array(&snap_raw)) };
    let diag_raw: Vec<O> = diags
        .iter()
        .map(|&o| {
            inc(o);
            o
        })
        .collect();
    let diags_arr = unsafe { Obj::from_raw(mk_array(&diag_raw)) };
    let sticky_raw: Vec<O> = sticky_diags
        .iter()
        .map(|&o| {
            inc(o);
            o
        })
        .collect();
    let sticky_arr = unsafe { Obj::from_raw(mk_array(&sticky_raw)) };
    let ver = version.max(0) as usize;
    call_io(
        rt,
        "LeapServer.buildDocument",
        &[
            Arg::Obj(uri_obj.borrow().raw()),
            Arg::Obj(mod_obj.borrow().raw()),
            Arg::Obj(bx(ver)),
            Arg::Obj(file_map),
            Arg::Obj(header),
            Arg::Obj(snaps_arr.borrow().raw()),
            Arg::Obj(diags_arr.borrow().raw()),
            Arg::Obj(sticky_arr.borrow().raw()),
        ],
    )
}

pub(crate) fn rpc_connect<C: Core>(rt: &mut Rt<H<C>>, session_id: u64, init_params: O) -> Result<String, String> {
    let out = call_io(rt, "LeapServer.rpcConnect", &[Arg::Scalar(session_id), Arg::Obj(init_params)])?;
    Ok(out.borrow().str().to_owned())
}

pub(crate) fn rpc_keep_alive<C: Core>(rt: &mut Rt<H<C>>, params_json: &str) -> Result<(), String> {
    let s = unsafe { Obj::from_raw(mk_string(params_json)) };
    let _ = call_io(rt, "LeapServer.rpcKeepAlive", &[Arg::Obj(s.borrow().raw())])?;
    Ok(())
}

pub(crate) fn rpc_release<C: Core>(rt: &mut Rt<H<C>>, params_json: &str) -> Result<(), String> {
    let s = unsafe { Obj::from_raw(mk_string(params_json)) };
    let _ = call_io(rt, "LeapServer.rpcRelease", &[Arg::Obj(s.borrow().raw())])?;
    Ok(())
}

pub(crate) fn handle_hover<C: Core>(
    rt: &mut Rt<H<C>>,
    doc: O,
    init_params: O,
    params_json: &str,
) -> Result<String, String> {
    let s = unsafe { Obj::from_raw(mk_string(params_json)) };
    let out = call_io(
        rt,
        "LeapServer.handleHover",
        &[Arg::Obj(doc), Arg::Obj(init_params), Arg::Obj(s.borrow().raw())],
    )?;
    Ok(out.borrow().str().to_owned())
}

pub(crate) fn handle_definition<C: Core>(
    rt: &mut Rt<H<C>>,
    doc: O,
    init_params: O,
    kind: usize,
    params_json: &str,
) -> Result<String, String> {
    let s = unsafe { Obj::from_raw(mk_string(params_json)) };
    let out = call_io(
        rt,
        "LeapServer.handleDefinition",
        &[
            Arg::Obj(doc),
            Arg::Obj(init_params),
            Arg::Obj(bx(kind)),
            Arg::Obj(s.borrow().raw()),
        ],
    )?;
    Ok(out.borrow().str().to_owned())
}

pub(crate) fn handle_plain_goal<C: Core>(
    rt: &mut Rt<H<C>>,
    doc: O,
    init_params: O,
    params_json: &str,
) -> Result<String, String> {
    let s = unsafe { Obj::from_raw(mk_string(params_json)) };
    let out = call_io(
        rt,
        "LeapServer.handlePlainGoal",
        &[Arg::Obj(doc), Arg::Obj(init_params), Arg::Obj(s.borrow().raw())],
    )?;
    Ok(out.borrow().str().to_owned())
}

pub(crate) fn handle_plain_term_goal<C: Core>(
    rt: &mut Rt<H<C>>,
    doc: O,
    init_params: O,
    params_json: &str,
) -> Result<String, String> {
    let s = unsafe { Obj::from_raw(mk_string(params_json)) };
    let out = call_io(
        rt,
        "LeapServer.handlePlainTermGoal",
        &[Arg::Obj(doc), Arg::Obj(init_params), Arg::Obj(s.borrow().raw())],
    )?;
    Ok(out.borrow().str().to_owned())
}

pub(crate) fn handle_rpc_call<C: Core>(
    rt: &mut Rt<H<C>>,
    doc: O,
    init_params: O,
    params_json: &str,
) -> Result<String, String> {
    handle_json_request(rt, "LeapServer.handleRpcCall", doc, init_params, params_json)
}

pub(crate) fn handle_json_request<C: Core>(
    rt: &mut Rt<H<C>>,
    fn_name: &str,
    doc: O,
    init_params: O,
    params_json: &str,
) -> Result<String, String> {
    let s = unsafe { Obj::from_raw(mk_string(params_json)) };
    let out = call_io(
        rt,
        fn_name,
        &[Arg::Obj(doc), Arg::Obj(init_params), Arg::Obj(s.borrow().raw())],
    )?;
    Ok(out.borrow().str().to_owned())
}

pub(crate) fn collect_module_refs<C: Core>(rt: &mut Rt<H<C>>, doc: O) -> Result<String, String> {
    let out = call_io(rt, "LeapServer.collectModuleRefs", &[Arg::Obj(doc)])?;
    Ok(out.borrow().str().to_owned())
}

/// Lazy index over imported declarations for fast LSP `textDocument/completion`: every constant before the current
/// module's own, the dependency snapshot's and the workspace modules' the file imports (restored after the snapshot).
/// Indexed once per worker on its first completion request, and again when the file's imports change, so qualified
/// (`Nat.add_`) and dot (`n.su`) queries do O(1) prefix lookups instead of scanning all constants and calling `whnf`
/// on every header declaration in interpreted Lean.
pub(super) struct CompletionIndex {
    imports_end: usize,
    by_prefix: FxHashMap<Name, Vec<Name>>,
    all_decls: Vec<Name>,
}

/// The position of the current module's first constant: the constants before it are the imports'.
fn imports_end<C: Core>(rt: &mut Rt<H<C>>) -> usize {
    let m = &rt.elab().m;
    let env = m.env();
    (env.imported_len()..env.len()).find(|&i| m.module_of(env.name_at(i)).is_none()).unwrap_or(env.len())
}

impl CompletionIndex {
    fn build<C: Core>(rt: &mut Rt<H<C>>, imports_end: usize) -> Self {
        let m = &rt.elab().m;
        let env = m.env();
        let names = &m.st_ref().names;
        let mut by_prefix: FxHashMap<Name, Vec<Name>> = FxHashMap::default();
        let mut all_decls = Vec::with_capacity(imports_end / 2);
        for i in 0..imports_end {
            let n = env.name_at(i);
            if names.is_internal(n) || names.last_str(n).is_none() {
                continue;
            }
            let prefix = names.prefix(n);
            by_prefix.entry(prefix).or_default().push(n);
            all_decls.push(n);
        }
        Self { imports_end, by_prefix, all_decls }
    }
}

fn ensure_completion_index<C: Core>(rt: &mut Rt<H<C>>) -> CompletionIndex {
    let end = imports_end(rt);
    if let Some(index) = rt.host.completion_index.take()
        && index.imports_end == end
    {
        return index;
    }
    CompletionIndex::build(rt, end)
}

/// Case-insensitive subsequence match matching `Lean.String.charactersIn`.
fn characters_in(pattern: &str, text: &str) -> bool {
    if pattern.is_empty() {
        return true;
    }
    if pattern.is_ascii() && text.is_ascii() {
        let p = pattern.as_bytes();
        let t = text.as_bytes();
        let mut ti = 0;
        for &pb in p {
            let lo = pb.to_ascii_lowercase();
            let hi = pb.to_ascii_uppercase();
            while ti < t.len() && t[ti] != lo && t[ti] != hi {
                ti += 1;
            }
            if ti == t.len() {
                return false;
            }
            ti += 1;
        }
        return true;
    }
    let mut t_chars = text.chars().map(|c| c.to_lowercase());
    'outer: for pc in pattern.chars() {
        let mut p_low = pc.to_lowercase();
        let first = p_low.next();
        let second = p_low.next();
        for mut tc in t_chars.by_ref() {
            if tc.next() == first && tc.next() == second {
                continue 'outer;
            }
        }
        return false;
    }
    true
}

/// Relevance tier for ordering completion candidates (lower is better).
fn match_rank(pattern: &str, leaf: &str) -> u8 {
    if pattern.is_empty() {
        return 0;
    }
    if leaf == pattern {
        return 0;
    }
    if leaf.starts_with(pattern) {
        return 1;
    }
    if leaf.len() >= pattern.len()
        && leaf.is_char_boundary(pattern.len())
        && leaf[..pattern.len()].eq_ignore_ascii_case(pattern)
    {
        return 2;
    }
    if leaf.contains(pattern) {
        return 3;
    }
    if pattern.is_ascii()
        && leaf.is_ascii()
        && leaf
            .as_bytes()
            .windows(pattern.len())
            .any(|w| w.eq_ignore_ascii_case(pattern.as_bytes()))
    {
        return 4;
    }
    5
}

fn read_name_array<C: Core>(h: &mut MetaHost<C>, arr: O) -> Vec<Name> {
    let n = unsafe { array_size(arr) };
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        let elem = unsafe { array_get(arr, i) };
        out.push(syntax::native_name(h, elem));
    }
    out
}

lean_rt::prim! {
    /// `LeapServer.matchIdDecls (namespaces : @& Array (Name × Array Name)) (id : @& Name) (danglingDot : Bool) : BaseIO (Array (Name × Name))`
    fn match_id_decls[C: Core](rt: H<C>, namespaces: Ref, id: Ref, dangling_dot: u8, _w: Erased) -> Obj {
        let ns_arr = namespaces.raw();
        let ns_len = unsafe { array_size(ns_arr) };
        let mut ns_list: Vec<(Name, Vec<Name>)> = Vec::with_capacity(ns_len);
        for i in 0..ns_len {
            let pair = unsafe { array_get(ns_arr, i) };
            let ns_obj = unsafe { ctor_get(pair, 0) };
            let exs_obj = unsafe { ctor_get(pair, 1) };
            let ns = syntax::native_name(&mut rt.host, ns_obj);
            let exs = read_name_array(&mut rt.host, exs_obj);
            ns_list.push((ns, exs));
        }
        let id_name = syntax::native_name(&mut rt.host, id.raw());
        let index = ensure_completion_index(rt);

        let mut matches: FxHashMap<Name, Name> = FxHashMap::default();
        let mut pattern = String::new();
        {
            let names = &mut rt.elab().m.st().names;
            if dangling_dot != 0 {
                for (ns, exs) in &ns_list {
                    let target = if ns.is_anon() {
                        id_name
                    } else if id_name.is_anon() {
                        *ns
                    } else {
                        names.append(*ns, id_name)
                    };
                    if let Some(bucket) = index.by_prefix.get(&target) {
                        for &decl in bucket {
                            if exs.contains(&decl) {
                                continue;
                            }
                            let Some(leaf) = names.last_str(decl) else { continue };
                            let leaf_owned = leaf.to_owned();
                            let label = names.str(Name::ANON, &leaf_owned);
                            matches.entry(decl).or_insert(label);
                        }
                    }
                }
            } else if let Some(s1) = names.last_str(id_name).map(str::to_owned) {
                let p1 = names.prefix(id_name);
                if !p1.is_anon() {
                    for (ns, exs) in &ns_list {
                        let target = if ns.is_anon() { p1 } else { names.append(*ns, p1) };
                        if let Some(bucket) = index.by_prefix.get(&target) {
                            for &decl in bucket {
                                if exs.contains(&decl) {
                                    continue;
                                }
                                let Some(leaf) = names.last_str(decl) else { continue };
                                if characters_in(&s1, leaf) {
                                    let leaf_owned = leaf.to_owned();
                                    let label = names.str(Name::ANON, &leaf_owned);
                                    matches.entry(decl).or_insert(label);
                                }
                            }
                        }
                    }
                } else {
                    for &decl in &index.all_decls {
                        let Some(leaf) = names.last_str(decl) else { continue };
                        if !characters_in(&s1, leaf) {
                            continue;
                        }
                        let mut best: Option<(usize, Name)> = None;
                        for (ns, exs) in &ns_list {
                            if exs.contains(&decl) {
                                continue;
                            }
                            if ns.is_anon() {
                                let parts = names.num_parts(decl);
                                if best.is_none_or(|(bp, _)| parts < bp) {
                                    best = Some((parts, decl));
                                }
                            } else if names.is_prefix_of(*ns, decl)
                                && let Some(stripped) = names.strip_prefix(*ns, decl)
                                && !stripped.is_anon()
                            {
                                let parts = names.num_parts(stripped);
                                if best.is_none_or(|(bp, _)| parts < bp) {
                                    best = Some((parts, stripped));
                                }
                            }
                        }
                        if let Some((_, label)) = best {
                            matches.insert(decl, label);
                        }
                    }
                }
                pattern = s1;
            }
        }
        rt.host.completion_index = Some(index);

        let mut pairs: Vec<(Name, Name)> = matches.into_iter().collect();
        {
            let names = &rt.elab().m.st_ref().names;
            pairs.sort_by(|&(d1, l1), &(d2, l2)| {
                let s1 = names.last_str(l1).unwrap_or("");
                let s2 = names.last_str(l2).unwrap_or("");
                let r1 = if dangling_dot != 0 { 0 } else { match_rank(&pattern, s1) };
                let r2 = if dangling_dot != 0 { 0 } else { match_rank(&pattern, s2) };
                r1.cmp(&r2)
                    .then_with(|| names.num_parts(l1).cmp(&names.num_parts(l2)))
                    .then_with(|| s1.len().cmp(&s2.len()))
                    .then_with(|| s1.cmp(s2))
                    .then_with(|| d1.0.cmp(&d2.0))
            });
        }

        let mut out: Vec<O> = Vec::with_capacity(pairs.len());
        for (decl, label) in pairs {
            let d = syntax::lean_name(&mut rt.host, decl);
            let l = syntax::lean_name(&mut rt.host, label);
            unsafe {
                let prod = alloc_ctor(0, 2, 0);
                ctor_set(prod, 0, d);
                ctor_set(prod, 1, l);
                out.push(prod);
            }
        }
        Ok(unsafe { Obj::from_raw(mk_array(&out)) })
    }
}

lean_rt::prim! {
    /// `LeapServer.matchPrefixDecls (prefixes : @& Array Name) (filter : @& String) : BaseIO (Array Name)`
    fn match_prefix_decls[C: Core](rt: H<C>, prefixes: Ref, filter: Ref, _w: Erased) -> Obj {
        let prefix_list = read_name_array(&mut rt.host, prefixes.raw());
        let filter_str = filter.str().to_owned();
        let index = ensure_completion_index(rt);

        let mut seen: FxHashSet<Name> = FxHashSet::default();
        let mut found: Vec<Name> = Vec::new();
        {
            let names = &rt.elab().m.st_ref().names;
            for p in prefix_list {
                if let Some(bucket) = index.by_prefix.get(&p) {
                    for &decl in bucket {
                        if !seen.insert(decl) {
                            continue;
                        }
                        if !filter_str.is_empty() {
                            let Some(leaf) = names.last_str(decl) else { continue };
                            if !characters_in(&filter_str, leaf) {
                                continue;
                            }
                        }
                        found.push(decl);
                    }
                }
            }
            found.sort_by(|&d1, &d2| {
                let s1 = names.last_str(d1).unwrap_or("");
                let s2 = names.last_str(d2).unwrap_or("");
                match_rank(&filter_str, s1)
                    .cmp(&match_rank(&filter_str, s2))
                    .then_with(|| s1.len().cmp(&s2.len()))
                    .then_with(|| s1.cmp(s2))
                    .then_with(|| d1.0.cmp(&d2.0))
            });
        }
        rt.host.completion_index = Some(index);

        let out: Vec<O> = found
            .into_iter()
            .map(|decl| syntax::lean_name(&mut rt.host, decl))
            .collect();
        Ok(unsafe { Obj::from_raw(mk_array(&out)) })
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_typed("LeapServer.matchIdDecls", match_id_decls::<C>());
    rt.over_typed("LeapServer.matchPrefixDecls", match_prefix_decls::<C>());
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn completion_characters_in_and_rank() {
        assert!(characters_in("", "anything"));
        assert!(characters_in("add_", "add_assoc"));
        assert!(characters_in("add_", "lt_sub_iff_add_lt"));
        assert!(characters_in("Add", "add_comm"));
        assert!(!characters_in("add_z", "add_comm"));
        assert!(match_rank("add_", "add_assoc") < match_rank("add_", "lt_sub_iff_add_lt"));
        assert!(match_rank("add_", "add_assoc") < match_rank("add_", "pow_add_one'"));
        assert_eq!(match_rank("add", "add"), 0);
        assert_eq!(match_rank("add_", "add_comm"), 1);
        assert_eq!(match_rank("ADD_", "add_comm"), 2);
        assert_eq!(match_rank("add_", "pow_add_one'"), 3);
        assert_eq!(match_rank("add_", "lt_sub_iff_add_lt"), 3);
        assert_eq!(match_rank("add_", "a_d_d_x"), 5);
    }
}
