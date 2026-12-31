//! What the selected theorems rest on, in the environment that the build made.
use super::source::{File, Selection, waiting};
use super::{Refusal, Workspace, implication, refuse};
use crate::build::export::{Decl, Env, Options, export_names, with_env};
use crate::elab::decl_places::{Component, FullName};
use crate::env::{Const, Kind};
use crate::name::Name;
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::BTreeSet;
use std::path::Path;

pub(super) struct Found {
    /// The names of the theorems to prove as vlean writes them, one for each selected one: with hypotheses, it is another
    /// theorem ([`implication`]).
    pub names: Vec<String>,
    /// The assumed theorems that each has for hypotheses.
    pub hypotheses: Vec<Vec<FullName>>,
    /// Which of them a claim proves already.
    pub is_claimed: Vec<bool>,
    /// The theorems that claims prove among all that the selected ones rest on: under which name, and the claim's text.
    pub claims: Vec<(String, String)>,
    /// From selected theorems to axioms that claims do not permit, one path to each axiom.
    pub other_axioms: Vec<Vec<String>>,
    /// The excluded theorems that selected ones rest on, each with a selected one.
    pub still_proved: Vec<(String, String)>,
    /// The declarations that only replaced proofs use: a file and a place in it.
    pub unused: Vec<(usize, usize)>,
}

/// Look into the environment of the selected modules, and write the kernel export of the theorems `picked` to `export`, with those
/// of `assumed` that they use for hypotheses.
pub(super) fn read(ws: &Workspace, selection: &Selection, picked: &[(usize, usize)], excluded: &[(usize, usize)], assumed: &[FullName], export: &Path) -> Result<Found, Refusal> {
    let failed = |message: String| Refusal { code: "internal", message, names: Vec::new() };
    let found = with_env(&ws.set(), &waiting(ws), &selection.modules(), |mut env, modules| {
        let own = own_constants(&env, &selection.files, modules);
        let mut roots = Vec::new();
        for &(file, place) in picked {
            let name = selection.files[file].places[place].name.user();
            roots.push(*own[file].get(&name).ok_or_else(|| format!("{name} is not in the build of {}", selection.files[file].module))?);
        }
        let (hypotheses, theorems) = match assume(&mut env, selection, picked, assumed, modules, &mut roots) {
            Ok(assumed) => assumed,
            Err(refusal) => return Ok(Err(refusal)),
        };
        let module = env.module_of(&theorems);
        let mut env = env.with(&module)?;
        let used: Vec<Name> = hypotheses.iter().flatten().copied().collect();
        let hypotheses = hypotheses.iter().map(|of| of.iter().map(|&n| FullName::of(&env.st.names, n)).collect()).collect();
        let mut names = Vec::new();
        for &root in &roots {
            names.push(crate::claims::spelled(&env.st.names, root).ok_or_else(|| format!("vlean cannot write the name {}", env.st.names.display(root)))?);
        }
        let mut reached = Reached::default();
        for &root in &roots { reached.from(&mut env, root)?; }
        let is_claimed = roots.iter().map(|root| reached.claimed.contains(root)).collect();
        let other_axioms = if reached.axioms.is_empty() { Vec::new() } else { reached.axioms.iter().map(|&a| reached.path(&env, a)).collect() };
        let still_proved = excluded.iter().filter_map(|&(file, place)| {
            let name = selection.files[file].places[place].name.user();
            let n = *own[file].get(&name).filter(|n| reached.from.contains_key(n) && !reached.claimed.contains(n))?;
            Some((name.to_string(), reached.path(&env, n).swap_remove(0)))
        }).collect();
        let unused = if other_axioms.is_empty() { unused(&mut env, selection, picked, &own, &used) } else { Vec::new() };
        if other_axioms.is_empty() {
            let mut out = std::fs::File::create(export).map_err(|e| format!("{}: {e}", export.display()))?;
            export_names(env, roots, Options::default(), &mut out)?;
        }
        Ok(Ok(Found { names, hypotheses, is_claimed, claims: reached.claims, other_axioms, still_proved, unused }))
    });
    found.map_err(|e| failed(e.into()))?
}

/// The hypotheses of each of `roots`, the theorems `picked`, among those that the caller calls `assumed`, and the theorems that
/// have them, which take the places of theirs in `roots`. A theorem that a claim proves keeps it.
fn assume(env: &mut Env, selection: &Selection, picked: &[(usize, usize)], assumed: &[FullName], modules: &[String], roots: &mut [Name]) -> Result<(Vec<Vec<Name>>, Vec<Const>), Refusal> {
    let mut names = Vec::new();
    for wanted in assumed {
        let n = implication::assumed(env, wanted)?;
        if roots.contains(&n) { return refuse("assumption", format!("{wanted} is selected and assumed. Leave out one of the two.")).map_err(|r: Refusal| r.about([wanted.to_string()])); }
        if !names.contains(&n) { names.push(n); }
    }
    let (mut hypotheses, mut theorems) = (vec![Vec::new(); roots.len()], Vec::new());
    if names.is_empty() { return Ok((hypotheses, theorems)); }
    for (k, root) in roots.iter_mut().enumerate() {
        let d = env.find(*root).expect("a selected theorem");
        if env.certificate(d.module, d.values[0]).is_some() { continue; }
        let theorem = *root;
        // One that is proved from them already is claimed as it is.
        let given = env.st.names.str(*root, implication::GIVEN);
        let existing = implication::existing(env, *root, given);
        if let Some(of) = &existing && of.iter().all(|n| names.contains(n)) {
            *root = given;
            hypotheses[k] = of.clone();
            continue;
        }
        let Some(new) = implication::of(env, *root, &names)? else { continue };
        let file = &selection.files[picked[k].0];
        for &n in &new.hypotheses {
            // The source names them.
            let (name, of) = (FullName::of(&env.st.names, n), &modules[env.at[&n].0 as usize]);
            if name.user().0.iter().any(|c| matches!(c, Component::Num(_)) || matches!(c, Component::Str(s) if s.contains(['«', '»']))) {
                return refuse("assumption", format!("no source can name {}, so it cannot be assumed.", name.user()));
            }
            if name.user() != name && *of != file.module {
                return refuse("assumption", format!("{} is private to {of}, so that {} cannot name it. Leave it out of `--assume`, or make it public.", name.user(), file.module));
            }
        }
        if env.at.contains_key(&given) {
            let shown = |n| FullName::of(&env.st.names, n).user().to_string();
            return refuse("assumption", existing.map_or_else(|| format!("there is a declaration {} already, which is the name that this proof needs.", shown(given)), |of|
                format!("the source proves {} by a claim, from {}. Assume exactly those, or bring back its original proof.", shown(theorem), of.into_iter().map(shown).collect::<Vec<_>>().join(", "))));
        }
        *root = new.theorem.name;
        hypotheses[k] = new.hypotheses;
        theorems.push(new.theorem);
    }
    if let Some(k) = names.iter().position(|n| !hypotheses.iter().flatten().any(|h| h == n)) {
        return refuse("assumption", format!("none of the selected theorems uses {} in its proof, or only by way of a claim. Leave it out of `--assume`.", FullName::of(&env.st.names, names[k]).user()));
    }
    Ok((hypotheses, theorems))
}

/// Which of the theorems `picked` rest on one of the declarations that vlean shows as `labels`.
pub(super) fn needing(ws: &Workspace, selection: &Selection, picked: &[(usize, usize)], labels: &std::collections::HashSet<&str>) -> Result<Vec<usize>, Refusal> {
    let needing = with_env(&ws.set(), &waiting(ws), &selection.modules(), |mut env, modules| {
        let own = own_constants(&env, &selection.files, modules);
        let mut needing = Vec::new();
        for (k, &(file, place)) in picked.iter().enumerate() {
            let Some(&root) = own[file].get(&selection.files[file].places[place].name.user()) else { continue };
            let mut reached = Reached::default();
            reached.from(&mut env, root)?;
            let with_hypotheses = FullName([&*FullName::of(&env.st.names, root).0, &[Component::Str(implication::GIVEN.into())]].concat());
            if labels.contains(with_hypotheses.unquoted().as_str()) || reached.from.keys().any(|&n| labels.contains(FullName::of(&env.st.names, n).unquoted().as_str())) { needing.push(k); }
        }
        Ok(needing)
    });
    needing.map_err(|e| Refusal { code: "internal", message: e.into(), names: Vec::new() })
}

/// Each file's constants, by their names without what makes them private.
fn own_constants(env: &Env, files: &[File], modules: &[String]) -> Vec<FxHashMap<FullName, Name>> {
    let place: FxHashMap<usize, usize> = files.iter().enumerate().filter_map(|(i, f)| Some((modules.iter().position(|m| *m == f.module)?, i))).collect();
    let mut own = vec![FxHashMap::default(); files.len()];
    for &n in &env.order {
        if let Some(&i) = place.get(&(env.at[&n].0 as usize)) { own[i].insert(FullName::of(&env.st.names, n).user(), n); }
    }
    own
}

/// The constants that some theorems rest on.
#[derive(Default)]
struct Reached {
    /// Each one with the constant that it was found from.
    from: FxHashMap<Name, Option<Name>>,
    claimed: FxHashSet<Name>,
    claims: Vec<(String, String)>,
    /// Those that claims do not permit.
    axioms: Vec<Name>,
}

impl Reached {
    fn from(&mut self, env: &mut Env, root: Name) -> Result<(), String> {
        let standard = crate::claims::STANDARD_AXIOMS.map(|a| env.st.names.of(a));
        if self.from.contains_key(&root) { return Ok(()); }
        self.from.insert(root, None);
        let mut queue = std::collections::VecDeque::from([root]);
        while let Some(n) = queue.pop_front() {
            let Some(Decl { c, module, values, .. }) = env.find(n) else { return Err(format!("{} is not in the environment", env.st.names.display(n))) };
            if matches!(c.kind, Kind::Axiom) && !standard.contains(&n) { self.axioms.push(n); }
            if matches!(c.kind, Kind::Thm { .. }) && let Some(certificate) = env.certificate(module, values[0]) {
                if !self.claims.contains(&certificate) { self.claims.push(certificate); }
                self.claimed.insert(n);
            }
            for used in uses(env, n, self.claimed.contains(&n)) {
                if let std::collections::hash_map::Entry::Vacant(slot) = self.from.entry(used) {
                    slot.insert(Some(n));
                    queue.push_back(used);
                }
            }
        }
        Ok(())
    }

    /// How `n` was found, from the root.
    fn path(&self, env: &Env, n: Name) -> Vec<String> {
        let mut path = vec![n];
        while let Some(&Some(from)) = self.from.get(path.last().expect("the axiom")) { path.push(from); }
        path.iter().rev().map(|&n| FullName::of(&env.st.names, n).user().to_string()).collect()
    }
}

/// The constants that the declaration `n` names, without its value when `of_type_alone`.
pub(super) fn uses(env: &mut Env, n: Name, of_type_alone: bool) -> Vec<Name> {
    let Some(Decl { c, module, ty, values }) = env.find(n) else { return Vec::new() };
    let mut used = env.used_constants(module, ty);
    match &c.kind {
        Kind::Thm { .. } if !of_type_alone => used.extend(env.used_constants(module, values[0])),
        Kind::Def { .. } | Kind::Opaque { .. } => used.extend(env.used_constants(module, values[0])),
        Kind::Induct { all, ctors, .. } => { used.extend(all); used.extend(ctors); }
        Kind::Ctor { induct, .. } => used.push(*induct),
        Kind::Rec { all, .. } => used.extend(all),
        _ => {}
    }
    used
}

/// The declarations of the files that nothing uses once the proofs of the theorems `picked` are gone: neither another
/// declaration of theirs, as far as the kernel sees it, nor any text of the project outside of those proofs. Something that
/// is not built can still need one without naming it. The new sources name `named`.
fn unused(env: &mut Env, selection: &Selection, picked: &[(usize, usize)], own: &[FxHashMap<FullName, Name>], named: &[Name]) -> Vec<(usize, usize)> {
    type Place = (usize, usize);
    let files = &selection.files;
    let picked: BTreeSet<Place> = picked.iter().copied().collect();
    let replaced = |(file, place): Place| files[file].places[place].proof.ok().filter(|_| picked.contains(&(file, place)));
    // Which declaration of a source each constant belongs to: Lean names those that it makes for one after it.
    let mut places: FxHashMap<Name, Place> = FxHashMap::default();
    for (i, file) in files.iter().enumerate() {
        for (j, p) in file.places.iter().enumerate() {
            if let Some(&n) = own[i].get(&p.name.user()) { places.insert(n, (i, j)); }
        }
    }
    let owner = |env: &Env, mut n: Name| loop {
        if let Some(&place) = places.get(&n) { return Some(place); }
        if n.is_anon() { return None; }
        n = env.st.names.prefix(n);
    };
    // Who uses each declaration, `None` for what is no declaration of the files, and what the replaced proofs use.
    let mut users: FxHashMap<Place, BTreeSet<Option<Place>>> = FxHashMap::default();
    let mut by_proofs: FxHashMap<Place, BTreeSet<Place>> = FxHashMap::default();
    for &n in own.iter().flat_map(|names| names.values()) {
        let user = owner(env, n);
        let is_replaced = user.is_some_and(|u| replaced(u).is_some());
        let is_statement = user.is_some_and(|u| places.get(&n) == Some(&u));
        let stated: FxHashSet<Name> = if is_replaced && is_statement { uses(env, n, true).into_iter().collect() } else { FxHashSet::default() };
        for used in uses(env, n, false) {
            let Some(of) = owner(env, used).filter(|&of| Some(of) != user) else { continue };
            if is_replaced && !stated.contains(&used) {
                by_proofs.entry(user.expect("a replaced theorem")).or_default().insert(of);
            } else {
                users.entry(of).or_default().insert(user);
            }
        }
    }
    for &n in named { if let Some(place) = owner(env, n) { users.entry(place).or_default().insert(None); } }
    let mut left: BTreeSet<Place> = BTreeSet::new();
    let mut queue: Vec<Place> = by_proofs.values().flatten().copied().collect();
    while let Some(place) = queue.pop() {
        if picked.contains(&place) || !left.insert(place) { continue; }
        for (&of, by) in &users { if by.contains(&Some(place)) { queue.push(of); } }
    }
    // The text can use one where the kernel does not see it: in a list of lemmas, or in a file that was not built.
    for &(i, j) in &left {
        let p = &files[i].places[j];
        let word = &p.name.last();
        let by = users.entry((i, j)).or_default();
        // Lean finds it by its attributes or as an instance, and no text tells.
        if p.is_registered { by.insert(None); }
        if selection.others.iter().any(|text| !super::source::mentions(text, word).is_empty()) { by.insert(None); }
        for (k, file) in files.iter().enumerate() {
            for at in file.mentions(word) {
                let around = file.places.iter().position(|p| (p.start..p.end).contains(&at)).map(|l| (k, l));
                if around == Some((i, j)) || around.and_then(replaced).is_some_and(|(start, end)| (start..end).contains(&at)) { continue; }
                by.insert(around);
            }
        }
    }
    loop {
        let used: Vec<Place> = left.iter().copied().filter(|p| users.get(p).is_some_and(|by| by.iter().any(|u| u.is_none_or(|u| !left.contains(&u))))).collect();
        if used.is_empty() { return left.into_iter().collect(); }
        for p in used { left.remove(&p); }
    }
}
