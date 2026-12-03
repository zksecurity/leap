//! Structural authorization of arithmetic shortcuts against pinned definitions.
//! Each reference is data from one Lean release's Init export. It is not another
//! checker, an executable oracle, a list of accepted input hashes, or an axiom.
use crate::{
    env::{Decl, Environment, Hints, Kind, NameKey, Rule},
    parse::{Input, flag, uint},
    term::*,
};
#[cfg(test)]
use num_bigint::BigUint;
#[cfg(test)]
use num_traits::Zero;
use rustc_hash::{FxHashMap, FxHashSet};
use std::num::NonZeroUsize;
use std::sync::OnceLock;

pub use crate::verified_shift::shift_right;

struct Reference {
    input: Input,
    declarations: FxHashMap<Name, Decl>,
    group: FxHashMap<Name, Vec<Name>>,
}

/// The pinned arithmetic packages, one per supported Lean release; each is
/// loaded when first tried. `authorized` searches `[1, 0, 2]` (v4.35.0 first).
const REFERENCES: [&str; 3] = [
    include_str!("nat_reference/v4.34.1.ndjson"),
    include_str!("nat_reference/v4.35.0.ndjson"),
    include_str!("nat_reference/v4.29.1.ndjson"),
];

impl Reference {
    fn load(text: &str) -> Self {
        let mut input = Input::new(NonZeroUsize::MIN);
        let est = (text.len() / 54).max(64);
        input.t.reserve(est);
        input.env.reserve_for_export(est);
        let mut reference = Self {
            input,
            declarations: FxHashMap::default(),
            group: FxHashMap::default(),
        };
        let mut doc = crate::json::Document::default();
        let bytes = text.as_bytes();
        let mut start = 0;
        while start < bytes.len() {
            if let Some(len) = reference.input.fast_native_reference_line(&bytes[start..]) {
                start += len + 1;
                continue;
            }
            let end = line_end(bytes, start);
            // A line ends at `\n` or `\r\n`; the last line may lack its ending.
            let line = if end < bytes.len() && end > start && bytes[end - 1] == b'\r' {
                &text[start..end - 1]
            } else {
                &text[start..end]
            };
            reference.record(&mut doc, line);
            start = end + 1;
        }
        reference
    }

    fn record(&mut self, doc: &mut crate::json::Document, line: &str) {
        let Self {
            input,
            declarations,
            group,
        } = self;
        let record = match crate::ingest::decode(doc, line) {
            Ok(record) => record,
            Err(e) => panic!("invalid built-in reference record: {e}"),
        };
        let Some(v) = input
            .commit_term(record)
            .expect("invalid built-in reference term")
        else {
            return;
        };
        if v.get("meta").is_some() {
            return;
        }
        let mut members = Vec::new();
        if let Some(v) = v.get("inductive") {
            for d in v.field("types").unwrap().elements().unwrap() {
                let params = uint(d, "numParams").unwrap();
                let indices = uint(d, "numIndices").unwrap();
                let ty = input.expr(d.field("type").unwrap()).unwrap();
                let result = reference_result(&input.t, ty, params + indices);
                let d = input
                    .base_decl(
                        d,
                        Kind::Inductive {
                            params,
                            indices,
                            ctors: input.names(d.field("ctors").unwrap()).unwrap(),
                            recursive: flag(d, "isRec").unwrap(),
                            reflexive: flag(d, "isReflexive").unwrap(),
                            nested: uint(d, "numNested").unwrap(),
                            all: input.names(d.field("all").unwrap()).unwrap(),
                            result,
                            // References carry no index level.
                            index: 0,
                        },
                    )
                    .unwrap();
                members.push(d.name);
                declarations.insert(d.name, d);
            }
            for d in v.field("ctors").unwrap().elements().unwrap() {
                let d = input
                    .base_decl(
                        d,
                        Kind::Constructor {
                            induct: input.name(d.field("induct").unwrap()).unwrap(),
                            params: uint(d, "numParams").unwrap(),
                            fields: uint(d, "numFields").unwrap(),
                        },
                    )
                    .unwrap();
                members.push(d.name);
                declarations.insert(d.name, d);
            }
            for d in v.field("recs").unwrap().elements().unwrap() {
                let rules = d
                    .field("rules")
                    .unwrap()
                    .elements()
                    .unwrap()
                    .map(|r| Rule {
                        ctor: input.name(r.field("ctor").unwrap()).unwrap(),
                        nfields: uint(r, "nfields").unwrap(),
                        rhs: input.expr(r.field("rhs").unwrap()).unwrap(),
                    })
                    .collect();
                let d = input
                    .base_decl(
                        d,
                        Kind::Recursor {
                            params: uint(d, "numParams").unwrap(),
                            indices: uint(d, "numIndices").unwrap(),
                            motives: uint(d, "numMotives").unwrap(),
                            minors: uint(d, "numMinors").unwrap(),
                            rules,
                            k: flag(d, "k").unwrap(),
                            induct: 0,
                        },
                    )
                    .unwrap();
                members.push(d.name);
                declarations.insert(d.name, d);
            }
        } else {
            let (key, v) = v.members().next().unwrap();
            let kind = match &*key.unwrap() {
                "def" => Kind::Definition {
                    value: input.expr(v.field("value").unwrap()).unwrap(),
                    hints: Hints::Opaque,
                },
                "axiom" => Kind::Axiom,
                "thm" | "opaque" => Kind::Opaque,
                "quot" => Kind::Quot(v.field("kind").unwrap().as_str().unwrap().into()),
                _ => panic!("unknown reference declaration"),
            };
            let d = input.base_decl(v, kind).unwrap();
            members.push(d.name);
            declarations.insert(d.name, d);
        }
        for &n in &members {
            group.insert(n, members.clone());
        }
    }
}

/// The index of the first `\n` in `bytes` at or after `start`, or the length.
fn line_end(bytes: &[u8], start: usize) -> usize {
    let mut i = start;
    while i < bytes.len() && bytes[i] != b'\n' {
        i += 1;
    }
    i
}

struct Match<'a> {
    actual: &'a Terms,
    env: &'a Environment,
    /// How the check resolves spellings (`synthetic::resolve`).
    context: &'a crate::synthetic::Context,
    reference: &'a Reference,
    /// The reference constants met, each with the actual constant in its place.
    dependencies: Vec<(Name, Name)>,
    expressions: FxHashSet<(Expr, Expr)>,
    levels: FxHashSet<(Level, Level)>,
    params: &'a [Name],
    reference_params: &'a [Name],
}
impl Match<'_> {
    fn name(&self, actual: Name, expected: Name) -> bool {
        same_name_modulo_copy(self.env, actual, &self.reference.input.env, expected)
    }
    fn level(&mut self, actual: Level, expected: Level) -> bool {
        if !self.levels.insert((actual, expected)) {
            return true;
        }
        match (
            &self.actual.u.levels[actual as usize],
            &self.reference.input.t.u.levels[expected as usize],
        ) {
            (Univ::Zero, Univ::Zero) => true,
            (Univ::Param(a), Univ::Param(b)) => {
                match (
                    self.params.iter().position(|p| p == a),
                    self.reference_params.iter().position(|p| p == b),
                ) {
                    (Some(i), Some(j)) => i == j,
                    (None, None) => self.name(*a, *b),
                    _ => false,
                }
            }
            (Univ::Succ(a), Univ::Succ(b)) => self.level(*a, *b),
            (Univ::Max(a, b), Univ::Max(c, d)) | (Univ::IMax(a, b), Univ::IMax(c, d)) => {
                self.level(*a, *c) && self.level(*b, *d)
            }
            _ => false,
        }
    }
    fn expr(&mut self, actual: Expr, expected: Expr) -> bool {
        if !self.expressions.insert((actual, expected)) {
            return true;
        }
        match (
            &self.actual.nodes[actual as usize],
            &self.reference.input.t.nodes[expected as usize],
        ) {
            (Node::Bound(a), Node::Bound(b)) => a == b,
            (Node::Sort(a), Node::Sort(b)) => self.level(*a, *b),
            (Node::Const(a, us), Node::Const(b, vs)) => {
                self.dependencies.push((*b, *a));
                if !self.name(*a, *b) || us.len() != vs.len() {
                    return false;
                }
                for (&u, &v) in us.iter().zip(vs.iter()) {
                    if !self.level(u, v) {
                        return false;
                    }
                }
                true
            }
            (Node::App(a, b), Node::App(c, d))
            | (Node::Pi(a, b), Node::Pi(c, d))
            | (Node::Lam(a, b), Node::Lam(c, d)) => self.expr(*a, *c) && self.expr(*b, *d),
            (Node::Let(a, b, c), Node::Let(d, e, f)) => {
                self.expr(*a, *d) && self.expr(*b, *e) && self.expr(*c, *f)
            }
            (Node::Proj(a, i, x), Node::Proj(b, j, y)) => {
                self.dependencies.push((*b, *a));
                self.name(*a, *b) && i == j && self.expr(*x, *y)
            }
            (Node::Nat(a), Node::Nat(b)) => {
                if let Some(&n) = self.reference.input.env.name_map().get("Nat") {
                    let Some(actual) = crate::synthetic::resolve(self.env, self.context, "Nat") else {
                        return false;
                    };
                    self.dependencies.push((n, actual));
                }
                a == b
            }
            (Node::Str(a), Node::Str(b)) => a == b,
            _ => false,
        }
    }
    fn names(&mut self, a: &[Name], b: &[Name]) -> bool {
        a.len() == b.len() && a.iter().zip(b).all(|(&a, &b)| self.name(a, b))
    }
    fn kind(&mut self, a: &Kind, b: &Kind) -> bool {
        match (a, b) {
            (Kind::Definition { value: a, .. }, Kind::Definition { value: b, .. }) => {
                self.expr(*a, *b)
            }
            (Kind::Axiom, Kind::Axiom) | (Kind::Opaque, Kind::Opaque) => true,
            (
                Kind::Inductive {
                    params: ap,
                    indices: ai,
                    ctors: ac,
                    recursive: ar,
                    all: aa,
                    ..
                },
                Kind::Inductive {
                    params: bp,
                    indices: bi,
                    ctors: bc,
                    recursive: br,
                    all: ba,
                    ..
                },
            ) => ap == bp && ai == bi && ar == br && self.names(ac, bc) && self.names(aa, ba),
            (
                Kind::Constructor {
                    induct: a,
                    params: ap,
                    fields: af,
                },
                Kind::Constructor {
                    induct: b,
                    params: bp,
                    fields: bf,
                },
            ) => self.name(*a, *b) && ap == bp && af == bf,
            (
                Kind::Recursor {
                    params: ap,
                    indices: ai,
                    motives: am,
                    minors: an,
                    rules: ar,
                    k: ak,
                    ..
                },
                Kind::Recursor {
                    params: bp,
                    indices: bi,
                    motives: bm,
                    minors: bn,
                    rules: br,
                    k: bk,
                    ..
                },
            ) => {
                if (ap, ai, am, an, ak) != (bp, bi, bm, bn, bk) || ar.len() != br.len() {
                    return false;
                }
                for (a, b) in ar.iter().zip(br) {
                    if !self.name(a.ctor, b.ctor)
                        || a.nfields != b.nfields
                        || !self.expr(a.rhs, b.rhs)
                    {
                        return false;
                    }
                }
                true
            }
            (Kind::Quot(a), Kind::Quot(b)) => a == b,
            _ => false,
        }
    }
}

/// Whether operation `name`'s whole defining package is one of the pinned
/// references, for a check resolving spellings in `context`.
pub fn authorized(t: &Terms, env: &Environment, context: &crate::synthetic::Context, name: Name) -> bool {
    // Try v4.35.0 first (current Lean stack & CompPoly/CompStark), then v4.34.1, then v4.29.1.
    matches(reference(1), t, env, context, name)
        || matches(reference(0), t, env, context, name)
        || matches(reference(2), t, env, context, name)
}

/// The pinned reference `REFERENCES[i]`, loaded on first use.
fn reference(i: usize) -> &'static Reference {
    static LOADED: [OnceLock<Reference>; REFERENCES.len()] = [OnceLock::new(), OnceLock::new(), OnceLock::new()];
    LOADED[i].get_or_init(|| Reference::load(REFERENCES[i]))
}

/// Whether `s` names a declaration native results stand for: `Nat.beq` and `Nat.ble` give `Bool.true` or
/// `Bool.false`, the others a literal of `Nat`, which unfolds to `Nat.zero` and `Nat.succ`.
fn is_result_name(s: &str) -> bool {
    s == "Nat" || s == "Nat.zero" || s == "Nat.succ" || s == "Bool.true" || s == "Bool.false"
}

fn matches(reference: &Reference, t: &Terms, env: &Environment, context: &crate::synthetic::Context, name: Name) -> bool {
    let Some(&root) = reference.input.env.name_map().get(&env.names()[name as usize]) else {
        return false;
    };
    // Display text need not determine a name, so the queried name itself must
    // be the reference root.
    if !env.same_name(name, &reference.input.env, root) {
        return false;
    }
    // Each reference declaration is visited with the actual declaration in its
    // place: the constant the actual term has where the reference has it, so
    // that a package member installed under a copy name is still found. Group
    // members no term reaches are looked up by name.
    let mut todo = vec![(root, Some(name))];
    let mut visited = FxHashSet::default();
    let mut members = FxHashSet::default();
    while let Some((n, paired)) = todo.pop() {
        let actual_name = match paired {
            Some(a) => a,
            None if members.contains(&n) => continue,
            None => match crate::synthetic::resolve(env, context, &reference.input.env.names()[n as usize]) {
                Some(a) => a,
                None => return false,
            },
        };
        if !visited.insert((n, actual_name)) {
            continue;
        }
        // A result names these by display text (`nbe::Known`): the package's must be the declarations the text names,
        // or its results would be another package's values.
        let text = &reference.input.env.names()[n as usize];
        if is_result_name(text.as_ref()) && crate::synthetic::resolve(env, context, text) != Some(actual_name) {
            return false;
        }
        members.insert(n);
        let Some(expected) = reference.declarations.get(&n) else {
            return false;
        };
        let Some(actual) = env.decls().get(&actual_name) else {
            return false;
        };
        if actual.params.len() != expected.params.len() || actual.unsafe_ || actual.partial {
            return false;
        }
        let mut matcher = Match {
            actual: t,
            env,
            context,
            reference,
            dependencies: Vec::new(),
            expressions: FxHashSet::default(),
            levels: FxHashSet::default(),
            params: &actual.params,
            reference_params: &expected.params,
        };
        if !matcher.name(actual_name, n)
            || !matcher.expr(actual.ty, expected.ty)
            || !matcher.kind(&actual.kind, &expected.kind)
        {
            return false;
        }
        todo.reserve(matcher.dependencies.len());
        for (b, a) in matcher.dependencies {
            todo.push((b, Some(a)));
        }
        if let Some(group) = reference.group.get(&n) {
            let mut gi = 0;
            while gi < group.len() {
                let g = group[gi];
                if g != n {
                    todo.push((g, None));
                }
                gi += 1;
            }
        }
    }
    true
}

/// Whether name `n` of `env` is name `m` of `other` once the copy components
/// `._leap_copy.k` that module views mint for repeated declarations are
/// dropped from `n`. Only `Input::declaration_name` makes that component.
fn same_name_modulo_copy(env: &Environment, n: Name, other: &Environment, m: Name) -> bool {
    if let NameKey::Num(p, _) = &env.name_keys()[n as usize]
        && let NameKey::Str(q, s) = &env.name_keys()[*p as usize]
        && s.as_ref() == crate::parse::COPY
    {
        return same_name_modulo_copy(env, *q, other, m);
    }
    match (&env.name_keys()[n as usize], &other.name_keys()[m as usize]) {
        (NameKey::Root, NameKey::Root) => true,
        (NameKey::Str(p, a), NameKey::Str(q, b)) => a == b && same_name_modulo_copy(env, *p, other, *q),
        (NameKey::Num(p, a), NameKey::Num(q, b)) => a == b && same_name_modulo_copy(env, *p, other, *q),
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn arbitrary_right_shift_uses_word_and_bit_parts() {
        let value = BigUint::new(vec![0x12345678, 0x9abcdef0, 0x87654321, 1]);
        // All counts use the same digit algorithm, including nonzero results
        // and whole-word boundaries.
        for count in [
            0usize, 1, 7, 31, 32, 33, 63, 64, 65, 95, 96, 97, 127, 128, 200,
        ] {
            assert_eq!(shift_right(value.clone(), &count.into()), &value >> count);
        }
        let huge = BigUint::from(1u32) << 128usize;
        assert_eq!(shift_right(value, &huge), BigUint::zero());
    }
    /// The spellings are the fixed ones and the members of the pinned packages' groups of several declarations, which
    /// `matches` looks up by spelling.
    #[test]
    fn spellings_are_the_fixed_ones_and_the_packages_group_members() {
        let mut spellings: Vec<String> = (0..REFERENCES.len())
            .flat_map(|i| {
                let reference = reference(i);
                reference.group.iter().filter(|(_, group)| group.len() > 1).map(|(&n, _)| reference.input.env.names()[n as usize].to_string())
            })
            .chain(crate::synthetic::FIXED.iter().map(|s| s.to_string()))
            .collect();
        spellings.sort();
        spellings.dedup();
        assert_eq!(spellings, crate::synthetic::SPELLINGS);
    }
    #[test]
    fn pinned_arithmetic_packages_authorize_their_operations() {
        for source in REFERENCES {
            pinned_arithmetic_package_authorizes_its_operations(source);
        }
    }
    #[test]
    fn pinned_arithmetic_packages_use_only_theorem_opaque_entries() {
        for source in REFERENCES {
            let mut document = crate::json::Document::default();
            let mut theorems = 0;
            for (line_number, line) in source.lines().enumerate() {
                if let crate::ingest::Record::Other(fields) =
                    crate::ingest::decode(&mut document, line).unwrap()
                {
                    assert!(fields.get("opaque").is_none(), "opaque at line {}", line_number + 1);
                    theorems += usize::from(fields.get("thm").is_some());
                }
            }
            assert!(theorems > 0);
        }
    }
    #[test]
    fn copy_names_compare_as_their_display_names() {
        let mut actual = Input::new(NonZeroUsize::MIN);
        let mut reference = Input::new(NonZeroUsize::MIN);
        let name = |env: &mut Environment, parts: &[&str], copy: Option<u64>| {
            let mut n = 0;
            for part in parts {
                n = env.str_name(n, part);
            }
            if let Some(k) = copy {
                let marker = env.str_name(n, crate::parse::COPY);
                n = env.num_name(marker, k.into());
            }
            n
        };
        let helper = name(&mut reference.env, &["Nat", "add", "_f"], None);
        let copy = name(&mut actual.env, &["Nat", "add", "_f"], Some(1));
        let other = name(&mut actual.env, &["Nat", "add", "_g"], Some(1));
        let plain = name(&mut actual.env, &["Nat", "add", "_f"], None);
        assert!(same_name_modulo_copy(&actual.env, copy, &reference.env, helper));
        assert!(same_name_modulo_copy(&actual.env, plain, &reference.env, helper));
        assert!(!same_name_modulo_copy(&actual.env, other, &reference.env, helper));
        let reference_copy = name(&mut reference.env, &["Nat", "add", "_f"], Some(1));
        assert!(!same_name_modulo_copy(&actual.env, plain, &reference.env, reference_copy));
    }
    #[test]
    fn shift_left_authorizes_without_certificate_support() {
        for source in REFERENCES {
            let mut reference = Reference::load(source);
            let mut actual = reference.input.env.detached();
            *actual.decls_mut() = (
                reference
                    .declarations
                    .iter()
                    .map(|(&name, decl)| (name, std::sync::Arc::new(decl.clone())))
                    .collect()
            );
            let shift_left = actual.name_map()["Nat.shiftLeft"];
            let mut todo = vec![shift_left];
            let mut members = FxHashSet::default();
            while let Some(n) = todo.pop() {
                if !members.insert(n) {
                    continue;
                }
                let decl = &reference.declarations[&n];
                let mut matcher = Match {
                    actual: &reference.input.t,
                    env: &actual,
                    context: &crate::synthetic::Context::LIVE,
                    reference: &reference,
                    dependencies: Vec::new(),
                    expressions: FxHashSet::default(),
                    levels: FxHashSet::default(),
                    params: &decl.params,
                    reference_params: &decl.params,
                };
                assert!(matcher.expr(decl.ty, decl.ty));
                assert!(matcher.kind(&decl.kind, &decl.kind));
                todo.extend(matcher.dependencies.iter().map(|&(b, _)| b));
                todo.extend(&reference.group[&n]);
            }
            *actual.decls_mut() = (actual.decls().iter()
                .filter(|(n,_)| members.contains(n)).map(|(&n,d)| (n,d.clone())).collect());
            for name in [
                "Nat.ble",
                "Nat.sub",
                "Bool",
                "Bool.true",
                "Bool.false",
                "Bool.rec",
                "Eq",
                "Eq.refl",
                "Eq.rec",
            ] {
                assert!(!actual.decls().contains_key(&actual.name_map()[name]), "{name}");
            }
            assert!(authorized(&reference.input.t, &actual, &crate::synthetic::Context::LIVE, shift_left));
        }
    }
    fn pinned_arithmetic_package_authorizes_its_operations(source: &str) {
        let mut input = Input::new(NonZeroUsize::MIN);
        input.read(source.as_bytes(), None).unwrap();
        for operation in [
            "add",
            "sub",
            "mul",
            "pow",
            "div",
            "mod",
            "gcd",
            "beq",
            "ble",
            "land",
            "lor",
            "xor",
            "shiftLeft",
            "shiftRight",
        ] {
            let name = input.env.name_map()[format!("Nat.{operation}").as_str()];
            assert!(authorized(&input.t, &input.env, &crate::synthetic::Context::LIVE, name), "Nat.{operation}");
        }
    }
}

#[cfg(test)]
#[path = "nat_reference/image_tests.rs"]
mod image_tests;

/// The sort ending a built-in reference inductive's type, a literal telescope
/// of its parameters and indices.
pub(crate) fn reference_result(t: &crate::term::Terms, mut ty: crate::term::Expr, binders: usize) -> crate::term::Level {
    for _ in 0..binders {
        let crate::term::Node::Pi(_, body) = &t.nodes[ty as usize] else {
            panic!("built-in reference inductive type is not a literal telescope");
        };
        ty = *body;
    }
    let crate::term::Node::Sort(level) = &t.nodes[ty as usize] else {
        panic!("built-in reference inductive type does not end in a sort");
    };
    *level
}
