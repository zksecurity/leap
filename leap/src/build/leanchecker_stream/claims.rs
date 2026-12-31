#![forbid(unsafe_code)]
//! What the checker holds a theorem to that a vlean claim proves ([`crate::claims`]).
//!
//! What a claim proves is a statement with all the declarations below it. So when a module has a certificate, every module is checked in
//! its own view ([`super::replay_views_isolated_from`]), over what its imports and theirs declare, and [`Rows`] keeps of each module what
//! the kernel was sent. No file is taken at its word for what a theorem rests on, as in Lean's `exportedAxiomsExt`.
use super::{ModBitSet, ModConst, ModExpr, ModKind, PipeHeader, PipeMod};
use leap_kernel::parse::Input;
use leap_kernel::term as kt;
use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;

/// The names that the kernel looks up by itself, which no term has to have: for the literals of strings (`nbe/string_schema.rs`)
/// and numbers (`Known` in `nbe.rs`), for quotients (`quotient.rs`), and for the statements and certificates of claims
/// (`ImplicitPins` in `vlean/cert.rs`). They are `SPELLINGS` in its `synthetic.rs`, whole, so that none is left to be reached from
/// another one, which need not be so in a file.
const KERNEL_SPELLINGS: [&str; 25] = [
    "And", "Bool", "Bool.false", "Bool.true", "Char", "Char.ofNat", "Eq", "Iff", "List", "List.cons", "List.nil",
    "Nat", "Nat.succ", "Nat.zero", "Nonempty", "Quot", "Quot.mk", "String", "String.ofList", "True", "autoParam",
    "eagerReduce", "optParam", "outParam", "semiOutParam",
];

/// The constants that a certificate is recognised by.
pub(super) struct Certificates {
    sound: kt::Name,
    intro: kt::Name,
}

impl Certificates {
    pub(super) fn new(input: &mut Input) -> Self {
        let truth = input.str_name(0, "True");
        let vlean = input.str_name(0, crate::claims::SOUND[0]);
        Certificates { sound: input.str_name(vlean, crate::claims::SOUND[1]), intro: input.str_name(truth, "intro") }
    }

    /// Whether the proof of `c` is a certificate.
    ///
    /// This finds every one that the kernel can take for its claim. The kernel takes that way only for a theorem, by the value it is sent
    /// (`certificate_candidate_head` in `leap-kernel`), and refuses it (`validate_certificate_grammar`) unless the value is up to three
    /// constants bound, and then `VLean.sound` applied to two texts, a statement and `True.intro`, neither constant with universes: what is
    /// looked for here, by the constants' names alone, whether they are installed or not, and without the conditions on the bound constants
    /// and the types. The kernel replays any other theorem about `VLean.sound` as every theorem, or refuses it.
    fn is_one(&self, pm: &PipeMod, names: &[kt::Name], c: &ModConst) -> bool {
        let ModKind::Thm { value, .. } = c.kind else { return false };
        let node = |e: u32| &pm.exprs[e as usize];
        let is = |e: u32, name: kt::Name| matches!(node(e), &ModExpr::Const(n, _, levels) if names[n as usize] == name && levels == 0);
        let mut e = value;
        for _ in crate::claims::STANDARD_AXIOMS {
            let &ModExpr::Let(_, axiom, body) = node(e) else { break };
            if !matches!(node(axiom), ModExpr::Const(..)) { return false; }
            e = body;
        }
        let mut args = [e; 4];
        for at in (0..4).rev() {
            let &ModExpr::App(f, arg) = node(e) else { return false };
            (e, args[at]) = (f, arg);
        }
        is(e, self.sound) && is(args[3], self.intro) && args[..2].iter().all(|&text| matches!(node(text), ModExpr::Str(_)))
    }

    /// Whether `pm` has a theorem with a certificate for a proof.
    pub(super) fn are_in(&self, pm: &PipeMod, names: &[kt::Name]) -> bool { pm.consts.iter().any(|c| self.is_one(pm, names, c)) }

    /// The theorems of `pm` with a certificate for a proof.
    pub(super) fn of(&self, pm: &PipeMod, names: &[kt::Name]) -> Vec<kt::Name> {
        pm.consts.iter().filter(|c| self.is_one(pm, names, c)).map(|c| names[c.name as usize]).collect()
    }
}

enum Kind { Quot(u8), Induct { nested: u32 }, Rec, Other }

/// What a module declares under a name.
struct Row {
    kind: Kind,
    /// The replay leaves out what is `unsafe` or `partial`.
    is_safe: bool,
    /// The names in the declaration, but its own.
    used: Box<[kt::Name]>,
}

/// What the modules declare, as the kernel was sent it.
pub(super) struct Rows {
    declared: FxHashMap<kt::Name, SmallVec<[(u32, Row); 1]>>,
    certified: FxHashSet<kt::Name>,
}

impl Rows {
    pub(super) fn new() -> Self { Rows { declared: FxHashMap::default(), certified: FxHashSet::default() } }

    /// Keep what `pm`, module `module`, declares.
    pub(super) fn record(&mut self, module: u32, pm: &PipeMod, names: &[kt::Name], certificates: &Certificates) {
        self.certified.extend(certificates.of(pm, names));
        let mut at = vec![0u32; pm.exprs.len()];
        for (now, c) in (1u32..).zip(&pm.consts) {
            let mut used: FxHashSet<u32> = FxHashSet::default();
            let mut stack = vec![c.ty];
            let kind = match &c.kind {
                ModKind::Def { value, .. } | ModKind::Thm { value, .. } | ModKind::Opaque { value, .. } => { stack.push(*value); Kind::Other }
                ModKind::Axiom | ModKind::ThmOmitted { .. } => Kind::Other,
                ModKind::Quot(kind) => Kind::Quot(*kind),
                ModKind::Induct { all, ctors, nnested, .. } => {
                    used.extend(all.iter().chain(ctors));
                    Kind::Induct { nested: if all.first() == Some(&c.name) { *nnested } else { 0 } }
                }
                ModKind::Ctor { induct, .. } => { used.insert(*induct); Kind::Other }
                ModKind::Rec { all, rules, .. } => {
                    used.extend(all);
                    for rule in rules { used.insert(rule.ctor); stack.push(rule.rhs); }
                    Kind::Rec
                }
            };
            while let Some(e) = stack.pop() {
                if std::mem::replace(&mut at[e as usize], now) == now { continue; }
                match pm.exprs[e as usize] {
                    ModExpr::Const(n, _, _) => { used.insert(n); }
                    ModExpr::App(a, b) | ModExpr::Lam(a, b) | ModExpr::Pi(a, b) => stack.extend([a, b]),
                    ModExpr::Let(a, b, c) => stack.extend([a, b, c]),
                    ModExpr::Proj(s, _, e) => { used.insert(s); stack.push(e); }
                    ModExpr::BVar(_) | ModExpr::Sort(_) | ModExpr::Nat(_) | ModExpr::BigNat(_) | ModExpr::Str(_) => {}
                }
            }
            used.remove(&c.name);
            let row = Row {
                kind, is_safe: !c.unsafe_ && !matches!(c.kind, ModKind::Def { partial: true, .. }), used: used.iter().map(|&n| names[n as usize]).collect(),
            };
            self.declared.entry(names[c.name as usize]).or_default().push((module, row));
        }
    }

    /// Refuse the modules when one of them has a theorem that a claim proves, by its certificate or by another proof, that rests on
    /// something which the kernel could have otherwise than the files say. `imports` are the modules below each one.
    ///
    /// This looks at every name that the theorem and its proof reach: through types and bodies, by the axioms that the claim permits, by all
    /// that the kernel looks up by itself, and through inductive types and quotients as wholes, with the recursors that the kernel makes for
    /// a type and the four constants that it makes for quotients.
    /// - No name has a second declaration in the view, in one module or in two, the same or another, for example as an axiom and as
    ///   a theorem that states it. The kernel would take one of them.
    /// - No declaration is `unsafe` or `partial`: the replay leaves those out. A name that nobody declares is refused by the replay.
    /// - Of what the kernel makes itself, the module of the type or the quotient has a row each, of its kind. The replay compares
    ///   those rows with what the kernel made, but it takes any row of a recursor's name for one, and does not notice a missing
    ///   constant of quotients.
    ///
    /// With that, the kernel has under every such name what the file says: the declaration that it was sent, or its own that the
    /// replay found the same.
    ///
    /// A proof beside a claim can come back to the theorem only by one that an import has, itself, through a lemma or as another
    /// duplicate. The theorem has two declarations in that view, and is refused. Within the module the replay finds no order for
    /// such a proof.
    pub(super) fn refuse_unlike_files(&self, input: &mut Input, header: &PipeHeader, imports: &[ModBitSet]) -> Result<(), String> {
        let unsaid = KERNEL_SPELLINGS.map(|name| name.split('.').fold(0, |n, part| input.str_name(n, part)));
        let mut theorems: Vec<(u32, kt::Name)> = self.certified.iter()
            .flat_map(|&theorem| self.declared[&theorem].iter().map(move |&(module, _)| (module, theorem))).collect();
        theorems.sort_unstable();
        theorems.dedup();
        let mut of = None;
        // What an earlier theorem of the module rests on has one declaration each.
        let mut seen: FxHashSet<kt::Name> = FxHashSet::default();
        for (module, theorem) in theorems {
            if of.replace(module) != Some(module) { seen.clear(); }
            let name = |m: u32| &header.mods[m as usize].name;
            let refused = |input: &Input, why: String| Err(format!("Cannot check '{}' in {}: {why}.", input.name_text(theorem), name(module)));
            let mut left: Vec<kt::Name> = unsaid.into_iter().chain([theorem]).collect();
            while let Some(n) = left.pop() {
                if !seen.insert(n) { continue; }
                let mut of = self.declared.get(&n).into_iter().flatten().filter(|(m, _)| *m == module || imports[module as usize].contains(*m));
                let Some((first, row)) = of.next() else { continue };
                if let Some((second, _)) = of.next() {
                    let (first, second, n) = (name(*first), name(*second), input.name_text(n));
                    let twice = if first == second { format!("{first} declares '{n}' twice") } else { format!("both {first} and {second} declare '{n}'") };
                    return refused(input, format!("{twice}, and everything a vlean certificate rests on must have exactly one declaration"));
                }
                if !row.is_safe {
                    return refused(input, format!("'{}' in {} is unsafe or partial, and a vlean certificate rests on it", input.name_text(n), name(*first)));
                }
                left.extend(&row.used);
                // What the kernel makes with this declaration, by the name and whether a row is of that.
                let mut made: Vec<(kt::Name, fn(&Kind) -> bool)> = Vec::new();
                match row.kind {
                    Kind::Induct { nested } => {
                        made.push((input.str_name(n, "rec"), |kind| matches!(kind, Kind::Rec)));
                        for i in 1..=nested { made.push((input.str_name(n, &format!("rec_{i}")), |kind| matches!(kind, Kind::Rec))); }
                    }
                    Kind::Quot(_) => {
                        let quot = input.str_name(0, "Quot");
                        made.push((quot, |kind| matches!(kind, Kind::Quot(0))));
                        made.push((input.str_name(quot, "mk"), |kind| matches!(kind, Kind::Quot(1))));
                        made.push((input.str_name(quot, "lift"), |kind| matches!(kind, Kind::Quot(2))));
                        made.push((input.str_name(quot, "ind"), |kind| matches!(kind, Kind::Quot(3))));
                    }
                    Kind::Rec | Kind::Other => {}
                }
                for (made, is_that) in made {
                    if !self.declared.get(&made).is_some_and(|of| of.iter().any(|(m, row)| m == first && row.is_safe && is_that(&row.kind))) {
                        return refused(input, format!("{} declares '{}' without the '{}' that belongs to it, and a vlean certificate rests on it",
                            name(*first), input.name_text(n), input.name_text(made)));
                    }
                    left.push(made);
                }
            }
        }
        Ok(())
    }
}

/// The kernel's message `e` with the names that the modules have. In the view of a module the kernel has a name of its own
/// (`T._leap_copy.#1`) for a constant whose name another module has too.
pub(super) fn with_original_names(e: &str) -> String {
    const COPY: &str = "._leap_copy.";
    let mut parts = e.split(COPY);
    let mut said = parts.next().unwrap_or_default().to_owned();
    for part in parts {
        // The kernel's own component is followed by a number. A name that somebody gave stays as it is.
        let after = part.strip_prefix('#').map(|number| number.trim_start_matches(|c: char| c.is_ascii_digit())).filter(|after| after.len() + 1 < part.len());
        if after.is_none() { said.push_str(COPY); }
        said.push_str(after.unwrap_or(part));
    }
    said
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_kernels_spellings_are_all_looked_at() {
        let source = include_str!("../../../../kernel/src/synthetic.rs");
        let list = source.split_once("SPELLINGS: [&str;").and_then(|(_, rest)| rest.split_once("= [")?.1.split_once("];")).expect("the kernel's list").0;
        assert_eq!(list.split('"').skip(1).step_by(2).collect::<Vec<_>>(), KERNEL_SPELLINGS);
    }

    #[test]
    fn a_message_has_the_names_of_the_files() {
        for (kernel, file) in [
            ("unknown constant A._leap_copy.#1", "unknown constant A"),
            ("`A._leap_copy.#12.b` and `C._leap_copy.#3`.", "`A.b` and `C`."),
            ("«A._leap_copy.foo», A._leap_copy.#, A._leap_copy.1", "«A._leap_copy.foo», A._leap_copy.#, A._leap_copy.1"),
        ] { assert_eq!(with_original_names(kernel), file); }
    }
}
