//! Where the declarations of a file are written, as `leap succinct` asks for them: one JSON line for each declaration
//! command that the file elaborates, in the file that [`FILE`] names.
#![forbid(unsafe_code)]
use super::Elab;
use crate::core::Core;
use crate::name::{Name, Names, Part};
use crate::syntax::{Info, Syntax};
use std::io::Write;

/// The environment variable that names the file to append to.
pub const FILE: &str = "LEAP_DECLARATION_PLACES";

/// The last line, once the whole file is elaborated.
pub const END: &str = "end";

/// A name by its components, outside of any table of names.
#[derive(serde::Serialize, serde::Deserialize, Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct FullName(pub Vec<Component>);

#[derive(serde::Serialize, serde::Deserialize, Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
#[serde(untagged)]
pub enum Component { Num(u64), Str(String) }

impl FullName {
    pub fn of(names: &Names, n: Name) -> Self {
        FullName(names.parts(n).into_iter().map(|part| match part {
            Part::Num(k) => Component::Num(k),
            Part::Str(s) => Component::Str(names.sym_str(s).to_owned()),
        }).collect())
    }

    /// The name that the source has: a private one without the prefix `_private.MODULE.0`.
    pub fn user(&self) -> FullName {
        let is_private = self.0.first() == Some(&Component::Str("_private".into()));
        let end = self.0.iter().position(|c| *c == Component::Num(0)).filter(|_| is_private);
        FullName(self.0[end.map_or(0, |i| i + 1)..].to_vec())
    }

    /// The name when the source is that of the module `module`: what makes a private one private has the module's name.
    pub fn in_module(&self, module: &FullName) -> FullName {
        let user = self.user();
        if user == *self { return user; }
        let prefix = [&[Component::Str("_private".into())], &*module.0, &[Component::Num(0)]].concat();
        FullName([prefix, user.0].concat())
    }

    /// The last component as it is in a source.
    pub fn last(&self) -> String {
        match self.0.last() { Some(Component::Str(s)) => s.clone(), Some(Component::Num(k)) => k.to_string(), None => String::new() }
    }

    /// The components with dots between them. Different names can have this in common.
    pub fn unquoted(&self) -> String {
        self.0.iter().map(|c| match c { Component::Str(s) => s.clone(), Component::Num(k) => k.to_string() }).collect::<Vec<_>>().join(".")
    }
}

/// As a name literal of Lean, which no other name has.
impl std::fmt::Display for FullName {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        use crate::parse::chars::{is_id_first, is_id_rest};
        for (i, c) in self.0.iter().enumerate() {
            if i > 0 { f.write_str(".")?; }
            match c {
                Component::Num(k) => write!(f, "{k}")?,
                Component::Str(s) if s.starts_with(is_id_first) && s.chars().all(is_id_rest) => f.write_str(s)?,
                Component::Str(s) => write!(f, "«{s}»")?,
            }
        }
        Ok(())
    }
}

/// Why the proof of a theorem cannot be replaced where it is written.
#[derive(serde::Serialize, serde::Deserialize, Clone, Copy, Debug, PartialEq, Eq)]
pub enum ByHand {
    /// It is in a `mutual` block.
    Mutual,
    /// A macro writes the theorem, or uses its proof for something else too.
    Macro,
    /// An attribute makes another theorem from the proof itself, not from the theorem.
    Copied,
}

/// A declaration of a file. Positions are byte offsets in the text that is elaborated, and ends are after the last byte.
#[derive(serde::Serialize, serde::Deserialize, Clone, Debug)]
pub struct Place {
    /// The full name, with a private one's prefix.
    pub name: FullName,
    pub theorem: bool,
    /// The command.
    pub start: u32,
    pub end: u32,
    /// The declared name in it.
    pub name_start: u32,
    /// Everything after the statement of a theorem: `:= …` or the equations, with their `where` and `termination_by`.
    pub proof: Result<(u32, u32), ByHand>,
    /// Whether it is an instance or has attributes, so that Lean can use it where nothing names it.
    pub is_registered: bool,
}

/// The attributes that translate a proof, so that it has to be there.
const COPYING: [&str; 2] = ["to_additive", "to_dual"];

/// The first source range of a token of `s` that meets `range`, or whether there is one.
fn meets(s: &Syntax, (start, end): (u32, u32)) -> bool {
    match s.1 {
        Info::Orig { pos, end: to, .. } if pos < end && start < to && pos < to => true,
        _ => s.args().iter().any(|a| meets(a, (start, end))),
    }
}

/// Whether `s` has the text `word` as a token.
fn has_word(names: &Names, s: &Syntax, word: &str) -> bool {
    s.atom_val().is_some_and(|a| a.trim() == word) || s.ident_name().is_some_and(|n| names.display(n) == word) || s.args().iter().any(|a| has_word(names, a, word))
}

/// Add `line` to the file that [`FILE`] names, if it does.
fn tell(line: impl FnOnce() -> Option<String>) {
    static TO: std::sync::LazyLock<Option<std::path::PathBuf>> = std::sync::LazyLock::new(|| std::env::var_os(FILE).map(Into::into));
    let Some((to, line)) = TO.as_ref().and_then(|to| Some((to, line()? + "\n"))) else { return };
    let file = std::fs::File::options().append(true).create(true).open(to);
    file.and_then(|mut f| f.write_all(line.as_bytes())).unwrap_or_else(|e| panic!("{}: {e}", to.display()));
}

/// Tell that the file is elaborated.
pub(super) fn tell_end() { tell(|| Some(END.to_owned())); }

impl<C: Core> Elab<C> {
    /// Tell of the declaration `name`, which the command `c` makes.
    pub(super) fn tell_place(&self, name: Name, c: &Syntax, in_mutual: bool) {
        tell(|| {
            let (mods, d) = (c.arg(0), c.arg(1));
            let (start, end, name_start) = (c.head_pos()?, c.tail_end()?, d.arg(1).head_pos()?);
            let names = &self.m.st_ref().names;
            let attributes = mods.arg(1);
            let proof = if in_mutual { Err(ByHand::Mutual) }
                else if COPYING.iter().any(|word| has_word(names, &attributes, word)) { Err(ByHand::Copied) }
                else { self.own_range(c, &d.arg(3)).ok_or(ByHand::Macro) };
            let place = Place { name: FullName::of(names, name), theorem: d.kind() == self.k.theorem, start, end, name_start, proof,
                is_registered: d.kind() == self.k.instance || attributes.nargs() > 0 };
            Some(serde_json::to_string(&place).expect("a place as JSON"))
        });
    }

    /// Where the part `value` of the declaration command `c` is written, when what is written there is that part and
    /// nothing else. A macro can use what it is given more than once, so each macro that led to `c` has to expand to one
    /// command, and the last to `c`.
    fn own_range(&self, c: &Syntax, value: &Syntax) -> Option<(u32, u32)> {
        let (Some(Info::Orig { pos: start, .. }), Some(Info::Orig { end, .. })) = (value.head_info(), value.tail_info()) else { return None };
        // Lean's own expansion of `theorem A.b` to `namespace A` with `theorem b` is no user of the parts.
        let expansions: Vec<&Syntax> = self.term_reader.expansions.iter().filter(|(input, _)| input.kind() != self.k.declaration).map(|(_, output)| output).collect();
        let several = [self.k.null, self.k.in_cmd, self.k.mutual_cmd];
        let is_alone = !expansions.iter().any(|output| several.contains(&output.kind()))
            && expansions.last().is_none_or(|output| output.kind() == self.k.declaration)
            && !super::lean_meta::in_forwarded_command::<C>();
        let elsewhere = meets(&c.arg(0), (start, end)) || c.arg(1).args().iter().take(3).any(|s| meets(s, (start, end)));
        (is_alone && !elsewhere && start < end).then_some((start, end))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_literal_is_of_one_name() {
        let mut names = Names::new();
        let mut parts = |parts: &[&str]| { let n = parts.iter().fold(Name::ANON, |n, p| names.str(n, p)); FullName::of(&names, n) };
        let [nested, quoted, spaced, digits] = [parts(&["A", "B"]), parts(&["A.B"]), parts(&["c d"]), parts(&["A", "1"])];
        assert_eq!([&nested, &quoted, &spaced, &digits].map(ToString::to_string), ["A.B", "«A.B»", "«c d»", "A.«1»"]);
        assert_eq!(nested.unquoted(), quoted.unquoted());
        assert_ne!(nested, quoted);
    }

    #[test]
    fn the_name_of_the_source_is_without_what_makes_it_private() {
        let str = |s: &str| Component::Str(s.into());
        let private = FullName(vec![str("_private"), str("Demo"), str("Even"), Component::Num(0), str("A"), str("b")]);
        assert_eq!(private.user().to_string(), "A.b");
        assert_eq!(private.user().user(), private.user());
        let other = FullName(vec![str("Other")]);
        assert_eq!(private.in_module(&other).to_string(), "_private.Other.0.A.b");
        assert_eq!(private.user().in_module(&other), private.user());
        assert_eq!(FullName(vec![str("A"), Component::Num(0), str("b")]).user().to_string(), "A.0.b");
    }
}
