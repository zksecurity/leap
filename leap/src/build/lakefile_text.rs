//! What the text of a package's `lakefile.lean` says of its modules, without running it: a guess at the configuration that Lake gets by
//! evaluating the file, good enough to begin a download with that the real configuration then has to ask for too (`Workspace::start_ahead`).
//! Nothing else may rest on it. The plain forms are read: `lean_lib` and `lean_exe` with literal fields.
#![forbid(unsafe_code)]

/// What a lakefile seems to declare.
#[derive(Debug, PartialEq)]
pub(super) struct Guess {
    /// The text of a `lakefile.toml` that declares it.
    pub toml: String,
    /// Whether it has an `extern_lib`, which a `lakefile.toml` can't.
    pub has_extern_libs: bool,
}

/// The configuration of the lakefile `text`, of a package that requires `requires`, without the targets whose modules are not plain. A root,
/// for which `dependency` is none, has to have a default target, each of them plain; `dependency` is the name of another package.
pub(super) fn guess(text: &str, requires: &[String], dependency: Option<&str>) -> Option<Guess> {
    let tokens = tokens(text)?;
    let quoted = |s: &str| serde_json::to_string(s).expect("a string");
    let (mut package, mut defaults, mut targets) = (None, Vec::new(), String::new());
    let mut is_default = false;
    let mut has_extern_libs = false;
    for command in commands(&tokens) {
        let (attributes, command) = attributes(command);
        is_default |= attributes;
        let [Token { kind: Kind::Word(keyword), .. }, rest @ ..] = command else { continue };
        let default = std::mem::take(&mut is_default);
        let keyword = keyword.as_str();
        has_extern_libs |= keyword == "extern_lib";
        if !matches!(keyword, "package" | "lean_lib" | "lean_exe") { continue; }
        let [Token { kind: Kind::Word(name) | Kind::Text(name), .. }, rest @ ..] = rest else { return None };
        let fields = fields(rest);
        if keyword == "package" {
            let mut lines = format!("name = {}\n", quoted(name));
            for field in ["srcDir", "packagesDir"] {
                if let Some(value) = value_of(&fields, field) { lines += &format!("{field} = {}\n", quoted(text_of(value)?)); }
            }
            if package.replace(lines).is_some() { return None; }
            continue;
        }
        match target(keyword, name, &fields, &quoted) {
            Some(target) => targets += &target,
            None if default && dependency.is_none() => return None,
            None => continue,
        }
        // Of a dependency, modules are taken and no target.
        if default && dependency.is_none() { defaults.push(quoted(name)); }
    }
    if dependency.is_none() && defaults.is_empty() { return None; }
    let package = package.or_else(|| Some(format!("name = {}\n", quoted(dependency?))));
    let requires: String = requires.iter().map(|name| format!("[[require]]\nname = {}\n", quoted(name))).collect();
    Some(Guess { toml: format!("{}defaultTargets = [{}]\n{requires}{targets}", package?, defaults.join(", ")), has_extern_libs })
}

/// The table of the target `name` that `keyword` declares with `fields`: none when a field that says which modules it has is no literal.
fn target(keyword: &str, name: &str, fields: &[(&str, &[Token])], quoted: &dyn Fn(&str) -> String) -> Option<String> {
    let mut table = format!("[[{keyword}]]\nname = {}\n", quoted(name));
    if let Some(value) = value_of(fields, "srcDir") { table += &format!("srcDir = {}\n", quoted(text_of(value)?)); }
    if keyword == "lean_exe" {
        if let Some(value) = value_of(fields, "root") {
            let [Token { kind: Kind::Name(root), .. }] = value else { return None };
            table += &format!("root = {}\n", quoted(root));
        }
        return Some(table);
    }
    for field in ["roots", "globs"] {
        let Some(value) = value_of(fields, field) else { continue };
        let names = items(value)?.into_iter().map(|item| match (item, field) {
            ([Token { kind: Kind::Name(name), .. }], _) => Some(quoted(name)),
            (item, "globs") => glob(item).map(|glob| quoted(&glob)),
            _ => None,
        }).collect::<Option<Vec<_>>>()?;
        table += &format!("{field} = [{}]\n", names.join(", "));
    }
    Some(table)
}

/// A glob of more than one token, as a `lakefile.toml` has it.
fn glob(item: &[Token]) -> Option<String> {
    let suffix = match item {
        [Token { kind: Kind::Name(_), .. }, Token { kind: Kind::Sign(sign @ (".+" | ".*")), .. }] => sign,
        [Token { kind: Kind::Word(kind), .. }, Token { kind: Kind::Name(_), .. }] => match kind.rsplit('.').next()? {
            "one" => "",
            "submodules" => ".+",
            "andSubmodules" => ".*",
            _ => return None,
        },
        _ => return None,
    };
    item.iter().find_map(|t| if let Kind::Name(name) = &t.kind { Some(format!("{name}{suffix}")) } else { None })
}

fn value_of<'a>(fields: &[(&str, &'a [Token])], name: &str) -> Option<&'a [Token]> { fields.iter().find(|(n, _)| *n == name).map(|&(_, value)| value) }

fn text_of(value: &[Token]) -> Option<&str> { if let [Token { kind: Kind::Text(text), .. }] = value { Some(text) } else { None } }

/// The items of an array literal.
fn items(value: &[Token]) -> Option<Vec<&[Token]>> {
    let [Token { kind: Kind::Sign("#["), .. }, items @ .., Token { kind: Kind::Sign("]"), .. }] = value else { return None };
    if items.iter().any(|t| matches!(t.kind, Kind::Sign("#[" | "]"))) { return None; }
    Some(items.split(|t| t.kind == Kind::Sign(",")).filter(|item| !item.is_empty()).collect())
}

/// The fields of a declaration's body, `where …`, `:= { … }` or `{ … }`, each with its value's tokens: a field's name stands before `:=`.
fn fields(body: &[Token]) -> Vec<(&str, &[Token])> {
    let braces = body.iter().take(2).position(|t| t.kind == Kind::Sign("{"));
    let body = braces.map_or(body, |at| &body[at + 1..]);
    let mut depth = 0i32;
    let mut starts = Vec::new();
    let mut end = body.len();
    for (i, t) in body.iter().enumerate() {
        match &t.kind {
            Kind::Sign("#[" | "[" | "(" | "{" | "⟨") => depth += 1,
            Kind::Sign("]" | ")" | "}" | "⟩") => depth -= 1,
            Kind::Word(name) if depth == 0 && body.get(i + 1).is_some_and(|t| t.kind == Kind::Sign(":=")) => starts.push((i, name.as_str())),
            _ => {}
        }
        if depth < 0 { end = i; break; }
    }
    starts.iter().enumerate().map(|(k, &(at, name))| {
        let value = &body[at + 2..starts.get(k + 1).map_or(end, |next| next.0)];
        (name, value.strip_suffix(&[Token { at_margin: false, kind: Kind::Sign(",") }]).unwrap_or(value))
    }).collect()
}

/// Whether the attributes before a command name it a default target, and the command after them.
fn attributes(mut command: &[Token]) -> (bool, &[Token]) {
    let mut is_default = false;
    while let [Token { kind: Kind::Sign("@"), .. }, Token { kind: Kind::Sign("["), .. }, rest @ ..] = command {
        let Some(end) = rest.iter().position(|t| t.kind == Kind::Sign("]")) else { return (false, &[]) };
        is_default |= rest[..end].iter().any(|t| matches!(&t.kind, Kind::Word(w) if w == "default_target"));
        command = &rest[end + 1..];
    }
    (is_default, command)
}

/// The commands of a file, by the custom that each begins at the margin and goes on indented.
fn commands(tokens: &[Token]) -> impl Iterator<Item = &[Token]> {
    tokens.chunk_by(|_, next| !next.at_margin)
}

#[derive(Debug, PartialEq)]
struct Token {
    /// Whether it begins its line.
    at_margin: bool,
    kind: Kind,
}

#[derive(Debug, PartialEq)]
enum Kind {
    /// An identifier, its parts with their `«»`, or a keyword, without a dot before it (`.submodules`).
    Word(String),
    /// A name literal, without its backquote.
    Name(String),
    /// A string literal's content.
    Text(String),
    Sign(&'static str),
    /// Anything else.
    Other,
}

/// The longer ones before those they begin with.
const SIGNS: [&str; 15] = [":=", "#[", ".+", ".*", "[", "]", "(", ")", "{", "}", "⟨", "⟩", ",", "@", "="];

/// The tokens of `text` without its comments: none when a comment, a string or a name has no end.
fn tokens(text: &str) -> Option<Vec<Token>> {
    let mut out = Vec::new();
    let mut rest = text;
    let mut at_margin = true;
    while let Some(c) = rest.chars().next() {
        if c.is_whitespace() {
            at_margin = c == '\n';
            rest = &rest[c.len_utf8()..];
            continue;
        }
        if rest.starts_with("--") {
            rest = &rest[rest.find('\n').unwrap_or(rest.len())..];
            continue;
        }
        if rest.starts_with("/-") {
            rest = after_comment(rest)?;
            continue;
        }
        let (kind, after) = if c == '"' {
            string(&rest[1..])?
        } else if c == '`' {
            let (name, after) = identifier(&rest[1..])?;
            (if name.is_empty() { Kind::Other } else { Kind::Name(name.into()) }, after)
        } else if let Some(sign) = SIGNS.into_iter().find(|sign| rest.starts_with(sign)) {
            (Kind::Sign(sign), &rest[sign.len()..])
        } else {
            let (word, after) = identifier(rest.strip_prefix('.').unwrap_or(rest))?;
            if word.is_empty() { (Kind::Other, &rest[c.len_utf8()..]) } else { (Kind::Word(word.into()), after) }
        };
        out.push(Token { at_margin: std::mem::take(&mut at_margin), kind });
        rest = after;
    }
    Some(out)
}

/// What follows the comment that `text` begins with, which others may nest in.
fn after_comment(text: &str) -> Option<&str> {
    let mut depth = 0;
    let mut at = 0;
    loop {
        let rest = &text[at..];
        match (rest.starts_with("/-"), rest.starts_with("-/")) {
            (true, _) => { depth += 1; at += 2; }
            (_, true) => { depth -= 1; at += 2; }
            _ => at += rest.chars().next()?.len_utf8(),
        }
        if depth == 0 { return Some(&text[at..]); }
    }
}

/// The string literal whose content begins `text`, and what follows it: one with an escape is not taken apart.
fn string(text: &str) -> Option<(Kind, &str)> {
    let mut escaped = false;
    let mut plain = true;
    for (i, c) in text.char_indices() {
        match c {
            _ if escaped => escaped = false,
            '\\' => (escaped, plain) = (true, false),
            '"' => return Some((if plain { Kind::Text(text[..i].into()) } else { Kind::Other }, &text[i + 1..])),
            _ => {}
        }
    }
    None
}

/// The identifier that `text` begins with, empty when it begins with none, and what follows it: a dot belongs to it when a part comes after.
fn identifier(text: &str) -> Option<(&str, &str)> {
    use crate::parse::chars::{is_id_first, is_id_rest};
    let mut at = 0;
    loop {
        let part = &text[at..];
        let end = match part.chars().next() {
            Some('«') => part.find('»')? + '»'.len_utf8(),
            Some(c) if is_id_first(c) => part.find(|c| !is_id_rest(c)).unwrap_or(part.len()),
            // The dot before is no part of it.
            _ => return Some(text.split_at(at.saturating_sub(1))),
        };
        at += end;
        if !text[at..].starts_with('.') { return Some(text.split_at(at)); }
        at += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::{Guess, guess};

    fn root(text: &str) -> Option<Guess> { guess(text, &[], None) }

    /// The plain forms, with what stands between them: other commands, comments, options and targets that are not read.
    #[test]
    fn a_plain_lakefile_is_read() {
        let text = r#"
import Lake
open Lake DSL

/- lean_lib Commented /- nested -/ where -/
package «my-pkg» where
  srcDir := "src"
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`pp.unicode.fun, true⟩] -- a comment: "
  moreLeancArgs := if get_config? native == some "true" then #["-march=native"] else #[]

require "leanprover-community" / mathlib @ git "main"

/-- The library. -/
@[default_target]
lean_lib Main where
  platformIndependent := true

@[default_target, test_driver] lean_lib Rooted where
  srcDir := "a b"
  roots := #[`Rooted.A, `Rooted.«B-c»]
  globs := #[`One, .one `Two, Glob.submodules `Three, .andSubmodules `Four,
    `Five.+, `Six.*]

lean_lib Computed where
  globs := Array.range 6 |>.map fun i ↦ .submodules <| .str `N s!"S{i}"

lean_lib Braced := {
  roots := #[`Braced.X],
  srcDir := "braced"
}

target text pkg : System.FilePath := do
  let lean_lib := 1
  pure "x\"y"

@[default_target]
lean_exe «a-tool» where
  root := `Tool
"#;
        assert_eq!(guess(text, &["mathlib".into()], None).unwrap(), Guess { has_extern_libs: false, toml: r#"name = "«my-pkg»"
srcDir = "src"
defaultTargets = ["Main", "Rooted", "«a-tool»"]
[[require]]
name = "mathlib"
[[lean_lib]]
name = "Main"
[[lean_lib]]
name = "Rooted"
srcDir = "a b"
roots = ["Rooted.A", "Rooted.«B-c»"]
globs = ["One", "Two", "Three.+", "Four.*", "Five.+", "Six.*"]
[[lean_lib]]
name = "Braced"
srcDir = "braced"
roots = ["Braced.X"]
[[lean_exe]]
name = "«a-tool»"
root = "Tool"
"#.into() });
    }

    /// Where the modules of a default target are not written out, or there is none, nothing is guessed; and text that ends anywhere does no harm.
    #[test]
    fn what_is_not_plain_gives_no_guess() {
        let package = "package p\n";
        for rest in ["lean_lib A\n", "@[default_target]\nlean_lib A where\n  roots := someRoots\n", "@[default_target]\nlean_lib A where\n  srcDir := \"a\" / \"b\"\n",
            "@[default_target]\nlean_lib A where\n  globs := #[.submodules (`A ++ `B)]\n", "@[default_target]\ntarget t : Unit := pure ()\n", "@[default_target]\nlean_exe a where\n  root := main\n"] {
            assert_eq!(root(&format!("{package}{rest}")), None, "{rest}");
        }
        assert_eq!(root("@[default_target]\nlean_lib A\n"), None, "no package");
        assert_eq!(guess("meta if new then\n  package p\n@[default_target]\nlean_lib A where\n  roots := someRoots\nlean_lib B\nextern_lib n pkg := x\n", &[], Some("d")),
            Some(Guess { toml: "name = \"d\"\ndefaultTargets = []\n[[lean_lib]]\nname = \"B\"\n".into(), has_extern_libs: true }), "a dependency");
        let text = "package p where\n  srcDir := \"s\"\n/- c -/\n@[default_target]\nlean_lib «A» where\n  roots := #[`A.«b», `C]\n  globs := #[.one `A, `B.+]\n";
        assert!(root(text).is_some());
        for at in (0..text.len()).filter(|&at| text.is_char_boundary(at)) {
            let _ = root(&text[..at]);
            let _ = root(&text[at..]);
        }
    }
}
