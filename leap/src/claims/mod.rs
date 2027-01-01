//! vlean claims as proofs.
//!
//! A claim is a succinct proof that Lean's kernel accepts some declarations, each bounded by the axioms its hidden proof
//! rests on. leap-kernel takes a certificate of a claim for the proof of a whole theorem, and alone decides whether it is
//! one. The Lean module `VLean` (`lean-vlean/`) makes the certificates and explains refusals, from what [`verifier`] says
//! that a claim shows.
#![forbid(unsafe_code)]
pub mod verifier;

use crate::env::Store;
use crate::expr::{E, Expr};
use crate::name::{Name, Names};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::{Mutex, PoisonError};

/// Set in the environment of a command that was told `--no-vlean`, and of `leap check`, for it and the processes it starts: their
/// kernels take no claims, and refuse everything that declares or imports [`SOUND`].
pub const OFF: &str = "LEAP_NO_VLEAN";

/// Whether this command's kernels take claims.
pub fn enabled() -> bool {
    static ENABLED: std::sync::LazyLock<bool> = std::sync::LazyLock::new(|| std::env::var_os(OFF).is_none());
    *ENABLED
}

/// The sources of the library `VLean`, by their paths in it.
const LIBRARY: [(&str, &str); 2] = [("VLean.lean", include_str!("../../lean-vlean/VLean.lean")), ("VLean/Core.lean", include_str!("../../lean-vlean/VLean/Core.lean"))];

/// Where leap has the sources of `VLean`, for the projects that import it and have no package with it. The folder is named
/// by what is in it, so that another leap has another one. [`write_library`] makes it.
pub fn library_dir() -> &'static Path {
    static DIR: std::sync::LazyLock<PathBuf> = std::sync::LazyLock::new(|| {
        let mut hasher = blake3::Hasher::new_derive_key("leap: the library VLean");
        for (path, text) in LIBRARY { hasher.update(path.as_bytes()).update(b"\0").update(&(text.len() as u64).to_le_bytes()).update(text.as_bytes()); }
        crate::elab::lean_meta::cache_dir().join("vlean").join(&hasher.finalize().to_hex()[..32])
    });
    &DIR
}

/// Write the sources of `VLean`, unless they are there as this leap has them.
pub fn write_library() -> Result<(), String> {
    for (path, text) in LIBRARY {
        let file = library_dir().join(path);
        if std::fs::read(&file).is_ok_and(|there| there == text.as_bytes()) { continue; }
        crate::cli::write_atomic(&file, text.as_bytes()).map_err(|e| format!("the library VLean: {}: {e}", file.display()))?;
    }
    Ok(())
}

/// The axiom behind every theorem that a claim proves, by the parts of its name.
pub const SOUND: [&str; 2] = ["VLean", "sound"];

/// Whether the artifact `hash` at `path` is there and does not declare the axiom behind claims.
pub fn is_free(path: &Path, hash: &crate::artifact::Hash) -> bool {
    use crate::build::const_section::ConstSection;
    static KNOWN: Mutex<BTreeMap<crate::artifact::Hash, bool>> = Mutex::new(BTreeMap::new());
    if let Some(&free) = KNOWN.lock().unwrap_or_else(PoisonError::into_inner).get(hash) { return free; }
    let free = crate::artifact::Artifact::map(path, hash).ok().is_some_and(|a| ConstSection::of_artifact(&a).is_ok_and(|s| !s.declares(&SOUND)));
    KNOWN.lock().unwrap_or_else(PoisonError::into_inner).insert(*hash, free);
    free
}

/// Whether the artifact `hash` at `path` names the axiom behind claims, or cannot be shown not to: only a module that does can
/// have a certificate in it.
pub fn may_have_certificate(path: &Path, hash: &crate::artifact::Hash) -> bool {
    use crate::build::const_section::ConstSection;
    crate::artifact::Artifact::map(path, hash).ok().is_none_or(|a| ConstSection::of_artifact(&a).ok().is_none_or(|s| s.names(&SOUND)))
}

/// The proof systems of zero-knowledge claims, by vlean's numbers, whose keys leap-kernel pins. A verifier can be built that takes
/// others, for tests or to try one out.
const RELEASED: &[u32] = &[];

pub fn is_released(release: u32) -> bool { RELEASED.contains(&release) }

/// Whether there is a claim in `bytes`, or something like one, with a proof of a system that is not among [`RELEASED`].
pub fn has_unreleased(bytes: &[u8]) -> bool {
    // As vlean writes it, and the verifier takes no other spelling.
    const NODE: &[u8] = b"{\"k\":\"node\",\"release\":";
    memchr::memmem::find_iter(bytes, NODE).any(|at| {
        let number: String = bytes[at + NODE.len()..].iter().take_while(|b| b.is_ascii_digit()).map(|&b| char::from(b)).collect();
        !number.parse().is_ok_and(is_released)
    })
}

/// How often a kernel of this process was sent a claim that [`has_unreleased`] is about. Whether it took it says nothing about another
/// verifier, which leap's builds do not know. So no build keeps the result of a module during which this goes up.
pub static UNRELEASED: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

/// Why a command with `--no-vlean` refuses the file `file`, which imports the module `import` that leap brings along, and what imports it.
pub fn refusal(file: &Path, import: &str) -> String {
    format!("{} imports `{import}`, which is for theorems that vlean claims prove. `--no-vlean` and `leap check` refuse it and every module that imports it.",
        file.display())
}

/// With `--no-vlean`, end a command that is about to use the builds `modules`, by name, artifact and place, if one of them
/// declares the axiom behind claims, or cannot be shown not to.
pub fn refuse_claims<'a>(modules: impl Iterator<Item = (&'a str, &'a crate::artifact::Hash, PathBuf)>) {
    if enabled() { return; }
    for (module, hash, path) in modules {
        if is_free(&path, hash) { continue; }
        eprintln!("error: {module} declares the axiom `{}`, on which every theorem proved by a vlean claim relies, or its build is \
            incomplete. `--no-vlean` and `leap check` refuse everything that imports it.", SOUND.join("."));
        std::process::exit(1);
    }
}

/// Why there are no bytes of a claim.
pub enum Unread { Absent, Refused(String) }

/// The bytes of the file `at`, which are not more than a claim can have.
pub fn read(at: &Path) -> Result<Vec<u8>, Unread> {
    use std::io::Read;
    let refused = |e: std::io::Error| match e.kind() {
        std::io::ErrorKind::NotFound => Unread::Absent,
        _ => Unread::Refused(e.to_string()),
    };
    // Opening something else than a file could wait forever.
    let meta = std::fs::metadata(at).map_err(refused)?;
    if !meta.is_file() { return Err(Unread::Refused(if meta.is_dir() { "it is a folder" } else { "it is not a file" }.into())); }
    let mut bytes = Vec::new();
    std::fs::File::open(at).map_err(refused)?.take(verifier::LONGEST + 1).read_to_end(&mut bytes).map_err(refused)?;
    if bytes.len() as u64 > verifier::LONGEST { return Err(Unread::Refused("it is larger than 64 MB, more than a claim can be".into())); }
    Ok(bytes)
}

/// The claims that this process has read, with the hash of what each read found: none where it found nothing to read.
static READ: Mutex<BTreeMap<PathBuf, Option<blake3::Hash>>> = Mutex::new(BTreeMap::new());

/// The place that `path` names, whether something is there or not.
fn place(path: &Path) -> PathBuf {
    let folder = path.parent().and_then(|folder| std::fs::canonicalize(folder).ok());
    folder.zip(path.file_name()).map_or_else(|| path.to_owned(), |(folder, name)| folder.join(name))
}

/// Remember what a read of the claim `path` found.
pub fn note_read(path: &Path, found: &Result<Vec<u8>, Unread>) {
    let hash = found.as_ref().ok().map(|claim| blake3::hash(claim));
    READ.lock().unwrap_or_else(PoisonError::into_inner).insert(place(path), hash);
}

/// Whether this process has read the claim `path`, and the file is not, or cannot be shown to be, what the last read found.
pub fn has_changed(path: &Path) -> bool {
    let Some(before) = READ.lock().unwrap_or_else(PoisonError::into_inner).get(&place(path)).copied() else { return false };
    match read(path) {
        Ok(now) => before != Some(blake3::hash(&now)),
        Err(Unread::Absent) => before.is_some(),
        Err(Unread::Refused(_)) => true,
    }
}

/// A theorem's final signature, as it enters the environment.
#[derive(Clone, Debug)]
pub struct Signature {
    pub name: Name,
    pub lparams: Vec<Name>,
    pub ty: Expr,
}

/// The axioms a hidden proof may rest on.
pub const STANDARD_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];

/// The refusal of a claim that proves the theorem's statement inside its proof.
pub const STEP: &str = "`vlean_verify` proves a whole theorem, not a step of its proof. Make it the whole proof here, or \
    state the step as a theorem of its own, prove that one with a claim, and use it here.";

/// The name that a theorem of the environment was proved under, as vlean writes it, when its proof `e` is a certificate as
/// `VLean.certificate` makes them: up to three axioms bound and not used, then `sound` with a name, a claim, the statement
/// and `True.intro` for the evidence. That is no evidence to Lean, whose rules would refuse the proof. So a theorem that a
/// kernel took with it was taken for its claim. One with evidence of the right type, assumed by somebody, has a proof like
/// any other. Metadata anywhere in `e` is looked through, as leap-kernel never gets it.
pub fn certified_as(st: &Store, e: Expr, sound: Name) -> Option<&str> { certificate(st, e, sound).map(|(name, _)| name) }

/// What [`certified_as`] finds, with the text of the claim.
pub fn certificate(st: &Store, mut e: Expr, sound: Name) -> Option<(&str, &str)> {
    let node = |mut e: Expr| loop { match st.get(e) { E::MData(_, inner) => e = inner, node => return node } };
    let intro = ["True", "intro"].iter().try_fold(Name::ANON, |n, part| st.names.find_str(n, part))?;
    for _ in STANDARD_AXIOMS {
        let E::Let(_, _, axiom, body, _) = node(e) else { break };
        if !matches!(node(axiom), E::Const(..)) { return None; }
        e = body;
    }
    let none = crate::level::Levels::default();
    let mut args = [e; 4];
    for at in (0..4).rev() {
        let E::App(f, arg) = node(e) else { return None };
        (e, args[at]) = (f, arg);
    }
    match (node(e), node(args[0]), node(args[1]), node(args[3])) {
        (E::Const(n, levels), E::Str(name), E::Str(claim), E::Const(evidence, of)) if (n, levels, evidence, of) == (sound, none, intro, none) =>
            Some((&st.ex.strs[name as usize], &st.ex.strs[claim as usize])),
        _ => None,
    }
}

/// `n` as vlean writes it, unless it has a component that vlean cannot write.
pub fn spelled(names: &Names, n: Name) -> Option<String> {
    let parts = names.parts(n).into_iter().map(|part| match part {
        crate::name::Part::Num(k) => Some(k.to_string()),
        crate::name::Part::Str(s) => {
            let s = names.sym_str(s);
            if s.contains(['«', '»']) { return None; }
            let is_plain = !s.contains('.') && !s.bytes().all(|b| b.is_ascii_digit());
            Some(if is_plain { s.to_owned() } else { format!("«{s}»") })
        }
    });
    parts.collect::<Option<Vec<_>>>().map(|parts| parts.join("."))
}

/// The name that vlean writes `s`, when leap can have it.
pub fn named(names: &mut Names, s: &str) -> Option<Name> {
    let (mut rest, mut n) = (s, Name::ANON);
    loop {
        let tail;
        if let Some(quoted) = rest.strip_prefix('«') {
            let part;
            (part, tail) = quoted.split_once('»')?;
            n = names.str(n, part);
        } else {
            let part = &rest[..rest.find('.').unwrap_or(rest.len())];
            tail = &rest[part.len()..];
            n = if part.bytes().all(|b| b.is_ascii_digit()) { names.num(n, part.parse().ok()?) } else { names.str(n, part) };
        }
        if tail.is_empty() { return Some(n); }
        rest = tail.strip_prefix('.')?;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn names_are_read_as_vlean_writes_them() {
        let mut names = Names::new();
        let one = { let a = names.str(Name::ANON, "A"); let n = names.num(a, 1); names.str(n, "b'") };
        assert_eq!(named(&mut names, "A.1.b'"), Some(one));
        let quoted = ["a.b", "1", "", "c d"].iter().fold(Name::ANON, |n, part| names.str(n, part));
        assert_eq!(named(&mut names, "«a.b».«1».«».c d"), Some(quoted));
        for (n, s) in [(one, "A.1.b'"), (quoted, "«a.b».«1».«».c d")] { assert_eq!(spelled(&names, n).as_deref(), Some(s)); }
        for bad in ["", "a.", "a..b", "«a", "«a»b", "99999999999999999999"] { assert_eq!(named(&mut names, bad), None, "{bad}"); }
    }

    #[test]
    fn a_claim_of_an_unreleased_proof_system_is_found() {
        for (text, wants) in [("", false), (r#"{"k":"header","version":2}"#, false), (r#"x{"k":"node","release":0}"#, true), (r#"{"k":"node","release":}"#, true), (r#"{"k":"node","release":77777777777777}"#, true)] {
            assert_eq!(has_unreleased(text.as_bytes()), wants, "{text}");
        }
        for release in RELEASED { assert!(!has_unreleased(format!("{{\"k\":\"node\",\"release\":{release}}}").as_bytes())); }
    }

    #[test]
    fn a_claim_has_changed_when_its_own_file_has() {
        let root = std::env::temp_dir().join(format!("leap-claims-read-{}", std::process::id()));
        let [here, there] = ["a", "b"].map(|folder| root.join(folder).join("proof.vclaim"));
        for path in [&here, &there] { std::fs::create_dir_all(path.parent().unwrap()).unwrap(); }
        std::fs::write(&here, "one").unwrap();
        note_read(&root.join("a/../a/proof.vclaim"), &Ok(b"one".to_vec()));
        std::fs::write(&there, "one").unwrap();
        assert!(!has_changed(&there), "a file of the same name that nothing here read");
        assert!(!has_changed(&here), "written again as it was");
        std::fs::write(&here, "two").unwrap();
        assert!(has_changed(&here));
        std::fs::remove_file(&here).unwrap();
        assert!(has_changed(&here), "gone");
        note_read(&here, &Err(Unread::Absent));
        assert!(!has_changed(&here), "read when it was gone");
        std::fs::write(&here, "one").unwrap();
        assert!(has_changed(&here), "there now");
        std::fs::remove_file(&here).unwrap();
        std::fs::create_dir(&here).unwrap();
        assert!(has_changed(&here), "no file");
        std::fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn a_certificate_has_one_form() {
        let mut st = Store::empty();
        let prop = st.prop();
        let [sound, propext, x, intro, assumed] = ["VLean.sound", "propext", "x", "True.intro", "assumed"].map(|n| st.names.of(n));
        let [head, axiom, intro, assumed] = [sound, propext, intro, assumed].map(|n| st.cnst(n, &[]));
        let text = st.ex.strs.intern("N.T".into());
        let text = st.mk(E::Str(text));
        let bare = st.apps(head, &[text, text, prop, intro]);
        let bound = |st: &mut Store, value, body| st.mk(E::Let(x, prop, value, body, false));
        let one = bound(&mut st, axiom, bare);
        assert_eq!(certified_as(&st, bare, sound), Some("N.T"));
        assert_eq!(certified_as(&st, one, sound), Some("N.T"));
        let four = (0..4).fold(bare, |e, _| bound(&mut st, axiom, e));
        let other = bound(&mut st, prop, bare);
        let short = st.apps(head, &[text, text, intro]);
        let unnamed = st.apps(head, &[prop, text, prop, intro]);
        let no_claim = st.apps(head, &[text, prop, prop, intro]);
        // A proof from evidence that somebody assumes is a proof by Lean's rules.
        let from_evidence = st.apps(head, &[text, text, prop, assumed]);
        for e in [four, other, short, unnamed, no_claim, from_evidence, head] { assert_eq!(certified_as(&st, e, sound), None); }
        assert_eq!(certified_as(&st, bare, propext), None);
        // With universes, which neither constant has.
        let one = st.lv.succ(crate::level::LevelStore::ZERO);
        let [sound_1, intro_1] = [sound, st.names.of("True.intro")].map(|n| st.cnst(n, &[one]));
        for args in [(sound_1, intro), (head, intro_1)] {
            let e = st.apps(args.0, &[text, text, prop, args.1]);
            assert_eq!(certified_as(&st, e, sound), None);
        }
        let kv = crate::expr::KV(st.ex.kvs.intern(Vec::new().into_boxed_slice()));
        let [head, text, axiom, intro] = [head, text, axiom, intro].map(|e| st.mdata(kv, e));
        // Around the head, both texts, the axiom and the evidence, and around each partial application.
        let annotated = [text, text, prop, intro].into_iter().fold(head, |f, arg| { let e = st.apps(f, &[arg]); st.mdata(kv, e) });
        let annotated = bound(&mut st, axiom, annotated);
        let annotated = st.mdata(kv, annotated);
        assert_eq!(certified_as(&st, annotated, sound), Some("N.T"), "metadata");
    }
}
