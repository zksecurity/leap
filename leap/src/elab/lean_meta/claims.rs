//! The functions of the Lean module `VLean` (`lean-vlean/VLean.lean`), which gives claims their syntax and messages:
//! the theorem being proved, what a claim shows, and whether leap-kernel takes a certificate for the theorem's proof.
#![forbid(unsafe_code)]
use super::lend::Lend as _;
use super::{MetaHost, handles, syntax};
use super::env::cancel_token_set;
use crate::claims::Unread;
use crate::claims::verifier::{self, Answer, Failure, Reason};
use crate::core::Core;
use crate::env::{Block, Const, Kind, LazyExpr, strip_unexported_mdata};
use crate::kernel::report::{Certificate, Unhashable};
use crate::name::Name;
use lean_rt::interp::{Rt, Trap};
use lean_rt::prims::io::ReadContent;
use lean_rt::obj::{Any, Obj, Ref};
use lean_rt::typed::Erased;
use lean_rt::view::{Array, Nat, Opt, Str};
use std::path::Path;

type H<C> = MetaHost<C>;

lean_rt::prim! {
    /// `VLean.inLeap : BaseIO Bool`
    fn in_leap[C: Core](_rt: H<C>, _w: Erased) -> u8 { Ok(1) }
}

lean_rt::prim! {
    /// `VLean.currentTheorem : BaseIO (Option Signature)`
    fn current_theorem[C: Core](rt: H<C>, _w: Erased) -> Obj {
        let Some(sig) = rt.elab().claimed.clone() else { return Ok(Obj::<Opt<Any>>::none().erase()) };
        let fields = [name(rt, sig.name), names(rt, &sig.lparams), handles::expr(&mut rt.host, sig.ty)];
        Ok(Obj::some(Obj::ctor(0, fields, 0)).erase())
    }
}

lean_rt::prim! {
    /// `VLean.openClaim (path : @& String) (cancel : @& Option IO.CancelToken) : BaseIO (Except Problem Claim)`
    fn open_claim[C: Core](rt: H<C>, path: Ref, cancel: Ref, _w: Erased) -> Obj {
        let path = path.downcast::<Str>().map_err(Trap)?.as_str();
        if let Some(why) = verifier::unsupported(std::env::consts::OS) { return Ok(Obj::ctor(0, [Problem::OtherSystem.with([text(&why)])], 0)); }
        // A cached build of the module serves every checkout of it, each of which has to read its own claim.
        if Path::new(path).is_absolute() { return Ok(Obj::ctor(0, [Problem::Absolute.alone()], 0)); }
        // The path of the source file is no input of the module's result, as it is for Lean code that asks for it.
        let file = rt.host.file_name_obj.clone().ok_or_else(|| Trap("VLean.openClaim outside a file".into()))?;
        let at = Path::new(file.borrow().as_str()).parent().unwrap_or(Path::new("")).join(path);
        let claim = crate::claims::read(&at);
        // As `include_str`'s: a cached build of the module depends on the file, on what these bytes were or on there being
        // none.
        let found = match &claim {
            Ok(claim) => ReadContent::Hash(*blake3::hash(claim).as_bytes()),
            Err(Unread::Absent) => ReadContent::Absent,
            Err(Unread::Refused(_)) => ReadContent::Untold,
        };
        lean_rt::prims::io::note_source_relative_read(rt, &at, found);
        crate::claims::note_read(&at, &claim);
        let claim = match claim {
            Ok(claim) => open(&claim, &|| cancel_token_set(cancel)),
            Err(Unread::Absent) => {
                let claims = claims_in(at.parent().unwrap_or(Path::new("")));
                Err(Problem::Missing.with([texts(&claims)]))
            }
            Err(Unread::Refused(why)) => Err(Problem::Unreadable.with([text(&why)])),
        };
        Ok(match claim {
            Ok(claim) => Obj::ctor(1, [claim], 0),
            Err(problem) => Obj::ctor(0, [problem], 0),
        })
    }
}

/// The `VLean.Claim` that `claim` is, or the `VLean.Problem` with it.
fn open(claim: &[u8], cancelled: &dyn Fn() -> bool) -> Result<Obj, Obj> {
    if claim.starts_with(b"version https://git-lfs.github.com/spec/") { return Err(Problem::Pointer.alone()); }
    let answer = verifier::check(claim, cancelled).map_err(|e| match e {
        Failure::Missing(program) => Problem::NoVerifier.with([text(&program)]),
        Failure::Failed(why) => Problem::Failed.with([text(&why)]),
    })?;
    match &*answer {
        Answer::Openings(openings) => {
            let openings: Obj<Array<Any>> = Obj::array_of(openings.iter().map(opening));
            let claim = std::str::from_utf8(claim).expect("the verifier reads only text");
            Ok(Obj::ctor(0, [text(claim), openings.erase()], 0))
        }
        Answer::Refused { reason, detail } => Err(match reason {
            Reason::NotAClaim => Problem::NotAClaim.with([text(detail)]),
            Reason::OtherKind => Problem::OtherKind.with([text(detail)]),
            Reason::OtherFormat => Problem::OtherFormat.with([text(detail)]),
            Reason::OtherVersion => Problem::OtherVersion.with([text(detail)]),
            Reason::Damaged => Problem::Damaged.with([text(detail)]),
            Reason::Conditional => Problem::Conditional.alone(),
            Reason::Unproven => Problem::Unproven.with([text(detail)]),
        }),
    }
}

/// A `VLean.Opening`.
fn opening(opening: &verifier::Opening) -> Obj {
    let theorem = match &opening.theorem {
        Some(theorem) => Obj::some(Obj::ctor(0, [text(&theorem.statement), nat(theorem.universes as usize)], 0)),
        None => Obj::none(),
    };
    Obj::ctor(0, [text(&opening.name), theorem.erase(), texts(&opening.axioms)], 0)
}

lean_rt::prim! {
    /// `VLean.askKernel (sig : @& Signature) (certificate : @& Expr) : BaseIO Reply`
    fn ask_kernel[C: Core](rt: H<C>, sig: Ref, certificate: Ref, _w: Erased) -> Obj {
        let value = handles::to_expr_closed(&mut rt.host, certificate)?;
        let sig = crate::claims::Signature {
            name: syntax::native_name_ref(&mut rt.host, sig.field(0)),
            lparams: sig.field(1).downcast::<Array<Any>>().map_err(Trap)?.iter().map(|n| syntax::native_name_ref(&mut rt.host, n)).collect(),
            ty: handles::to_expr_closed(&mut rt.host, sig.field(2))?,
        };
        let e = rt.elab();
        // The theorem as it enters the environment: the kernel keeps what it accepts here, and does not check it again.
        let theorem = Const {
            name: sig.name, lparams: sig.lparams, ty: strip_unexported_mdata(e.m.st(), sig.ty), unsafe_: false,
            kind: Kind::Thm { value: LazyExpr::ready(strip_unexported_mdata(e.m.st(), value)), all: Block::Alone },
        };
        drop(e.m.take_kernel_report());
        let Err(refused) = e.m.check_pending_decide(&theorem) else {
            e.certified = e.claimed.as_ref().is_some_and(|claimed| claimed.name == theorem.name);
            return Ok(Reply::Accepted.alone());
        };
        let report = e.m.take_kernel_report();
        if !refused.is_error() || report.is_none() { return Err(Trap(super::messages::ex_text(rt, &refused))); }
        let report = report.expect("a refusal's report").report;
        let named = |rt: &mut Rt<H<C>>, i| { let n = report.name_in(&mut rt.elab().m.st().names, i); name(rt, n) };
        Ok(match &report.certificate {
            Some(Certificate::Mismatch { statement }) => Reply::Mismatch.with([text(statement)]),
            Some(Certificate::Unhashable(why)) => {
                let why = match *why {
                    Unhashable::Unsafe(n) => Obj::ctor(0, [named(rt, n)], 0),
                    Unhashable::Axiom(n) => Obj::ctor(1, [named(rt, n)], 0),
                    Unhashable::TooLarge => Obj::scalar(2),
                    Unhashable::OtherDefinition(n) => Obj::ctor(3, [named(rt, n)], 0),
                };
                Reply::Unhashable.with([why])
            }
            Some(Certificate::NotFor(detail)) => Reply::NotFor.with([text(detail)]),
            Some(Certificate::Other(detail)) => Reply::Refused.with([text(detail)]),
            None => Reply::Refused.with([text(&super::messages::ex_text(rt, &refused))]),
        })
    }
}

/// The constructors of `VLean.Problem` that leap makes, in its order, after the first, which Lean makes.
#[derive(Clone, Copy)]
#[repr(u8)]
enum Problem { Absolute = 1, Missing, Unreadable, Pointer, NotAClaim, OtherKind, OtherFormat, OtherVersion, Damaged, Conditional, Unproven, NoVerifier, Failed, OtherSystem }

/// The constructors of `VLean.Reply`, in its order.
#[derive(Clone, Copy)]
#[repr(u8)]
enum Reply { Accepted, Mismatch, Unhashable, NotFor, Refused }

/// An object of a Lean inductive type by its constructor.
trait Constructor: Copy {
    fn index(self) -> u8;
    fn with<const N: usize>(self, fields: [Obj; N]) -> Obj { Obj::ctor(self.index(), fields, 0) }
    fn alone(self) -> Obj { Obj::scalar(self.index() as usize) }
}

impl Constructor for Problem { fn index(self) -> u8 { self as u8 } }
impl Constructor for Reply { fn index(self) -> u8 { self as u8 } }

/// The claim files in `folder`, by name.
fn claims_in(folder: &Path) -> Vec<String> {
    let folder = if folder.as_os_str().is_empty() { Path::new(".") } else { folder };
    let entries = std::fs::read_dir(folder).into_iter().flatten().flatten();
    let mut claims: Vec<String> = entries.filter_map(|e| e.file_name().into_string().ok()).filter(|n| n.ends_with(".vclaim")).collect();
    claims.sort();
    claims
}

fn texts(ss: &[String]) -> Obj {
    let ss: Obj<Array<Any>> = Obj::array_of(ss.iter().map(|s| text(s)));
    ss.erase()
}
fn text(s: &str) -> Obj { Obj::<Str>::string_of(s).erase() }
fn nat(n: usize) -> Obj { Obj::<Nat>::small(n).erase() }
fn name<C: Core>(rt: &mut Rt<H<C>>, n: Name) -> Obj { syntax::lean_name_owned(&mut rt.host, n).erase() }
fn names<C: Core>(rt: &mut Rt<H<C>>, ns: &[Name]) -> Obj {
    let ns: Vec<Obj> = ns.iter().map(|&n| name(rt, n)).collect();
    let ns: Obj<Array<Any>> = Obj::array_of(ns.into_iter());
    ns.erase()
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_typed("VLean.inLeap", in_leap::<C>());
    rt.over_typed("VLean.currentTheorem", current_theorem::<C>());
    rt.over_typed("VLean.openClaim", open_claim::<C>());
    rt.over_typed("VLean.askKernel", ask_kernel::<C>());
}
