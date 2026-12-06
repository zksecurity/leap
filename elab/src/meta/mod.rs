//! The metaprogramming core: local contexts, metavariables, and the
//! operations of Lean's `MetaM` (`whnf`, `inferType`, `isDefEq`, instance
//! synthesis) on the store's terms.
pub mod aux;
mod ex;
pub use ex::{catch, none_on_error, raise_pending, swap_pending, take_deferred, take_pending, take_swallowed, has_pending, Pending, Caught, Disarmed, Ex, Handled, Runtime, RuntimeLimit, RuntimeParts, R};
pub mod binding;
pub(crate) mod branch;
pub mod realize;
pub mod defeq;
pub(crate) mod diagnostics;
mod diagnostic_state;
pub mod discr;
pub mod fvbound;
pub mod infer;
pub mod inst;
pub mod kabstract;
mod let_to_have;
pub mod levels;
pub mod mpool;
pub(crate) mod projection;
pub mod trace;
pub mod synth;
pub mod synth_order;
pub(crate) mod unification_hint;
pub mod whnf;
pub mod xcache;
pub mod xcands;
pub mod lasting;
pub mod localinst;
pub mod msg_data;
mod ctx;
pub(crate) mod termcache;
mod visible;
pub mod layers;
pub(crate) use visible::alpha_eq;
#[cfg(test)]
mod assignment_tests;
#[cfg(test)]
mod unit_tests;

use crate::env::{Env, Store};
use crate::expr::{Expr, BI, E};
use crate::info::Info;
use crate::level::{LNode, Level};
use crate::name::Name;
use rustc_hash::{FxHashMap, FxHashSet};
use std::rc::Rc;

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash, PartialOrd, Ord)]
#[repr(u8)]
pub enum Transparency {
    /// Lean's `.none`: nothing unfolds.
    None,
    Reducible,
    Instances,
    Implicit,
    Default,
    All,
}

impl Transparency {
    /// Lean's `toString` of the `TransparencyMode`.
    pub fn lean_name(self) -> &'static str {
        match self {
            Transparency::None => "none",
            Transparency::Reducible => "reducible",
            Transparency::Instances => "instances",
            Transparency::Implicit => "implicit",
            Transparency::Default => "default",
            Transparency::All => "all",
        }
    }
}

/// An error message: its text, and for a message made of terms, its structure in the local context it was made in,
/// from which Lean code receives the error as Lean raises it, for Lean's pretty printer to render. An exception Lean
/// code threw keeps its `MessageData` and its reference as thrown; its text is formatted when native code reads it
/// (`Elab::error_text`).
#[derive(Clone)]
pub struct ErrMsg(Box<ErrBody>);

#[derive(Clone)]
struct ErrBody {
    /// The reference the error was raised at: none until the native scope it leaves gives it one (`set_ref`); a Lean
    /// exception's as thrown, which a reference without a position (`.missing`) leaves to the enclosing one when it is
    /// logged, as Lean's `logAt` does.
    reference: Option<crate::syntax::Syntax>,
    /// A Lean exception's text is formatted from its structure when first read.
    text: std::cell::OnceCell<String>,
    structure: Option<crate::elab::lean_meta::StructuredMessage>,
    /// A Lean throw that reads no local or metavariable context, made into the structure only when the message is
    /// observed (logged, or raised into Lean code), so errors the elaborator catches and discards cost no Lean call.
    deferred: Option<Msg>,
    /// Whether `CoreM`'s `logMessage` logs the message while elaboration errors are suppressed (after a parse error).
    kept_on_partial_syntax: bool,
    /// Whether the message has the macro stack it was thrown under (`addMacroStack`, under `pp.macroStack`).
    macro_stack: bool,
}

#[derive(Clone)]
pub(crate) struct DiagnosticHint {
    pub reference: crate::syntax::Syntax,
    pub text: msg_data::MsgData,
    pub suggestions: Vec<HintSuggestion>,
}

#[derive(Clone)]
pub enum SuggestionReplacement {
    Text(String),
    Syntax(crate::name::Name, crate::syntax::Syntax),
}

/// A code action and its inline preview. Positions are UTF-8 offsets into the source file.
#[derive(Clone)]
pub struct HintSuggestion {
    pub(crate) replacement: SuggestionReplacement,
    pub(crate) span: Option<std::ops::Range<u32>>,
    pub(crate) title: Option<String>,
    pub(crate) preview: Option<crate::syntax::Syntax>,
    pub(crate) constant_label: Option<Name>,
    pub(crate) without_diff: bool,
    /// `preInfo?`: text shown before the suggestion.
    pub(crate) pre_info: Option<String>,
}

impl HintSuggestion {
    pub fn text(text: impl Into<String>, span: std::ops::Range<u32>) -> Self {
        Self { replacement: SuggestionReplacement::Text(text.into()), span: Some(span), title: None, preview: None, constant_label: None, without_diff: false, pre_info: None }
    }

    /// Use Lean's category printer for the replacement and the hint's reference for the edit.
    pub fn syntax(category: crate::name::Name, replacement: crate::syntax::Syntax) -> Self {
        Self { replacement: SuggestionReplacement::Syntax(category, replacement), span: None, title: None, preview: None, constant_label: None, without_diff: false, pre_info: None }
    }

    /// Replace a term with a qualified constant, displaying a link to its declaration.
    pub fn constant(category: Name, name: Name) -> Self {
        Self {
            constant_label: Some(name),
            without_diff: true,
            ..Self::syntax(category, crate::syntax::Syntax::ident(name))
        }
    }

    pub fn with_title(mut self, title: impl Into<String>) -> Self {
        self.title = Some(title.into());
        self
    }

    /// Lean's `Hint.Suggestion` replacing the hint's reference with `text`.
    pub fn at_reference(text: impl Into<String>) -> Self {
        Self { replacement: SuggestionReplacement::Text(text.into()), span: None, title: None, preview: None, constant_label: None, without_diff: false, pre_info: None }
    }

    pub fn with_pre_info(mut self, pre_info: impl Into<String>) -> Self {
        self.pre_info = Some(pre_info.into());
        self
    }

    pub fn with_preview(mut self, preview: crate::syntax::Syntax) -> Self {
        self.preview = Some(preview);
        self
    }

    pub fn without_diff(mut self) -> Self {
        self.without_diff = true;
        self
    }
}

/// Additional Lean message data supplied by the application that requested an instance.
#[derive(Clone)]
pub enum InstanceNote {
    Text(&'static str),
    Lean(lean_rt::obj::Obj),
    /// `elabNumLit`'s: the numeral and the type it is expected at.
    Numeral(String, Expr),
}

impl std::fmt::Debug for InstanceNote {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Text(s) => f.debug_tuple("Text").field(s).finish(),
            Self::Lean(_) => f.write_str("MessageData"),
            Self::Numeral(v, e) => f.debug_tuple("Numeral").field(v).field(e).finish(),
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub enum InstanceFailure { Missing, Assignment, Values, Types, Stuck }

impl InstanceFailure {
    pub(crate) fn function(self) -> &'static str {
        match self {
            Self::Missing => "Leap.throwMissingInstance",
            Self::Assignment => "Leap.throwUnassignedInstance",
            Self::Values => "Leap.throwDifferentInstances",
            Self::Types => "Leap.throwDifferentInstanceTypes",
            Self::Stuck => "Leap.throwStuckInstance",
        }
    }
}

/// A message's structure, for Lean code to raise the error as Lean does.
#[derive(Clone)]
pub enum Msg {
    Text,
    Instance { kind: InstanceFailure, args: Vec<Expr>, note: Option<InstanceNote> },
    PatternCount { expected: usize, patterns: Vec<crate::syntax::Syntax> },
    ResolveLVal { args: [Expr; 5], field_ref: crate::syntax::Syntax, full_ref: crate::syntax::Syntax },
    /// `findDeprecatedBinderName?`'s warning (`rename`), or `ElabAppArgs`'s error for a removed parameter, about the
    /// named argument `reference` of parameter `old` of `decl`.
    DeprecatedArg { reference: crate::syntax::Syntax, decl: Name, old: Name, rename: bool },
    /// `throwInvalidNamedArg` for the named argument `reference` named `name` of the function `function` (anonymous
    /// when not a constant), whose parameters found so far are `valid`.
    InvalidNamedArg { reference: crate::syntax::Syntax, name: Name, function: Name, valid: Vec<Name> },
    /// `CollectPatternVars`'s `throwInvalidNamedArgs`: the named arguments `refs`, named `names`, of the pattern
    /// function `fun_id` with parameters `params`, `used` of them given.
    PatternNamedArgs { fun_id: crate::syntax::Syntax, refs: Vec<crate::syntax::Syntax>, names: Vec<Name>, params: Vec<Name>, used: Vec<Name> },
    /// The exception Lean's function `lean` throws on the terms `args` (its explicit arguments, in order;
    /// metavariables instantiated).
    Throw { lean: LeanThrow, args: Vec<crate::expr::Expr> },
    /// `throwError data`, with the terms `data` mentions and the metavariables `context` (whose declarations Lean's
    /// metavariable context must have, as `withContext` of a metavariable gives a message about it).
    Data { data: std::rc::Rc<msg_data::MsgData>, context: Vec<u32> },
}

impl Msg {
    pub(crate) fn roots(&self, st: &mut Store) -> std::borrow::Cow<'_, [Expr]> {
        use std::borrow::Cow;
        match self {
            Msg::Text | Msg::PatternCount { .. } | Msg::DeprecatedArg { .. } | Msg::InvalidNamedArg { .. } | Msg::PatternNamedArgs { .. } => Cow::Borrowed(&[]),
            Msg::Instance { args, note: Some(InstanceNote::Numeral(_, ty)), .. } => {
                let mut roots = Vec::with_capacity(args.len() + 1);
                roots.extend_from_slice(args);
                roots.push(*ty);
                Cow::Owned(roots)
            }
            Msg::Throw { args, .. } | Msg::Instance { args, .. } => Cow::Borrowed(args),
            Msg::ResolveLVal { args, .. } => Cow::Borrowed(args),
            Msg::Data { data, context } => {
                let mut roots = Vec::new();
                data.roots(st, &mut roots);
                roots.extend(context.iter().map(|&g| st.mvar(g)));
                Cow::Owned(roots)
            }
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub enum ApplySubject {
    Term,
    Expression,
    Constant,
}

/// The Lean core `MetaM` functions that raise native errors as Lean raises them.
#[derive(Clone, Copy, Debug)]
pub enum LeanThrow {
    /// `throwAppTypeMismatch f a`.
    AppTypeMismatch,
    /// `throwTypeMismatchError header? expectedType eType e`: the header as a one-component name, anonymous for none.
    TypeMismatch(Name),
    /// `decide`'s error on the goal given, whose proposition did not reduce to `true`.
    DecideFailed,
    ApplyUnification { subject: ApplySubject, conclusion: bool },
    ApplyArity(usize),
    ApplyNMismatch(usize),
    ApplyAssigned,
    ReflAssigned,
    ReflExpectedEquality,
    ReflEqualityMismatch,
    RflExpectedRelation,
    RflMismatch,
    RflNoLemma,
    RflUnsolved { heq: bool },
    ApplyAssignInstance,
    FailedToSynthesize,
    SimpaMismatch,
    SimpaOccurs,
    SimpaClose,
    CalcEndpoint { right: bool },
    CalcTransInstance,
    TacticOccurs,
    RewriteAssigned,
    RewriteAssignInstance,
    RewriteInvalid,
    RewriteMVar,
    RewriteNoOccurrence,
    RewriteDependent,
    RewriteNoLocation,
    RwaTypeMismatch,
    RewriteEquations(Name, bool),
    IntroAnnotation,
    SubstInvalidEq,
    /// `resolveLValAux e eType lval`'s exception (`Leap.throwResolveLVal`).
    ResolveLVal,
    DottedAtomic(Name),
    DottedNoExpectedType(Name),
    DottedInvalidType(Name),
    DottedUnknown { ident: Name, full: Name },
    DottedUniverse,
    DottedPrivate(Name),
    DottedLocalUniverses,
    AssumptionFailed,
    UnassignedLevels(LevelErrorSite),
    InductiveParamMismatch,
    UnknownConstant(Name),
    /// `addLValArg`'s `throwUnusableParameter`: the parameter's user name, whether named arguments were allowed,
    /// whether the function was coerced (the arguments: the function, the function before coercion, the parameter's
    /// type).
    LValUnusableParameter { user_name: Name, allow_named: bool, coerced: bool },
    /// `addLValArg`'s failure to find a parameter of type `base ...` (the arguments: the function, the function
    /// before coercion, the value).
    LValNoParameter { base: Name, coerced: bool },
    UnknownIdentifier { ident: Name, hint: Name, auto_bound: bool },
    DeclarationValueLevel(Name),
    InductiveTypeLevel(Name),
    InductiveFieldLevel(Name),
    InductiveCtorLevel(Name),
}

/// Origin of an expression registered by Term.registerLevelMVarErrorExprInfo.
#[derive(Clone, Copy, Debug)]
pub enum LevelErrorSite {
    Binder(Name),
    Let,
    Have,
    Field(Name),
    FieldDefault(Name),
}

impl LevelErrorSite {
    pub fn label(self, names: &crate::name::Names) -> String {
        match self {
            Self::Binder(n) if names.has_macro_scopes(n) => "Failed to infer universe levels in binder type".into(),
            Self::Binder(n) => format!("Failed to infer universe levels in type of binder `{}`", names.display(n)),
            Self::Let => "failed to infer universe levels in `let` declaration type".into(),
            Self::Have => "failed to infer universe levels in `have` declaration type".into(),
            Self::Field(n) => format!("Failed to infer universe levels in type of field `{}`", names.display(n)),
            Self::FieldDefault(n) => format!("Failed to infer universe levels in default value for field `{}`", names.display(n)),
        }
    }
}

impl LeanThrow {
    pub fn name_args(self) -> smallvec::SmallVec<[Name; 2]> {
        match self {
            Self::TypeMismatch(n) => smallvec::smallvec![n],
            Self::DottedAtomic(n) | Self::DottedNoExpectedType(n) | Self::DottedInvalidType(n) | Self::DottedPrivate(n) => smallvec::smallvec![n],
            Self::DottedUnknown { ident, full } => smallvec::smallvec![ident, full],
            Self::UnknownIdentifier { ident, hint, .. } => smallvec::smallvec![ident, hint],
            Self::DeclarationValueLevel(n) | Self::InductiveTypeLevel(n) | Self::InductiveFieldLevel(n) | Self::InductiveCtorLevel(n) | Self::UnknownConstant(n) => smallvec::smallvec![n],
            Self::UnassignedLevels(LevelErrorSite::Binder(n) | LevelErrorSite::Field(n) | LevelErrorSite::FieldDefault(n)) => smallvec::smallvec![n],
            Self::LValUnusableParameter { user_name, .. } => smallvec::smallvec![user_name],
            Self::LValNoParameter { base, .. } => smallvec::smallvec![base],
            _ => smallvec::SmallVec::new(),
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            LeanThrow::ApplyUnification { .. } => "Leap.throwApplyUnification",
            LeanThrow::ApplyArity(_) => "Leap.throwApplyArity",
            LeanThrow::ApplyNMismatch(_) => "Leap.throwApplyNMismatch",
            LeanThrow::ReflAssigned => "Leap.throwReflAssigned",
            LeanThrow::ReflExpectedEquality => "Leap.throwReflExpectedEquality",
            LeanThrow::ReflEqualityMismatch => "Leap.throwReflEqualityMismatch",
            LeanThrow::RflExpectedRelation => "Leap.throwRflExpectedRelation",
            LeanThrow::RflMismatch => "Leap.throwRflMismatch",
            LeanThrow::RflNoLemma => "Leap.throwRflNoLemma",
            LeanThrow::RflUnsolved { .. } => "Leap.throwRflUnsolved",
            LeanThrow::ApplyAssigned => "Leap.throwApplyAssigned",
            LeanThrow::ApplyAssignInstance => "Leap.throwApplyAssignInstance",
            LeanThrow::FailedToSynthesize => "Lean.Meta.throwFailedToSynthesize",
            LeanThrow::UnassignedLevels(site) => match site {
                LevelErrorSite::Binder(_) => "Leap.throwBinderLevel",
                LevelErrorSite::Let => "Leap.throwLetLevel",
                LevelErrorSite::Have => "Leap.throwHaveLevel",
                LevelErrorSite::Field(_) => "Leap.throwFieldLevel",
                LevelErrorSite::FieldDefault(_) => "Leap.throwFieldDefaultLevel",
            },
            LeanThrow::UnknownConstant(_) => "Leap.throwUnknownConstInTerm",
            LeanThrow::LValUnusableParameter { .. } => "Leap.throwLValUnusableParameter",
            LeanThrow::LValNoParameter { .. } => "Leap.throwLValNoParameter",
            LeanThrow::UnknownIdentifier { auto_bound: true, .. } => "Leap.throwAppUnknownAutoImplicit",
            LeanThrow::UnknownIdentifier { auto_bound: false, .. } => "Leap.throwAppUnknownIdentifier",
            LeanThrow::AppTypeMismatch => "Lean.Meta.throwAppTypeMismatch",
            LeanThrow::TypeMismatch(_) => "Leap.throwTypeMismatch",
            LeanThrow::DecideFailed => "Leap.throwDecideFailed",
            LeanThrow::InductiveParamMismatch => "Leap.throwInductiveParamMismatch",
            LeanThrow::DeclarationValueLevel(_) => "Leap.throwDeclarationValueLevel",
            LeanThrow::InductiveTypeLevel(_) => "Leap.throwInductiveTypeLevel",
            LeanThrow::InductiveFieldLevel(_) => "Leap.throwInductiveFieldLevel",
            LeanThrow::InductiveCtorLevel(_) => "Leap.throwInductiveCtorLevel",
            LeanThrow::SimpaMismatch => "Leap.throwSimpaMismatch",
            LeanThrow::SimpaOccurs => "Leap.throwSimpaOccurs",
            LeanThrow::SimpaClose => "Leap.throwSimpaClose",
            LeanThrow::ResolveLVal => "Leap.throwResolveLVal",
            LeanThrow::DottedAtomic(_) => "Leap.throwDottedAtomic",
            LeanThrow::DottedNoExpectedType(_) => "Leap.throwDottedNoExpectedType",
            LeanThrow::DottedInvalidType(_) => "Leap.throwDottedInvalidType",
            LeanThrow::DottedUnknown { .. } => "Leap.throwDottedUnknown",
            LeanThrow::DottedUniverse => "Leap.throwDottedUniverse",
            LeanThrow::DottedPrivate(_) => "Leap.throwDottedPrivate",
            LeanThrow::DottedLocalUniverses => "Leap.throwDottedLocalUniverses",
            LeanThrow::CalcEndpoint { .. } => "Leap.throwCalcEndpoint",
            LeanThrow::CalcTransInstance => "Leap.throwCalcTransInstance",
            LeanThrow::TacticOccurs => "Leap.throwTacticOccurs",
            LeanThrow::RewriteAssigned => "Leap.throwRewriteAssigned",
            LeanThrow::RewriteAssignInstance => "Leap.throwRewriteAssignInstance",
            LeanThrow::RewriteInvalid => "Leap.throwRewriteInvalid",
            LeanThrow::RewriteMVar => "Leap.throwRewriteMVar",
            LeanThrow::RewriteNoOccurrence => "Leap.throwRewriteNoOccurrence",
            LeanThrow::RewriteDependent => "Leap.throwRewriteDependent",
            LeanThrow::RewriteNoLocation => "Leap.throwRewriteNoLocation",
            LeanThrow::RwaTypeMismatch => "Leap.throwRwaTypeMismatch",
            LeanThrow::RewriteEquations(..) => "Leap.throwRewriteEquations",
            LeanThrow::IntroAnnotation => "Leap.throwIntroAnnotation",
            LeanThrow::AssumptionFailed => "Leap.throwAssumptionFailed",
            LeanThrow::SubstInvalidEq => "Leap.throwSubstInvalidEq",
        }
    }
}

impl LeanThrow {
    /// Whether Lean's function reads nothing of the local and metavariable contexts (only its arguments, the
    /// environment, options, namespace, open declarations and reference), so its message can be made later.
    pub(crate) fn context_free(&self) -> bool {
        matches!(self, LeanThrow::UnknownIdentifier { .. } | LeanThrow::UnknownConstant(_))
    }
}

impl ErrMsg {
    pub(crate) fn reference(&self) -> Option<&crate::syntax::Syntax> { self.0.reference.as_ref() }
    /// The exception Lean code threw at `reference` with message `data`, whose text is `text` when the boundary
    /// formatted it (a runtime error's, which native code tells by its text), else formatted when first read.
    pub(crate) fn thrown(reference: crate::syntax::Syntax, data: crate::elab::lean_meta::StructuredMessage, text: Option<String>) -> Self {
        let body = ErrBody { reference: Some(reference), text: text.map(std::cell::OnceCell::from).unwrap_or_default(), structure: Some(data), deferred: None, kept_on_partial_syntax: false, macro_stack: false};
        ErrMsg(Box::new(body))
    }
    pub(crate) fn set_ref(&mut self, reference: &crate::syntax::Syntax) {
        if self.0.reference.is_none() && reference.head_pos().is_some() {
            self.0.reference = Some(reference.clone());
        }
    }
    pub(crate) fn with_structure(mut self, data: crate::elab::lean_meta::StructuredMessage) -> Self {
        self.0.structure = Some(data);
        self
    }
    pub(crate) fn structure(&self) -> Option<&crate::elab::lean_meta::StructuredMessage> {
        self.0.structure.as_ref()
    }
    /// The message `text` whose structure is the context-free throw `msg`, made when observed.
    pub(crate) fn deferred_throw(text: String, msg: Msg) -> Self {
        ErrMsg(Box::new(ErrBody { reference: None, text: text.into(), structure: None, deferred: Some(msg), kept_on_partial_syntax: false, macro_stack: false}))
    }
    pub(crate) fn deferred(&self) -> Option<&Msg> {
        self.0.deferred.as_ref()
    }
    pub(crate) fn kept_on_partial_syntax(&self) -> bool {
        self.0.kept_on_partial_syntax
    }
    pub(crate) fn has_macro_stack(&self) -> bool {
        self.0.macro_stack
    }
    pub(crate) fn with_macro_stack(mut self) -> Self {
        self.0.macro_stack = true;
        self
    }
    pub(crate) fn keep_on_partial_syntax(mut self, kept: bool) -> Self {
        self.0.kept_on_partial_syntax = kept;
        self
    }
    /// The text, unless it is a Lean exception's not formatted yet (`Elab::error_text` formats it).
    pub fn formatted(&self) -> Option<&str> {
        self.0.text.get().map(String::as_str)
    }
    /// The text of an error the engine raised, which is native.
    pub fn native_text(&self) -> &str {
        self.formatted().expect("an engine error's text is native")
    }
    /// A Lean exception's text, formatted from its structure (`format`) on first use.
    pub(crate) fn text_or_format(&self, format: impl FnOnce(&crate::elab::lean_meta::StructuredMessage) -> String) -> &str {
        self.0.text.get_or_init(|| format(self.0.structure.as_ref().expect("an unformatted message is a Lean exception's")))
    }
}

impl From<String> for ErrMsg {
    fn from(text: String) -> ErrMsg {
        ErrMsg(Box::new(ErrBody { reference: None, text: text.into(), structure: None, deferred: None, kept_on_partial_syntax: false, macro_stack: false}))
    }
}

impl From<&str> for ErrMsg {
    fn from(text: &str) -> ErrMsg {
        ErrMsg::from(text.to_string())
    }
}

impl std::fmt::Debug for ErrMsg {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.formatted() {
            Some(text) => std::fmt::Debug::fmt(text, f),
            None => f.write_str("<a Lean exception's message>"),
        }
    }
}

/// Lean's `maxRecDepthErrorMessage`.
pub const MAX_REC_DEPTH_MESSAGE: &str = "maximum recursion depth has been reached\nuse `set_option maxRecDepth <num>` to increase limit\nuse `set_option diagnostics true` to get diagnostic information";

pub fn err<T>(s: impl Into<String>) -> R<T> {
    let text: String = s.into();
    Err(Ex::error(text))
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MKind {
    Natural,
    Synthetic,
    SyntheticOpaque,
}

/// A local context: the last node of a chain, 0 for the empty context.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default, Hash)]
pub struct Ctx(pub u32);

#[derive(Clone, Debug)]
pub struct FVarDecl {
    pub name: Name,
    pub ty: Expr,
    pub val: Option<Expr>,
    pub bi: BI,
    pub nondep: bool,
    /// The context node that first added this variable.
    pub home: Ctx,
    /// Whether its type is a class (a local instance).
    pub inst: bool,
    pub kind: LocalKind,
}

/// Lean's `LocalDeclKind`, in its constructor order.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum LocalKind {
    #[default]
    Default,
    /// A temporary variable of a macro or tactic: a let variable `whnf` unfolds whatever `zetaDelta` says.
    ImplDetail,
    /// A recursive declaration's own local (`withAuxDecl`), with the declaration's full name when its context maps
    /// it to one (`LocalContext.auxDeclToFullName`; a context Lean code assembles from declarations may not).
    AuxDecl(Option<Name>),
}

impl LocalKind {
    /// The constructor index of Lean's `LocalDeclKind`.
    pub fn lean_index(self) -> u64 {
        match self {
            LocalKind::Default => 0,
            LocalKind::ImplDetail => 1,
            LocalKind::AuxDecl(_) => 2,
        }
    }
}

impl FVarDecl {
    /// Lean's `LocalDecl.isImplementationDetail`: hidden from tactics, instance search and goal display.
    pub fn is_implementation_detail(&self) -> bool { self.kind != LocalKind::Default }

    /// Lean's `LocalDecl.value?`: a nondependent `have` hides its value.
    pub fn visible_value(&self) -> Option<Expr> {
        if self.nondep { None } else { self.val }
    }
}

struct ZetaTracking {
    id: u64,
    fvars: FxHashSet<u32>,
}

/// The tracking and caches `exit_zeta_tracking` restores.
pub struct ZetaTrackSaved {
    outer: Option<ZetaTracking>,
    caches: Box<inst::Caches>,
    transient: FxHashMap<defeq::DefEqKey, bool>,
    memo: WhnfMemo,
    infer_memo: InferMemo,
    synth: synth::Answers,
}

/// A custom unfolding predicate on definitions (`Meta::can_unfold_custom`), which the engine lends itself to for the
/// call.
pub type CanUnfold = Rc<dyn Fn(&mut Meta, Name) -> bool>;

/// The predicate and caches `exit_can_unfold` restores.
pub struct CanUnfoldSaved {
    p: Option<CanUnfold>,
    caches: Box<inst::Caches>,
    memo: WhnfMemo,
    infer_memo: InferMemo,
}

/// The configuration and caches `exit_zeta_delta` restores.
pub struct ZetaSaved {
    on: bool,
    set: FxHashSet<u32>,
    keep: bool,
    /// The enclosing frame's caches, owned by this restore point until it exits.
    held: (Box<inst::Caches>, WhnfMemo),
    /// The transient defeq cache, set aside while a nonempty `zetaDeltaSet` runs on fresh caches.
    transient: Option<FxHashMap<defeq::DefEqKey, bool>>,
}

/// The caches of the other `eta_struct` setting, which `exit_eta_struct` brings back.
pub struct EtaSaved {
    caches: Box<inst::Caches>,
    memo: WhnfMemo,
}

/// The home of a free variable, and the context of a metavariable, whose declaration the engine has not seen (Lean
/// code made it; its terms mention it): looking the declaration up is Lean's "unknown free variable" or "unknown
/// metavariable" error, until the declaration comes (`declare_fvar`, `redeclare_mvar`).
pub const UNDECLARED: Ctx = Ctx(u32::MAX);

#[derive(Clone, Copy, Debug)]
pub struct CtxNode {
    pub fvar: u32,
    /// The variable's user name in this context and those extending it (Lean's `LocalDecl.userName`, which a
    /// context renaming the variable changes).
    pub name: Name,
    pub prev: Ctx,
    pub len: u32,
    /// The latest node at or before this one holding a local instance.
    pub last_inst: Ctx,
    /// The first node of the increasing free-variable ID run ending here.
    pub run: Ctx,
    /// An ancestor link for logarithmic searches within increasing runs.
    pub jump: Ctx,
}

impl CtxNode {
    /// Derive membership-search links from the immutable predecessor.
    pub(crate) fn index(&mut self, nodes: &[CtxNode], id: Ctx) {
        let p = nodes[self.prev.0 as usize];
        self.run = if self.prev.0 != 0 && p.fvar < self.fvar { p.run } else { id };
        let j = nodes[p.jump.0 as usize];
        let jj = nodes[j.jump.0 as usize];
        self.jump = if p.len - j.len == j.len - jj.len { j.jump } else { self.prev };
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MVarDecl {
    pub ty: Expr,
    pub lctx: Ctx,
    pub kind: MKind,
    pub depth: u32,
    pub user_name: Name,
    pub num_scope_args: u32,
    /// An instance argument of an instance being tried: assignments must keep its type up to instances
    /// transparency (Lean's `markInstanceTyped`).
    pub instance_typed: bool,
}

impl MVarDecl {
    /// Whether the engine has the declaration: an undeclared metavariable (`UNDECLARED`) is Lean's own, declared in
    /// Lean's metavariable context, and its context is no context of the engine's.
    pub fn declared(&self) -> bool {
        self.lctx != UNDECLARED
    }
}

/// The Lean options of the declaration being elaborated that change elaboration, with Lean's defaults.
#[derive(Clone, Copy, Debug)]
pub struct Opts {
    /// `backward.isDefEq.respectTransparency`
    pub respect_transparency: bool,
    /// `backward.isDefEq.respectTransparency.types`
    pub respect_transparency_types: bool,
    /// `backward.isDefEq.lazyWhnfCore`
    pub lazy_whnf_core: bool,
    pub lazy_proj_delta: bool,
    pub implicit_bump: bool,
    pub throw_on_stuck_after_app: bool,
    pub respect_instance_search_types: bool,
    pub reducible_class_field: bool,
    pub canon_instances: bool,
    /// `maxSynthPendingDepth`
    pub max_synth_pending_depth: u32,
    /// `autoImplicit`
    pub auto_implicit: bool,
    /// `autoLift`
    pub auto_lift: bool,
    /// `relaxedAutoImplicit`
    pub relaxed_auto_implicit: bool,
    /// `match.ignoreUnusedAlts`
    pub match_ignore_unused_alts: bool,
    /// `backward.match.rowMajor`
    pub match_row_major: bool,
    /// `backward.inferInstanceAs.wrap`
    pub wrap_inferred_instances: bool,
    /// `backward.inferInstanceAs.wrap.instances`
    pub wrap_instance_definitions: bool,
    /// `backward.inferInstanceAs.wrap.data`
    pub wrap_instance_data: bool,
    /// `backward.inferInstanceAs.wrap.reuseSubInstances`
    pub wrap_reuse_sub_instances: bool,
    /// `Elab.async`
    pub elab_async: bool,
    /// `Elab.inServer`
    pub in_server: bool,
    /// `maxHeartbeats` and `synthInstance.maxHeartbeats`, in thousands (0: no limit).
    pub max_heartbeats: u64,
    pub synth_max_heartbeats: u64,
    /// `synthInstance.maxSize`: the largest answer instance search keeps, in instances.
    pub synth_max_size: u64,
    /// `hygiene`
    pub hygiene: bool,
    /// `tactic.skipAssignedInstances`
    pub skip_assigned_instances: bool,
    /// `tactic.hygienic`
    pub tactic_hygienic: bool,
    /// `debug.proofAsSorry`
    pub proof_as_sorry: bool,
    /// `debug.terminalTacticsAsSorry`
    pub terminal_tactics_as_sorry: bool,
    /// `debug.rawDecreasingByGoal`
    pub raw_decreasing_by_goal: bool,
    /// `wf.preprocess`
    pub wf_preprocess: bool,
    pub legacy_do: bool,
    /// `tactic.simp.trace`
    pub simp_trace: bool,
    /// `simp.rfl.checkTransparency`
    pub simp_rfl_check_transparency: bool,
    /// `warning.simp.varHead` and `warning.simp.otherHead`.
    pub warn_simp_var_head: bool,
    pub warn_simp_other_head: bool,
    /// `backward.split`
    pub(crate) backward_split: bool,
    /// `cleanup.letToHave`
    pub cleanup_let_to_have: bool,
    /// `warn.sorry`
    pub warn_sorry: bool,
    /// `backward.proofsInPublic`
    pub proofs_in_public: bool,
    pub check_synth_order: bool,
    pub trace_synth_order: bool,
    pub warn_class_def_reducibility: bool,
    /// `backward.privateInPublic`
    pub private_in_public: bool,
    /// `backward.defeqAttrib.useBackward`: `dsimp` also uses `@[backward_defeq]` theorems.
    pub nonrecursive_eqns: bool,
    pub deep_recursive_split: bool,
    pub defeq_use_backward: bool,
    /// `showInferredTerminationBy`
    pub show_inferred_termination_by: bool,
    /// `maxRecDepth`
    pub max_rec_depth: u32,
    /// `maxUniverseOffset`
    pub max_universe_offset: u64,
    /// `inductive.autoPromoteIndices`
    pub inductive_auto_promote_indices: bool,
    /// `bootstrap.inductiveCheckResultingUniverse`
    pub inductive_check_resulting_universe: bool,
    pub strict_resolution_order: bool,
    pub trace_resolution_order: bool,
    pub trace_definition_body: bool,
    pub trace_structure: bool,
    pub trace_elab_command: bool,
    pub pp_macro_stack: bool,
    pub trace_struct_inst: bool,
    pub trace_modify_op: bool,
    pub(crate) trace_meta: trace::Options,
    pub trace_profiler: bool,
    pub trace_profiler_heartbeats: bool,
    pub trace_profiler_threshold: u64,
    pub trace_instance_name: bool,
    /// `genCtorIdx`
    pub gen_ctor_idx: bool,
    /// `genSizeOf`
    pub gen_size_of: bool,
    /// `genSizeOfSpec`
    pub gen_size_of_spec: bool,
    /// `genInjectivity`
    pub gen_injectivity: bool,
    /// `bootstrap.genMatcherCode`
    pub bootstrap_gen_matcher_code: bool,
    /// `backward.linearNoConfusionType`
    pub backward_linear_no_confusion_type: bool,
    /// `simprocs`
    pub simprocs: bool,
    pub dsimp_instances: bool,
    pub exponentiation_threshold: u64,
    /// `debug.moduleNameAtTimeout`: a timeout message names where it struck.
    pub module_name_at_timeout: bool,
    /// `diagnostics`
    pub diagnostics: bool,
    /// `linter.unusedSimpArgs` and `linter.all`, when set (`Linter.getLinterValue`).
    pub linter_unused_simp_args: Option<bool>,
    pub linter_all: Option<bool>,
}

impl Default for Opts {
    fn default() -> Self {
        Opts {
            respect_transparency: true,
            respect_transparency_types: true,
            lazy_whnf_core: true,
            lazy_proj_delta: true,
            implicit_bump: true,
            throw_on_stuck_after_app: false,
            respect_instance_search_types: true,
            reducible_class_field: true,
            canon_instances: true,
            max_synth_pending_depth: 1,
            auto_implicit: true,
            auto_lift: true,
            relaxed_auto_implicit: true,
            match_ignore_unused_alts: false,
            match_row_major: true,
            wrap_inferred_instances: true,
            wrap_instance_definitions: true,
            wrap_instance_data: true,
            wrap_reuse_sub_instances: true,
            elab_async: false,
            in_server: false,
            max_heartbeats: 200000,
            synth_max_heartbeats: 20000,
            synth_max_size: 128,
            hygiene: true,
            tactic_hygienic: true,
            proof_as_sorry: false,
            terminal_tactics_as_sorry: false,
            raw_decreasing_by_goal: false,
            wf_preprocess: true,
            legacy_do: false,
            simp_trace: false,
            simp_rfl_check_transparency: false,
            warn_simp_var_head: true,
            warn_simp_other_head: true,
            backward_split: true,
            skip_assigned_instances: true,
            cleanup_let_to_have: true,
            warn_sorry: true,
            proofs_in_public: false,
            check_synth_order: true,
            trace_synth_order: false,
            warn_class_def_reducibility: true,
            private_in_public: false,
            nonrecursive_eqns: true,
            deep_recursive_split: true,
            defeq_use_backward: false,
            show_inferred_termination_by: false,
            max_rec_depth: 512,
            max_universe_offset: 32,
            inductive_auto_promote_indices: true,
            inductive_check_resulting_universe: true,
            strict_resolution_order: false,
            trace_resolution_order: false,
            trace_definition_body: false,
            trace_structure: false,
            trace_elab_command: false,
            pp_macro_stack: false,
            trace_struct_inst: false,
            trace_modify_op: false,
            trace_meta: Default::default(),
            trace_profiler: false,
            trace_profiler_heartbeats: false,
            trace_profiler_threshold: 10,
            trace_instance_name: false,
            gen_ctor_idx: true,
            gen_size_of: true,
            gen_size_of_spec: true,
            gen_injectivity: true,
            bootstrap_gen_matcher_code: true,
            backward_linear_no_confusion_type: true,
            simprocs: true,
            dsimp_instances: false,
            exponentiation_threshold: 256,
            module_name_at_timeout: true,
            diagnostics: false,
            linter_unused_simp_args: None,
            linter_all: None,
        }
    }
}

/// A `Nat` option's value, at most `u64::MAX`: Lean's `Nat` has no bound, and a limit no count reaches is the same
/// limit.
fn nat_option(name: &str, value: &str) -> u64 {
    assert!(!value.is_empty() && value.bytes().all(|b| b.is_ascii_digit()), "{name}: number expected");
    value.parse().unwrap_or(u64::MAX)
}

impl Opts {
    /// Reader options that can change unification or reduction under the same Meta configuration.
    pub(crate) fn defeq_options_key(&self) -> u8 {
        self.respect_transparency as u8
            | (self.respect_transparency_types as u8) << 1
            | (!self.lazy_whnf_core as u8) << 2
            | (!self.lazy_proj_delta as u8) << 3
            | (!self.implicit_bump as u8) << 4
            | (self.throw_on_stuck_after_app as u8) << 5
            | (!self.respect_instance_search_types as u8) << 6
            | (!self.reducible_class_field as u8) << 7
    }

    pub(crate) fn set_defeq_options_key(&mut self, key: u8) {
        self.respect_transparency = key & 1 != 0;
        self.respect_transparency_types = key & 2 != 0;
        self.lazy_whnf_core = key & 4 == 0;
        self.lazy_proj_delta = key & 8 == 0;
        self.implicit_bump = key & 16 == 0;
        self.throw_on_stuck_after_app = key & 32 != 0;
        self.respect_instance_search_types = key & 64 == 0;
        self.reducible_class_field = key & 128 == 0;
    }

    pub(crate) fn synth_options_key(&self) -> u16 {
        self.defeq_options_key() as u16 | (!self.canon_instances as u16) << 8
    }

    /// Set option `name` to `value` as `set_option` does; options that don't change elaboration are ignored.
    pub fn set(&mut self, name: &str, value: &str) {
        let on = value == "true";
        if let Some(class) = name.strip_prefix("trace.") {
            self.trace_meta.set(class, on);
        }
        match name {
            "backward.isDefEq.respectTransparency" => self.respect_transparency = on,
            "backward.isDefEq.respectTransparency.types" => self.respect_transparency_types = on,
            "backward.isDefEq.lazyWhnfCore" => self.lazy_whnf_core = on,
            "backward.isDefEq.lazyProjDelta" => self.lazy_proj_delta = on,
            "backward.isDefEq.implicitBump" => self.implicit_bump = on,
            "backward.isDefEq.throwOnStuckAfterApp" => self.throw_on_stuck_after_app = on,
            "backward.isDefEq.respectTransparency.instanceSearchTypes" => self.respect_instance_search_types = on,
            "backward.whnf.reducibleClassField" => self.reducible_class_field = on,
            "backward.synthInstance.canonInstances" => self.canon_instances = on,
            "maxSynthPendingDepth" => self.max_synth_pending_depth = value.parse().expect("maxSynthPendingDepth: number expected"),
            "backward.dsimp.instances" => self.dsimp_instances = on,
            "backward.split" => self.backward_split = on,
            "exponentiation.threshold" => self.exponentiation_threshold = value.parse().unwrap_or(u64::MAX),
            "autoImplicit" => self.auto_implicit = on,
            "autoLift" => self.auto_lift = on,
            "relaxedAutoImplicit" => self.relaxed_auto_implicit = on,
            "match.ignoreUnusedAlts" => self.match_ignore_unused_alts = on,
            "backward.match.rowMajor" => self.match_row_major = on,
            "backward.inferInstanceAs.wrap" => self.wrap_inferred_instances = on,
            "backward.inferInstanceAs.wrap.instances" => self.wrap_instance_definitions = on,
            "backward.inferInstanceAs.wrap.data" => self.wrap_instance_data = on,
            "backward.inferInstanceAs.wrap.reuseSubInstances" => self.wrap_reuse_sub_instances = on,
            "Elab.async" => self.elab_async = on,
            "Elab.inServer" => self.in_server = on,
            "hygiene" => self.hygiene = on,
            "tactic.skipAssignedInstances" => self.skip_assigned_instances = on,
            "tactic.hygienic" => self.tactic_hygienic = on,
            "debug.proofAsSorry" => self.proof_as_sorry = on,
            "debug.terminalTacticsAsSorry" => self.terminal_tactics_as_sorry = on,
            "debug.rawDecreasingByGoal" => self.raw_decreasing_by_goal = on,
            "wf.preprocess" => self.wf_preprocess = on,
            "backward.do.legacy" => self.legacy_do = on,
            "tactic.simp.trace" => self.simp_trace = on,
            "simp.rfl.checkTransparency" => self.simp_rfl_check_transparency = on,
            "warning.simp.varHead" => self.warn_simp_var_head = on,
            "warning.simp.otherHead" => self.warn_simp_other_head = on,
            "cleanup.letToHave" => self.cleanup_let_to_have = on,
            "backward.proofsInPublic" => self.proofs_in_public = on,
            "synthInstance.checkSynthOrder" => self.check_synth_order = on,
            "trace.Meta.synthOrder" => self.trace_synth_order = on,
            "warn.classDefReducibility" => self.warn_class_def_reducibility = on,
            "backward.privateInPublic" => self.private_in_public = on,
            "backward.eqns.nonrecursive" => self.nonrecursive_eqns = on,
            "showInferredTerminationBy" => self.show_inferred_termination_by = on,
            "backward.eqns.deepRecursiveSplit" => self.deep_recursive_split = on,
            "backward.defeqAttrib.useBackward" => self.defeq_use_backward = on,
            "maxHeartbeats" => self.max_heartbeats = nat_option(name, value),
            "synthInstance.maxHeartbeats" => self.synth_max_heartbeats = nat_option(name, value),
            "synthInstance.maxSize" => self.synth_max_size = nat_option(name, value),
            "maxRecDepth" => self.max_rec_depth = nat_option(name, value).min(u32::MAX as u64) as u32,
            "maxUniverseOffset" => self.max_universe_offset = nat_option(name, value),
            "bootstrap.inductiveCheckResultingUniverse" => self.inductive_check_resulting_universe = on,
            "inductive.autoPromoteIndices" => self.inductive_auto_promote_indices = on,
            "structure.strictResolutionOrder" => self.strict_resolution_order = on,
            "trace.Elab.instance.mkInstanceName" => self.trace_instance_name = on,
            "trace.profiler" => self.trace_profiler = on,
            "trace.profiler.useHeartbeats" => self.trace_profiler_heartbeats = on,
            "trace.profiler.threshold" => self.trace_profiler_threshold = value.parse().unwrap_or(u64::MAX),
            "trace.Elab.structInst" => self.trace_struct_inst = on,
            "trace.Elab.structInst.modifyOp" => self.trace_modify_op = on,
            "trace.Elab.definition.body" => self.trace_definition_body = on,
            "trace.Elab.structure" => self.trace_structure = on,
            "trace.Elab.command" => self.trace_elab_command = on,
            "pp.macroStack" => self.pp_macro_stack = on,
            "trace.Elab.structure.resolutionOrder" => self.trace_resolution_order = on,
            "genCtorIdx" => self.gen_ctor_idx = on,
            "genSizeOf" => self.gen_size_of = on,
            "genSizeOfSpec" => self.gen_size_of_spec = on,
            "genInjectivity" => self.gen_injectivity = on,
            "bootstrap.genMatcherCode" => self.bootstrap_gen_matcher_code = on,
            "backward.linearNoConfusionType" => self.backward_linear_no_confusion_type = on,
            "simprocs" => self.simprocs = on,
            "diagnostics" => self.diagnostics = on,
            "debug.moduleNameAtTimeout" => self.module_name_at_timeout = on,
            "linter.unusedSimpArgs" => self.linter_unused_simp_args = Some(on),
            "linter.all" => self.linter_all = Some(on),
            "warn.sorry" => self.warn_sorry = on,
            _ => {}
        }
    }
}

/// Lean's heartbeat budgets: the count the command's (`maxHeartbeats`, from `Core.Context.initHeartbeats`) and the
/// running instance synthesis's (`synthInstance.maxHeartbeats`) start from, the budget spent, how many of the
/// engine's term nodes the count has taken up, and the charges for the engine's steps not yet in it.
#[derive(Default)]
pub struct Heartbeats {
    pub core_init: u64,
    pub synth_init: Option<u64>,
    pub timeout: Option<Timeout>,
    counted: usize,
    charged: u64,
    /// Every heartbeat the engine's steps charged, never reset: what a computation cost is its growth, with the new
    /// term nodes.
    work: u64,
    /// Every new term node `heartbeats` counted, never reset.
    nodes: u64,
}

/// Where the count stood when import work began ([`Meta::import_work_begin`]).
pub struct ImportMark {
    beats: u64,
    units: [u64; crate::units::PATHS.len()],
}

/// The heartbeats a unification step (`isExprDefEqAuxImpl`) charges, and a `whnf` past its easy cases: Lean's
/// allocations for the step beyond the engine's new terms, about three quarters of what stock spends on the cheapest
/// such steps (unfolding a recursive definition level by level, a typeclass loop's instance step), so that a budget
/// stock's work fits in ours does too. A `whnf` that performs no reduction (a term already in WHNF, such as a stuck
/// projection or application) allocates much less in Lean (~7–14 heartbeats vs ~200+ when reducing), so it charges
/// `WHNF_NOOP_HEARTBEATS` and adds the remainder only when a reduction happens.
pub(crate) const DEFEQ_STEP_HEARTBEATS: u64 = 160;
pub(crate) const WHNF_NOOP_HEARTBEATS: u64 = 5;
pub(crate) const WHNF_STEP_HEARTBEATS: u64 = 35;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Timeout {
    Core,
    Synth,
    /// `whnf`'s `withIncRecDepth` reached `maxRecDepth`: `whnf` returns its term unreduced and the next `tick` fails,
    /// for its caller to raise Lean's runtime exception (`limit_error`).
    RecDepth,
}

/// Lean's `throwMaxHeartbeat` message, at `site` when given, for the limit `option` (`max` in thousands).
pub fn timeout_message(site: Option<&str>, option: &str, max: u64) -> String {
    let at = site.map_or(String::new(), |site| format!(" at `{site}`"));
    format!("(deterministic) timeout{at}, maximum number of heartbeats ({max}) has been reached\n\nNote: Use `set_option {option} <num>` to set the limit.\n\nHint: Additional diagnostic information may be available using the `set_option diagnostics true` command.")
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Delayed {
    pub fvars: Vec<u32>,
    pub pending: u32,
}

#[derive(Clone, Copy, Debug)]
pub struct LMVarDecl {
    pub depth: u32,
    pub order: LMVarOrder,
}

/// Where a universe metavariable stands in the order of Lean's metavariable names, which `Level.normLt` sorts them by:
/// Lean names each `_uniq.N` as it creates it. The engine's `i`-th one is `(i, anonymous)`; one Lean code created is
/// `(b, n)`, with `b` the engine's count when the Lean run that made it started and `n` its Lean name.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LMVarOrder {
    pub created_after: u32,
    pub lean_name: Name,
}

/// Universe metavariable `a` before `b` in [`LMVarOrder`]'s order, a total one: the engine's count before, the engine's
/// metavariables before Lean code's, Lean names by `Name.lt`.
pub(crate) fn lmvar_lt(names: &crate::name::Names, lmvars: &[LMVarDecl], a: u32, b: u32) -> bool {
    let (x, y) = (lmvars[a as usize].order, lmvars[b as usize].order);
    if x.created_after != y.created_after {
        return x.created_after < y.created_after;
    }
    match (x.lean_name == Name::ANON, y.lean_name == Name::ANON) {
        (true, false) => true,
        (false, true) => false,
        (false, false) if x.lean_name != y.lean_name => crate::level::name_lt(names, x.lean_name, y.lean_name),
        _ => a < b,
    }
}

enum Undo {
    Assign(u32),
    SetAssignment(u32, Expr),
    LAssign(u32, Option<Level>),
    Delayed(u32, Option<Box<Delayed>>),
    Kind(u32, MKind),
    UserName(u32, Name),
    Reassign(u32, Expr),
    LReassign(u32, Level),
    Redeclare(u32, Box<MVarDecl>),
    LRedeclare(u32, u32),
    /// The let variable newly recorded by zeta-delta tracking.
    Zeta(u64, u32),
}

pub(crate) const IMV_MEMO_BITS: u32 = 14;

/// The process's `LEAP_TRACE_TC`, `LEAP_TRACE_DEFEQ` and `LEAP_TC_STATS` switches.
static TRACE_FLAGS: std::sync::LazyLock<(bool, bool, bool)> = std::sync::LazyLock::new(|| {
    let on = |v: &str| std::env::var_os(v).is_some();
    (on("LEAP_TRACE_TC"), on("LEAP_TRACE_DEFEQ"), on("LEAP_TC_STATS"))
});

/// Direct-mapped `whnf` memo with a per-buffer generation counter stored in each 24-byte slot's padding so
/// clearing or recycling a buffer is O(1) without touching its 384 KiB backing slice.
pub(super) struct WhnfMemo {
    pub(super) slots: Box<[(u32, u32, u64, u32, Transparency)]>,
    pub(super) generation: u32,
}

/// Direct-mapped `infer` memo with a per-buffer generation counter stored in each 24-byte slot's padding.
pub(super) struct InferMemo {
    pub(super) slots: Box<[(u32, u32, u64, u32, bool)]>,
    pub(super) generation: u32,
}

const _: () = assert!(
    std::mem::size_of::<(u32, u32, u64, u32, Transparency)>() == 24
        && std::mem::size_of::<(u32, u32, u64, u32, bool)>() == 24
);

impl WhnfMemo {
    #[inline]
    pub(super) fn clear(&mut self) {
        self.generation = self.generation.wrapping_add(1);
        if self.generation == 0 {
            self.slots.fill((0, 0, 0, 0, Transparency::Reducible));
            self.generation = 1;
        }
    }
}

impl InferMemo {
    #[inline]
    pub(super) fn clear(&mut self) {
        self.generation = self.generation.wrapping_add(1);
        if self.generation == 0 {
            self.slots.fill((0, 0, 0, 0, false));
            self.generation = 1;
        }
    }
}

fn empty_whnf_memo() -> WhnfMemo {
    // Generation zero is invalid. Zero bytes also represent the valid Reducible discriminant; the other
    // fields are integers, so the entire empty table can use the allocator's zeroed allocation.
    WhnfMemo {
        slots: unsafe { Box::new_zeroed_slice(1 << IMV_MEMO_BITS).assume_init() },
        generation: 1,
    }
}

fn empty_infer_memo() -> InferMemo {
    // Every field is an integer or a flag, and generation zero is invalid.
    InferMemo {
        slots: unsafe { Box::new_zeroed_slice(1 << IMV_MEMO_BITS).assume_init() },
        generation: 1,
    }
}

type MVarNames = im::HashMap<Name, u32, rustc_hash::FxBuildHasher>;

/// Assignments and user names to restore when instance search revisits a saved state.
#[derive(Clone, Debug, Default)]
pub struct Snap {
    user_names: MVarNames,
    /// Entries after those of `parent`.
    entries: Rc<Vec<SnapEntry>>,
    /// Number of ancestors.
    depth: u32,
    parent: Option<Rc<Snap>>,
    postponed: Vec<Postponed>,
    /// Which of the metavariables and universe metavariables made since the base were undone when the snapshot was
    /// taken: the others belong to its state, which `goto` brings back with them (Lean's restored context has them).
    undone: (UndoneSpan, UndoneSpan),
}

/// The undone IDs among `lo..hi`.
#[derive(Clone, Debug, Default)]
struct UndoneSpan {
    lo: u32,
    hi: u32,
    undone: Vec<(u32, u32)>,
}

#[derive(Clone, Debug)]
enum SnapEntry {
    Assign(u32, Expr),
    SetAssignment(u32, Expr),
    LAssign(u32, Option<Level>),
    Delayed(u32, Delayed),
    Kind(u32, MKind),
    UserName(u32, Name),
    Reassign(u32, Expr),
    Redeclare(u32, Box<MVarDecl>),
    LRedeclare(u32, u32),
    Zeta(u64, u32),
}

#[derive(Clone, Debug)]
pub struct Saved {
    user_names: MVarNames,
    trail: usize,
    postponed: Vec<Postponed>,
    /// `undo_epoch` when saved: while it is unchanged, the trail past `trail` is what happened since.
    undo: u64,
    /// How many metavariables and universe metavariables existed: restoring undoes those made since.
    mvars: u32,
    lmvars: u32,
    /// The length of `refused_exponents` for a state of `save`: Lean's `SavedState.restore` restores the message log,
    /// `withNewMCtxDepth` only the metavariable context.
    exponents: Option<usize>,
}

/// A state of the assignments that stays reachable while held, wherever the trail goes: a save point while the trail
/// keeps it, and once the trail leaves it, the entries since the state it extends (`Meta::goto_point`).
pub struct Point {
    saved: Saved,
    branch: std::cell::OnceCell<Branch>,
}

/// A point's state as the state of `base` and the trail entries since, with the values they had at the point.
struct Branch {
    base: Rc<Point>,
    entries: Box<[SnapEntry]>,
}

impl Point {
    pub fn saved(&self) -> &Saved {
        &self.saved
    }
}

/// Ranges of metavariable IDs, disjoint and in order: those a restore undid. With the lowest ID whose status changed
/// at each change (`low_since`), for numberings of the IDs in order that depend on which were undone.
#[derive(Clone, Default, Debug)]
pub struct Undone(Vec<(u32, u32)>, UndoneChanges);

/// The changes' lowest IDs by epoch, each lower than those of the later changes kept: a change dominates the earlier
/// ones whose lowest ID is not below its own. `id` names this history: a copy starts one of its own, so an epoch read
/// from one history is never compared with another's.
#[derive(Debug)]
struct UndoneChanges {
    id: u64,
    epoch: u64,
    lows: Vec<(u64, u32)>,
}

fn undone_history() -> u64 {
    static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
}

impl Default for UndoneChanges {
    fn default() -> Self {
        UndoneChanges { id: undone_history(), epoch: 0, lows: Vec::new() }
    }
}

impl Clone for UndoneChanges {
    fn clone(&self) -> Self {
        UndoneChanges { id: undone_history(), epoch: self.epoch, lows: self.lows.clone() }
    }
}

impl Undone {
    /// The epoch of the last change.
    pub fn epoch(&self) -> u64 {
        self.1.epoch
    }
    /// The history the epochs count: its own for each copy.
    pub fn history(&self) -> u64 {
        self.1.id
    }
    /// The lowest ID whose undone status changed after epoch `epoch` (made anew, undone, brought back): none when none
    /// changed.
    pub fn low_since(&self, epoch: u64) -> Option<u32> {
        let lows = &self.1.lows;
        lows.get(lows.partition_point(|&(e, _)| e <= epoch)).map(|&(_, low)| low)
    }
    /// The IDs from `low` on may have changed their status.
    fn changed_from(&mut self, low: u32) {
        let changes = &mut self.1;
        changes.epoch += 1;
        while changes.lows.last().is_some_and(|&(_, l)| l >= low) { changes.lows.pop(); }
        changes.lows.push((changes.epoch, low));
    }
    /// No ID keeps its status: the metavariables are all dropped.
    fn reset(&mut self) {
        self.0.clear();
        self.changed_from(0);
    }
    /// The IDs from `from` to `to`, the newest ones, were undone.
    fn undo(&mut self, from: u32, to: u32) {
        if from >= to { return; }
        self.changed_from(from);
        let mut start = from;
        while let Some(&(s, e)) = self.0.last() {
            if e < start { break; }
            start = start.min(s);
            self.0.pop();
        }
        self.0.push((start, to));
    }
    /// The IDs from `from` on are made anew (the metavariables are dropped): none of them was undone.
    pub fn forget_from(&mut self, from: u32) {
        self.changed_from(from);
        while let Some(last) = self.0.last_mut() {
            if last.1 <= from { break; }
            if last.0 < from { last.1 = from; break; }
            self.0.pop();
        }
    }
    /// The undone IDs among `lo..hi`.
    fn span(&self, lo: u32, hi: u32) -> UndoneSpan {
        let i = self.0.partition_point(|&(_, e)| e <= lo);
        let undone = self.0[i..].iter().take_while(|&&(s, _)| s < hi).map(|&(s, e)| (s.max(lo), e.min(hi))).collect();
        UndoneSpan { lo, hi, undone }
    }
    /// The IDs among `span.lo..span.hi` are undone exactly as `span` has them.
    fn set_span(&mut self, span: &UndoneSpan) {
        let (lo, hi) = (span.lo, span.hi);
        if lo >= hi { return; }
        self.changed_from(lo);
        // The ranges that meet or touch `lo..hi`: their parts outside it stay, the span replaces the rest.
        let i = self.0.partition_point(|&(_, e)| e < lo);
        let j = i + self.0[i..].iter().take_while(|&&(s, _)| s <= hi).count();
        let mut pieces: Vec<(u32, u32)> = Vec::with_capacity(span.undone.len() + 2);
        let outside_before = (i < j && self.0[i].0 < lo).then(|| (self.0[i].0, lo));
        let outside_after = (i < j && self.0[j - 1].1 > hi).then(|| (hi, self.0[j - 1].1));
        for (s, e) in outside_before.into_iter().chain(span.undone.iter().copied()).chain(outside_after) {
            match pieces.last_mut() {
                Some(last) if last.1 >= s => last.1 = last.1.max(e),
                _ => pieces.push((s, e)),
            }
        }
        self.0.splice(i..j, pieces);
    }
    /// The ranges below `n`.
    fn below(&self, n: u32) -> Vec<(u32, u32)> {
        self.0.iter().filter(|&&(s, _)| s < n).map(|&(s, e)| (s, e.min(n))).collect()
    }
    /// Whether ID `id` was undone.
    pub fn contains(&self, id: u32) -> bool {
        if self.0.last().is_none_or(|&(_, e)| e <= id) { return false; }
        let i = self.0.partition_point(|&(_, e)| e <= id);
        self.0.get(i).is_some_and(|&(s, _)| s <= id)
    }
}

/// The undone metavariable and universe metavariable IDs among those a saved state had (`Meta::undone_below`).
#[derive(Clone, PartialEq, Debug)]
pub struct UndoneBelow(Vec<(u32, u32)>, Vec<(u32, u32)>);

pub struct DepthScope {
    saved: Saved,
    allow_level_assign: bool,
    id: u64,
}

/// The engine's settings of the running Lean task, which each task has of its own as a thread of its own has in stock
/// (`Meta::swap_task_registers`), and the caches it holds while another task runs under other settings
/// (`Meta::switch_task_caches`). The metavariable assignments are the task's world, which a switch reaches with
/// `snapshot` and `goto` from `Meta::origin`.
pub struct TaskRegisters {
    lctx: Ctx,
    depth: u32,
    native_mctx_scopes: Vec<u64>,
    allow_level_assign: bool,
    transparency: Transparency,
    eta_struct: bool,
    smart_unfolding: bool,
    zeta_delta: bool,
    zeta_delta_set: FxHashSet<u32>,
    zeta_stash: [Option<(Box<inst::Caches>, WhnfMemo)>; 2],
    zeta_tracked: Option<ZetaTracking>,
    whnf_let_mvar: bool,
    reduction_diagnostics: diagnostics::Reduction,
    at_matcher: bool,
    can_unfold_custom: Option<CanUnfold>,
    lean_fresh: u64,
    mvars_to_abstract: Vec<u32>,
    cfg: defeq::Cfg,
    opts: Opts,
    hb: Heartbeats,
    defeq_depth: usize,
    recursion_depth: crate::core::RecursionDepth,
    qdepth: u32,
    track: bool,
    exporting: bool,
    synth_pending_depth: u32,
    caches: Option<TaskCaches>,
}

/// The caches valid under a task's settings that depend on them.
pub struct TaskCaches {
    caches: Box<inst::Caches>,
    transient: FxHashMap<defeq::DefEqKey, bool>,
    whnf_memo: WhnfMemo,
    infer_memo: InferMemo,
}

impl TaskRegisters {
    /// `Meta::cache_settings` of these registers.
    fn cache_settings(&self) -> Option<(bool, bool, bool)> {
        (self.zeta_tracked.is_none() && self.can_unfold_custom.is_none() && self.zeta_delta_set.is_empty())
            .then_some((self.eta_struct, self.zeta_delta, self.smart_unfolding))
    }
}

#[derive(Clone)]
pub struct Postponed {
    pub lhs: Level,
    pub rhs: Level,
    pub(crate) origin: Rc<PostponedOrigin>,
}

pub(crate) enum PostponedOrigin {
    Native { reference: crate::syntax::Syntax, context: Option<DefEqContext> },
    Lean { reference: lean_rt::obj::Obj<lean_rt::views::Syntax>, context: lean_rt::obj::Obj<lean_rt::view::Opt<lean_rt::views::DefEqContext>> },
}

#[derive(Clone, Copy)]
pub(crate) struct DefEqContext {
    pub lhs: Expr,
    pub rhs: Expr,
    pub local: Ctx,
}

impl Postponed {
    pub(crate) fn native(lhs: Level, rhs: Level, reference: crate::syntax::Syntax, context: Option<DefEqContext>) -> Self {
        let origin = Rc::new(PostponedOrigin::Native { reference, context });
        Self { lhs, rhs, origin }
    }

    pub(crate) fn extend_roots(&self, m: &mut impl crate::core::Core, roots: &mut std::borrow::Cow<'_, [Expr]>) {
        let (lhs, rhs) = (m.st().sort(self.lhs), m.st().sort(self.rhs));
        roots.to_mut().extend([lhs, rhs]);
        if let PostponedOrigin::Native { context: Some(ctx), .. } = self.origin.as_ref() {
            roots.to_mut().extend([ctx.lhs, ctx.rhs]);
            let mut local = ctx.local;
            while let Some((prev, x)) = m.ctx_tail(local) {
                let decl = m.fdecl(x);
                roots.to_mut().push(decl.ty);
                roots.to_mut().extend(decl.val);
                local = prev;
            }
        }
    }
}

impl std::fmt::Debug for Postponed {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Postponed").field("lhs", &self.lhs).field("rhs", &self.rhs).finish_non_exhaustive()
    }
}

pub struct SmartUnfoldingSaved {
    enabled: bool,
    caches: Box<inst::Caches>,
    memo: WhnfMemo,
}

/// The reduction state of one view of the constants (the declaration's, or the module's exported one,
/// `with_exported_lookup`): the caches, the definitional equality and instance synthesis state.
pub struct ViewState {
    caches: Box<inst::Caches>,
    whnf_memo: WhnfMemo,
    infer_memo: InferMemo,
    dq: defeq::DefEqState,
    zeta_stash: [Option<(Box<inst::Caches>, WhnfMemo)>; 2],
    synth: Box<synth::State>,
    xcache: xcache::XCache,
    xcands: xcands::XCands,
}

/// What the view's reduction state depends on beyond its own caches' keys: the environment, its auxiliary
/// declarations, reducibility and entries, the caches' resets (`Meta::view_epoch`), and the settings whose changes
/// run on caches of their own.
type ViewStamp = (u64, usize, u64, u64, u64, u64, [bool; 6]);

/// How the engine sees the environment's constants: as the declaration does, as importers of the module do
/// (Lean's exported environment, for Lean code run in the public scope), or as the declaration does but with each
/// definition whose body is not exposed seen as its axiom (the native elaboration of an exposed body).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum View {
    Declaration,
    Exported,
    Public,
}

/// The view `Meta::enter_view` or `Meta::enter_public_view` left, its `exporting` and whether it was in a public
/// scope.
pub struct ViewSaved {
    view: View,
    exporting: bool,
    public_scope: bool,
}

/// How the engine's work for a Lean environment sees constants of the module that environment does not see as the
/// constant index has them (`Meta::replace_branch_view`): hidden (`None`), or as the earlier constant of the name at
/// its index position.
pub type BranchView = std::sync::Arc<rustc_hash::FxHashMap<Name, Option<u32>>>;

/// The selected constants and the auxiliary prefix at entry. Auxiliaries that native work introduces
/// inside this view are visible even when the view hides an installation of their name.
#[derive(Clone)]
pub struct BranchState {
    pub(crate) view: BranchView,
    pub(crate) aux_revision: u64,
}

pub struct Meta {
    /// The view in force.
    view: View,
    /// In the native elaboration of an exposed body (`enter_public_view`): `exporting` decides between the public
    /// view and the declaration's (`set_exporting`).
    in_public_scope: bool,
    /// Look constants up in the module's exported view (`view` is `View::Exported`).
    exported_lookup: bool,
    /// Each view's reduction state while another is in force, with the stamp it was valid at: a later switch to the
    /// view takes it up when the stamp still holds.
    stashed_views: [Option<(ViewStamp, Box<ViewState>)>; 3],
    /// The declaration view's replay log while another view is in force.
    declaration_qlog: Option<Box<crate::qlog::QLog>>,
    /// Counts the resets of the reduction caches that no other part of `ViewStamp` shows.
    pub(crate) view_epoch: u64,
    pub st: Store,
    /// Empty stores used while a realization borrows the active term store, one per nesting depth.
    realization_stores: Vec<Store>,
    /// Membership tables of finished realizations, cleared, for the next one's (`fork_realization`).
    membership_pool: Vec<ctx::Membership>,
    pub env: Env,
    /// Changes to the environment's metadata and module views, including restored branches.
    pub(crate) environment_generation: u64,
    /// The changes of `environment_generation` that are changes of the branch view (`replace_branch_view`), which a
    /// Lean environment's own lookups do not read (`suspend_branch_view`).
    branch_view_changes: u64,
    /// Changes to the instance tables and other checkpointed metadata that come without a new generation (the
    /// scope's local instances, module views).
    entries_version: u64,
    /// The tables of the last environment checkpoint, with what they depend on.
    checkpoint_tables: std::cell::RefCell<Option<(realize::TablesKey, std::rc::Rc<realize::Tables>)>>,
    pub info: Info,
    /// The version of the reducibility statuses (`Reducibility::version`) the reduction and instance caches hold
    /// results for.
    caches_red: u64,
    pub fvars: Vec<FVarDecl>,
    pub ctx_nodes: Vec<CtxNode>,
    ctx_membership: ctx::Membership,
    /// Free variable translations by term and immutable receiving context.
    ctx_remaps: Option<Box<crate::env::TCache>>,
    ctx_names: FxHashMap<u32, im::HashMap<Name, u32>>,
    /// Binder infos a context node gives its variable other than its declaration's (Lean's `LocalDecl.binderInfo`,
    /// which Lean code changes per context, `setBinderInfosD`), by node.
    ctx_bis: FxHashMap<u32, BI>,
    pub lctx: Ctx,
    pub mvars: Vec<MVarDecl>,
    /// Lean's MetavarContext.userNames, including assigned metavariables.
    user_names: MVarNames,
    pub massign: Vec<Option<Expr>>,
    pub dassign: FxHashMap<u32, Delayed>,
    pub lmvars: Vec<LMVarDecl>,
    pub lassign: Vec<Option<Level>>,
    trail: Vec<Undo>,
    diagnostic_versions: diagnostic_state::Versions,
    pub postponed: Vec<Postponed>,
    pub(crate) reference: crate::syntax::Syntax,
    defeq_context: Option<DefEqContext>,
    pub depth: u32,
    /// Native depth scopes, with distinct identities even when no assignments separate sibling scopes.
    pub(crate) native_mctx_scopes: Vec<u64>,
    next_native_mctx_scope: u64,
    pub allow_level_assign: bool,
    pub transparency: Transparency,
    /// Lean's `Meta.Config.etaStruct` as `.all` (on) or `.none` (off): structure eta in `whnf_core`'s recursor
    /// reduction and in `is_def_eq`.
    pub eta_struct: bool,
    /// Lean's `smartUnfolding` option: definitions with a `_sunfold` unfold through it.
    pub smart_unfolding: bool,
    /// Lean's `Meta.Config.zetaDelta`: whether `whnf` unfolds let-bound free variables; off, only those of
    /// `zeta_delta_set` (Lean's `zetaDeltaSet`) unfold.
    pub zeta_delta: bool,
    pub zeta_delta_set: FxHashSet<u32>,
    /// The caches of each `zeta_delta` setting (with an empty `zeta_delta_set`) while the other one runs.
    zeta_stash: [Option<(Box<inst::Caches>, WhnfMemo)>; 2],
    /// Lean's `zetaDeltaFVarIds` under `trackZetaDelta`: the let variables `whnf` unfolded.
    zeta_tracked: Option<ZetaTracking>,
    next_zeta_tracking_id: u64,
    /// Whether the running `whnf` or `isDefEq` unfolded a let variable whose value has metavariables: its result
    /// then holds only while no assignment changes. Every cache keyed on metavariable-free terms must respect it, as
    /// a let variable reaches a later assignment through its value.
    whnf_let_mvar: bool,
    pub(crate) reduction_diagnostics: diagnostics::Reduction,
    /// Inside match reduction below default transparency (Lean's `canUnfoldAtMatcher`).
    pub at_matcher: bool,
    /// Lean's `Meta.Context.customCanUnfoldPredicate?`: whether a definition may be unfolded, in place of the
    /// transparency's answer.
    pub can_unfold_custom: Option<CanUnfold>,
    /// The fresh names Lean's implementation of the engine's work so far would have drawn from Core's name generator
    /// (Lean code calling the engine advances its generator by those of the call). A native port of a Lean function
    /// reproduces the Lean state it touches besides its result (these names, caches, `zetaDeltaFVarIds`): equal
    /// results with a shifted name generator still change later Lean output.
    pub lean_fresh: u64,
    /// The metavariables the running `mk_binding_vars` binds, which `elimMVarDeps` leaves alone.
    mvars_to_abstract: Vec<u32>,
    pub cfg: defeq::Cfg,
    pub opts: Opts,
    /// The project's options, which every declaration starts from.
    pub project_opts: Opts,
    pub dq: defeq::DefEqState,
    pub k: crate::known::Known,
    /// Global instances, indexed by their discrimination tree keys.
    pub inst_trie: discr::InstTrie,
    /// Constants the elaborator must not see: the declaration being elaborated, `hidden_added` (the constants its
    /// command added), and by `is_hidden`'s rule the auxiliary constants Lean makes under its name.
    pub hidden: Option<Name>,
    pub hidden_added: Vec<Name>,
    /// The constants of the module that Lean code's environment the engine works for does not see as the constant
    /// index has them: bound in an environment it went back from (`SavedState.restore`), they are not found, or found
    /// as the earlier constant of the name that environment has, until it sees them again.
    branch_view: BranchView,
    branch_aux_revision: u64,
    /// Whether `branch_view` has any entry, read by every lookup.
    branch_viewing: bool,
    /// Instances instance search does not find: in a declaration replayed against its module, the instances the
    /// module declares from the declaration's position on (the corpus line's `laterInstances`).
    pub hidden_instances: rustc_hash::FxHashSet<Name>,
    /// The auxiliary declarations the current declaration's elaboration added, in order, which `find` returns
    /// ahead of the hidden stock constants of the same names until `reset`.
    pub aux: aux::AuxDecls,
    pub caches: Box<inst::Caches>,
    pub hb: Heartbeats,
    pub synth: Box<synth::State>,
    pub(crate) trace_journal: trace::Journal,
    /// The exponents `check_exponent` refused with a warning, in order, for the caller to log as Lean's
    /// `checkExponent` does (`take_refused_exponents`).
    refused_exponents: Vec<num_bigint::BigUint>,
    /// Namespaces whose scoped instances are active.
    pub active_ns: Vec<Name>,
    pub(crate) unification_hint_scope: crate::info::UnificationHintScopes,
    hint_index: unification_hint::Index,
    pub(crate) hint_overlay: Option<Rc<unification_hint::Overlay>>,
    /// `attribute [local instance]` constants, and erased instances.
    pub local_insts: Vec<(Name, u32)>,
    pub local: localinst::LocalInsts,
    pub erased_insts: Vec<Name>,
    pub fresh: u64,
    /// The base trail length of the last `goto`, and the chain of snapshots the state is made of (root first, as
    /// `goto` replayed them or `adopt_snapshot` took them), each with the trail length right after it; levels are
    /// dropped when the trail is restored below them.
    snap_path: (usize, Vec<(Rc<Snap>, usize)>),
    /// The held points the trail keeps, by their trail length: when a restore leaves one, it becomes a branch.
    points: Vec<(usize, std::rc::Weak<Point>)>,
    /// The metavariables and universe metavariables a restore undid: made after its save point.
    pub undone: (Undone, Undone),
    /// Changes whenever an assignment is made or undone (not when one is replaced by an equivalent one).
    assign_epoch: u64,
    /// Identity of the current metavariable state (parallel to `trail`, length `trail.len() + 1`):
    /// every state-changing trail push gets a fresh monotonic ID, and restoring the trail restores
    /// the exact prior state ID so caches survive failed speculative checkpoints.
    state_ids: Vec<u64>,
    next_state_id: u64,
    /// Results of `instantiate_mvars` by term, with the assignment and undo epochs they were computed in.
    imv_memo: Box<[(u32, u32, u64, u64)]>,
    /// Changes on every change of the assignments other than a new assignment: undoing, overwriting, or a
    /// change from outside. Between two values of `undo_epoch` assignments only grow.
    pub undo_epoch: u64,
    /// The trail lengths undoing went down to, each with the `undo_epoch` it began: increasing in both, an entry kept
    /// only while no later one went lower. Below the first entry past a saved state's epoch (or its own trail
    /// length), the trail is as it was when the state was saved.
    undo_floors: Vec<(u64, usize)>,
    /// Terms that `instantiate_mvars` returned or built, which are instantiated as of their epoch.
    imv_done: Box<[(u32, u64)]>,
    /// Results of `whnf` of terms with metavariables by (term, transparency), valid in their epoch.
    whnf_memo: WhnfMemo,
    /// Results of `infer` for terms with free variables or metavariables, valid in their epoch.
    infer_memo: InferMemo,
    /// Recycled memo buffers for scoped cache switches (`enter_zeta_delta`, `enter_can_unfold`, etc.)
    /// so nested/repeated switches reuse memory in place instead of allocating fresh 384 KiB slices.
    free_whnf_memos: Vec<WhnfMemo>,
    free_infer_memos: Vec<InferMemo>,
    pub trace_tc: bool,
    pub trace_defeq: bool,
    pub trace_tc_stats: bool,
    pub defeq_depth: usize,
    /// Lean's `currRecDepth` of the engine's `isDefEq` and `inferType` (`withIncRecDepth`).
    pub(crate) recursion_depth: crate::core::RecursionDepth,
    /// The query log being written, and the nesting of logged queries (only the outermost is logged).
    pub qlog: Option<Box<crate::qlog::QLog>>,
    pub qdepth: u32,
    /// Whether to record the metavariables whose assignment, delayed assignment or kind changes, and
    /// the level metavariables whose assignment changes, in `dirty_m` and `dirty_l`.
    pub track: bool,
    pub dirty_m: Vec<u32>,
    pub dirty_l: Vec<u32>,
    /// Instance answers shared across declarations.
    pub xcache: xcache::XCache,
    /// The environment's modules, for per-module environments (`enter_module`).
    pub modules: Option<crate::modules::Modules>,
    /// The kernel declarations are checked with, when a run has one (a file build does).
    pub kernel: Option<crate::kernel::worker::BuildKernel>,
    /// The kernels of the import roots of the module's running programs, and what they are made from.
    pub root_kernels: realize::RootKernels,
    /// The constants the current module added that the kernel has not declared yet (it checks them at the module's
    /// end, or before the module's next inductive block).
    pub kernel_pending: crate::shared::Shared<Vec<Name>>,
    /// The records `add_entry` added since each open overlay (`Core::enter_entries`) began, innermost last, each with
    /// its layer: what the native run itself added, which stays when the overlay's entries go.
    pub overlay_entries: Vec<Vec<(crate::record::RecordLayer, crate::record::Record)>>,
    /// The environment layer of the records taken now, and whether the layer has taken one.
    pub record_layer: crate::record::RecordLayer,
    pub layer_used: bool,
    /// The records taken in force since a Lean environment layer first took one at each overlay depth, to take
    /// them out again when Lean code drops that layer (`layers`).
    pub entry_journals: crate::shared::Shared<Vec<layers::EntryJournal>>,
    /// The modules the current declaration sees, all when none.
    pub visible: Option<crate::modules::ModuleSet>,
    /// The modules whose constants the current declaration finds: `visible`'s, except in an environment after import
    /// (`importEnv?`), which has the current module's constants its own lineage added (the constant index from
    /// `import_revision`) and none of the module's entries.
    pub visible_constants: Option<crate::modules::ModuleSet>,
    /// The constant index right after the current module's imports (`enter_module`): its revision and length; before
    /// a module, every constant is an import.
    import_revision: Option<(usize, usize)>,
    /// The modules the current module's environment has, all when none (`Modules::loaded`).
    pub loaded: Option<crate::modules::ModuleSet>,
    /// Effective `import all` modules, in environment order, excluding the current module.
    pub import_all_modules: Vec<Name>,
    /// Lean's `env.isExporting`: elaboration in the public scope of a `module` file sees the public environment
    /// (only constants and instances its public imports export).
    pub exporting: bool,
    /// The position of each module in the current module's import order (`Modules::import_rank`): the order its
    /// imported instances entered Lean's instance tree.
    pub import_rank: std::sync::Arc<[u32]>,
    /// Instance candidates shared across declarations.
    pub xcands: xcands::XCands,
    pub lasting: lasting::Lasting,
    /// The newest free variable of terms, for instantiating delayed assignments.
    pub fvbound: fvbound::FvBound,
    /// Exact memo tables lent to traversals.
    pub memo_pool: mpool::MemoPool,
    /// The constants this declaration has looked up, with all their prefixes: what anything it stores for
    /// other declarations may depend on.
    found: Found,
    /// Direct-mapped hits for the current declaration's dependency set.
    recent_finds: [std::cell::Cell<Name>; 256],
    /// While positive, an instance search is running; `searched_hidden` notes a lookup of the hidden target in it.
    pub searching: u32,
    pub searched_hidden: std::cell::Cell<bool>,
    /// The number of names right after the environment and elaboration data were loaded.
    pub data_names: u32,
    pub(crate) environment_limit: usize,
    realization_parent: Option<realize::Parent>,
}

pub type Found = Rc<std::cell::RefCell<FoundSet>>;

/// What a lookup of a name finds ([`Meta::resolve`]), decided without decoding a constant: an auxiliary declaration of
/// the current declaration, or the `i`-th constant of the index, whole or in its axiom form.
#[derive(Clone, Copy, Debug)]
pub enum Resolved<'a> {
    Aux(&'a crate::env::Const),
    Indexed { i: usize, axiom: bool },
}

/// The revisions of the engine state a lookup in a Lean environment reads: of the constant index's branch, of the
/// visibility settings and the module views (`environment_generation`, but for changes of the branch view, which such
/// a lookup suspends), of the auxiliary declarations, and the export level of lookups.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct FindRevision {
    index: usize,
    generation: u64,
    aux: u64,
    view: View,
}

/// Looked-up constants and their prefixes, shared by cached results of the declaration.
#[derive(Default)]
pub struct FoundSet {
    pub names: rustc_hash::FxHashSet<Name>,
    /// Whether the declaration read one of its own auxiliary declarations: its shared results may depend on
    /// them, and later declarations see the stock constants instead.
    pub aux: bool,
}

impl FoundSet {
    pub fn contains(&self, n: Name) -> bool {
        self.names.contains(&n)
    }
}

impl Meta {
    /// Lean's `withIncRecDepth`: `f` one level deeper, or the `maxRecDepth` error at the limit.
    #[inline]
    pub fn with_inc_rec_depth<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        self.recursion_depth.enter(self.opts.max_rec_depth)?;
        let r = f(self);
        self.recursion_depth.current -= 1;
        r
    }

    pub fn new(mut st: Store, env: Env, info: Info) -> Meta {
        let k = crate::known::Known::new(&mut st.names);
        Self::with_known(st, env, info, k)
    }

    fn with_known(st: Store, env: Env, info: Info, k: crate::known::Known) -> Meta {
        let mut m = Meta {
            exported_lookup: false,
            view: View::Declaration,
            in_public_scope: false,
            stashed_views: [None, None, None],
            declaration_qlog: None,
            view_epoch: 0,
            st,
            realization_stores: Vec::new(),
            membership_pool: Vec::new(),
            env,
            info,
            caches_red: 0,
            fvars: vec![FVarDecl {
                name: Name::ANON,
                ty: Expr(0),
                val: None,
                bi: BI::Default,
                nondep: false,
                home: Ctx(0),
                inst: false,
                kind: LocalKind::Default,
            }],
            ctx_nodes: vec![CtxNode { fvar: 0, name: Name::ANON, prev: Ctx(0), len: 0, last_inst: Ctx(0), run: Ctx(0), jump: Ctx(0) }],
            ctx_membership: Default::default(),
            ctx_remaps: None,
            ctx_names: Default::default(),
            ctx_bis: Default::default(),
            lctx: Ctx(0),
            mvars: Vec::new(),
            user_names: Default::default(),
            massign: Vec::new(),
            dassign: FxHashMap::default(),
            lmvars: Vec::new(),
            lassign: Vec::new(),
            trail: Vec::new(),
            diagnostic_versions: Default::default(),
            postponed: Vec::new(),
            reference: crate::syntax::Syntax::missing(),
            defeq_context: None,
            depth: 0,
            native_mctx_scopes: Vec::new(),
            next_native_mctx_scope: 0,
            allow_level_assign: false,
            transparency: Transparency::Default,
            eta_struct: true,
            smart_unfolding: true,
            zeta_delta: true,
            zeta_delta_set: FxHashSet::default(),
            zeta_stash: [None, None],
            zeta_tracked: None,
            next_zeta_tracking_id: 0,
            whnf_let_mvar: false,
            reduction_diagnostics: Default::default(),
            at_matcher: false,
            can_unfold_custom: None,
            lean_fresh: 0,
            mvars_to_abstract: Vec::new(),
            cfg: defeq::Cfg::default(),
            opts: Opts::default(),
            project_opts: Opts::default(),
            dq: defeq::DefEqState::default(),
            k,
            inst_trie: discr::InstTrie::new(),
            hidden: None,
            hidden_added: Vec::new(),
            branch_view: BranchView::default(),
            branch_aux_revision: 0,
            branch_viewing: false,
            hidden_instances: Default::default(),
            aux: aux::AuxDecls::default(),
            caches: Default::default(),
            hb: Heartbeats::default(),
            synth: Default::default(),
            trace_journal: Default::default(),
            refused_exponents: Vec::new(),
            active_ns: Vec::new(),
            unification_hint_scope: Default::default(),
            hint_index: Default::default(),
            hint_overlay: None,
            local_insts: Vec::new(),
            local: localinst::LocalInsts::default(),
            erased_insts: Vec::new(),
            fresh: 0,
            snap_path: (0, Vec::new()),
            points: Vec::new(),
            undone: Default::default(),
            assign_epoch: 1,
            state_ids: vec![1],
            next_state_id: 1,
            // These integer tables also use epoch zero for empty entries.
            imv_memo: unsafe { Box::new_zeroed_slice(1 << IMV_MEMO_BITS).assume_init() },
            undo_epoch: 1,
            undo_floors: Vec::new(),
            imv_done: unsafe { Box::new_zeroed_slice(1 << IMV_MEMO_BITS).assume_init() },
            whnf_memo: empty_whnf_memo(),
            infer_memo: empty_infer_memo(),
            free_whnf_memos: Vec::new(),
            free_infer_memos: Vec::new(),
            trace_tc: TRACE_FLAGS.0,
            trace_defeq: TRACE_FLAGS.1,
            trace_tc_stats: TRACE_FLAGS.2,
            defeq_depth: 0,
            recursion_depth: Default::default(),
            qlog: None,
            qdepth: 0,
            track: false,
            dirty_m: Vec::new(),
            dirty_l: Vec::new(),
            xcache: xcache::XCache::default(),
            environment_generation: 0,
            branch_view_changes: 0,
            entries_version: 0,
            checkpoint_tables: Default::default(),
            modules: None,
            kernel: None,
            root_kernels: Default::default(),
            kernel_pending: Default::default(),
            overlay_entries: Vec::new(),
            record_layer: crate::record::MODULE_LAYER,
            layer_used: false,
            entry_journals: Default::default(),
            visible: None,
            visible_constants: None,
            import_revision: None,
            loaded: None,
            import_all_modules: Vec::new(),
            exporting: true,
            import_rank: std::sync::Arc::from([]),
            xcands: xcands::XCands::default(),
            lasting: lasting::Lasting::default(),
            fvbound: fvbound::FvBound::default(),
            memo_pool: mpool::MemoPool::default(),
            found: Default::default(),
            recent_finds: [const { std::cell::Cell::new(Name::ANON) }; 256],
            searching: 0,
            searched_hidden: Default::default(),
            environment_limit: usize::MAX,
            realization_parent: None,
            data_names: 0,
        };
        m.st.set_checkpoint();
        m
    }

    /// Forget everything about the previous declaration.
    pub fn reset(&mut self) {
        self.checkpoint_tables.take();
        self.lasting_persist();
        self.reduction_diagnostics = Default::default();
        self.aux.clear();
        self.opts = self.project_opts;
        self.fvars.truncate(1);
        if self.fvars.capacity() > 1 << 16 { self.fvars.shrink_to_fit(); }
        crate::shared::clear_map(&mut self.st.fvar_alias);
        self.ctx_nodes.truncate(1);
        if self.ctx_nodes.capacity() > 1 << 16 { self.ctx_nodes.shrink_to_fit(); }
        self.clear_ctx_membership();
        crate::shared::clear_map(&mut self.ctx_names);
        crate::shared::clear_map(&mut self.ctx_bis);
        self.lctx = Ctx(0);
        crate::shared::clear_vec(&mut self.mvars);
        self.user_names = Default::default();
        crate::shared::clear_vec(&mut self.massign);
        crate::shared::clear_map(&mut self.dassign);
        crate::shared::clear_vec(&mut self.lmvars);
        crate::shared::clear_vec(&mut self.lassign);
        crate::shared::clear_vec(&mut self.trail);
        crate::shared::clear_vec(&mut self.state_ids);
        self.next_state_id += 1;
        self.state_ids.push(self.next_state_id);
        self.diagnostic_versions = Default::default();
        self.points.clear();
        self.undone.0.reset();
        self.undone.1.reset();
        self.snap_path.1.clear();
        self.assign_epoch += 1;
        self.undo_epoch += 1;
        self.undo_floors.clear();
        self.undo_floors.push((self.undo_epoch, 0));
        crate::shared::clear_vec(&mut self.postponed);
        self.depth = 0;
        self.native_mctx_scopes.clear();
        self.allow_level_assign = false;
        self.transparency = Transparency::Default;
        self.cfg = defeq::Cfg::default();
        crate::shared::clear_map(&mut self.dq.transient);
        crate::shared::clear_map(&mut self.dq.fun_info);
        self.caches.clear();
        self.view_epoch += 1;
        self.stashed_views = [None, None, None];
        self.zeta_delta = true;
        self.zeta_delta_set.clear();
        self.zeta_stash = [None, None];
        self.zeta_tracked = None;
        *self.synth = synth::State::default();
        self.found = Default::default();
        for slot in &self.recent_finds { slot.set(Name::ANON); }
        self.fvbound.clear();
        self.st.ex.rewind();
        self.st.lv.rewind();
    }

    /// `reset` of a declaration's settings only, its terms, contexts and metavariables kept (a declaration of a
    /// command Lean code has the engine elaborate, whose caller holds terms of the engine's).
    pub fn reset_settings(&mut self) {
        self.checkpoint_tables.take();
        self.opts = self.project_opts;
        self.lctx = Ctx(0);
        crate::shared::clear_vec(&mut self.postponed);
        self.depth = 0;
        self.native_mctx_scopes.clear();
        self.allow_level_assign = false;
        self.transparency = Transparency::Default;
        self.cfg = defeq::Cfg::default();
        self.zeta_delta = true;
        self.zeta_delta_set.clear();
        self.zeta_stash = [None, None];
        self.zeta_tracked = None;
        *self.synth = synth::State::default();
    }

    // Constants.

    /// Drop provisional declarations. A term naming one can refer to a different binding after the rollback.
    pub(crate) fn truncate_aux(&mut self, len: usize) {
        if len == self.aux.len() {
            return;
        }
        self.aux.truncate(len);
        self.clear_aux_dependent_caches();
    }

    /// Make unpublished declarations visible for `run` without adding them to the module or the kernel.
    pub(crate) fn with_provisional_consts<T>(&mut self, consts: &[crate::env::Const], run: impl FnOnce(&mut Self) -> T) -> T {
        let len = self.aux.len();
        for c in consts {
            self.aux.push(c.clone(), crate::modules::Exported::AsIs);
        }
        self.clear_aux_dependent_caches();
        let result = run(self);
        self.truncate_aux(len);
        result
    }

    fn clear_aux_dependent_caches(&mut self) {
        self.view_epoch += 1;
        self.caches.clear();
        self.whnf_memo.clear();
        self.infer_memo.clear();
        self.zeta_stash = [None, None];
        crate::shared::clear_map(&mut self.dq.transient);
        crate::shared::clear_map(&mut self.dq.fun_info);
        self.synth.cache.clear();
        self.synth.clear_scope_caches();
    }

    /// A constant visible to the elaborator.
    pub fn find(&self, n: Name) -> Option<&crate::env::Const> {
        self.find_in::<false>(n)
    }

    /// Whether `find(n)` would return `Some(_)`, noting the lookup as `find` does, without decoding the constant.
    pub fn contains(&self, n: Name) -> bool {
        self.resolve(n).is_some()
    }

    pub(crate) fn find_kernel(&self, n: Name) -> Option<&crate::env::Const> {
        self.find_in::<true>(n)
    }

    /// Whether `find_kernel(n)` would return `Some(_)`, without decoding the constant or noting the lookup.
    pub(crate) fn contains_kernel(&self, n: Name) -> bool {
        if self.branch_viewing && let Some(&seen) = self.branch_view.get(&n) {
            if let Some(entry) = self.branch_aux(n) {
                return entry.get(self.exported_lookup).is_some();
            }
            return seen.is_some();
        }
        if !self.aux.is_empty() && let Some(entry) = self.aux.entry(n) {
            return entry.get(self.exported_lookup).is_some();
        }
        !self.is_hidden(n) && self.seen_form::<true>(n).is_some()
    }

    /// What [`Meta::find`] of `n` finds, decided without decoding it, noting the lookup as `find` does.
    pub fn resolve(&self, n: Name) -> Option<Resolved<'_>> {
        self.resolve_in::<false>(n)
    }

    /// What [`Meta::find_kernel`] of `n` finds, as [`Meta::resolve`].
    pub fn resolve_kernel(&self, n: Name) -> Option<Resolved<'_>> {
        self.resolve_in::<true>(n)
    }

    /// The constant a resolution found.
    #[inline]
    pub fn materialize<'a>(&'a self, r: Resolved<'a>) -> &'a crate::env::Const {
        match r {
            Resolved::Aux(c) => c,
            Resolved::Indexed { i, axiom } => self.materialized(i, axiom),
        }
    }

    fn find_in<const KERNEL: bool>(&self, n: Name) -> Option<&crate::env::Const> {
        let r = self.resolve_in::<KERNEL>(n)?;
        Some(self.materialize(r))
    }

    /// The one lookup of a name behind `find`, `contains` and `resolve`: the branch view, the current declaration's
    /// auxiliary declarations, the hidden target, then the constant index as the declaration sees it.
    fn resolve_in<const KERNEL: bool>(&self, n: Name) -> Option<Resolved<'_>> {
        if self.branch_viewing && let Some(&seen) = self.branch_view.get(&n) {
            if let Some(entry) = self.branch_aux(n) {
                return self.find_aux(entry).map(Resolved::Aux);
            }
            if self.searching > 0 {
                self.searched_hidden.set(true);
            }
            return seen.map(|i| i as usize).filter(|&i| KERNEL || !self.is_kernel_only(i))
                .map(|i| Resolved::Indexed { i, axiom: false });
        }
        if !self.aux.is_empty()
            && let Some(entry) = self.aux.entry(n)
        {
            return self.find_aux(entry).map(Resolved::Aux);
        }
        if self.is_hidden(n) {
            if self.searching > 0 {
                self.searched_hidden.set(true);
            }
            return None;
        }
        let (i, axiom) = self.seen_form::<KERNEL>(n)?;
        let slot = &self.recent_finds[(n.0 & 255) as usize];
        if slot.get() != n {
            slot.set(n);
            let mut found = self.found.borrow_mut();
            let mut x = n;
            while x != Name::ANON && found.names.insert(x) {
                x = self.st.names.prefix(x);
            }
        }
        Some(Resolved::Indexed { i, axiom })
    }
    /// Whether [`Meta::find`] of `n` reads only the constant index and the module views: `n` is a constant of an
    /// imported module, neither hidden nor shadowed by an auxiliary declaration.
    pub fn finds_imported(&self, n: Name) -> bool {
        self.aux.entry(n).is_none() && !self.is_hidden(n)
            && self.modules.as_ref().zip(self.env.index_of(n)).is_some_and(|(ms, i)| Some(ms.of_const(i)) != ms.current)
    }
    /// What [`Meta::find`] of a constant [`Meta::finds_imported`] depends on besides it: the declaration's record of
    /// the constants it looked up, which `find` extends, and [`FindRevision`].
    pub fn find_revision(&self) -> (&Found, FindRevision) {
        let generation = self.environment_generation - self.branch_view_changes;
        (&self.found, FindRevision { index: self.env.revision(), generation, aux: self.aux.revision(), view: self.view })
    }
    /// `find` of an auxiliary declaration of the current declaration; out of line, so that `find` stays small where
    /// every caller inlines it.
    #[inline(never)]
    fn find_aux<'a>(&self, entry: &'a aux::Entry) -> Option<&'a crate::env::Const> {
        // A result that read it must not be shared: later declarations see the stock constant.
        if self.searching > 0 {
            self.searched_hidden.set(true);
        }
        self.found.borrow_mut().aux = true;
        entry.get(self.exported_lookup)
    }
    /// The hidden constants: the target, then the constants its command added (`set_hidden`'s list).
    pub fn hidden_names(&self) -> impl Iterator<Item = Name> + '_ {
        self.hidden.into_iter().chain(self.hidden_added.iter().copied())
    }
    /// Whether the environment of the Lean code the engine works for does not see the module's constant `n` as the
    /// constant index has it (it sees none of the name, or an earlier one).
    #[inline]
    pub fn branch_hides(&self, n: Name) -> bool {
        self.branch_viewing && self.branch_view.contains_key(&n)
    }
    pub(crate) fn branch_installation(&self, n: Name) -> Option<u32> {
        match self.branch_view.get(&n) {
            Some(&view) if self.branch_viewing => view,
            _ => self.env.index_of(n).map(|i| i as u32),
        }
    }
    /// Lookups as the constant index has them until `resume_branch_view`, for a Lean environment's own lookups: whether
    /// the view applied.
    pub fn suspend_branch_view(&mut self) -> bool {
        std::mem::replace(&mut self.branch_viewing, false)
    }
    pub fn resume_branch_view(&mut self, viewing: bool) {
        self.branch_viewing = viewing;
    }
    /// `sees_name` in the view of the Lean code the engine works for (`branch_view`).
    pub fn sees_name_in_view(&self, n: Name) -> bool {
        match self.branch_view.get(&n) {
            Some(seen) if self.branch_viewing => seen.is_some(),
            _ => self.sees_name(n),
        }
    }
    /// Work for Lean code with view `view` from now on; the view before. What the engine found and cached under
    /// another view is stale.
    pub fn replace_branch_view(&mut self, view: BranchView) -> BranchState {
        let mut saved = BranchState { view, aux_revision: self.aux.revision() };
        self.swap_branch_view(&mut saved);
        saved
    }

    /// Refresh the calling branch after a nested frame adds constants to its environment. Provisional
    /// declarations made by this branch still count as its own.
    pub(crate) fn refresh_branch_view(&mut self, view: BranchView) {
        let mut saved = BranchState { view, aux_revision: self.branch_aux_revision };
        self.swap_branch_view(&mut saved);
    }

    pub fn swap_branch_view(&mut self, saved: &mut BranchState) {
        let changed = !std::sync::Arc::ptr_eq(&saved.view, &self.branch_view) && saved.view != self.branch_view;
        if changed || (!saved.view.is_empty() && saved.aux_revision != self.branch_aux_revision) {
            self.environment_generation += 1;
            self.branch_view_changes += 1;
            self.synth.cache.clear();
            self.synth.clear_scope_caches();
        }
        self.branch_viewing = !saved.view.is_empty();
        std::mem::swap(&mut self.branch_view, &mut saved.view);
        std::mem::swap(&mut self.branch_aux_revision, &mut saved.aux_revision);
    }

    pub(crate) fn select_kernel_branch(&mut self) {
        if let Some(kernel) = &mut self.kernel {
            kernel.select_branch(&self.env, self.branch_viewing.then_some(&self.branch_view));
        }
    }

    fn branch_aux(&self, n: Name) -> Option<&aux::Entry> {
        self.aux.entry(n).filter(|entry| entry.revision > self.branch_aux_revision)
    }
    /// The view sees the constant index's constant `n`: the work added it.
    pub fn branch_take_up(&mut self, n: Name) {
        if self.branch_hides(n) {
            std::sync::Arc::make_mut(&mut self.branch_view).remove(&n);
            self.branch_viewing = !self.branch_view.is_empty();
            self.environment_generation += 1;
            self.branch_view_changes += 1;
        }
    }
    pub(crate) fn set_hidden_names(&mut self, hidden: &[Name]) {
        let head = hidden.first().copied();
        let rest = hidden.get(1..).unwrap_or_default();
        if self.hidden != head || self.hidden_added != rest {
            self.environment_generation += 1;
            self.hidden = head;
            self.hidden_added.clear();
            self.hidden_added.extend_from_slice(rest);
        }
    }
    /// The auxiliary declaration of the current declaration named `n`, without `find`'s bookkeeping; a later one
    /// supersedes an earlier (the axiom a recursive function is while its definition is made).
    pub fn aux_const(&self, n: Name) -> Option<&crate::env::Const> {
        let entry = if self.branch_hides(n) { self.branch_aux(n) } else { self.aux.entry(n) };
        entry?.get(self.exported_lookup)
    }
    /// Whether `n` is the declaration being elaborated or an auxiliary its elaboration creates
    /// (an internal name under it, a matcher, an abstracted proof, an equation lemma, ...).
    pub fn is_hidden(&self, n: Name) -> bool {
        let Some(h) = self.hidden else { return false };
        let added = &self.hidden_added;
        let names = &self.st.names;
        // Every component is interned after its prefix. Most imported names predate the target.
        if n.0 < h.0 || !names.is_prefix_of(h, n) {
            return added.contains(&n);
        }
        let mut cur = n;
        while cur != h {
            let parent = names.prefix(cur);
            match names.part(cur) {
                crate::name::Part::Num(_) => return true,
                crate::name::Part::Str(s) => {
                    let s = names.sym_str(s);
                    if s.starts_with('_') || (parent == h && is_aux_component(s)) { return true; }
                }
            }
            cur = parent;
        }
        n == h || added.contains(&n)
    }

    // Local context.

    pub fn ctx_len(&self, c: Ctx) -> u32 {
        self.ctx_nodes[c.0 as usize].len
    }
    pub fn push_node_pub(&mut self, prev: Ctx, fvar: u32) -> Ctx {
        self.push_node(prev, fvar)
    }
    /// `prev` extended by `fvar` under its declaration's name.
    fn push_node(&mut self, prev: Ctx, fvar: u32) -> Ctx {
        let name = self.fvars[fvar as usize].name;
        self.push_named(prev, fvar, name)
    }
    /// `prev` extended by `fvar` under the user name `name` (the declaration's, or another context's renaming).
    pub fn push_named(&mut self, prev: Ctx, fvar: u32, name: Name) -> Ctx {
        let p = self.ctx_nodes[prev.0 as usize];
        let id = Ctx(self.ctx_nodes.len() as u32);
        let last_inst = if self.fvars[fvar as usize].inst { id } else { p.last_inst };
        let mut node = CtxNode { fvar, name, prev, len: p.len + 1, last_inst, run: id, jump: Ctx(0) };
        node.index(&self.ctx_nodes, id);
        self.ctx_nodes.push(node);
        id
    }
    /// Add a local declaration to the current context; returns the fvar.
    pub fn push_local(&mut self, name: Name, ty: Expr, val: Option<Expr>, bi: BI, nondep: bool) -> Expr {
        self.push_local_kind(name, ty, val, bi, nondep, LocalKind::Default)
    }
    /// Add a declaration for the same Lean free variable to the current context.
    /// The two engine declarations have independent types, values and instance indexes.
    pub fn push_local_alias(&mut self, original: Ctx, x: u32, ty: Expr, val: Option<Expr>, nondep: bool) -> Expr {
        let name = self.local_name(original, x);
        let bi = self.local_bi(original, x);
        let d = self.fdecl(x);
        let alias = self.push_local_kind(name, ty, val, bi, nondep, d.kind);
        let root = self.st.fvar_root(x);
        let id = self.fvar_id(alias);
        self.st.fvar_alias.insert(id, root);
        alias
    }
    /// A term binder's local kind comes from the first name component, including for macro-scoped names.
    pub fn push_binder(&mut self, name: Name, ty: Expr, val: Option<Expr>, bi: BI, nondep: bool) -> Expr {
        let names = &self.st.names;
        let detail = names.last_str(names.root(name)).is_some_and(|s| s.starts_with("__"));
        self.push_local_kind(name, ty, val, bi, nondep, if detail { LocalKind::ImplDetail } else { LocalKind::Default })
    }
    /// Add an implementation-detail local (`LocalDeclKind.implDetail`) to the current context.
    pub fn push_impl_detail(&mut self, name: Name, ty: Expr, val: Option<Expr>, nondep: bool) -> Expr {
        self.push_local_kind(name, ty, val, BI::Default, nondep, LocalKind::ImplDetail)
    }
    fn push_local_kind(&mut self, name: Name, ty: Expr, val: Option<Expr>, bi: BI, nondep: bool, kind: LocalKind) -> Expr {
        let inst = kind == LocalKind::Default && self.local_instance_class(ty);
        self.push_decl(name, ty, val, bi, nondep, kind, inst)
    }
    /// Add a local Lean code declared to the current context: a local instance when its type is a class, as Lean's
    /// `withLocalDecl`, `withLetDecl` and `intro` make it whatever its kind, except a recursive declaration's own
    /// local, which `withAuxDecl` binds as no local instance.
    pub fn push_lean_local(&mut self, name: Name, ty: Expr, val: Option<Expr>, bi: BI, nondep: bool, kind: LocalKind) -> Expr {
        let inst = Self::lean_local_instance(kind) && self.local_instance_class(ty);
        self.push_decl(name, ty, val, bi, nondep, kind, inst)
    }
    /// Whether a local of type `ty` is a local instance: its type a class (`withNewFVar`'s `isClass?`, whose
    /// `catch _ => none` lets a runtime exception through). Binding a local cannot fail here, so a runtime exception is
    /// left to the next limit check.
    fn local_instance_class(&mut self, ty: Expr) -> bool {
        match self.is_class(ty) {
            Ok(class) => class.is_some(),
            Err(ex) => {
                if let Err(runtime) = ex.into_caught() {
                    runtime.defer();
                }
                false
            }
        }
    }
    /// Whether a local of kind `kind` Lean code declared can be a local instance (`push_lean_local`).
    fn lean_local_instance(kind: LocalKind) -> bool {
        !matches!(kind, LocalKind::AuxDecl(_))
    }
    fn push_decl(&mut self, name: Name, ty: Expr, val: Option<Expr>, bi: BI, nondep: bool, kind: LocalKind, inst: bool) -> Expr {
        let id = self.fvars.len() as u32;
        self.fvars.push(FVarDecl { name, ty, val, bi, nondep, home: Ctx(0), inst, kind });
        let c = self.push_node(self.lctx, id);
        self.fvars[id as usize].home = c;
        self.lctx = c;
        self.st.fvar(id)
    }
    /// A free variable without a declaration, named `name` in Lean's errors.
    pub fn undeclared_fvar(&mut self, name: Name) -> Expr {
        let id = self.fvars.len() as u32;
        let e = self.st.fvar(id);
        self.fvars.push(FVarDecl { name, ty: e, val: None, bi: BI::Default, nondep: false, home: UNDECLARED, inst: false, kind: LocalKind::Default });
        e
    }
    /// Give the undeclared free variable `x` the declaration of kind `kind` Lean code made, added to the current
    /// context (a local instance as `push_lean_local` decides).
    pub fn declare_fvar(&mut self, x: u32, name: Name, ty: Expr, val: Option<Expr>, bi: BI, nondep: bool, kind: LocalKind) {
        debug_assert_eq!(self.fvars[x as usize].home, UNDECLARED);
        let inst = Self::lean_local_instance(kind) && self.local_instance_class(ty);
        self.fvars[x as usize] = FVarDecl { name, ty, val, bi, nondep, home: UNDECLARED, inst, kind };
        let c = self.push_node(self.lctx, x);
        self.fvars[x as usize].home = c;
        self.lctx = c;
    }
    /// A metavariable without a declaration, named `name` in Lean's errors; not assignable until declared.
    pub fn undeclared_mvar(&mut self, name: Name) -> Expr {
        let sort = self.st.prop();
        let e = self.new_mvar_in(sort, UNDECLARED, MKind::Natural, name);
        let m = match self.st.get(e) { E::MVar(m) => m, _ => unreachable!() };
        // At no depth: assignable only once declared, as Lean's `isAssignable` fails on an unknown metavariable.
        self.mvars[m as usize].ty = e;
        self.mvars[m as usize].depth = u32::MAX;
        e
    }
    pub fn fvar_id(&self, e: Expr) -> u32 {
        match self.st.get(e) {
            E::FVar(i) => i,
            _ => panic!("not an fvar"),
        }
    }
    /// Replace the type and value of free variable `x`'s declaration (Lean's `LocalContext.modifyLocalDecl`);
    /// returns the previous ones.
    pub fn set_local_type_value(&mut self, x: u32, ty: Expr, val: Option<Expr>) -> (Expr, Option<Expr>) {
        let d = &mut self.fvars[x as usize];
        (std::mem::replace(&mut d.ty, ty), std::mem::replace(&mut d.val, val))
    }
    /// Set the kind of free variable `x` (Lean's `LocalDeclKind`).
    pub fn set_local_kind(&mut self, x: u32, kind: LocalKind) {
        self.fvars[x as usize].kind = kind;
    }
    pub fn fdecl(&self, x: u32) -> &FVarDecl {
        &self.fvars[x as usize]
    }
    /// Whether fvar `x` is in context `c`.
    pub fn ctx_contains(&self, c: Ctx, x: u32) -> bool {
        let home = self.fvars[x as usize].home;
        // A context cannot contain a variable created after its last node.
        if c.0 <= home.0 {
            return c == home;
        }
        if let Some(value) = self.ctx_membership.get(c, x) {
            return value;
        }
        let value = self.ctx_contains_uncached(c, x);
        self.ctx_membership.put(c, x, value);
        value
    }

    pub(crate) fn clear_ctx_membership(&mut self) {
        self.ctx_membership.clear();
        self.dq.assignment_scopes.clear();
        if let Some(cache) = self.ctx_remaps.take() {
            self.st.pool.give(cache);
        }
    }

    fn ctx_contains_uncached(&self, c: Ctx, x: u32) -> bool {
        let mut n = c;
        while n.0 != 0 {
            let node = self.ctx_nodes[n.0 as usize];
            let first = self.ctx_nodes[node.run.0 as usize];
            if first.fvar <= x && x <= node.fvar {
                let mut at = n;
                while self.ctx_nodes[at.0 as usize].len >= first.len {
                    let node = self.ctx_nodes[at.0 as usize];
                    if node.fvar == x { return true; }
                    if node.fvar < x { break; }
                    let jump = self.ctx_nodes[node.jump.0 as usize];
                    at = if jump.len >= first.len && jump.fvar >= x { node.jump } else { node.prev };
                }
            }
            n = first.prev;
        }
        false
    }
    /// The position of `x`'s declaration in `ctx` (Lean's `LocalDecl.index`, declaration order), a declaration for
    /// the same Lean free variable included.
    pub fn local_index(&self, ctx: Ctx, x: u32) -> Option<u32> {
        let root = self.st.fvar_root(x);
        let mut c = ctx;
        while c.0 != 0 && c != UNDECLARED {
            let node = self.ctx_nodes[c.0 as usize];
            if node.fvar == x || self.st.fvar_root(node.fvar) == root { return Some(node.len); }
            c = node.prev;
        }
        None
    }
    /// The immutable declaration representing this Lean FVarId in `ctx`.
    pub fn local_fvar(&self, ctx: Ctx, x: u32) -> Option<u32> {
        if ctx == UNDECLARED { return None; }
        if self.ctx_contains(ctx, x) { return Some(x); }
        if self.st.fvar_alias.is_empty() { return None; }
        let root = self.st.fvar_root(x);
        let mut c = ctx;
        while c.0 != 0 {
            let node = self.ctx_nodes[c.0 as usize];
            if self.st.fvar_root(node.fvar) == root { return Some(node.fvar); }
            c = node.prev;
        }
        None
    }

    /// Read an open term produced in another local context using this context's
    /// declarations for the same Lean free variables. Unrelated variables stay free.
    pub(crate) fn fvars_in_context(&mut self, ctx: Ctx, e: Expr) -> Expr {
        if self.st.fvar_alias.is_empty() || !self.st.has_fvar(e) || ctx == UNDECLARED || ctx.0 == 0 {
            return e;
        }
        if let Some(result) = self.ctx_remaps.as_ref().and_then(|cache| cache.get(e, ctx.0)) {
            return result;
        }
        let mut locals = FxHashMap::default();
        let mut c = ctx;
        while c.0 != 0 {
            let node = self.ctx_nodes[c.0 as usize];
            locals.entry(self.st.fvar_root(node.fvar)).or_insert(node.fvar);
            c = node.prev;
        }
        // A new declaration for an existing FVarId extends the alias map without changing earlier contexts or terms.
        let cache = self.ctx_remaps.get_or_insert_with(|| self.st.pool.take());
        self.st.remap_fvars_in(e, &locals, ctx.0, cache)
    }

    /// Lean's `instantiateLCtxMVars`. Share the original prefix and retain each Lean FVarId,
    /// including its membership in the metavariable's local instances.
    fn instantiate_lctx_mvars(&mut self, ctx: Ctx) -> (Ctx, FxHashMap<u32, u32>) {
        self.map_lctx_suffix(ctx, Ctx(0), |me, prefix, ty, val| {
            (me.instantiate_mvars_in(prefix, ty), val.map(|v| me.instantiate_mvars_in(prefix, v)))
        })
    }

    /// Strip binder annotations from the context after `base`, retaining the original declarations in other contexts.
    pub(crate) fn cleanup_lctx_types(&mut self, ctx: Ctx, base: Ctx) -> Ctx {
        let mut first = ctx;
        let mut current = ctx;
        while current != base {
            let node = self.ctx_nodes[current.0 as usize];
            let ty = self.fvars[node.fvar as usize].ty;
            if self.cleanup_annotations(ty) != ty {
                first = node.prev;
            }
            current = node.prev;
        }
        if first == ctx {
            return ctx;
        }
        self.map_lctx_suffix(ctx, first, |me, _, ty, val| (me.cleanup_annotations(ty), val)).0
    }

    fn map_lctx_suffix(
        &mut self, ctx: Ctx, base: Ctx,
        mut f: impl FnMut(&mut Self, Ctx, Expr, Option<Expr>) -> (Expr, Option<Expr>),
    ) -> (Ctx, FxHashMap<u32, u32>) {
        let mut nodes = Vec::with_capacity((self.ctx_len(ctx) - self.ctx_len(base)) as usize);
        let mut prefix = ctx;
        while prefix != base {
            nodes.push(prefix);
            prefix = self.ctx_nodes[prefix.0 as usize].prev;
        }
        let mut changed = FxHashMap::default();
        for original in nodes.into_iter().rev() {
            let node = self.ctx_nodes[original.0 as usize];
            let decl = self.fvars[node.fvar as usize].clone();
            let (ty, val) = f(self, prefix, decl.ty, decl.val);
            let ty = self.st.remap_fvars(ty, &changed);
            let val = val.map(|v| self.st.remap_fvars(v, &changed));
            if prefix == node.prev && ty == decl.ty && val == decl.val {
                prefix = original;
                continue;
            }
            let bi = self.local_bi(original, node.fvar);
            if ty == decl.ty && val == decl.val {
                prefix = self.push_named_bi(prefix, node.fvar, node.name, bi);
            } else {
                let local = self.fvars.len() as u32;
                self.fvars.push(FVarDecl { name: node.name, ty, val, bi, ..decl });
                prefix = self.push_node(prefix, local);
                self.fvars[local as usize].home = prefix;
                let root = self.st.fvar_root(node.fvar);
                self.st.fvar_alias.insert(local, root);
                changed.insert(root, local);
            }
        }
        (prefix, changed)
    }

    pub fn instantiate_mvar_decl_mvars(&mut self, m: u32) {
        let d = self.mdecl(m).clone();
        let (ctx, changes) = self.instantiate_lctx_mvars(d.lctx);
        let ty = self.instantiate_mvars_in(ctx, d.ty);
        let ty = self.st.remap_fvars(ty, &changes);
        if ctx != d.lctx || ty != d.ty {
            self.redeclare_mvar(m, ty, ctx, d.kind, d.depth, d.user_name);
        }
    }

    /// The newest declaration named `name`, indexed over persistent context prefixes.
    pub fn ctx_find_name(&mut self, c: Ctx, name: Name) -> Option<u32> {
        if c.0 == 0 { return None; }
        if let Some(index) = self.ctx_names.get(&c.0) { return index.get(&name).copied(); }
        let mut suffix = Vec::new();
        let mut prefix = c;
        while prefix.0 != 0 && !self.ctx_names.contains_key(&prefix.0) {
            let node = self.ctx_nodes[prefix.0 as usize];
            suffix.push((node.fvar, node.name));
            prefix = node.prev;
        }
        let mut index = self.ctx_names.get(&prefix.0).cloned().unwrap_or_default();
        for (x, name) in suffix.into_iter().rev() { index.insert(name, x); }
        let result = index.get(&name).copied();
        self.ctx_names.insert(c.0, index);
        result
    }

    /// The fvars of a context with their user names in it, oldest first.
    pub fn ctx_named(&self, c: Ctx) -> Vec<(u32, Name)> {
        let mut v = Vec::with_capacity(self.ctx_len(c) as usize);
        let mut n = c;
        while n.0 != 0 {
            let node = self.ctx_nodes[n.0 as usize];
            v.push((node.fvar, node.name));
            n = node.prev;
        }
        v.reverse();
        v
    }
    /// `prev` extended by `fvar` under the user name `name` and binder info `bi` (another context's change).
    pub fn push_named_bi(&mut self, prev: Ctx, fvar: u32, name: Name, bi: BI) -> Ctx {
        let c = self.push_named(prev, fvar, name);
        if bi != self.fvars[fvar as usize].bi {
            self.ctx_bis.insert(c.0, bi);
        }
        c
    }
    /// The binder info of fvar `x` in context `c` (its declaration's when `c` does not change it).
    pub fn local_bi(&self, c: Ctx, x: u32) -> BI {
        let own = self.fvars[x as usize].bi;
        if self.ctx_bis.is_empty() {
            return own;
        }
        let mut n = c;
        while n.0 != 0 {
            let node = self.ctx_nodes[n.0 as usize];
            if node.fvar == x {
                return self.ctx_bis.get(&n.0).copied().unwrap_or(own);
            }
            n = node.prev;
        }
        own
    }
    /// The user name of fvar `x` in context `c` (its declaration's when `c` does not have it).
    pub fn local_name(&self, c: Ctx, x: u32) -> Name {
        if self.fvars[x as usize].home == c { return self.fvars[x as usize].name; }
        let mut n = c;
        while n.0 != 0 {
            let node = self.ctx_nodes[n.0 as usize];
            if node.fvar == x { return node.name; }
            n = node.prev;
        }
        self.fvars[x as usize].name
    }
    /// The last declaration of a nonempty context and its persistent prefix.
    pub fn ctx_tail(&self, c: Ctx) -> Option<(Ctx, u32)> {
        if c.0 == 0 { return None; }
        let node = self.ctx_nodes[c.0 as usize];
        Some((node.prev, node.fvar))
    }
    /// The fvars of a context, oldest first.
    pub fn ctx_fvars(&self, c: Ctx) -> Vec<u32> {
        let mut v = Vec::with_capacity(self.ctx_len(c) as usize);
        let mut n = c;
        while n.0 != 0 {
            v.push(self.ctx_nodes[n.0 as usize].fvar);
            n = self.ctx_nodes[n.0 as usize].prev;
        }
        v.reverse();
        v
    }
    /// The local instances of a context, newest first.
    pub fn ctx_insts(&self, c: Ctx) -> Vec<u32> {
        let mut v = Vec::new();
        let mut n = self.ctx_nodes[c.0 as usize].last_inst;
        while n.0 != 0 {
            let node = self.ctx_nodes[n.0 as usize];
            v.push(node.fvar);
            n = self.ctx_nodes[node.prev.0 as usize].last_inst;
        }
        v
    }
    /// A context with the given fvars removed.
    pub fn ctx_erase(&mut self, c: Ctx, xs: &[u32]) -> Ctx {
        // The context's declarations of `xs`: a variable an alias names is its root's, which is older than the alias.
        let aliased = !self.st.fvar_alias.is_empty();
        let roots: Vec<u32> = if aliased { xs.iter().map(|&x| self.st.fvar_root(x)).collect() } else { Vec::new() };
        let Some(first) = (if aliased { &roots[..] } else { xs }).iter().map(|&x| self.fvars[x as usize].home.0).min() else { return c; };
        let mut n = c;
        let mut suffix = Vec::new();
        let mut changed = false;
        // A prefix older than every erased variable cannot contain any of them.
        while n.0 != 0 && n.0 >= first {
            let node = self.ctx_nodes[n.0 as usize];
            if if aliased { roots.contains(&self.st.fvar_root(node.fvar)) } else { xs.contains(&node.fvar) } { changed = true; }
            else { suffix.push((node.fvar, node.name)); }
            n = node.prev;
        }
        if !changed { return c; }
        for (x, name) in suffix.into_iter().rev() { n = self.push_named(n, x, name); }
        n
    }

    // Metavariables.

    pub fn new_mvar_in(&mut self, ty: Expr, lctx: Ctx, kind: MKind, user_name: Name) -> Expr {
        let id = self.mvars.len() as u32;
        self.mvars.push(MVarDecl { ty, lctx, kind, depth: self.depth, user_name, num_scope_args: 0, instance_typed: false });
        if lctx != UNDECLARED && !user_name.is_anon() {
            self.user_names.insert(user_name, id);
        }
        self.massign.push(None);
        self.st.mvar(id)
    }
    pub fn find_user_mvar(&self, name: Name) -> Option<u32> {
        self.user_names.get(&name).copied()
    }

    /// `elabSyntheticHole` may reuse an assigned metavariable after its local context changes
    /// if every variable in the instantiated value still belongs to the active context.
    fn well_formed_in(&self, e: Expr, lctx: Ctx) -> bool {
        let mut todo = vec![e];
        let mut seen = FxHashSet::default();
        while let Some(e) = todo.pop() {
            if (!self.st.has_fvar(e) && !self.st.has_mvar(e)) || !seen.insert(e) { continue; }
            match self.st.get(e) {
                E::FVar(x) if !self.ctx_contains(lctx, x) => return false,
                E::MVar(m) if !self.is_sub_prefix(self.mdecl(m).lctx, lctx, &[]) => {
                    let Some(value) = self.assignment(m) else { return false };
                    todo.push(value);
                }
                E::App(f, a) | E::Pi(_, _, f, a) | E::Lam(_, _, f, a) => todo.extend([f, a]),
                E::Let(_, t, v, b, _) => todo.extend([t, v, b]),
                E::MData(_, b) | E::Proj(_, _, b) => todo.push(b),
                _ => {}
            }
        }
        true
    }

    pub fn synthetic_hole(&mut self, name: Name, expected: Option<Expr>) -> R<Expr> {
        let previous = self.find_user_mvar(name);
        if let Some(m) = previous {
            let context = self.mdecl(m).lctx;
            if self.is_sub_prefix(context, self.lctx, &[]) { return Ok(self.st.mvar(m)); }
            if let Some(value) = self.assignment(m) {
                let value = self.instantiate_mvars(value);
                if self.well_formed_in(value, self.lctx) { return Ok(value); }
                let value = crate::pp::pp(self, value, 8);
                return err(format!("synthetic hole has already been defined and assigned to value incompatible with the current context\n  {value}"));
            }
            if self.dassign.contains_key(&m) {
                return err("synthetic hole has already been defined and delayed-assigned with an incompatible local context");
            }
            if !self.is_sub_prefix(self.lctx, context, &[]) {
                return err("synthetic hole has already been defined with an incompatible local context");
            }
        }
        let ty = expected.unwrap_or_else(|| self.new_type_mvar());
        let hole = self.new_mvar_in(ty, self.lctx, MKind::SyntheticOpaque, name);
        if let Some(m) = previous { self.assign(m, hole); }
        Ok(hole)
    }
    pub fn new_mvar(&mut self, ty: Expr, kind: MKind) -> Expr {
        self.new_mvar_in(ty, self.lctx, kind, Name::ANON)
    }
    /// A universe metavariable without a declaration: at no depth, so never assignable, until the declaration comes
    /// (`redeclare_lmvar`).
    pub fn undeclared_lmvar(&mut self, order: LMVarOrder) -> Level {
        let id = self.lmvars.len() as u32;
        self.lmvars.push(LMVarDecl { depth: u32::MAX, order });
        self.lassign.push(None);
        self.st.lv.mvar(id)
    }
    /// A universe metavariable Lean code made, at the current depth.
    pub fn new_lean_lmvar(&mut self, order: LMVarOrder) -> Level {
        let id = self.lmvars.len() as u32;
        self.lmvars.push(LMVarDecl { depth: self.depth, order });
        self.lassign.push(None);
        self.st.lv.mvar(id)
    }
    pub fn new_lmvar(&mut self) -> Level {
        let id = self.lmvars.len() as u32;
        self.lmvars.push(LMVarDecl { depth: self.depth, order: LMVarOrder { created_after: id, lean_name: Name::ANON } });
        self.lassign.push(None);
        self.st.lv.mvar(id)
    }
    /// A fresh `Sort ?u`.
    pub fn new_sort_mvar(&mut self) -> Expr {
        let u = self.new_lmvar();
        self.st.sort(u)
    }
    /// A fresh type `?α : Sort ?u`.
    pub fn new_type_mvar(&mut self) -> Expr {
        let s = self.new_sort_mvar();
        self.new_mvar(s, MKind::Natural)
    }
    pub fn mdecl(&self, m: u32) -> &MVarDecl {
        &self.mvars[m as usize]
    }
    pub fn assignment(&self, m: u32) -> Option<Expr> {
        self.massign[m as usize]
    }
    pub(crate) fn assignment_revision(&self) -> u64 {
        self.assign_epoch
    }
    pub fn is_assigned(&self, m: u32) -> bool {
        self.massign[m as usize].is_some()
    }
    pub fn is_delayed(&self, m: u32) -> bool {
        self.dassign.contains_key(&m)
    }
    #[inline]
    pub(crate) fn state_id(&self) -> u64 {
        debug_assert_eq!(self.state_ids.len(), self.trail.len() + 1);
        *self.state_ids.last().unwrap()
    }
    #[inline]
    pub(super) fn root_state_id(&self) -> u64 {
        self.state_ids[0]
    }
    #[inline]
    fn push_trail(&mut self, undo: Undo, changes_state: bool) {
        self.trail.push(undo);
        let next = if changes_state {
            self.next_state_id += 1;
            self.next_state_id
        } else {
            *self.state_ids.last().unwrap()
        };
        self.state_ids.push(next);
    }
    pub fn assign(&mut self, m: u32, v: Expr) {
        debug_assert!(self.massign[m as usize].is_none());
        if self.massign[m as usize].is_some() {
            self.undo_epoch += 1;
        }
        self.assign_epoch += 1;
        self.massign[m as usize] = Some(v);
        self.push_trail(Undo::Assign(m), true);
        self.mark_m(m);
    }
    /// Set an assignment from Lean's metavariable context, preserving overwritten values on rollback.
    pub fn set_assignment(&mut self, m: u32, v: Expr) {
        match self.massign[m as usize] {
            None => self.assign(m, v),
            Some(old) if old == v => {},
            Some(old) => {
                self.assign_epoch += 1;
                self.undo_epoch += 1;
                self.massign[m as usize] = Some(v);
                self.push_trail(Undo::SetAssignment(m, old), true);
                self.mark_m(m);
            }
        }
    }
    #[inline]
    fn mark_m(&mut self, m: u32) {
        if self.track {
            self.dirty_m.push(m);
        }
    }
    #[inline]
    fn mark_l(&mut self, m: u32) {
        if self.track {
            self.dirty_l.push(m);
        }
    }
    /// Invalidate the memo tables after the state was changed from outside.
    pub fn bump_epoch(&mut self) {
        self.assign_epoch += 1;
        self.undo_epoch += 1;
        for id in &mut self.state_ids {
            self.next_state_id += 1;
            *id = self.next_state_id;
        }
    }
    /// Replace an assignment by an equivalent one (path compression).
    pub fn reassign_pub(&mut self, m: u32, v: Expr) {
        let old = self.massign[m as usize].unwrap();
        self.massign[m as usize] = Some(v);
        self.push_trail(Undo::Reassign(m, old), false);
        self.mark_m(m);
    }
    pub fn assign_delayed(&mut self, m: u32, fvars: Vec<u32>, pending: u32) {
        if self.dassign.contains_key(&m) {
            self.undo_epoch += 1;
        }
        self.assign_epoch += 1;
        let old = self.dassign.insert(m, Delayed { fvars, pending });
        self.push_trail(Undo::Delayed(m, old.map(Box::new)), true);
        self.mark_m(m);
    }
    pub fn set_kind(&mut self, m: u32, k: MKind) {
        let old = self.mvars[m as usize].kind;
        self.mvars[m as usize].kind = k;
        self.push_trail(Undo::Kind(m, old), true);
        self.mark_m(m);
    }
    /// Lean's `setMVarUserName` binds the tag even if another goal shadowed this goal under the same name.
    pub fn set_mvar_user_name(&mut self, m: u32, name: Name) {
        let old = self.mvars[m as usize].user_name;
        if old != name {
            self.mvars[m as usize].user_name = name;
            self.push_trail(Undo::UserName(m, old), false);
            self.mark_m(m);
            if !old.is_anon() {
                self.user_names.remove(&old);
            }
        }
        if !name.is_anon() {
            self.user_names.insert(name, m);
        }
    }
    /// Declare universe metavariable `m` anew at `depth` (where it is assignable).
    pub fn redeclare_lmvar(&mut self, m: u32, depth: u32) {
        let old = std::mem::replace(&mut self.lmvars[m as usize].depth, depth);
        self.push_trail(Undo::LRedeclare(m, old), true);
        self.assign_epoch += 1;
        self.undo_epoch += 1;
        self.mark_l(m);
    }
    /// Declare metavariable `m` anew, as Lean code that declares its name again does: its type, context, kind, depth
    /// and user name are the new declaration's.
    pub fn redeclare_mvar(&mut self, m: u32, ty: Expr, lctx: Ctx, kind: MKind, depth: u32, user_name: Name) {
        let d = MVarDecl { ty, lctx, kind, depth, user_name, ..self.mvars[m as usize].clone() };
        let old = std::mem::replace(&mut self.mvars[m as usize], d);
        if old.user_name != user_name || !old.declared() {
            if old.declared() && !old.user_name.is_anon() {
                self.user_names.remove(&old.user_name);
            }
            if lctx != UNDECLARED && !user_name.is_anon() {
                self.user_names.insert(user_name, m);
            }
        }
        self.push_trail(Undo::Redeclare(m, Box::new(old)), true);
        self.assign_epoch += 1;
        self.undo_epoch += 1;
        self.mark_m(m);
    }
    /// Set `m`'s `MetavarDecl.numScopeArgs`, as a declaration Lean made carries it.
    pub fn set_num_scope_args(&mut self, m: u32, n: u32) {
        if self.mvars[m as usize].num_scope_args == n {
            return;
        }
        let old = self.mvars[m as usize].clone();
        self.mvars[m as usize].num_scope_args = n;
        self.push_trail(Undo::Redeclare(m, Box::new(old)), true);
        self.assign_epoch += 1;
        self.undo_epoch += 1;
        self.mark_m(m);
    }
    pub fn is_assignable(&self, m: u32) -> bool {
        self.mvars[m as usize].depth == self.depth
    }
    pub fn lassignment(&self, m: u32) -> Option<Level> {
        self.lassign[m as usize]
    }
    pub fn lassign_set(&mut self, m: u32, l: Level) {
        self.set_level_assignment(m, Some(l));
    }
    /// Install the binding in a metavariable context, including an unassigned declaration.
    pub fn set_level_assignment(&mut self, m: u32, value: Option<Level>) {
        let old = self.lassign[m as usize];
        if old == value { return; }
        if old.is_some() { self.undo_epoch += 1; }
        self.assign_epoch += 1;
        self.lassign[m as usize] = value;
        self.push_trail(Undo::LAssign(m, old), true);
        self.mark_l(m);
    }
    pub fn is_lassignable(&self, m: u32) -> bool {
        let d = self.lmvars[m as usize].depth;
        d == self.depth || (self.allow_level_assign && d <= self.depth)
    }
    pub fn save(&self) -> Saved {
        Saved { trail: self.trail.len(), user_names: self.user_names.clone(), postponed: self.postponed.clone(), undo: self.undo_epoch,
            mvars: self.mvars.len() as u32, lmvars: self.lmvars.len() as u32, exponents: Some(self.refused_exponents.len()) }
    }
    /// Lean's `checkExponent`: whether `n` is within `exponentiation.threshold`. A refused exponent with `warning`
    /// waits in `refused_exponents` for its warning.
    pub fn check_exponent(&mut self, n: &num_bigint::BigUint, warning: bool) -> bool {
        if *n <= num_bigint::BigUint::from(self.opts.exponentiation_threshold) { return true; }
        if warning { self.refused_exponents.push(n.clone()); }
        false
    }
    pub fn take_refused_exponents(&mut self) -> Vec<num_bigint::BigUint> {
        std::mem::take(&mut self.refused_exponents)
    }
    /// The metavariables the trail assigns or delay-assigns past the lowest point it went down to since `s` was
    /// saved, possibly repeated: among them every metavariable assigned now that was not when `s` was saved. `None`
    /// when those entries outnumber `limit`.
    pub fn assigned_since(&self, s: &Saved, limit: usize) -> Option<Vec<u32>> {
        let floor = self.floor_since(s);
        if self.trail.len() - floor > limit { return None; }
        Some(self.trail[floor..].iter().filter_map(|u| match *u {
            Undo::Assign(m) | Undo::SetAssignment(m, _) | Undo::Reassign(m, _) | Undo::Delayed(m, _) => Some(m),
            _ => None,
        }).collect())
    }
    /// The universe metavariables the trail assigns past the lowest point it went down to since `s` was saved, as
    /// `assigned_since`.
    pub fn lassigned_since(&self, s: &Saved, limit: usize) -> Option<Vec<u32>> {
        let floor = self.floor_since(s);
        if self.trail.len() - floor > limit { return None; }
        Some(self.trail[floor..].iter().filter_map(|u| match *u {
            Undo::LAssign(m, _) | Undo::LReassign(m, _) => Some(m),
            _ => None,
        }).collect())
    }
    /// The undone IDs among the metavariables and universe metavariables of `s`, for `grew_since`.
    pub fn undone_below(&self, s: &Saved) -> UndoneBelow {
        UndoneBelow(self.undone.0.below(s.mvars), self.undone.1.below(s.lmvars))
    }
    /// Whether the state extends `s` by new metavariables and new assignments alone: the trail kept `s`, none of the
    /// metavariables of `s` was undone since (`undone`, what `undone_below` gave at `s`), and the trail since assigns
    /// those only anew, without assigning one again, redeclaring, renaming or changing the kind of one.
    pub fn grew_since(&self, s: &Saved, undone: &UndoneBelow) -> bool {
        if s.trail > self.trail.len() || self.floor_since(s) != s.trail || self.undone_below(s) != *undone {
            return false;
        }
        self.trail[s.trail..].iter().all(|u| match *u {
            Undo::Assign(_) | Undo::Zeta(..) | Undo::Delayed(_, None) | Undo::LAssign(_, None) => true,
            Undo::SetAssignment(m, _) | Undo::Delayed(m, Some(_)) | Undo::Kind(m, _) | Undo::UserName(m, _)
            | Undo::Reassign(m, _) | Undo::Redeclare(m, _) => m >= s.mvars,
            Undo::LAssign(m, Some(_)) | Undo::LReassign(m, _) | Undo::LRedeclare(m, _) => m >= s.lmvars,
        })
    }
    /// The lowest point the trail went down to since `(undo_epoch, trail_len)`.
    pub(super) fn unchanged_trail_prefix(&self, undo_epoch: u64, trail_len: usize) -> usize {
        let first = self.undo_floors.partition_point(|&(e, _)| e <= undo_epoch);
        self.undo_floors.get(first).map_or(trail_len, |&(_, t)| t.min(trail_len)).min(self.trail.len())
    }
    /// The lowest point the trail went down to since `s` was saved.
    fn floor_since(&self, s: &Saved) -> usize {
        self.unchanged_trail_prefix(s.undo, s.trail)
    }
    /// The current state as a point.
    pub fn point(&mut self) -> Rc<Point> {
        let p = Rc::new(Point { saved: self.save(), branch: std::cell::OnceCell::new() });
        if self.points.len() == self.points.capacity() {
            self.points.retain(|(_, w)| w.strong_count() > 0);
        }
        self.points.push((self.trail.len(), Rc::downgrade(&p)));
        p
    }
    /// Whether the current metavariable state is still at `p` (`goto_point(p)` would be a no-op).
    pub fn at_point(&self, p: &Point) -> bool {
        let s = &p.saved;
        p.branch.get().is_none()
            && self.trail.len() == s.trail
            && self.floor_since(s) == s.trail
            && self.mvars.len() == s.mvars as usize
            && self.lmvars.len() == s.lmvars as usize
            && self.user_names.ptr_eq(&s.user_names)
            && self.postponed.len() == s.postponed.len()
            && self.postponed.iter().zip(&s.postponed).all(|(a, b)| {
                a.lhs == b.lhs && a.rhs == b.rhs && Rc::ptr_eq(&a.origin, &b.origin)
            })
    }
    /// Return to the state of `p`: restore the point it extends that the trail keeps and replay the entries since.
    /// Whether it replayed any: the trail then keeps the state, but not `p` itself.
    pub fn goto_point(&mut self, p: &Rc<Point>) -> bool {
        let mut chain: smallvec::SmallVec<[&Branch; 8]> = smallvec::SmallVec::new();
        let mut kept = p;
        while let Some(b) = kept.branch.get() {
            chain.push(b);
            kept = &b.base;
        }
        self.go_to_trail(kept.saved.clone());
        if chain.is_empty() { return false; }
        for b in chain.into_iter().rev() {
            for e in b.entries.iter() {
                self.replay(e);
            }
        }
        self.postponed = p.saved.postponed.clone();
        self.user_names = p.saved.user_names.clone();
        true
    }
    /// The held points above the trail length `s` restores to become branches, before the trail leaves them: each the
    /// entries since the point below it, the lowest since a point of `s`.
    fn branch_points(&mut self, s: &Saved) {
        let first = self.points.partition_point(|&(t, _)| t <= s.trail);
        let above: Vec<Rc<Point>> = self.points.drain(first..).filter_map(|(_, w)| w.upgrade()).collect();
        if above.is_empty() { return; }
        let kept = match self.points.last() {
            Some((t, w)) if *t == s.trail => w.upgrade(),
            _ => None,
        };
        let below = kept.unwrap_or_else(|| {
            let q = Rc::new(Point { saved: s.clone(), branch: std::cell::OnceCell::new() });
            self.points.push((s.trail, Rc::downgrade(&q)));
            q
        });
        for k in (0..above.len()).rev() {
            let p = &above[k];
            self.restore_trail(p.saved.clone());
            let base = if k == 0 { below.clone() } else { above[k - 1].clone() };
            let entries = self.snap_entries(base.saved.trail).into_boxed_slice();
            let _ = p.branch.set(Branch { base, entries });
        }
    }
    /// `restore` on the way out of a checkpoint failing with `e`. Lean's `try … catch` does not run its handler for a
    /// runtime exception, so the message log is not restored: refused exponents keep their warnings.
    pub fn restore_after(&mut self, s: Saved, e: &Ex) {
        let exponents = if e.is_runtime() { None } else { s.exponents };
        self.restore(Saved { exponents, ..s });
    }
    /// Undo what happened since `s` was saved, the metavariables made since included (`undone`).
    pub fn restore(&mut self, s: Saved) {
        self.undone.0.undo(s.mvars, self.mvars.len() as u32);
        self.undone.1.undo(s.lmvars, self.lmvars.len() as u32);
        self.go_to_trail(s);
    }
    pub(crate) fn restore_preserving_zeta(&mut self, s: Saved) {
        let used = self.zeta_notes_since(s.trail);
        self.restore(s);
        for x in used {
            self.note_zeta(x);
        }
    }
    /// The let variables the running zeta-delta tracking noted since the trail had length `trail`.
    fn zeta_notes_since(&self, trail: usize) -> Vec<u32> {
        self.zeta_tracked.as_ref().map(|tracked| {
            self.trail[trail..].iter().filter_map(|undo| match undo {
                Undo::Zeta(id, x) if *id == tracked.id && tracked.fvars.contains(x) => Some(*x),
                _ => None,
            }).collect()
        }).unwrap_or_default()
    }
    /// Return the assignments to `s` (a world switch: the metavariables made since stay).
    fn go_to_trail(&mut self, s: Saved) {
        if self.points.last().is_some_and(|&(t, _)| t > s.trail) {
            self.branch_points(&s);
        }
        self.restore_trail(s);
    }
    fn restore_trail(&mut self, s: Saved) {
        if self.snap_path.0 > s.trail {
            self.snap_path.1.clear();
        } else {
            let keep = self.snap_path.1.iter().take_while(|(_, m)| *m <= s.trail).count();
            self.snap_path.1.truncate(keep);
        }
        if self.trail.len() > s.trail {
            self.assign_epoch += 1;
            self.undo_epoch += 1;
            while self.undo_floors.last().is_some_and(|&(_, t)| t >= s.trail) { self.undo_floors.pop(); }
            self.undo_floors.push((self.undo_epoch, s.trail));
        }
        let mut zeta_undone = false;
        let mut diagnostic_rollback = self.diagnostic_versions.rollback(s.trail);
        while self.trail.len() > s.trail {
            let undo = self.trail.pop().unwrap();
            if let Some(rollback) = &mut diagnostic_rollback { rollback.record(self, &undo); }
            match undo {
                // Lean's `SavedState.restore` restores `zetaDeltaFVarIds`.
                Undo::Zeta(id, x) => {
                    if let Some(t) = &mut self.zeta_tracked && t.id == id {
                        zeta_undone |= t.fvars.remove(&x);
                    }
                }
                Undo::Assign(m) => {
                    self.massign[m as usize] = None;
                    self.mark_m(m);
                }
                Undo::LAssign(m, old) => {
                    self.lassign[m as usize] = old;
                    self.mark_l(m);
                }
                Undo::Delayed(m, old) => {
                    if let Some(old) = old { self.dassign.insert(m, *old); } else { self.dassign.remove(&m); }
                    self.mark_m(m);
                }
                Undo::UserName(m, name) => {
                    self.mvars[m as usize].user_name = name;
                    self.mark_m(m);
                }
                Undo::Kind(m, k) => {
                    self.mvars[m as usize].kind = k;
                    self.mark_m(m);
                }
                Undo::Reassign(m, v) | Undo::SetAssignment(m, v) => {
                    self.massign[m as usize] = Some(v);
                    self.mark_m(m);
                }
                Undo::LReassign(m, l) => {
                    self.lassign[m as usize] = Some(l);
                    self.mark_l(m);
                }
                Undo::Redeclare(m, d) => {
                    self.mvars[m as usize] = *d;
                    self.mark_m(m);
                }
                Undo::LRedeclare(m, depth) => {
                    self.lmvars[m as usize].depth = depth;
                    self.mark_l(m);
                }
            }
        }
        self.state_ids.truncate(self.trail.len() + 1);
        if let Some(rollback) = diagnostic_rollback {
            rollback.finish(&mut self.diagnostic_versions, self.trail.len());
        }
        self.postponed = s.postponed;
        // Lean's whnf caches no terms with free variables: a reduction that unfolded a let variable no longer
        // recorded is computed again, and records it again.
        if zeta_undone {
            self.view_epoch += 1;
            self.caches.whnf.clear();
            self.caches.diagnostic_whnf.clear();
            self.caches.unfold.clear();
            self.caches.matcher.clear();
            self.caches.clear_defeq_per_call();
            self.caches.binding.clear();
            self.whnf_memo.clear();
        }
        self.user_names = s.user_names;
        if let Some(n) = s.exponents { self.refused_exponents.truncate(n); }
    }
    fn snap_entries(&self, from: usize) -> Vec<SnapEntry> {
        let mut entries = Vec::with_capacity(self.trail.len() - from);
        for u in &self.trail[from..] {
            entries.push(match *u {
                Undo::Assign(m) => SnapEntry::Assign(m, self.massign[m as usize].unwrap()),
                Undo::SetAssignment(m, _) => SnapEntry::SetAssignment(m, self.massign[m as usize].unwrap()),
                Undo::LAssign(m, _) | Undo::LReassign(m, _) => SnapEntry::LAssign(m, self.lassign[m as usize]),
                Undo::Delayed(m, _) => SnapEntry::Delayed(m, self.dassign[&m].clone()),
                Undo::UserName(m, _) => SnapEntry::UserName(m, self.mvars[m as usize].user_name),
                Undo::Kind(m, _) => SnapEntry::Kind(m, self.mvars[m as usize].kind),
                Undo::Reassign(m, _) => SnapEntry::Reassign(m, self.massign[m as usize].unwrap()),
                Undo::Redeclare(m, _) => SnapEntry::Redeclare(m, Box::new(self.mvars[m as usize].clone())),
                Undo::LRedeclare(m, _) => SnapEntry::LRedeclare(m, self.lmvars[m as usize].depth),
                Undo::Zeta(id, x) => SnapEntry::Zeta(id, x),
            });
        }
        entries
    }
    /// The state of the declaration before any assignment, which every later state extends.
    pub fn origin(&self) -> Saved {
        Saved { trail: 0, user_names: Default::default(), postponed: Vec::new(), undo: 0, mvars: 0, lmvars: 0, exponents: None }
    }
    /// Take `snap`, just returned by `snapshot(base)`, as the state's last level: the state is `base` extended by
    /// it, so that the next `snapshot` is a delta on it and a `goto` to it or past it replays nothing it holds.
    pub fn adopt_snapshot(&mut self, base: &Saved, snap: &Snap) {
        if self.snap_path.0 == base.trail && self.snap_path.1.last().is_some_and(|(l, _)| Rc::ptr_eq(&l.entries, &snap.entries)) { return; }
        let d = snap.depth as usize;
        let on_path = match &snap.parent {
            None => true,
            Some(p) => self.snap_path.0 == base.trail && self.snap_path.1.len() == d && Rc::ptr_eq(&self.snap_path.1[d - 1].0.entries, &p.entries),
        };
        if !on_path {
            self.snap_path.1.clear();
            return;
        }
        if snap.parent.is_none() { self.snap_path = (base.trail, Vec::new()); }
        self.snap_path.1.push((Rc::new(snap.clone()), self.trail.len()));
    }
    /// The registers of a task that starts now: the settings of the running one, whose caches it shares, outside the
    /// native scopes running (zeta tracking, a custom unfolding predicate on the running caller's objects).
    pub fn new_task_registers(&self) -> TaskRegisters {
        TaskRegisters {
            lctx: self.lctx,
            depth: self.depth,
            native_mctx_scopes: Vec::new(),
            allow_level_assign: self.allow_level_assign,
            transparency: self.transparency,
            eta_struct: self.eta_struct,
            smart_unfolding: self.smart_unfolding,
            zeta_delta: self.zeta_delta,
            zeta_delta_set: self.zeta_delta_set.clone(),
            zeta_stash: [None, None],
            zeta_tracked: None,
            whnf_let_mvar: self.whnf_let_mvar,
            reduction_diagnostics: Default::default(),
            at_matcher: self.at_matcher,
            can_unfold_custom: None,
            lean_fresh: self.lean_fresh,
            mvars_to_abstract: Vec::new(),
            cfg: self.cfg,
            opts: self.opts,
            hb: Heartbeats { core_init: self.hb.core_init, synth_init: self.hb.synth_init, timeout: None, counted: self.st.ex.made_nodes(), charged: 0, work: 0, nodes: 0 },
            defeq_depth: self.defeq_depth,
            recursion_depth: self.recursion_depth,
            qdepth: self.qdepth,
            track: self.track,
            exporting: self.exporting,
            synth_pending_depth: self.synth.pending_depth,
            caches: None,
        }
    }
    /// Exchange the running task's registers with `r`.
    pub fn swap_task_registers(&mut self, r: &mut TaskRegisters) {
        use std::mem::swap;
        macro_rules! fields { ($($f:ident),* $(,)?) => { $(swap(&mut self.$f, &mut r.$f);)* } }
        fields!(lctx, depth, native_mctx_scopes, allow_level_assign, transparency, eta_struct, smart_unfolding, zeta_delta, zeta_delta_set,
            zeta_stash, zeta_tracked, whnf_let_mvar, reduction_diagnostics, at_matcher, can_unfold_custom, lean_fresh,
            mvars_to_abstract, cfg, opts, hb, defeq_depth, recursion_depth, qdepth, track, exporting);
        swap(&mut self.synth.pending_depth, &mut r.synth_pending_depth);
    }
    /// The settings under which the caches that depend on settings serve every task with the same ones: `None` when
    /// a native scope's caches are its own (zeta tracking, a custom unfolding predicate, a `zetaDeltaSet`).
    fn cache_settings(&self) -> Option<(bool, bool, bool)> {
        (self.zeta_tracked.is_none() && self.can_unfold_custom.is_none() && self.zeta_delta_set.is_empty())
            .then_some((self.eta_struct, self.zeta_delta, self.smart_unfolding))
    }
    /// After `swap_task_registers` installed the next task's registers and gave `out` the running one's: the
    /// installed caches stay when both run under the same settings and the next holds none of its own; otherwise
    /// `out` takes them, and the next task's own (or new ones) are installed.
    pub fn switch_task_caches(&mut self, out: &mut TaskRegisters) {
        let own = out.caches.take();
        if own.is_none() && self.cache_settings().is_some() && self.cache_settings() == out.cache_settings() { return; }
        let next = own.unwrap_or_else(|| TaskCaches { caches: Default::default(), transient: Default::default(),
            whnf_memo: empty_whnf_memo(), infer_memo: empty_infer_memo() });
        out.caches = Some(TaskCaches {
            caches: std::mem::replace(&mut self.caches, next.caches),
            transient: std::mem::replace(&mut self.dq.transient, next.transient),
            whnf_memo: std::mem::replace(&mut self.whnf_memo, next.whnf_memo),
            infer_memo: std::mem::replace(&mut self.infer_memo, next.infer_memo),
        });
    }
    /// The assignments made since `base`: a delta on the deepest level of the snapshot path the state still
    /// extends.
    pub fn snapshot(&self, base: &Saved) -> Snap {
        if self.snap_path.0 == base.trail
            && let Some((parent, end)) = self.snap_path.1.last()
        {
            // Nothing since the level: the level itself.
            if self.trail.len() == *end && self.postponed.is_empty() && parent.postponed.is_empty()
                && self.user_names.ptr_eq(&parent.user_names)
            {
                return Snap { undone: self.undone_spans(base), ..(**parent).clone() };
            }
            return Snap {
                user_names: self.user_names.clone(),
                entries: Rc::new(self.snap_entries(*end)),
                depth: parent.depth + 1,
                parent: Some(parent.clone()),
                postponed: self.postponed.clone(),
                undone: self.undone_spans(base),
            };
        }
        Snap {
            user_names: self.user_names.clone(),
            entries: Rc::new(self.snap_entries(base.trail)),
            depth: 0,
            parent: None,
            postponed: self.postponed.clone(),
            undone: self.undone_spans(base),
        }
    }
    /// Which metavariables and universe metavariables made since `base` are undone now.
    fn undone_spans(&self, base: &Saved) -> (UndoneSpan, UndoneSpan) {
        (self.undone.0.span(base.mvars, self.mvars.len() as u32), self.undone.1.span(base.lmvars, self.lmvars.len() as u32))
    }
    /// Return to the state `base` extended by `snap`.
    pub fn goto(&mut self, base: &Saved, snap: &Snap) {
        // The levels the state already holds since the last `goto` (a level determines its ancestors) need no
        // replay; collect the others, deepest first.
        let path_valid = self.snap_path.0 == base.trail;
        let top = Rc::new(snap.clone());
        let mut chain: smallvec::SmallVec<[Rc<Snap>; 16]> = smallvec::SmallVec::new();
        let mut k = 0;
        let mut cur = Some(top);
        while let Some(s) = cur {
            let d = s.depth as usize;
            if path_valid && d < self.snap_path.1.len() && Rc::ptr_eq(&self.snap_path.1[d].0.entries, &s.entries) {
                k = d + 1;
                break;
            }
            cur = s.parent.clone();
            chain.push(s);
        }
        let trail = if k == 0 { base.trail } else { self.snap_path.1[k - 1].1 };
        self.go_to_trail(Saved { trail, user_names: base.user_names.clone(), postponed: base.postponed.clone(), undo: base.undo, mvars: base.mvars, lmvars: base.lmvars, exponents: None });
        if k == 0 {
            self.snap_path = (base.trail, Vec::new());
        } else {
            self.snap_path.1.truncate(k);
        }
        for level in chain.into_iter().rev() {
            for e in level.entries.iter() {
                self.replay(e);
            }
            self.snap_path.1.push((level, self.trail.len()));
        }
        self.postponed = snap.postponed.clone();
        self.user_names = snap.user_names.clone();
        self.undone.0.set_span(&snap.undone.0);
        self.undone.1.set_span(&snap.undone.1);
    }
    fn replay(&mut self, e: &SnapEntry) {
        match e {
            SnapEntry::Assign(m, v) => {
                if self.massign[*m as usize].is_none() {
                    self.assign(*m, *v)
                }
            }
            SnapEntry::SetAssignment(m, v) => self.set_assignment(*m, *v),
            SnapEntry::LAssign(m, l) => self.set_level_assignment(*m, *l),
            SnapEntry::Delayed(m, d) => self.assign_delayed(*m, d.fvars.clone(), d.pending),
            SnapEntry::UserName(m, name) => self.set_mvar_user_name(*m, *name),
            SnapEntry::Kind(m, k) => self.set_kind(*m, *k),
            SnapEntry::Reassign(m, v) => self.reassign_pub(*m, *v),
            SnapEntry::Redeclare(m, d) => self.redeclare_mvar(*m, d.ty, d.lctx, d.kind, d.depth, d.user_name),
            SnapEntry::LRedeclare(m, depth) => self.redeclare_lmvar(*m, *depth),
            SnapEntry::Zeta(id, x) => {
                if self.zeta_tracked.as_ref().is_some_and(|t| t.id == *id) {
                    self.note_zeta(*x);
                }
            }
        }
    }
    /// Drop what the reduction, defeq and instance caches hold when the reducibility statuses changed since they
    /// were filled: by an attribute, a restored environment or a Lean caller's entries. Lean keeps no `whnf` result
    /// below default transparency and starts its defeq caches per call; ours outlive both, so each lookup checks.
    #[inline]
    pub(crate) fn sync_reducibility(&mut self) {
        let v = self.info.red.version();
        if v != self.caches_red {
            self.caches_red = v;
            self.caches.whnf.clear();
            self.caches.unfold.clear();
            self.caches.matcher.clear();
            self.caches.clear_defeq_per_call();
            self.caches.defeq_closed.clear();
            self.caches.binding.clear();
            self.caches.infer.clear();
            self.whnf_memo.clear();
            self.infer_memo.clear();
            self.dq.transient.clear();
            self.xcache.clear_answers();
            self.xcands.clear();
            self.synth.clear_scope_caches();
        }
    }
    /// Lean's `postponeIsLevelDefEq`.
    pub fn add_postponed(&mut self, lhs: Level, rhs: Level) {
        self.trace_leaf(trace::Class::LevelDefEqStuck, |_| crate::md![msg_data::MsgData::Level(lhs), " =?= ", msg_data::MsgData::Level(rhs)]);
        self.postponed.push(Postponed::native(lhs, rhs, self.reference.clone(), self.defeq_context));
    }
    pub fn take_postponed(&mut self) -> Vec<Postponed> {
        std::mem::take(&mut self.postponed)
    }

    // Universe levels.

    pub fn instantiate_level(&mut self, l: Level) -> Level {
        if !self.st.lv.has_mvar(l) {
            return l;
        }
        match self.st.lv.get(l) {
            LNode::MVar(m) => match self.lassign[m as usize] {
                Some(v) => {
                    let v2 = self.instantiate_level(v);
                    if v2 != v {
                        self.lassign[m as usize] = Some(v2);
                        self.push_trail(Undo::LReassign(m, v), false);
                        self.mark_l(m);
                    }
                    v2
                }
                None => l,
            },
            // The C++ `update*` of `instantiateMVars`: an unchanged level is kept as it is, a changed one rebuilt with
            // `mk_max`/`mk_imax`.
            LNode::Succ(a) => {
                let a2 = self.instantiate_level(a);
                if a2 == a { l } else { self.st.lv.succ(a2) }
            }
            LNode::Max(a, b) => {
                let a2 = self.instantiate_level(a);
                let b2 = self.instantiate_level(b);
                if a2 == a && b2 == b { l } else { self.st.lv.max_core(a2, b2) }
            }
            LNode::IMax(a, b) => {
                let a2 = self.instantiate_level(a);
                let b2 = self.instantiate_level(b);
                if a2 == a && b2 == b { l } else { self.st.lv.imax_core(a2, b2) }
            }
            _ => l,
        }
    }
    /// `Level.normLt u v` on the levels as they are, assigned metavariables included.
    pub fn level_norm_lt(&self, u: Level, v: Level) -> bool {
        let lmvars = &self.lmvars;
        let names = &self.st.names;
        self.st.lv.norm_lt(names, &|a, b| lmvar_lt(names, lmvars, a, b), u, v)
    }
    pub fn normalize_level(&mut self, l: Level) -> Level {
        let l = self.instantiate_level(l);
        let lmvars = &self.lmvars;
        let names = &self.st.names;
        self.st.lv.normalize(names, &|a, b| lmvar_lt(names, lmvars, a, b), l)
    }

    pub fn fresh_name(&mut self, base: &str) -> Name {
        self.fresh += 1;
        let n = self.st.names.of(base);
        self.st.names.num(n, self.fresh)
    }

    pub fn with_transparency<T>(&mut self, t: Transparency, f: impl FnOnce(&mut Self) -> T) -> T {
        let old = self.transparency;
        self.transparency = t;
        let r = f(self);
        self.transparency = old;
        r
    }
    fn take_whnf_memo(&mut self) -> WhnfMemo {
        if let Some(mut memo) = self.free_whnf_memos.pop() {
            memo.clear();
            memo
        } else {
            empty_whnf_memo()
        }
    }

    fn return_whnf_memo(&mut self, memo: WhnfMemo) {
        if self.free_whnf_memos.len() < 4 {
            self.free_whnf_memos.push(memo);
        }
    }

    fn take_infer_memo(&mut self) -> InferMemo {
        if let Some(mut memo) = self.free_infer_memos.pop() {
            memo.clear();
            memo
        } else {
            empty_infer_memo()
        }
    }

    fn return_infer_memo(&mut self, memo: InferMemo) {
        if self.free_infer_memos.len() < 4 {
            self.free_infer_memos.push(memo);
        }
    }

    /// Run `f` with structure eta on or off. Lean keys its `whnf` and `isDefEq` caches by the configuration, so
    /// under a setting other than the current one `f` runs on fresh caches and the current ones come back after.
    /// `with_eta_struct`'s change, made until `exit_eta_struct`: `eta_struct` set to `on` (another setting than the
    /// current one), on caches of its own.
    pub fn enter_eta_struct(&mut self, on: bool) -> EtaSaved {
        assert_ne!(self.eta_struct, on, "an eta_struct change");
        let caches = std::mem::take(&mut self.caches);
        let fresh = self.take_whnf_memo();
        let memo = std::mem::replace(&mut self.whnf_memo, fresh);
        self.eta_struct = on;
        EtaSaved { caches, memo }
    }
    pub fn exit_eta_struct(&mut self, saved: EtaSaved) {
        self.eta_struct = !self.eta_struct;
        self.caches = saved.caches;
        let old = std::mem::replace(&mut self.whnf_memo, saved.memo);
        self.return_whnf_memo(old);
    }
    pub fn with_eta_struct<T>(&mut self, on: bool, f: impl FnOnce(&mut Self) -> T) -> T {
        if self.eta_struct == on {
            return f(self);
        }
        let caches = std::mem::take(&mut self.caches);
        let fresh = self.take_whnf_memo();
        let memo = std::mem::replace(&mut self.whnf_memo, fresh);
        self.eta_struct = on;
        let r = f(self);
        self.eta_struct = !on;
        self.caches = caches;
        let old = std::mem::replace(&mut self.whnf_memo, memo);
        self.return_whnf_memo(old);
        r
    }
    /// Unfold definitions as `p` says (Lean's `withCanUnfoldPred`) until `exit_can_unfold`, on fresh caches: the
    /// caches hold results of the transparency's predicate.
    pub fn enter_can_unfold(&mut self, p: CanUnfold) -> CanUnfoldSaved {
        let ticks = self.caches.ticks;
        let caches = std::mem::take(&mut self.caches);
        self.caches.ticks = ticks;
        let fresh_w = self.take_whnf_memo();
        let fresh_i = self.take_infer_memo();
        let memo = std::mem::replace(&mut self.whnf_memo, fresh_w);
        let infer_memo = std::mem::replace(&mut self.infer_memo, fresh_i);
        CanUnfoldSaved { p: self.can_unfold_custom.replace(p), caches, memo, infer_memo }
    }
    /// Unfold definitions by the transparency alone until `exit_can_unfold` restores the custom predicate, if any, on
    /// fresh caches (Lean's fresh `Meta.Context` of a `realizeValue`).
    pub fn suspend_can_unfold(&mut self) -> Option<CanUnfoldSaved> {
        self.can_unfold_custom.as_ref()?;
        let ticks = self.caches.ticks;
        let caches = std::mem::take(&mut self.caches);
        self.caches.ticks = ticks;
        let fresh_w = self.take_whnf_memo();
        let fresh_i = self.take_infer_memo();
        let memo = std::mem::replace(&mut self.whnf_memo, fresh_w);
        let infer_memo = std::mem::replace(&mut self.infer_memo, fresh_i);
        Some(CanUnfoldSaved { p: self.can_unfold_custom.take(), caches, memo, infer_memo })
    }
    pub fn exit_can_unfold(&mut self, saved: CanUnfoldSaved) {
        let ticks = self.caches.ticks;
        self.caches = saved.caches;
        self.caches.ticks = ticks;
        let old_w = std::mem::replace(&mut self.whnf_memo, saved.memo);
        let old_i = std::mem::replace(&mut self.infer_memo, saved.infer_memo);
        self.return_whnf_memo(old_w);
        self.return_infer_memo(old_i);
        self.can_unfold_custom = saved.p;
    }
    /// Run `f` with Lean's `smartUnfolding` as `on`, on fresh caches under a setting other than the current one (as
    /// `with_eta_struct`).
    pub fn with_smart_unfolding<T>(&mut self, on: bool, f: impl FnOnce(&mut Self) -> T) -> T {
        let saved = self.enter_smart_unfolding(on);
        let result = f(self);
        self.exit_smart_unfolding(saved);
        result
    }

    pub fn enter_smart_unfolding(&mut self, enabled: bool) -> Option<Box<SmartUnfoldingSaved>> {
        (self.smart_unfolding != enabled).then(|| {
            let caches = std::mem::take(&mut self.caches);
            self.caches.ticks = caches.ticks;
            let fresh = self.take_whnf_memo();
            Box::new(SmartUnfoldingSaved {
                enabled: std::mem::replace(&mut self.smart_unfolding, enabled),
                caches,
                memo: std::mem::replace(&mut self.whnf_memo, fresh),
            })
        })
    }

    pub fn exit_smart_unfolding(&mut self, saved: Option<Box<SmartUnfoldingSaved>>) {
        if let Some(saved) = saved {
            self.smart_unfolding = saved.enabled;
            let ticks = self.caches.ticks;
            self.caches = saved.caches;
            self.caches.ticks = ticks;
            let old = std::mem::replace(&mut self.whnf_memo, saved.memo);
            self.return_whnf_memo(old);
        }
    }
    /// Run `f` with Lean's `zetaDelta` as `on` and `zetaDeltaSet` as `set`.
    pub fn with_zeta_delta<T>(&mut self, on: bool, set: FxHashSet<u32>, f: impl FnOnce(&mut Self) -> T) -> T {
        if self.zeta_delta == on && self.zeta_delta_set == set {
            return f(self);
        }
        let saved = self.enter_zeta_delta(on, set);
        let r = f(self);
        self.exit_zeta_delta(saved);
        r
    }
    /// Switch to Lean's `zetaDelta` as `on` and `zetaDeltaSet` as `set` until `exit_zeta_delta`. Lean keys its caches
    /// by the configuration and starts fresh ones for a nonempty `zetaDeltaSet`: the caches of each setting with an
    /// empty set are kept across switches (under structure eta), those of a nonempty set dropped on exit.
    pub fn enter_zeta_delta(&mut self, on: bool, set: FxHashSet<u32>) -> ZetaSaved {
        let keep = self.eta_struct;
        let target = if keep && set.is_empty() {
            match self.zeta_stash[on as usize].take() {
                Some(stashed) => stashed,
                None => (Box::default(), self.take_whnf_memo()),
            }
        } else {
            (Box::default(), self.take_whnf_memo())
        };
        let ticks = self.caches.ticks;
        let cur = (std::mem::replace(&mut self.caches, target.0), std::mem::replace(&mut self.whnf_memo, target.1));
        self.caches.ticks = ticks;
        let on = std::mem::replace(&mut self.zeta_delta, on);
        let set = std::mem::replace(&mut self.zeta_delta_set, set);
        // Lean's `withZetaDeltaSet` runs a nonempty set on fresh caches (`withFreshCache`), the transient one included;
        // the `synthInstance` answers of a set are keyed by it instead (`synth_cache_flags`).
        let transient = (!self.zeta_delta_set.is_empty()).then(|| std::mem::take(&mut self.dq.transient));
        ZetaSaved { on, set, keep, held: cur, transient }
    }
    pub fn exit_zeta_delta(&mut self, saved: ZetaSaved) {
        let back = saved.held;
        let ticks = self.caches.ticks;
        let mine = (std::mem::replace(&mut self.caches, back.0), std::mem::replace(&mut self.whnf_memo, back.1));
        self.caches.ticks = ticks;
        if saved.keep && self.zeta_delta_set.is_empty() {
            if let Some((_, displaced)) = self.zeta_stash[self.zeta_delta as usize].replace(mine) {
                self.return_whnf_memo(displaced);
            }
        } else {
            self.return_whnf_memo(mine.1);
        }
        if let Some(t) = saved.transient {
            self.dq.transient = t;
        }
        self.zeta_delta = saved.on;
        self.zeta_delta_set = saved.set;
    }
    /// Lean's `withTrackingZetaDelta`: `f`'s result and the let variables `whnf` unfolded in it, on fresh caches so
    /// that no cached result hides an unfolding.
    pub fn with_zeta_delta_tracking<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> (T, FxHashSet<u32>) {
        let saved = self.enter_zeta_tracking();
        let r = f(self);
        (r, self.exit_zeta_tracking(saved))
    }
    /// Fresh reduction caches (whnf, inference, defeq), returning the ones in force.
    fn reset_reduction_caches(&mut self) -> (Box<inst::Caches>, WhnfMemo, InferMemo) {
        let ticks = self.caches.ticks;
        let caches = std::mem::take(&mut self.caches);
        self.caches.ticks = ticks;
        let fresh_w = self.take_whnf_memo();
        let fresh_i = self.take_infer_memo();
        let memo = std::mem::replace(&mut self.whnf_memo, fresh_w);
        let infer_memo = std::mem::replace(&mut self.infer_memo, fresh_i);
        (caches, memo, infer_memo)
    }

    /// Run Meta operations with the exported constants and their exposed bodies.
    pub fn with_exported_lookup<T>(&mut self, run: impl FnOnce(&mut Self) -> T) -> T {
        let saved = self.enter_view(true);
        let result = run(self);
        self.leave_view(saved);
        result
    }

    /// Look constants up in the module's exported view (`exported`, Lean's `isExporting` environment of a `module`
    /// file) or in the declaration's until `leave_view`, with `exporting` set to match.
    pub fn enter_view(&mut self, exported: bool) -> Option<ViewSaved> {
        let view = if exported { View::Exported } else { View::Declaration };
        let in_view = self.view == view || exported && !self.is_export_module();
        if in_view && self.exporting == exported {
            return None;
        }
        let saved = ViewSaved { view: self.view, exporting: self.exporting, public_scope: self.in_public_scope };
        if !in_view {
            self.switch_view(view);
            self.in_public_scope = false;
        }
        self.exporting = exported;
        Some(saved)
    }

    /// Elaborate natively in a `module` file's public scope until `leave_view`: while `exporting`, a definition whose
    /// body is not exposed is seen as its axiom; leaving the exporting context (`withoutExporting`) puts the
    /// declaration's view back in force until `exporting` is set again (`set_exporting`).
    pub fn enter_public_view(&mut self) -> Option<ViewSaved> {
        if self.in_public_scope || !self.is_export_module() {
            return None;
        }
        let saved = ViewSaved { view: self.view, exporting: self.exporting, public_scope: self.in_public_scope };
        self.in_public_scope = true;
        self.switch_view(if self.exporting { View::Public } else { View::Declaration });
        Some(saved)
    }

    /// Go back to the view `enter_view` or `enter_public_view` left.
    pub fn leave_view(&mut self, saved: Option<ViewSaved>) {
        let Some(saved) = saved else { return };
        self.switch_view(saved.view);
        self.exporting = saved.exporting;
        self.in_public_scope = saved.public_scope;
    }

    /// Lean's `setExporting`. In a public scope the view follows: the public view while exporting, the
    /// declaration's otherwise.
    pub fn set_exporting(&mut self, exporting: bool) {
        self.exporting = exporting;
        if self.in_public_scope {
            self.switch_view(if exporting { View::Public } else { View::Declaration });
        }
    }

    /// Put `view` in force. Each view has its own reduction state, kept while another is in force and taken up
    /// again while what it depends on stays (`ViewStamp`); the replay log stays with the declaration's view. The
    /// declaration's view and the public one share the instance synthesis state: synthesis unfolds at `instances`
    /// transparency, where a definition whose body is not exposed does not unfold in either.
    fn switch_view(&mut self, view: View) {
        if self.view == view {
            return;
        }
        let shared = matches!((self.view, view), (View::Declaration, View::Public) | (View::Public, View::Declaration));
        let stamp = self.view_stamp();
        let state = match self.stashed_views[view as usize].take() {
            Some((at, state)) if at == stamp => state,
            Some((_, mut state)) => {
                self.reset_view_state(&mut state, shared);
                state
            }
            None => Box::new(self.fresh_view_state(shared)),
        };
        let left = self.swap_view_state(state, !shared);
        self.stashed_views[self.view as usize] = Some((stamp, left));
        if self.view == View::Declaration {
            self.declaration_qlog = self.qlog.take();
        } else if view == View::Declaration {
            self.qlog = self.declaration_qlog.take();
        }
        self.view = view;
        self.exported_lookup = view == View::Exported;
    }

    fn view_stamp(&self) -> ViewStamp {
        let settings = [self.eta_struct, self.smart_unfolding, self.can_unfold_custom.is_none(), self.zeta_delta,
            self.zeta_delta_set.is_empty(), self.zeta_tracked.is_none()];
        (self.view_epoch, self.env.revision(), self.environment_generation, self.aux.revision(), self.info.red.version(),
            self.entries_version, settings)
    }

    /// A view's reduction state, before any reduction; with `shared`, its synthesis state is a placeholder, the shared
    /// one staying in force.
    fn fresh_view_state(&self, shared: bool) -> ViewState {
        let (xcache, xcands) = if shared {
            Default::default()
        } else {
            (self.xcache.environment(), self.xcands.environment(self.info.instances.len()))
        };
        ViewState {
            caches: Default::default(), whnf_memo: empty_whnf_memo(), infer_memo: empty_infer_memo(), dq: Default::default(),
            zeta_stash: [None, None], synth: Default::default(), xcache, xcands,
        }
    }

    /// Clear a stale `ViewState` in place, reusing its `whnf_memo` and `infer_memo` allocations.
    fn reset_view_state(&self, state: &mut ViewState, shared: bool) {
        state.caches = Default::default();
        state.whnf_memo.clear();
        state.infer_memo.clear();
        state.dq = Default::default();
        state.zeta_stash = [None, None];
        state.synth = Default::default();
        if shared {
            state.xcache = Default::default();
            state.xcands = Default::default();
        } else {
            state.xcache = self.xcache.environment();
            state.xcands = self.xcands.environment(self.info.instances.len());
        }
    }

    /// Put `state` in force, the caches' tick count and the synthesis depth going on: the state it replaced.
    /// Put `state` in force, its synthesis state with `instances`: the state it replaced.
    fn swap_view_state(&mut self, mut state: Box<ViewState>, instances: bool) -> Box<ViewState> {
        std::mem::swap(&mut state.caches, &mut self.caches);
        std::mem::swap(&mut state.whnf_memo, &mut self.whnf_memo);
        std::mem::swap(&mut state.infer_memo, &mut self.infer_memo);
        std::mem::swap(&mut state.dq, &mut self.dq);
        std::mem::swap(&mut state.zeta_stash, &mut self.zeta_stash);
        self.caches.ticks = state.caches.ticks;
        if instances {
            std::mem::swap(&mut state.synth, &mut self.synth);
            std::mem::swap(&mut state.xcache, &mut self.xcache);
            std::mem::swap(&mut state.xcands, &mut self.xcands);
            self.synth.pending_depth = state.synth.pending_depth;
        }
        state
    }
    /// Record that `whnf` unfolded the let variable `x`, when tracked (`trackZetaDelta`), undone by `restore`.
    pub(crate) fn note_zeta(&mut self, x: u32) {
        if let Some(t) = &mut self.zeta_tracked
            && t.fvars.insert(x)
        {
            let id = t.id;
            self.push_trail(Undo::Zeta(id, x), false);
        }
    }
    /// Whether the running zeta-delta tracking has seen `whnf` unfold the let variable `x`.
    pub fn zeta_tracked_contains(&self, x: u32) -> bool {
        self.zeta_tracked.as_ref().is_some_and(|t| t.fvars.contains(&x))
    }
    /// Track the let variables `whnf` unfolds until `exit_zeta_tracking`, on fresh caches.
    pub fn enter_zeta_tracking(&mut self) -> ZetaTrackSaved {
        let (caches, memo, infer_memo) = self.reset_reduction_caches();
        self.next_zeta_tracking_id += 1;
        let outer = self.zeta_tracked.replace(ZetaTracking { id: self.next_zeta_tracking_id, fvars: FxHashSet::default() });
        let transient = std::mem::take(&mut self.dq.transient);
        let synth = std::mem::take(&mut self.synth.cache);
        ZetaTrackSaved { outer, caches, transient, memo, infer_memo, synth }
    }
    /// The let variables `whnf` unfolded since `enter_zeta_tracking`. An enclosing tracking's set is as it was
    /// (`withResetZetaDeltaFVarIds`).
    pub fn exit_zeta_tracking(&mut self, saved: ZetaTrackSaved) -> FxHashSet<u32> {
        let tracking = std::mem::replace(&mut self.zeta_tracked, saved.outer);
        let ticks = self.caches.ticks;
        self.caches = saved.caches;
        self.caches.ticks = ticks;
        let old_w = std::mem::replace(&mut self.whnf_memo, saved.memo);
        let old_i = std::mem::replace(&mut self.infer_memo, saved.infer_memo);
        self.return_whnf_memo(old_w);
        self.return_infer_memo(old_i);
        self.dq.transient = saved.transient;
        self.synth.cache = saved.synth;
        tracking.map(|t| t.fvars).unwrap_or_default()
    }
    /// Run `f` with the current local context restored afterwards.
    pub fn scoped<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let old = self.lctx;
        let r = f(self);
        self.lctx = old;
        r
    }
    /// Start a fresh metavariable scope with read-only outer variables and no postponed levels.
    pub fn enter_depth_scope(&mut self) -> DepthScope {
        let saved = Saved { trail: self.trail.len(), user_names: self.user_names.clone(), postponed: self.take_postponed(), undo: self.undo_epoch,
            mvars: self.mvars.len() as u32, lmvars: self.lmvars.len() as u32, exponents: None };
        let allow_level_assign = std::mem::replace(&mut self.allow_level_assign, false);
        self.next_native_mctx_scope += 1;
        let id = self.next_native_mctx_scope;
        self.native_mctx_scopes.push(id);
        self.depth += 1;
        DepthScope { saved, allow_level_assign, id }
    }

    /// Leave the scope: its assignments are undone, its metavariables stay made (`withNewMCtxDepth`), and the let
    /// variables `whnf` unfolded in it stay noted: `withNewMCtxDepth` restores the metavariable context alone, not
    /// `zetaDeltaFVarIds`.
    pub fn exit_depth_scope(&mut self, scope: DepthScope) {
        assert_eq!(self.native_mctx_scopes.pop(), Some(scope.id));
        self.depth -= 1;
        self.allow_level_assign = scope.allow_level_assign;
        let used = self.zeta_notes_since(scope.saved.trail);
        self.go_to_trail(scope.saved);
        for x in used {
            self.note_zeta(x);
        }
    }

    pub fn new_depth<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let scope = self.enter_depth_scope();
        let r = f(self);
        self.exit_depth_scope(scope);
        r
    }
    /// Run `f`; restore the metavariable state if it fails or returns false.
    pub fn commit_when(&mut self, f: impl FnOnce(&mut Self) -> R<bool>) -> R<bool> {
        let s = self.save();
        match f(self) {
            Ok(true) => Ok(true),
            Ok(false) => {
                self.restore(s);
                Ok(false)
            }
            Err(e) => {
                self.restore_after(s, &e);
                Err(e)
            }
        }
    }
    pub fn try_or_restore<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let s = self.save();
        let r = f(self);
        if let Err(e) = &r {
            self.restore_after(s, e);
        }
        r
    }

    pub fn n(&mut self, s: &str) -> Name {
        self.st.names.of(s)
    }
}

/// The names Lean gives the auxiliary declarations of a definition `f`: `f.match_1`, `f.proof_1`,
/// equation lemmas `f.eq_1` and `f.eq_def`, functional induction and cases principles.
fn is_aux_component(s: &str) -> bool {
    let numbered = |p: &str| s.strip_prefix(p).is_some_and(|d| !d.is_empty() && d.bytes().all(|b| b.is_ascii_digit()));
    numbered("match_")
        || numbered("proof_")
        || numbered("eq_")
        || matches!(
            s,
            "eq_def" | "eq_unfold" | "induct" | "induct_unfolding" | "mutual_induct" | "mutual_induct_unfolding" | "fun_cases" | "fun_cases_unfolding" | "congr_simp"
        )
}

#[cfg(test)]
mod find_tests {
    use super::*;
    use crate::env::{Const, Kind};

    #[test]
    fn repeated_constant_reads_record_prefixes_in_each_declaration() {
        let mut st = Store::empty();
        let prefix = st.names.of("A");
        let name = st.names.of("A.x");
        let c = Const { name, lparams: Vec::new(), ty: st.prop(), kind: Kind::Axiom, unsafe_: false };
        let mut m = Meta::new(st, Env::new(vec![c]), Info::default());
        let first = m.found.clone();
        for _ in 0..2 { assert!(m.find(name).is_some()); }
        m.reset();
        assert!(!m.found.borrow().contains(name));
        assert!(m.find(name).is_some());
        for set in [&first, &m.found] {
            assert!(set.borrow().contains(name));
            assert!(set.borrow().contains(prefix));
        }
    }

    #[test]
    fn find_revision_moves_with_what_find_reads() {
        let mut st = Store::empty();
        let name = st.names.of("A.x");
        let aux = st.names.of("A.y");
        let c = Const { name, lparams: Vec::new(), ty: st.prop(), kind: Kind::Axiom, unsafe_: false };
        let mut m = Meta::new(st, Env::new(vec![c.clone()]), Info::default());
        // Without the modules no constant is an imported module's.
        assert!(!m.finds_imported(name));
        let revision = |m: &Meta| m.find_revision().1;
        let r0 = revision(&m);
        assert!(r0 == revision(&m));
        m.set_hidden_names(&[name]);
        let r1 = revision(&m);
        assert!(r1 != r0);
        m.aux.push(Const { name: aux, ..c }, crate::modules::Exported::AsIs);
        let r2 = revision(&m);
        assert!(r2 != r1);
        m.view = View::Exported;
        assert!(revision(&m) != r2);
        m.view = View::Declaration;
        assert!(revision(&m) == r2);
        let found = m.find_revision().0.clone();
        m.reset();
        assert!(!Rc::ptr_eq(&found, m.find_revision().0));
    }
}

#[cfg(test)]
mod depth_scope_tests {
    use super::*;

    #[test]
    fn zeta_rollback_respects_tracking_scopes() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Info::default());
        let outer = m.enter_zeta_tracking();
        m.note_zeta(1);
        let saved = m.save();
        let inner = m.enter_zeta_tracking();
        m.note_zeta(1);
        m.note_zeta(2);
        let inner_used = m.exit_zeta_tracking(inner);
        assert_eq!(inner_used, [1, 2].into_iter().collect());
        m.note_zeta(3);
        m.restore(saved);
        let outer_used = m.exit_zeta_tracking(outer);
        assert_eq!(outer_used, [1].into_iter().collect());
    }

    /// A depth scope's exit undoes its assignments but keeps what it noted unfolded (`withNewMCtxDepth`), while a
    /// checkpoint's restore undoes both.
    #[test]
    fn depth_scopes_keep_zeta_notes() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Info::default());
        let tracking = m.enter_zeta_tracking();
        let scope = m.enter_depth_scope();
        m.note_zeta(1);
        m.exit_depth_scope(scope);
        assert!(m.zeta_tracked_contains(1));
        let saved = m.save();
        let scope = m.enter_depth_scope();
        m.note_zeta(2);
        m.exit_depth_scope(scope);
        m.restore(saved);
        assert!(!m.zeta_tracked_contains(2));
        assert_eq!(m.exit_zeta_tracking(tracking), [1].into_iter().collect());
    }

    #[test]
    fn declaration_resets_drop_native_depth_scopes() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Info::default());
        let _scope = m.enter_depth_scope();
        assert_eq!(m.native_mctx_scopes.len(), 1);
        m.reset_settings();
        assert_eq!(m.depth, 0);
        assert!(m.native_mctx_scopes.is_empty());

        let _scope = m.enter_depth_scope();
        m.reset();
        assert_eq!(m.depth, 0);
        assert!(m.native_mctx_scopes.is_empty());
    }
}
