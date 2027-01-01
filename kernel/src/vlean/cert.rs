//! Whole-theorem admission of canonical vlean certificates (`vlean/kernel.md` §§2–3).
//!
//! Recognized only at the root of a safe `Declaration::Theorem` when `vlean_enabled` is true
//! and canonical unrelocated `VLean.sound` is installed in the predecessor environment.
//! Runs read-only over `&Environment` and `&Terms` strictly within the captured immutable
//! predecessor plan, with zero mutations to `Terms` or `Store`.

use super::encoding::HashError;
use super::hasher::{ImplicitPins, NamePart, StatementHash, StatementHasher};
use super::pins;
use super::verifier::{self, RefusalDiagnostic, RefusalReason, VerifyVerdict};
use crate::check::Result;
use crate::env::{Decl, Environment, Identity, Kind, NameKey};
use crate::error::Error;
use crate::limits::{Budget, Limits};
use crate::parse::Input;
use crate::scope_backend::NodeView;
use crate::term::{Expr, Level, Name, Terms, Univ};
use num_bigint::BigUint;
use rustc_hash::{FxHashMap, FxHashSet};

/// Captured immutable predecessor plan for one certified theorem job.
pub(crate) struct CertifiedJob {
    /// Every declaration handle present in the predecessor that this job may read.
    pub(crate) predecessor_decls: FxHashSet<Name>,
    pub(crate) original_names: FxHashMap<Name, Name>,
    pub(crate) block_recursors: FxHashMap<Name, Vec<Name>>,
    pub(crate) implicit_pins: ImplicitPins,
    pub(crate) vlean_sound: Name,
    pub(crate) vlean_accepted: Option<Name>,
}

/// Whether `n` has exact canonical structural name `VLean.sound` (unrelocated).
pub(crate) fn is_canonical_vlean_sound(env: &Environment, n: Name) -> bool {
    is_canonical_two_part(env, n, "VLean", "sound")
}

/// Whether `n` has exact canonical structural name `VLean.Accepted` (unrelocated).
pub(crate) fn is_canonical_vlean_accepted(env: &Environment, n: Name) -> bool {
    is_canonical_two_part(env, n, "VLean", "Accepted")
}

/// Whether `n` has exact canonical structural 1-part name `first` (unrelocated).
pub(crate) fn is_canonical_one_part(env: &Environment, n: Name, first: &str) -> bool {
    if (n as usize) >= env.name_keys().len() {
        return false;
    }
    matches!(env.name_key(n), NameKey::Str(0, s) if s.as_ref() == first)
}

/// Whether `n` has exact canonical structural 2-part name `first.second` (unrelocated).
pub(crate) fn is_canonical_two_part(
    env: &Environment,
    n: Name,
    first: &str,
    second: &str,
) -> bool {
    if (n as usize) >= env.name_keys().len() {
        return false;
    }
    let NameKey::Str(pre, s2) = env.name_key(n) else {
        return false;
    };
    if s2.as_ref() != second || (*pre as usize) >= env.name_keys().len() {
        return false;
    }
    matches!(env.name_key(*pre), NameKey::Str(0, s1) if s1.as_ref() == first)
}

/// Authoritative raw structural scan of `env.decls()` for canonical `VLean.sound`
/// (even when hidden by a module view or absent from display/interner maps).
pub(crate) fn env_has_canonical_vlean_sound(env: &Environment) -> bool {
    let len = env.name_keys().len();
    let mut i = 0usize;
    while i < len {
        let n = i as Name;
        if is_canonical_vlean_sound(env, n) && env.decls().contains_key(&n) {
            return true;
        }
        i += 1;
    }
    false
}

/// Parse `"rec"` -> `Some(0)` or `"rec_k"` (`k >= 1`, no leading zero) -> `Some(k)`.
pub(crate) fn parse_recursor_slot(part: &str) -> Option<usize> {
    let bytes = part.as_bytes();
    if bytes.len() < 3 || bytes[0] != b'r' || bytes[1] != b'e' || bytes[2] != b'c' {
        return None;
    }
    if bytes.len() == 3 {
        return Some(0);
    }
    if bytes[3] != b'_' || bytes.len() == 4 || bytes[4] == b'0' {
        return None;
    }
    let mut val = 0usize;
    let mut bi = 4;
    while bi < bytes.len() {
        let b = bytes[bi];
        if !b.is_ascii_digit() {
            return None;
        }
        val = val.checked_mul(10)?.checked_add((b - b'0') as usize)?;
        bi += 1;
    }
    Some(val)
}

pub(super) fn recursor_key(env: &Environment, n: Name) -> Option<(Name, usize)> {
    match env.name_key(n) {
        NameKey::Str(family, part) => {
            let slot = parse_recursor_slot(part.as_ref())?;
            Some((*family, slot))
        }
        _ => None,
    }
}

/// Single raw scan over `env.name_keys()` / `env.decls()` indexing every installed recursor by
/// `(family, slot)` and locating canonical `VLean.Accepted` if installed.
pub(crate) fn scan_recursors_and_accepted(
    env: &Environment,
    budget: &mut Budget,
) -> Result<(Option<Name>, FxHashMap<(Name, usize), Name>)> {
    let mut vlean_accepted = None;
    let mut recursors: FxHashMap<(Name, usize), Name> = FxHashMap::default();
    let len = env.name_keys().len();
    let mut i = 0usize;
    while i < len {
        if (i & 255) == 0 {
            budget.check_cancel()?;
        }
        let n = i as Name;
        if vlean_accepted.is_none()
            && is_canonical_vlean_accepted(env, n)
            && env.decls().contains_key(&n)
        {
            vlean_accepted = Some(n);
        } else if let Some(key) = recursor_key(env, n)
            && let Some(decl) = env.decls().get(&n)
            && matches!(decl.kind, Kind::Recursor { .. })
        {
            recursors.insert(key, n);
        }
        i += 1;
    }
    Ok((vlean_accepted, recursors))
}

/// Checked per-candidate lookup of reached recursor slots and `VLean.Accepted` via `env.name_intern`,
/// verifying structural keys and declaration kinds and falling back to at most one raw scan when
/// coverage is missing (e.g. one-shot compact CLI mode without `name_intern`). Holds zero persistent state.
struct RecursorResolver {
    fallback_scan: Option<(Option<Name>, FxHashMap<(Name, usize), Name>)>,
}

fn decimal_digit_str(d: u8) -> &'static str {
    match d {
        0 => "0",
        1 => "1",
        2 => "2",
        3 => "3",
        4 => "4",
        5 => "5",
        6 => "6",
        7 => "7",
        8 => "8",
        _ => "9",
    }
}

fn push_usize_decimal(out: &mut String, mut n: usize) {
    if n == 0 {
        out.push_str("0");
        return;
    }
    let mut digits = [0u8; 20];
    let mut len = 0usize;
    while n > 0 {
        digits[len] = (n % 10) as u8;
        n /= 10;
        len += 1;
    }
    while len > 0 {
        len -= 1;
        out.push_str(decimal_digit_str(digits[len]));
    }
}

impl RecursorResolver {
    fn new() -> Self {
        Self { fallback_scan: None }
    }

    fn lookup_str_child(env: &Environment, pre: Name, part: &str) -> Option<Name> {
        let key = NameKey::Str(pre, std::sync::Arc::from(part));
        env.name_intern.get(&key).copied()
    }

    fn ensure_scan(&mut self, env: &Environment, budget: &mut Budget) -> Result<()> {
        if self.fallback_scan.is_none() {
            self.fallback_scan = Some(scan_recursors_and_accepted(env, budget)?);
        }
        Ok(())
    }

    fn resolve_accepted(&mut self, env: &Environment, budget: &mut Budget) -> Result<Option<Name>> {
        if let Some(vlean) = Self::lookup_str_child(env, 0, "VLean")
            && let Some(acc) = Self::lookup_str_child(env, vlean, "Accepted")
            && is_canonical_vlean_accepted(env, acc)
            && env.decls().contains_key(&acc)
        {
            return Ok(Some(acc));
        }
        self.ensure_scan(env, budget)?;
        match &self.fallback_scan {
            Some((acc, _)) => Ok(*acc),
            None => Ok(None),
        }
    }

    fn resolve_recursor(
        &mut self,
        env: &Environment,
        family: Name,
        slot: usize,
        budget: &mut Budget,
    ) -> Result<Option<Name>> {
        let cand = if slot == 0 {
            Self::lookup_str_child(env, family, "rec")
        } else {
            let mut label = String::from("rec_");
            push_usize_decimal(&mut label, slot);
            Self::lookup_str_child(env, family, &label)
        };
        if let Some(n) = cand
            && recursor_key(env, n) == Some((family, slot))
            && let Some(decl) = env.decls().get(&n)
            && matches!(decl.kind, Kind::Recursor { .. })
        {
            return Ok(Some(n));
        }
        self.ensure_scan(env, budget)?;
        match &self.fallback_scan {
            Some((_, map)) => Ok(map.get(&(family, slot)).copied()),
            None => Ok(None),
        }
    }
}

/// Resolve an implicit literal/quotient builtin via exact canonical visible identity (`Input::spelling`),
/// rejecting copies and hidden declarations and requiring exact agreement with captured `context`.
fn resolve_canonical_implicit_pin(
    input: &Input,
    context: &crate::synthetic::Context,
    spelling: &str,
) -> Option<Name> {
    let n = input.spelling(spelling)?;
    match crate::synthetic::resolve(&input.env, context, spelling) {
        Some(ctx_n) if ctx_n == n => Some(n),
        _ => None,
    }
}

/// Cheap O(1) root check for whether `value` has the canonical 4-argument `VLean.sound` certificate
/// shape (after 0..=3 `let`s) with canonical `VLean.sound` installed in the predecessor `env.decls()`.
/// Never walks an unbounded `App` spine and performs zero map lookups on ordinary theorems.
pub(crate) fn certificate_candidate_head(
    env: &Environment,
    terms: &Terms,
    value: Expr,
) -> Option<Name> {
    let mut cur = value;
    let mut lets = 0usize;
    while lets < 3 {
        match terms.view_node(cur) {
            NodeView::Let(_, _, body) => {
                cur = body;
                lets += 1;
            }
            _ => break,
        }
    }
    let NodeView::App(f3, arg4) = terms.view_node(cur) else {
        return None;
    };
    if !matches!(terms.view_node(arg4), NodeView::Const(_, true)) {
        return None;
    }
    let NodeView::App(f2, _) = terms.view_node(f3) else {
        return None;
    };
    let NodeView::App(f1, claim_lit) = terms.view_node(f2) else {
        return None;
    };
    if !matches!(terms.view_node(claim_lit), NodeView::Str) {
        return None;
    }
    let NodeView::App(head, name_lit) = terms.view_node(f1) else {
        return None;
    };
    if !matches!(terms.view_node(name_lit), NodeView::Str) {
        return None;
    }
    let NodeView::Const(c, true) = terms.view_node(head) else {
        return None;
    };
    if is_canonical_vlean_sound(env, c) && env.decls().contains_key(&c) {
        Some(c)
    } else {
        None
    }
}

/// Extract the up to 3 `let`-bound constant handles and the `True.intro` sentinel handle from a
/// root certificate candidate `value`, so their closures can be captured separately from `d.ty`.
fn extract_cert_value_roots(terms: &Terms, value: Expr, out: &mut Vec<Name>) {
    let mut cur = value;
    let mut lets = 0usize;
    while lets < 3 {
        match terms.view_node(cur) {
            NodeView::Let(_, val, body) => {
                if let NodeView::Const(ax, _) = terms.view_node(val) {
                    out.push(ax);
                }
                cur = body;
                lets += 1;
            }
            _ => break,
        }
    }
    if let NodeView::App(_, arg4) = terms.view_node(cur)
        && let NodeView::Const(sentinel, _) = terms.view_node(arg4)
    {
        out.push(sentinel);
    }
}

/// Capture one immutable predecessor dependency plan for a certified theorem candidate BEFORE inserting `d`.
///
/// Walks `d.ty`'s physical statement cone (adding only implicit literal/quotient pins actually reached)
/// and separately captures the closure of the certificate `value`'s up to 3 `let`-bound permission axioms
/// plus `VLean.sound`, `VLean.Accepted`, and the `True.intro` sentinel.
pub(crate) fn capture_certified_job(
    input: &Input,
    d: &Decl,
    value: Expr,
    vlean_sound: Name,
    context: &crate::synthetic::Context,
    limits: Limits,
) -> Result<CertifiedJob> {
    let mut budget = Budget::from(limits);
    budget.check_cancel()?;

    let implicit_pins = ImplicitPins {
        eq: resolve_canonical_implicit_pin(input, context, "Eq"),
        quot_mk: resolve_canonical_implicit_pin(input, context, "Quot.mk"),
        nat: resolve_canonical_implicit_pin(input, context, "Nat"),
        string: resolve_canonical_implicit_pin(input, context, "String"),
        string_of_list: resolve_canonical_implicit_pin(input, context, "String.ofList"),
        list_nil: resolve_canonical_implicit_pin(input, context, "List.nil"),
        list_cons: resolve_canonical_implicit_pin(input, context, "List.cons"),
        char_ty: resolve_canonical_implicit_pin(input, context, "Char"),
        char_of_nat: resolve_canonical_implicit_pin(input, context, "Char.ofNat"),
    };
    let mut recursor_resolver = RecursorResolver::new();
    let vlean_accepted = recursor_resolver.resolve_accepted(&input.env, &mut budget)?;
    let (copy_of, minted) = input.copy_name_maps();

    let mut predecessor_decls: FxHashSet<Name> = FxHashSet::default();
    let mut original_names: FxHashMap<Name, Name> = FxHashMap::default();
    let mut block_recursors: FxHashMap<Name, Vec<Name>> = FxHashMap::default();
    record_original_name_chain(
        &input.env,
        copy_of,
        minted,
        d.name,
        &mut original_names,
        &mut budget,
    )?;

    // 1. Target statement cone (`d.ty` + only actually encountered literal/quotient implicit pins).
    let mut decl_stack: Vec<Name> = Vec::new();
    let mut expr_seen: FxHashSet<Expr> = FxHashSet::default();
    collect_expr_consts(
        &input.t,
        d.ty,
        &mut expr_seen,
        &mut decl_stack,
        implicit_pins,
        &mut budget,
    )?;
    capture_cone(
        &input.env,
        &input.t,
        copy_of,
        minted,
        implicit_pins,
        true,
        &mut recursor_resolver,
        &mut decl_stack,
        &mut expr_seen,
        &mut predecessor_decls,
        &mut original_names,
        &mut block_recursors,
        &mut budget,
    )?;

    // 2. Separate closure for certificate value roots (permission `let` axioms, `VLean.sound`, `VLean.Accepted`, `True.intro`).
    let mut perm_stack: Vec<Name> = Vec::new();
    perm_stack.push(vlean_sound);
    if let Some(acc) = vlean_accepted {
        perm_stack.push(acc);
    }
    extract_cert_value_roots(&input.t, value, &mut perm_stack);
    let mut perm_expr_seen: FxHashSet<Expr> = FxHashSet::default();
    capture_cone(
        &input.env,
        &input.t,
        copy_of,
        minted,
        implicit_pins,
        false,
        &mut recursor_resolver,
        &mut perm_stack,
        &mut perm_expr_seen,
        &mut predecessor_decls,
        &mut original_names,
        &mut block_recursors,
        &mut budget,
    )?;

    Ok(CertifiedJob {
        predecessor_decls,
        original_names,
        block_recursors,
        implicit_pins,
        vlean_sound,
        vlean_accepted,
    })
}

#[allow(clippy::too_many_arguments)]
fn capture_cone(
    env: &Environment,
    terms: &Terms,
    copy_of: &crate::storage::Map<Name, Name>,
    minted: &crate::storage::Map<Name, Name>,
    implicit_pins: ImplicitPins,
    include_implicit_lits: bool,
    recursor_resolver: &mut RecursorResolver,
    decl_stack: &mut Vec<Name>,
    expr_seen: &mut FxHashSet<Expr>,
    predecessor_decls: &mut FxHashSet<Name>,
    original_names: &mut FxHashMap<Name, Name>,
    block_recursors: &mut FxHashMap<Name, Vec<Name>>,
    budget: &mut Budget,
) -> Result<()> {
    let lits = if include_implicit_lits {
        implicit_pins
    } else {
        ImplicitPins::default()
    };
    let mut ticks = 0u32;
    while let Some(n) = decl_stack.pop() {
        ticks = ticks.wrapping_add(1);
        if (ticks & 255) == 0 {
            budget.check_cancel()?;
        }
        if !env.decls().contains_key(&n) {
            continue;
        }
        if !predecessor_decls.insert(n) {
            continue;
        }
        record_original_name_chain(env, copy_of, minted, n, original_names, budget)?;
        capture_one_decl(
            env,
            terms,
            n,
            implicit_pins,
            include_implicit_lits,
            lits,
            recursor_resolver,
            decl_stack,
            expr_seen,
            block_recursors,
            budget,
        )?;
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn capture_one_decl(
    env: &Environment,
    terms: &Terms,
    n: Name,
    implicit_pins: ImplicitPins,
    include_implicit_lits: bool,
    lits: ImplicitPins,
    recursor_resolver: &mut RecursorResolver,
    decl_stack: &mut Vec<Name>,
    expr_seen: &mut FxHashSet<Expr>,
    block_recursors: &mut FxHashMap<Name, Vec<Name>>,
    budget: &mut Budget,
) -> Result<()> {
    let Some(decl) = env.decls().get(&n) else {
        return Ok(());
    };
    collect_expr_consts(terms, decl.ty, expr_seen, decl_stack, lits, budget)?;
    match &decl.kind {
        Kind::Definition { value, .. } => {
            collect_expr_consts(terms, *value, expr_seen, decl_stack, lits, budget)?;
        }
        Kind::Opaque => {
            if let Some(Identity::Body { value, theorem: false }) = decl.identity.as_deref() {
                collect_expr_consts(terms, *value, expr_seen, decl_stack, lits, budget)?;
            }
        }
        Kind::Inductive { all, nested, ctors, .. } => {
            capture_inductive_block_recursors(
                env,
                all,
                *nested,
                recursor_resolver,
                decl_stack,
                block_recursors,
                budget,
            )?;
            let mut ai = 0;
            while ai < all.len() {
                decl_stack.push(all[ai]);
                ai += 1;
            }
            let mut ci = 0;
            while ci < ctors.len() {
                decl_stack.push(ctors[ci]);
                ci += 1;
            }
        }
        Kind::Constructor { induct, .. } => {
            decl_stack.push(*induct);
        }
        Kind::Recursor { rules, .. } => {
            if let Some(family) = env.recursor_family(n) {
                decl_stack.push(family);
            }
            let mut ri = 0;
            while ri < rules.len() {
                decl_stack.push(rules[ri].ctor);
                collect_expr_consts(terms, rules[ri].rhs, expr_seen, decl_stack, lits, budget)?;
                ri += 1;
            }
        }
        Kind::Quot(kind_str) => {
            if let Some(eq) = implicit_pins.eq {
                decl_stack.push(eq);
            }
            if include_implicit_lits
                && kind_str == "lift"
                && let Some(qmk) = implicit_pins.quot_mk
            {
                decl_stack.push(qmk);
            }
        }
        Kind::Axiom => {}
    }
    Ok(())
}

fn capture_inductive_block_recursors(
    env: &Environment,
    all: &[Name],
    nested: usize,
    recursor_resolver: &mut RecursorResolver,
    decl_stack: &mut Vec<Name>,
    block_recursors: &mut FxHashMap<Name, Vec<Name>>,
    budget: &mut Budget,
) -> Result<()> {
    let Some(&first) = all.first() else {
        return Ok(());
    };
    if block_recursors.contains_key(&first) {
        return Ok(());
    }
    let mut recs = Vec::with_capacity(all.len() + nested);
    let mut ok = true;
    let mut idx = 0;
    while idx < all.len() {
        if let Some(r) = recursor_resolver.resolve_recursor(env, all[idx], 0, budget)? {
            recs.push(r);
            decl_stack.push(r);
        } else {
            ok = false;
        }
        idx += 1;
    }
    let mut k = 0;
    while k < nested {
        k += 1;
        if let Some(r) = recursor_resolver.resolve_recursor(env, first, k, budget)? {
            recs.push(r);
            decl_stack.push(r);
        } else {
            ok = false;
        }
    }
    if ok {
        block_recursors.insert(first, recs);
    }
    Ok(())
}

fn next_original_name_step(
    env: &Environment,
    copy_of: &crate::storage::Map<Name, Name>,
    minted: &crate::storage::Map<Name, Name>,
    n: Name,
) -> (Option<Name>, Option<Name>) {
    if let Some(&orig) = copy_of.get(&n) {
        return (Some(orig), Some(orig));
    }
    if let Some(&orig) = minted.get(&n) {
        return (Some(orig), Some(orig));
    }
    if (n as usize) >= env.name_keys().len() {
        return (None, None);
    }
    match env.name_key(n) {
        NameKey::Root => (None, None),
        NameKey::Str(pre, _) | NameKey::Num(pre, _) => (None, Some(*pre)),
    }
}

fn record_original_name_chain(
    env: &Environment,
    copy_of: &crate::storage::Map<Name, Name>,
    minted: &crate::storage::Map<Name, Name>,
    mut n: Name,
    original_names: &mut FxHashMap<Name, Name>,
    budget: &mut Budget,
) -> Result<()> {
    let mut steps = 0u32;
    loop {
        steps = steps.wrapping_add(1);
        if (steps & 63) == 0 {
            budget.check_cancel()?;
        }
        if original_names.contains_key(&n) {
            break;
        }
        let (recorded, next) = next_original_name_step(env, copy_of, minted, n);
        if let Some(orig) = recorded {
            original_names.insert(n, orig);
        }
        match next {
            Some(pre) => n = pre,
            None => break,
        }
    }
    Ok(())
}

fn collect_expr_consts(
    terms: &Terms,
    root: Expr,
    seen: &mut FxHashSet<Expr>,
    out: &mut Vec<Name>,
    implicit_pins: ImplicitPins,
    budget: &mut Budget,
) -> Result<()> {
    let mut stack = vec![root];
    let mut ticks = 0u32;
    while let Some(e) = stack.pop() {
        ticks = ticks.wrapping_add(1);
        if (ticks & 255) == 0 {
            budget.check_cancel()?;
        }
        if !seen.insert(e) {
            continue;
        }
        match terms.view_node(e) {
            NodeView::Const(n, _) => out.push(n),
            NodeView::Proj(n, _, x) => {
                out.push(n);
                stack.push(x);
            }
            NodeView::App(a, b) | NodeView::Lam(a, b) | NodeView::Pi(a, b) => {
                stack.push(a);
                stack.push(b);
            }
            NodeView::Let(t, v, b) => {
                stack.push(t);
                stack.push(v);
                stack.push(b);
            }
            NodeView::Nat => {
                if let Some(n) = implicit_pins.nat {
                    out.push(n);
                }
            }
            NodeView::Str => {
                push_opt_name(out, implicit_pins.string);
                push_opt_name(out, implicit_pins.string_of_list);
                push_opt_name(out, implicit_pins.list_nil);
                push_opt_name(out, implicit_pins.list_cons);
                push_opt_name(out, implicit_pins.char_ty);
                push_opt_name(out, implicit_pins.char_of_nat);
                push_opt_name(out, implicit_pins.nat);
            }
            NodeView::Bound(_) | NodeView::Free(_) | NodeView::Sort(_) => {}
        }
    }
    Ok(())
}

fn push_opt_name(out: &mut Vec<Name>, handle: Option<Name>) {
    if let Some(n) = handle {
        out.push(n);
    }
}

fn bytes_all_ascii_digits(bytes: &[u8]) -> bool {
    let mut i = 0;
    while i < bytes.len() {
        if !bytes[i].is_ascii_digit() {
            return false;
        }
        i += 1;
    }
    true
}

fn bytes_contain_byte(bytes: &[u8], needle: u8) -> bool {
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == needle {
            return true;
        }
        i += 1;
    }
    false
}

/// Check whether UTF-8 bytes contain `«` (`0xC2 0xAB`) or `»` (`0xC2 0xBB`).
fn bytes_contain_guillemet(bytes: &[u8]) -> bool {
    let mut i = 0;
    while i + 1 < bytes.len() {
        if bytes[i] == 0xC2 && (bytes[i + 1] == 0xAB || bytes[i + 1] == 0xBB) {
            return true;
        }
        i += 1;
    }
    false
}

fn find_byte_from(bytes: &[u8], start: usize, needle: u8) -> Option<usize> {
    let mut i = start;
    while i < bytes.len() {
        if bytes[i] == needle {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// Find the UTF-8 byte sequence of `»` (`0xC2 0xBB`) starting at `start`.
fn find_close_guillemet_from(bytes: &[u8], start: usize) -> Option<usize> {
    let mut i = start;
    while i + 1 < bytes.len() {
        if bytes[i] == 0xC2 && bytes[i + 1] == 0xBB {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// Error during certificate grammar/name parsing, distinguishing interruption from refusal.
enum GrammarError {
    Invalid(String),
    Cancelled,
}

impl From<String> for GrammarError {
    fn from(s: String) -> Self {
        Self::Invalid(s)
    }
}

fn poll_grammar_cancel(budget: &mut Budget) -> std::result::Result<(), GrammarError> {
    match budget.check_cancel() {
        Ok(()) => Ok(()),
        Err(_) => Err(GrammarError::Cancelled),
    }
}

/// Parse an ASCII decimal byte slice into an arbitrary-precision `BigUint` using only
/// `BigUint::from(u32)`, multiplication, and addition (no `BigUint::parse_bytes` external model).
fn parse_decimal_biguint(
    bytes: &[u8],
    budget: &mut Budget,
) -> std::result::Result<BigUint, GrammarError> {
    let mut acc = BigUint::from(0u32);
    let ten = BigUint::from(10u32);
    let mut i = 0;
    while i < bytes.len() {
        if (i & 255) == 0 {
            poll_grammar_cancel(budget)?;
        }
        acc = acc * &ten + BigUint::from((bytes[i] - b'0') as u32);
        i += 1;
    }
    Ok(acc)
}

/// Parse one shortest-canonical `ExportName` component starting at byte offset `pos`.
/// Returns `(parsed_part, next_pos)` where `next_pos` is either `bytes.len()` or past a `.` separator.
fn parse_one_claim_component(
    s: &str,
    bytes: &[u8],
    pos: usize,
    budget: &mut Budget,
) -> std::result::Result<(NamePart, usize), GrammarError> {
    if pos + 1 < bytes.len() && bytes[pos] == 0xC2 && bytes[pos + 1] == 0xAB {
        let inner_start = pos + 2;
        let Some(end) = find_close_guillemet_from(bytes, inner_start) else {
            return Err(GrammarError::Invalid(
                "unclosed guillemet in certificate name literal".into(),
            ));
        };
        let inner_bytes = &bytes[inner_start..end];
        if bytes_contain_guillemet(inner_bytes) {
            return Err(GrammarError::Invalid(
                "certificate name component contains unrepresentable guillemets".into(),
            ));
        }
        let needs_quotes = inner_bytes.is_empty()
            || bytes_contain_byte(inner_bytes, b'.')
            || bytes_all_ascii_digits(inner_bytes);
        if !needs_quotes {
            return Err(GrammarError::Invalid(
                "certificate name literal must use shortest canonical quoting".into(),
            ));
        }
        let inner = &s[inner_start..end];
        let after = end + 2;
        if after < bytes.len() {
            if bytes[after] != b'.' || after + 1 == bytes.len() {
                return Err(GrammarError::Invalid(
                    "malformed separator after quoted certificate name component".into(),
                ));
            }
            return Ok((NamePart::Str(inner.to_owned()), after + 1));
        }
        return Ok((NamePart::Str(inner.to_owned()), after));
    }

    let (part_end, next_pos) = match find_byte_from(bytes, pos, b'.') {
        Some(dot) => {
            if dot + 1 == bytes.len() {
                return Err(GrammarError::Invalid(
                    "empty component in certificate name literal".into(),
                ));
            }
            (dot, dot + 1)
        }
        None => (bytes.len(), bytes.len()),
    };
    let part_bytes = &bytes[pos..part_end];
    if part_bytes.is_empty() {
        return Err(GrammarError::Invalid(
            "empty component in certificate name literal".into(),
        ));
    }
    if bytes_contain_guillemet(part_bytes) {
        return Err(GrammarError::Invalid(
            "certificate name component contains unrepresentable guillemets".into(),
        ));
    }
    if bytes_all_ascii_digits(part_bytes) {
        if part_bytes.len() > 1 && part_bytes[0] == b'0' {
            return Err(GrammarError::Invalid(
                "numeric certificate name component cannot have leading zeros".into(),
            ));
        }
        let num = parse_decimal_biguint(part_bytes, budget)?;
        Ok((NamePart::Num(num), next_pos))
    } else {
        let part = &s[pos..part_end];
        Ok((NamePart::Str(part.to_owned()), next_pos))
    }
}

/// Parse a certificate `name_lit` string into a structural sequence of [`NamePart`]s
/// (`vlean/kernel.md` §3.1, shortest canonical `ExportName` spelling), polling `budget`.
fn parse_claim_name_with_budget(
    s: &str,
    budget: &mut Budget,
) -> std::result::Result<Vec<NamePart>, GrammarError> {
    let bytes = s.as_bytes();
    if bytes.is_empty() {
        return Err(GrammarError::Invalid(
            "certificate name literal cannot be empty".into(),
        ));
    }
    let mut parts = Vec::new();
    let mut pos = 0usize;
    let mut steps = 0u32;
    while pos < bytes.len() {
        steps = steps.wrapping_add(1);
        if (steps & 63) == 0 {
            poll_grammar_cancel(budget)?;
        }
        let (part, next_pos) = parse_one_claim_component(s, bytes, pos, budget)?;
        parts.push(part);
        pos = next_pos;
    }
    Ok(parts)
}

#[cfg(test)]
pub(crate) fn parse_claim_name(s: &str) -> std::result::Result<Vec<NamePart>, String> {
    let mut budget = Budget::from(Limits::none());
    match parse_claim_name_with_budget(s, &mut budget) {
        Ok(parts) => Ok(parts),
        Err(GrammarError::Invalid(msg)) => Err(msg),
        Err(GrammarError::Cancelled) => Err("cancelled".into()),
    }
}

/// Validate the certificate grammar, compute `(address, info, name, statement)` once strictly
/// within `cap`'s predecessor plan, and call `verify_claim` once.
///
/// Called from `parse.rs::check_certified_dispatch` ONLY after ordinary
/// `check_declaration(..., value = None, theorem = true)` confirms `d.ty : Prop`.
/// Never mutates `Terms` or `Store` and never falls back on failure.
pub(crate) fn check_certified_job(
    env: &Environment,
    terms: &Terms,
    context: &crate::synthetic::Context,
    d: &Decl,
    value: Expr,
    cap: &CertifiedJob,
    budget: &mut Budget,
) -> Result<()> {
    budget.check_cancel()?;
    let (allowed_mask, allowed_axioms, claim_name, claim_bytes) =
        match validate_certificate_grammar(env, terms, context, d, value, cap, budget) {
            Ok(parsed) => parsed,
            Err(GrammarError::Cancelled) => {
                budget.check_cancel()?;
                return Err("vlean certificate check cancelled".into());
            }
            Err(GrammarError::Invalid(detail)) => {
                let message = format_vlean_refusal_message(env, d.name, &detail);
                return Err(Error::vlean_refused(
                    message,
                    RefusalDiagnostic {
                        decl_name: d.name,
                        reason: RefusalReason::InvalidCertificate,
                        detail,
                        hash_error: None,
                        hashes: None,
                    },
                ));
            }
        };

    let mut hasher = StatementHasher::new(
        env,
        terms,
        &cap.predecessor_decls,
        &cap.original_names,
        &cap.block_recursors,
        cap.implicit_pins.eq,
    );
    let hashes: StatementHash = match hasher.certify_theorem(
        &claim_name,
        &d.params,
        d.ty,
        allowed_mask,
        allowed_axioms,
        cap.implicit_pins,
        budget,
    ) {
        Ok(sh) => sh,
        Err(HashError::Cancelled) => {
            budget.check_cancel()?;
            return Err("vlean certificate check cancelled".into());
        }
        Err(err) => {
            let detail = format_hash_error(env, err);
            let message = format_vlean_refusal_message(env, d.name, &detail);
            return Err(Error::vlean_refused(
                message,
                RefusalDiagnostic {
                    decl_name: d.name,
                    reason: RefusalReason::HashError,
                    detail,
                    hash_error: Some(err),
                    hashes: None,
                },
            ));
        }
    };

    budget.check_cancel()?;
    match verifier::verify_claim(hashes.address, hashes.info, allowed_mask, claim_bytes) {
        VerifyVerdict::Accepted => Ok(()),
        VerifyVerdict::Refused(reason, detail) => {
            let message = format_vlean_refusal_message(env, d.name, &detail);
            Err(Error::vlean_refused(
                message,
                RefusalDiagnostic {
                    decl_name: d.name,
                    reason,
                    detail,
                    hash_error: None,
                    hashes: Some(hashes),
                },
            ))
        }
        VerifyVerdict::TransportError(detail) => {
            let message = format_vlean_refusal_message(env, d.name, &detail);
            Err(Error::vlean_refused(
                message,
                RefusalDiagnostic {
                    decl_name: d.name,
                    reason: RefusalReason::HelperUnavailable,
                    detail,
                    hash_error: None,
                    hashes: Some(hashes),
                },
            ))
        }
    }
}

fn push_display_name(out: &mut String, env: &Environment, n: Name) {
    if (n as usize) < env.names().len() {
        out.push_str(env.names()[n as usize].as_ref());
    } else {
        crate::env::push_decimal(out, n as u64);
    }
}

fn format_vlean_refusal_message(env: &Environment, decl_name: Name, detail: &str) -> String {
    let mut out = String::from("the vlean certificate of `");
    push_display_name(&mut out, env, decl_name);
    out.push_str("` is refused: ");
    out.push_str(detail);
    out
}

fn format_named_error(env: &Environment, prefix: &str, n: Name, suffix: &str) -> String {
    let mut out = String::from(prefix);
    push_display_name(&mut out, env, n);
    out.push_str(suffix);
    out
}

fn format_hash_error(env: &Environment, err: HashError) -> String {
    match err {
        HashError::SmallFieldTooLarge(_) => {
            String::from("statement contains an index or size outside the vlean hash bound")
        }
        HashError::FreeVariable => String::from("statement contains a free variable"),
        HashError::UnboundLevelParam(n) => {
            format_named_error(env, "unbound or duplicate universe parameter `", n, "`")
        }
        HashError::UnknownConstant(n) => {
            format_named_error(env, "unknown constant `", n, "` in statement")
        }
        HashError::UnsafeDeclaration(n) => format_named_error(
            env,
            "its statement uses `",
            n,
            "`, which is unsafe or partial",
        ),
        HashError::MissingIdentity(n) => format_named_error(
            env,
            "declaration `",
            n,
            "` is missing its kernel identity",
        ),
        HashError::MalformedDeclaration(n) => {
            format_named_error(env, "declaration `", n, "` is malformed")
        }
        HashError::ReservedCopyName(n) => {
            if n == 0 {
                String::from("claim name contains reserved internal component `_leap_copy`")
            } else {
                format_named_error(
                    env,
                    "declaration `",
                    n,
                    "` has an unmapped internal copy name",
                )
            }
        }
        HashError::AmbiguousDisplayName(n) => format_named_error(
            env,
            "declaration `",
            n,
            "` shares its display name with another reached declaration",
        ),
        HashError::CyclicDependency(n) => {
            format_named_error(env, "cyclic dependency at `", n, "`")
        }
        HashError::SelfProjection(n) => format_named_error(
            env,
            "self-projection through inductive type `",
            n,
            "` is not supported",
        ),
        HashError::PinMismatch(pin) => {
            let mut out = String::from("declaration `");
            out.push_str(pin.spelling());
            out.push_str("` does not match its pinned Lean 4.36 definition");
            out
        }
        HashError::AnonymousName => String::from("anonymous declaration name is not allowed"),
        HashError::ReservedTarget(_) => {
            String::from("claim name is a reserved vlean target")
        }
        HashError::TargetNameCollision(n) => format_named_error(
            env,
            "claim name collides with reached declaration `",
            n,
            "`",
        ),
        HashError::ForbiddenAxiom(n) => {
            if n == 0 {
                String::from("`sorryAx` is not allowed as a certified target")
            } else {
                format_named_error(env, "its statement rests on the axiom `", n, "`")
            }
        }
        HashError::Cancelled => String::from("statement hashing was cancelled"),
    }
}

fn validate_vlean_builtins(
    env: &Environment,
    terms: &Terms,
    context: &crate::synthetic::Context,
    cap: &CertifiedJob,
) -> std::result::Result<(), String> {
    if !cap.predecessor_decls.contains(&cap.vlean_sound) {
        return Err("VLean.sound is not installed in predecessor".into());
    }
    let Some(sound_decl) = env.decls().get(&cap.vlean_sound) else {
        return Err("VLean.sound is not installed".into());
    };
    if !is_canonical_vlean_sound(env, cap.vlean_sound)
        || sound_decl.unsafe_
        || sound_decl.partial
        || !matches!(sound_decl.kind, Kind::Axiom)
        || !sound_decl.params.is_empty()
    {
        return Err("VLean.sound is not the pinned safe axiom".into());
    }
    let Some(acc_name) = cap.vlean_accepted else {
        return Err("VLean.Accepted is not installed".into());
    };
    if !cap.predecessor_decls.contains(&acc_name) {
        return Err("VLean.Accepted is not installed in predecessor".into());
    }
    let Some(acc_decl) = env.decls().get(&acc_name) else {
        return Err("VLean.Accepted is not installed".into());
    };
    if !is_canonical_vlean_accepted(env, acc_name)
        || acc_decl.unsafe_
        || acc_decl.partial
        || !matches!(acc_decl.kind, Kind::Opaque)
        || !acc_decl.params.is_empty()
    {
        return Err("VLean.Accepted is not the pinned safe opaque".into());
    }
    let Some(Identity::Body { value: acc_body, theorem: false }) = acc_decl.identity.as_deref()
    else {
        return Err("VLean.Accepted must be a non-theorem opaque with canonical body".into());
    };
    let Some(string_name) = crate::synthetic::resolve(env, context, "String") else {
        return Err("String is not resolved in context".into());
    };
    if !is_vlean_accepted_type(terms, acc_decl.ty, string_name)
        || !is_vlean_accepted_body(terms, *acc_body, string_name)
    {
        return Err("VLean.Accepted signature or body mismatch".into());
    }
    if !is_vlean_sound_type(env, terms, sound_decl.ty, string_name) {
        return Err("VLean.sound signature mismatch".into());
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn validate_one_cert_let(
    env: &Environment,
    terms: &Terms,
    context: &crate::synthetic::Context,
    cap: &CertifiedJob,
    let_ty: Expr,
    let_val: Expr,
    let_body: Expr,
    next_order: u8,
    allowed_mask: u8,
) -> std::result::Result<(u8, u8, usize, Name), String> {
    if terms.short_bound_at(let_body) != 0 {
        return Err("certificate let binder is referenced in body".into());
    }
    if terms.has_free_at(let_ty)
        || terms.has_free_at(let_val)
        || terms.polymorphic_at(let_ty)
        || terms.polymorphic_at(let_val)
    {
        return Err("certificate let contains free variables or universe parameters".into());
    }
    let NodeView::Const(ax, empty_levels) = terms.view_node(let_val) else {
        return Err("certificate let value must be a standard axiom constant".into());
    };
    if !cap.predecessor_decls.contains(&ax) {
        return Err("certificate let axiom is not installed in predecessor".into());
    }
    let Some(ax_decl) = env.decls().get(&ax) else {
        return Err("certificate let axiom is not installed".into());
    };
    if ax_decl.unsafe_ || ax_decl.partial || !matches!(ax_decl.kind, Kind::Axiom) {
        return Err("certificate let constant is not a safe axiom".into());
    }
    let (order, bit, slot) = if is_canonical_one_part(env, ax, "propext") {
        if !empty_levels {
            return Err("propext in certificate let must have 0 universe arguments".into());
        }
        if !is_propext_type(env, terms, context, let_ty) {
            return Err("propext certificate let type mismatch".into());
        }
        (0u8, pins::AXIOM_PROPEXT, 0usize)
    } else if is_canonical_two_part(env, ax, "Classical", "choice") {
        if !const_has_single_level_one(terms, let_val, empty_levels) {
            return Err("Classical.choice in certificate let must have universe [1]".into());
        }
        if !is_classical_choice_level1_type(env, terms, context, let_ty) {
            return Err("Classical.choice certificate let type mismatch".into());
        }
        (1u8, pins::AXIOM_CLASSICAL_CHOICE, 1usize)
    } else if is_canonical_two_part(env, ax, "Quot", "sound") {
        if !const_has_single_level_one(terms, let_val, empty_levels) {
            return Err("Quot.sound in certificate let must have universe [1]".into());
        }
        if !is_quot_sound_level1_type(env, terms, context, let_ty) {
            return Err("Quot.sound certificate let type mismatch".into());
        }
        (2u8, pins::AXIOM_QUOT_SOUND, 2usize)
    } else {
        return Err("unexpected constant in certificate let".into());
    };
    if order < next_order || (allowed_mask & bit) != 0 {
        return Err("certificate let bindings out of canonical order or duplicated".into());
    }
    Ok((order + 1, allowed_mask | bit, slot, ax))
}

fn validate_cert_spine<'a>(
    env: &Environment,
    terms: &'a Terms,
    d: &Decl,
    cur: Expr,
    cap: &CertifiedJob,
    budget: &mut Budget,
) -> std::result::Result<(Vec<NamePart>, &'a [u8]), GrammarError> {
    let NodeView::App(f3, true_intro) = terms.view_node(cur) else {
        return Err(GrammarError::Invalid(
            "certificate spine must apply VLean.sound to 4 arguments".into(),
        ));
    };
    let NodeView::App(f2, p_expr) = terms.view_node(f3) else {
        return Err(GrammarError::Invalid(
            "certificate spine must apply VLean.sound to 4 arguments".into(),
        ));
    };
    let NodeView::App(f1, claim_lit) = terms.view_node(f2) else {
        return Err(GrammarError::Invalid(
            "certificate spine must apply VLean.sound to 4 arguments".into(),
        ));
    };
    let NodeView::App(head, name_lit) = terms.view_node(f1) else {
        return Err(GrammarError::Invalid(
            "certificate spine must apply VLean.sound to 4 arguments".into(),
        ));
    };
    let NodeView::Const(head_const, head_empty) = terms.view_node(head) else {
        return Err(GrammarError::Invalid(
            "certificate head must be VLean.sound".into(),
        ));
    };
    if head_const != cap.vlean_sound || !head_empty {
        return Err(GrammarError::Invalid(
            "certificate head must be VLean.sound with 0 universe arguments".into(),
        ));
    }
    let NodeView::Const(ti_const, ti_empty) = terms.view_node(true_intro) else {
        return Err(GrammarError::Invalid(
            "certificate sentinel must be True.intro".into(),
        ));
    };
    if !ti_empty
        || !cap.predecessor_decls.contains(&ti_const)
        || !is_canonical_two_part(env, ti_const, "True", "intro")
    {
        return Err(GrammarError::Invalid(
            "certificate sentinel must be canonical True.intro with 0 universe arguments".into(),
        ));
    }
    let Some(ti_decl) = env.decls().get(&ti_const) else {
        return Err(GrammarError::Invalid("True.intro is not installed".into()));
    };
    if ti_decl.unsafe_
        || ti_decl.partial
        || !matches!(ti_decl.kind, Kind::Constructor { params: 0, fields: 0, .. })
    {
        return Err(GrammarError::Invalid(
            "True.intro is not the pinned safe constructor".into(),
        ));
    }
    if !matches!(terms.view_node(name_lit), NodeView::Str) {
        return Err(GrammarError::Invalid(
            "certificate name argument must be a string literal".into(),
        ));
    }
    let claim_name = parse_claim_name_with_budget(terms.str_literal(name_lit), budget)?;
    if !matches!(terms.view_node(claim_lit), NodeView::Str) {
        return Err(GrammarError::Invalid(
            "certificate claim argument must be a string literal".into(),
        ));
    }
    let claim_bytes = terms.str_literal(claim_lit).as_bytes();
    if claim_bytes.len() > verifier::MAX_CLAIM_BYTES as usize {
        return Err(GrammarError::Invalid(
            "certificate claim exceeds maximum size".into(),
        ));
    }
    if !crate::declaration::same_replay_type(terms, p_expr, d.ty) {
        return Err(GrammarError::Invalid(
            "certificate proposition does not match declared theorem type".into(),
        ));
    }
    Ok((claim_name, claim_bytes))
}

/// Strictly validate the canonical root certificate term (`vlean/kernel.md` §§2.2, 3.1).
/// Returns `(allowed_axioms_mask, exact_let_axiom_handles, parsed_claim_name, claim_bytes)` on success.
fn validate_certificate_grammar<'a>(
    env: &Environment,
    terms: &'a Terms,
    context: &crate::synthetic::Context,
    d: &Decl,
    value: Expr,
    cap: &CertifiedJob,
    budget: &mut Budget,
) -> std::result::Result<(u8, [Option<Name>; 3], Vec<NamePart>, &'a [u8]), GrammarError> {
    if terms.has_free_at(value) {
        return Err(GrammarError::Invalid(
            "certificate contains free variables".into(),
        ));
    }
    validate_vlean_builtins(env, terms, context, cap)?;

    let mut cur = value;
    let mut allowed_mask = 0u8;
    let mut allowed_axioms: [Option<Name>; 3] = [None, None, None];
    let mut next_order = 0u8;
    let mut let_count = 0usize;
    while let NodeView::Let(let_ty, let_val, let_body) = terms.view_node(cur) {
        if let_count >= 3 {
            return Err(GrammarError::Invalid(
                "too many let bindings in certificate wrapper".into(),
            ));
        }
        let (o, m, slot, ax) = validate_one_cert_let(
            env,
            terms,
            context,
            cap,
            let_ty,
            let_val,
            let_body,
            next_order,
            allowed_mask,
        )?;
        next_order = o;
        allowed_mask = m;
        allowed_axioms[slot] = Some(ax);
        let_count += 1;
        cur = let_body;
    }

    let (claim_name, claim_bytes) = validate_cert_spine(env, terms, d, cur, cap, budget)?;
    Ok((allowed_mask, allowed_axioms, claim_name, claim_bytes))
}

fn is_level_zero(terms: &Terms, l: Level) -> bool {
    matches!(terms.u.levels[l as usize], Univ::Zero)
}

fn is_level_one(terms: &Terms, l: Level) -> bool {
    matches!(terms.u.levels[l as usize], Univ::Succ(inner) if is_level_zero(terms, inner))
}

fn is_sort_zero(terms: &Terms, e: Expr) -> bool {
    matches!(terms.view_node(e), NodeView::Sort(l) if is_level_zero(terms, l))
}

fn is_sort_one(terms: &Terms, e: Expr) -> bool {
    matches!(terms.view_node(e), NodeView::Sort(l) if is_level_one(terms, l))
}

fn is_const_no_levels(terms: &Terms, e: Expr, expected: Name) -> bool {
    matches!(terms.view_node(e), NodeView::Const(n, true) if n == expected)
}

fn const_has_single_level_one(terms: &Terms, e: Expr, empty_levels: bool) -> bool {
    if empty_levels {
        return false;
    }
    let args = terms.const_universe_args(e);
    args.len() == 1 && is_level_one(terms, args[0])
}

fn is_const_level_one(terms: &Terms, e: Expr, expected: Name) -> bool {
    matches!(terms.view_node(e), NodeView::Const(n, empty) if n == expected && const_has_single_level_one(terms, e, empty))
}

fn is_bvar(terms: &Terms, e: Expr, idx: u32) -> bool {
    matches!(terms.view_node(e), NodeView::Bound(i) if i == idx)
}

/// Structural check for `VLean.Accepted`'s type: `String → String → Prop → Prop`.
pub(crate) fn is_vlean_accepted_type(terms: &Terms, ty: Expr, string_name: Name) -> bool {
    let NodeView::Pi(d0, b0) = terms.view_node(ty) else { return false };
    let NodeView::Pi(d1, b1) = terms.view_node(b0) else { return false };
    let NodeView::Pi(d2, b2) = terms.view_node(b1) else { return false };
    is_const_no_levels(terms, d0, string_name)
        && is_const_no_levels(terms, d1, string_name)
        && is_sort_zero(terms, d2)
        && is_sort_zero(terms, b2)
}

/// Structural check for `VLean.Accepted`'s body: `fun (_ _ : String) (p : Prop) => p`.
pub(crate) fn is_vlean_accepted_body(terms: &Terms, val: Expr, string_name: Name) -> bool {
    let NodeView::Lam(d0, b0) = terms.view_node(val) else { return false };
    let NodeView::Lam(d1, b1) = terms.view_node(b0) else { return false };
    let NodeView::Lam(d2, b2) = terms.view_node(b1) else { return false };
    is_const_no_levels(terms, d0, string_name)
        && is_const_no_levels(terms, d1, string_name)
        && is_sort_zero(terms, d2)
        && is_bvar(terms, b2, 0)
}

/// Structural check for `VLean.sound`'s type:
/// `∀ (name claim : String) (P : Prop), VLean.Accepted name claim P → P`.
pub(crate) fn is_vlean_sound_type(
    env: &Environment,
    terms: &Terms,
    ty: Expr,
    string_name: Name,
) -> bool {
    let NodeView::Pi(d0, b0) = terms.view_node(ty) else { return false };
    let NodeView::Pi(d1, b1) = terms.view_node(b0) else { return false };
    let NodeView::Pi(d2, b2) = terms.view_node(b1) else { return false };
    let NodeView::Pi(d3, b3) = terms.view_node(b2) else { return false };
    if !is_const_no_levels(terms, d0, string_name)
        || !is_const_no_levels(terms, d1, string_name)
        || !is_sort_zero(terms, d2)
        || !is_bvar(terms, b3, 1)
    {
        return false;
    }
    let NodeView::App(f2, a2) = terms.view_node(d3) else { return false };
    let NodeView::App(f1, a1) = terms.view_node(f2) else { return false };
    let NodeView::App(head, a0) = terms.view_node(f1) else { return false };
    let NodeView::Const(acc_name, true) = terms.view_node(head) else {
        return false;
    };
    if !is_canonical_vlean_accepted(env, acc_name) {
        return false;
    }
    let Some(acc_decl) = env.decls().get(&acc_name) else {
        return false;
    };
    if acc_decl.unsafe_
        || acc_decl.partial
        || !matches!(acc_decl.kind, Kind::Opaque)
        || !acc_decl.params.is_empty()
    {
        return false;
    }
    is_bvar(terms, a0, 2) && is_bvar(terms, a1, 1) && is_bvar(terms, a2, 0)
}

/// Structural check for `propext`'s type: `∀ {a b : Prop}, (a ↔ b) → a = b`.
fn is_propext_type(
    env: &Environment,
    terms: &Terms,
    context: &crate::synthetic::Context,
    ty: Expr,
) -> bool {
    let Some(eq_name) = crate::synthetic::resolve(env, context, "Eq") else { return false };
    let Some(iff_name) = crate::synthetic::resolve(env, context, "Iff") else { return false };
    let NodeView::Pi(da, ba) = terms.view_node(ty) else { return false };
    let NodeView::Pi(db, bb) = terms.view_node(ba) else { return false };
    let NodeView::Pi(dh, bh) = terms.view_node(bb) else { return false };
    if !is_sort_zero(terms, da) || !is_sort_zero(terms, db) {
        return false;
    }
    let NodeView::App(iff_a, iff_b) = terms.view_node(dh) else { return false };
    let NodeView::App(iff_c, iff_a_arg) = terms.view_node(iff_a) else { return false };
    if !is_const_no_levels(terms, iff_c, iff_name)
        || !is_bvar(terms, iff_a_arg, 1)
        || !is_bvar(terms, iff_b, 0)
    {
        return false;
    }
    let NodeView::App(eq_ab, eq_b_arg) = terms.view_node(bh) else { return false };
    let NodeView::App(eq_ta, eq_a_arg) = terms.view_node(eq_ab) else { return false };
    let NodeView::App(eq_c, eq_ty_arg) = terms.view_node(eq_ta) else { return false };
    is_const_level_one(terms, eq_c, eq_name)
        && is_sort_zero(terms, eq_ty_arg)
        && is_bvar(terms, eq_a_arg, 2)
        && is_bvar(terms, eq_b_arg, 1)
}

/// Structural check for `Classical.choice.{1}`'s type: `∀ {α : Sort 1}, Nonempty.{1} α → α`.
fn is_classical_choice_level1_type(
    env: &Environment,
    terms: &Terms,
    context: &crate::synthetic::Context,
    ty: Expr,
) -> bool {
    let Some(nonempty) = crate::synthetic::resolve(env, context, "Nonempty") else { return false };
    let NodeView::Pi(da, ba) = terms.view_node(ty) else { return false };
    let NodeView::Pi(dh, bh) = terms.view_node(ba) else { return false };
    if !is_sort_one(terms, da) || !is_bvar(terms, bh, 1) {
        return false;
    }
    let NodeView::App(ne_c, ne_arg) = terms.view_node(dh) else { return false };
    is_const_level_one(terms, ne_c, nonempty) && is_bvar(terms, ne_arg, 0)
}

/// Structural check for `Quot.sound.{1}`'s type:
/// `∀ {α : Sort 1} {r : α → α → Prop} {a b : α}, r a b → Eq.{1} (Quot.{1} α r) (Quot.mk.{1} α r a) (Quot.mk.{1} α r b)`.
fn is_quot_sound_level1_type(
    env: &Environment,
    terms: &Terms,
    context: &crate::synthetic::Context,
    ty: Expr,
) -> bool {
    let Some(eq_name) = crate::synthetic::resolve(env, context, "Eq") else { return false };
    let Some(quot_name) = crate::synthetic::resolve(env, context, "Quot") else { return false };
    let Some(qmk_name) = crate::synthetic::resolve(env, context, "Quot.mk") else { return false };
    let NodeView::Pi(d_alpha, b0) = terms.view_node(ty) else { return false };
    let NodeView::Pi(d_r, b1) = terms.view_node(b0) else { return false };
    let NodeView::Pi(d_a, b2) = terms.view_node(b1) else { return false };
    let NodeView::Pi(d_b, b3) = terms.view_node(b2) else { return false };
    let NodeView::Pi(d_h, b4) = terms.view_node(b3) else { return false };
    if !is_sort_one(terms, d_alpha) || !is_bvar(terms, d_a, 1) || !is_bvar(terms, d_b, 2) {
        return false;
    }
    let NodeView::Pi(r0, r_b0) = terms.view_node(d_r) else { return false };
    let NodeView::Pi(r1, r_b1) = terms.view_node(r_b0) else { return false };
    if !is_bvar(terms, r0, 0) || !is_bvar(terms, r1, 1) || !is_sort_zero(terms, r_b1) {
        return false;
    }
    let NodeView::App(r_a, h_b) = terms.view_node(d_h) else { return false };
    let NodeView::App(r_var, h_a) = terms.view_node(r_a) else { return false };
    if !is_bvar(terms, r_var, 2) || !is_bvar(terms, h_a, 1) || !is_bvar(terms, h_b, 0) {
        return false;
    }
    let NodeView::App(eq_lhs, rhs) = terms.view_node(b4) else { return false };
    let NodeView::App(eq_ty, lhs) = terms.view_node(eq_lhs) else { return false };
    let NodeView::App(eq_c, q_ty) = terms.view_node(eq_ty) else { return false };
    if !is_const_level_one(terms, eq_c, eq_name) {
        return false;
    }
    let NodeView::App(q_alpha, q_r) = terms.view_node(q_ty) else { return false };
    let NodeView::App(q_c, q_a_arg) = terms.view_node(q_alpha) else { return false };
    if !is_const_level_one(terms, q_c, quot_name)
        || !is_bvar(terms, q_a_arg, 4)
        || !is_bvar(terms, q_r, 3)
    {
        return false;
    }
    let NodeView::App(lmk_r, lmk_a) = terms.view_node(lhs) else { return false };
    let NodeView::App(lmk_al, lmk_r_arg) = terms.view_node(lmk_r) else { return false };
    let NodeView::App(lmk_c, lmk_al_arg) = terms.view_node(lmk_al) else { return false };
    if !is_const_level_one(terms, lmk_c, qmk_name)
        || !is_bvar(terms, lmk_al_arg, 4)
        || !is_bvar(terms, lmk_r_arg, 3)
        || !is_bvar(terms, lmk_a, 2)
    {
        return false;
    }
    let NodeView::App(rmk_r, rmk_b) = terms.view_node(rhs) else { return false };
    let NodeView::App(rmk_al, rmk_r_arg) = terms.view_node(rmk_r) else { return false };
    let NodeView::App(rmk_c, rmk_al_arg) = terms.view_node(rmk_al) else { return false };
    is_const_level_one(terms, rmk_c, qmk_name)
        && is_bvar(terms, rmk_al_arg, 4)
        && is_bvar(terms, rmk_r_arg, 3)
        && is_bvar(terms, rmk_b, 1)
}
