//! In-kernel vlean statement and declaration hasher (`vlean/docs/hashing.md`, version 6).
//!
//! Computes vlean addresses and infos directly from an immutable predecessor plan captured over
//! `leap-kernel`'s `Environment` and `Terms`, reading full installed declarations from `env.decls()`
//! (ignoring `OpaqueMask` so unexposed `module` definitions hash as definitions rather than axioms)
//! and discriminating theorems from `opaque` constants through `Decl::identity`.

#[cfg(test)]
use super::encoding::AddrInfo;
use super::encoding::{self, role, HashError, Result};
use super::pins;
use super::poseidon2::{Digest, ZERO};
use crate::env::{Decl, Environment, Identity, Kind, NameKey};
use crate::limits::Budget;
use crate::scope_backend::NodeView;
use crate::term::{Expr, Level, Name, Terms, Univ};
use num_bigint::BigUint;
use rustc_hash::{FxHashMap, FxHashSet};

/// One structural component of a parsed Lean claim name (`vlean/kernel.md` §3.1–3.2).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum NamePart {
    Str(String),
    Num(BigUint),
}

/// Canonical visible handles for the implicit literal and quotient support declarations.
#[derive(Clone, Copy, Default)]
pub(crate) struct ImplicitPins {
    pub(crate) eq: Option<Name>,
    pub(crate) quot_mk: Option<Name>,
    pub(crate) nat: Option<Name>,
    pub(crate) string: Option<Name>,
    pub(crate) string_of_list: Option<Name>,
    pub(crate) list_nil: Option<Name>,
    pub(crate) list_cons: Option<Name>,
    pub(crate) char_ty: Option<Name>,
    pub(crate) char_of_nat: Option<Name>,
}

/// Full hash summary of a theorem statement, including diagnostic components (`name` and `statement`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StatementHash {
    pub address: Digest,
    pub info: Digest,
    pub name: Digest,
    pub statement: Digest,
}

#[derive(Default)]
struct TermCache {
    exprs: FxHashMap<Expr, Digest>,
    levels: FxHashMap<Level, Digest>,
}

/// Position of a member within an inductive block (`docs/hashing.md` section 5.2 & 8).
#[derive(Clone, Copy, Debug)]
struct BlockMember {
    role: u64,
    i: u64,
    j: u64,
    name: Name,
}

enum StepMatch {
    Done,
    Next(Name),
    Mismatch,
}

/// Computes vlean digests over an immutable predecessor plan in `Environment` and `Terms`.
pub struct StatementHasher<'a> {
    env: &'a Environment,
    terms: &'a Terms,
    allowed_decls: &'a FxHashSet<Name>,
    original_names: &'a FxHashMap<Name, Name>,
    block_recursors: &'a FxHashMap<Name, Vec<Name>>,
    eq_name: Option<Name>,
    addresses: FxHashMap<Name, Digest>,
    names: FxHashMap<Name, Digest>,
    mono_exprs: FxHashMap<Expr, Digest>,
    poly_caches: Vec<TermCache>,
    poly_index: FxHashMap<Vec<Name>, usize>,
    seen_display_name: FxHashMap<Digest, Name>,
}

impl<'a> StatementHasher<'a> {
    /// Create a hasher strictly restricted to the captured predecessor plan.
    pub(crate) fn new(
        env: &'a Environment,
        terms: &'a Terms,
        allowed_decls: &'a FxHashSet<Name>,
        original_names: &'a FxHashMap<Name, Name>,
        block_recursors: &'a FxHashMap<Name, Vec<Name>>,
        eq_name: Option<Name>,
    ) -> Self {
        Self {
            env,
            terms,
            allowed_decls,
            original_names,
            block_recursors,
            eq_name,
            addresses: FxHashMap::default(),
            names: FxHashMap::default(),
            mono_exprs: FxHashMap::default(),
            poly_caches: Vec::new(),
            poly_index: FxHashMap::default(),
            seen_display_name: FxHashMap::default(),
        }
    }

    fn poly_cache_index(&mut self, lparams: &[Name]) -> usize {
        if let Some(&idx) = self.poly_index.get(lparams) {
            return idx;
        }
        let idx = self.poly_caches.len();
        self.poly_caches.push(TermCache::default());
        self.poly_index.insert(lparams.to_vec(), idx);
        idx
    }

    /// Hash and preflight-check a certified theorem `(claim_name, params, ty)` to match
    /// `VLean.EndToEnd.Encoder.resolveClaim` + `encode` under `allowed_mask`.
    ///
    /// - Runs every target preflight check on the parsed structural `claim_name` (never looking up
    ///   `claim_name` in `env`) and verifies disjointness against every reached target-cone member.
    /// - Checks each enabled permission axiom (`allowed_axioms[0/1/2]`, bound directly from the
    ///   validated certificate `let`s) in its own separate closure against its canonical 4.36 pin.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn certify_theorem(
        &mut self,
        claim_name: &[NamePart],
        params: &[Name],
        ty: Expr,
        allowed_mask: u8,
        allowed_axioms: [Option<Name>; 3],
        implicit_pins: ImplicitPins,
        budget: &mut Budget,
    ) -> Result<StatementHash> {
        check_distinct_params(params)?;
        if claim_name.is_empty() {
            return Err(HashError::AnonymousName);
        }
        let mut ci = 0;
        while ci < claim_name.len() {
            if let NamePart::Str(s) = &claim_name[ci]
                && s == crate::parse::COPY
            {
                return Err(HashError::ReservedCopyName(0));
            }
            ci += 1;
        }
        if let Some((first, second)) = claim_two_part_name(claim_name) {
            if first == "sorryAx" && second.is_none() {
                return Err(HashError::ForbiddenAxiom(0));
            }
            if pins::is_reserved_target(first, second) {
                return Err(HashError::ReservedTarget(0));
            }
        }
        let target_name_digest = hash_name_parts(claim_name)?;
        let deps = self.collect_constants_for_roots(&[ty], true, implicit_pins, budget)?;
        self.resolve_cone(
            deps,
            true,
            target_name_digest,
            claim_name,
            allowed_mask,
            true,
            implicit_pins,
            budget,
        )?;
        let stmt_digest = self.hash_expr(ty, params, budget)?;
        let hashes = encoding::theorem(params.len() as u64, &target_name_digest, &stmt_digest)?;

        // Check each permission axiom bound by a validated `let` in its own closure against its 4.36 pin.
        self.check_permission_axiom(
            allowed_mask,
            pins::AXIOM_PROPEXT,
            allowed_axioms[0],
            pins::PinId::Propext,
            budget,
        )?;
        self.check_permission_axiom(
            allowed_mask,
            pins::AXIOM_CLASSICAL_CHOICE,
            allowed_axioms[1],
            pins::PinId::ClassicalChoice,
            budget,
        )?;
        self.check_permission_axiom(
            allowed_mask,
            pins::AXIOM_QUOT_SOUND,
            allowed_axioms[2],
            pins::PinId::QuotSound,
            budget,
        )?;
        Ok(StatementHash {
            address: hashes.address,
            info: hashes.info,
            name: target_name_digest,
            statement: stmt_digest,
        })
    }

    fn check_permission_axiom(
        &mut self,
        allowed_mask: u8,
        bit: u8,
        bound_handle: Option<Name>,
        pin: pins::PinId,
        budget: &mut Budget,
    ) -> Result<()> {
        if (allowed_mask & bit) != 0 {
            let ax_name = bound_handle.ok_or(HashError::PinMismatch(pin))?;
            let expected = pin.address();
            let actual = self.address_with_budget(ax_name, budget)?;
            if actual != expected {
                return Err(HashError::PinMismatch(pin));
            }
        }
        Ok(())
    }

    /// Compute the vlean address of installed declaration `n` (outside target-cone checking).
    pub(crate) fn address_with_budget(&mut self, n: Name, budget: &mut Budget) -> Result<Digest> {
        self.resolve_cone(
            vec![n],
            false,
            ZERO,
            &[],
            0,
            false,
            ImplicitPins::default(),
            budget,
        )?;
        self.addresses
            .get(&n)
            .copied()
            .ok_or(HashError::UnknownConstant(n))
    }

    /// Hash a theorem `(name, params, ty)`, which need not yet be installed in `env`.
    #[cfg(test)]
    pub fn theorem(&mut self, name: Name, params: &[Name], ty: Expr) -> Result<StatementHash> {
        let mut budget = Budget::from(crate::limits::Limits::none());
        check_distinct_params(params)?;
        let name_digest = self.hash_name_with_budget(name, &mut budget)?;
        let stmt_digest = self.statement(params, ty)?;
        let _ = budget.check_cancel();
        let hashes = encoding::theorem(params.len() as u64, &name_digest, &stmt_digest)?;
        Ok(StatementHash {
            address: hashes.address,
            info: hashes.info,
            name: name_digest,
            statement: stmt_digest,
        })
    }

    /// Hash a closed type or expression `ty` under ordered universe parameters `params`.
    #[cfg(test)]
    pub fn statement(&mut self, params: &[Name], ty: Expr) -> Result<Digest> {
        let mut budget = Budget::from(crate::limits::Limits::none());
        check_distinct_params(params)?;
        let deps =
            self.collect_constants_for_roots(&[ty], false, ImplicitPins::default(), &mut budget)?;
        self.resolve_cone(
            deps,
            false,
            ZERO,
            &[],
            0,
            false,
            ImplicitPins::default(),
            &mut budget,
        )?;
        self.hash_expr(ty, params, &mut budget)
    }

    /// Compute the vlean address of installed declaration `n`.
    #[cfg(test)]
    pub fn address(&mut self, n: Name) -> Result<Digest> {
        let mut budget = Budget::from(crate::limits::Limits::none());
        self.address_with_budget(n, &mut budget)
    }

    /// Compute both `address` and `info` of installed declaration `n`.
    #[cfg(test)]
    pub fn decl_addr_info(&mut self, n: Name) -> Result<AddrInfo> {
        let mut budget = Budget::from(crate::limits::Limits::none());
        let address = self.address_with_budget(n, &mut budget)?;
        let d = self.decl(n)?;
        check_safe(d)?;
        let u = d.params.len() as u64;
        let name_digest = self.hash_name_with_budget(d.name, &mut budget)?;
        let ty_digest = self.hash_expr(d.ty, &d.params, &mut budget)?;
        let info = match &d.kind {
            Kind::Axiom => encoding::axiom(u, &name_digest, &ty_digest)?.info,
            Kind::Definition { value, .. } => {
                let val_digest = self.hash_expr(*value, &d.params, &mut budget)?;
                encoding::definition(u, &name_digest, &ty_digest, &val_digest)?.info
            }
            Kind::Opaque => match d.identity.as_deref() {
                Some(Identity::Body { theorem: true, .. }) | Some(Identity::Theorem { .. }) => {
                    encoding::theorem(u, &name_digest, &ty_digest)?.info
                }
                Some(Identity::Body { value, theorem: false }) => {
                    let val_digest = self.hash_expr(*value, &d.params, &mut budget)?;
                    encoding::opaque(u, &name_digest, &ty_digest, &val_digest)?.info
                }
                _ => return Err(HashError::MissingIdentity(d.name)),
            },
            Kind::Inductive {
                params,
                indices,
                ctors,
                recursive,
                ..
            } => encoding::inductive_info(
                &name_digest,
                u,
                *params as u64,
                *indices as u64,
                ctors.len() as u64,
                *recursive,
                &ty_digest,
            )?,
            Kind::Constructor { params, fields, .. } => {
                encoding::constructor_info(&name_digest, u, *params as u64, *fields as u64, &ty_digest)?
            }
            Kind::Recursor {
                params,
                indices,
                motives,
                minors,
                rules,
                k,
                ..
            } => {
                let mut rule_digests = Vec::with_capacity(rules.len());
                let mut i = 0;
                while i < rules.len() {
                    let r = &rules[i];
                    let ctor_addr = self
                        .addresses
                        .get(&r.ctor)
                        .copied()
                        .ok_or(HashError::UnknownConstant(r.ctor))?;
                    let rhs_digest = self.hash_expr(r.rhs, &d.params, &mut budget)?;
                    rule_digests.push(encoding::rec_rule(&ctor_addr, r.nfields as u64, &rhs_digest)?);
                    i += 1;
                }
                encoding::recursor_info(
                    &name_digest,
                    u,
                    *params as u64,
                    *indices as u64,
                    *motives as u64,
                    *minors as u64,
                    *k,
                    &ty_digest,
                    &rule_digests,
                )?
            }
            Kind::Quot(kind_str) => {
                let kind_id = quot_kind_id(kind_str).ok_or(HashError::MalformedDeclaration(d.name))?;
                let eq = self.eq_name.ok_or(HashError::UnknownConstant(d.name))?;
                let eq_addr = self
                    .addresses
                    .get(&eq)
                    .copied()
                    .ok_or(HashError::UnknownConstant(eq))?;
                let pkg = encoding::quot_package(&eq_addr);
                encoding::quot_member(&pkg, kind_id, u, &ty_digest)?.info
            }
        };
        Ok(AddrInfo { address, info })
    }

    /// Hash the original structural Lean name of handle `n` (unwrapping relocated copies and
    /// rejecting any unmapped `_leap_copy` component), polling `budget` on long chains.
    pub(crate) fn hash_name_with_budget(&mut self, n: Name, budget: &mut Budget) -> Result<Digest> {
        if let Some(&d) = self.names.get(&n) {
            return Ok(d);
        }
        let mut chain = Vec::new();
        let mut cur = n;
        let mut steps = 0u32;
        loop {
            steps = steps.wrapping_add(1);
            if (steps & 63) == 0 {
                poll_cancel(budget)?;
            }
            if self.names.contains_key(&cur) {
                break;
            }
            let target = match self.original_names.get(&cur) {
                Some(&orig) => orig,
                None => cur,
            };
            if (target as usize) >= self.env.name_keys().len() {
                return Err(HashError::UnknownConstant(cur));
            }
            chain.push((cur, target));
            match self.env.name_key(target) {
                NameKey::Root => break,
                NameKey::Str(pre, _) | NameKey::Num(pre, _) => {
                    cur = *pre;
                }
            }
        }
        let mut pop_steps = 0u32;
        while let Some((orig_handle, target)) = chain.pop() {
            pop_steps = pop_steps.wrapping_add(1);
            if (pop_steps & 63) == 0 {
                poll_cancel(budget)?;
            }
            if self.names.contains_key(&orig_handle) {
                continue;
            }
            let d = match self.env.name_key(target) {
                NameKey::Root => encoding::name_anon(),
                NameKey::Str(pre, s) => {
                    if s.as_ref() == crate::parse::COPY {
                        return Err(HashError::ReservedCopyName(orig_handle));
                    }
                    let prefix = self
                        .names
                        .get(pre)
                        .copied()
                        .ok_or(HashError::UnknownConstant(*pre))?;
                    encoding::name_str(&prefix, s)?
                }
                NameKey::Num(pre, num) => {
                    let prefix = self
                        .names
                        .get(pre)
                        .copied()
                        .ok_or(HashError::UnknownConstant(*pre))?;
                    encoding::name_num(&prefix, num)?
                }
            };
            self.names.insert(orig_handle, d);
        }
        self.names
            .get(&n)
            .copied()
            .ok_or(HashError::UnknownConstant(n))
    }

    fn record_decl_name(&mut self, handle: Name, name_digest: Digest) -> Result<()> {
        if let Some(&prev) = self.seen_display_name.get(&name_digest) {
            if prev != handle {
                return Err(HashError::AmbiguousDisplayName(handle));
            }
        } else {
            self.seen_display_name.insert(name_digest, handle);
        }
        Ok(())
    }

    /// Look up declaration `n` strictly within the captured immutable predecessor plan.
    fn decl(&self, n: Name) -> Result<&'a Decl> {
        if !self.allowed_decls.contains(&n) {
            return Err(HashError::UnknownConstant(n));
        }
        match self.env.decls().get(&n) {
            Some(d) => Ok(d.as_ref()),
            None => Err(HashError::UnknownConstant(n)),
        }
    }

    /// Map any declaration `n` to its hashing unit: itself for non-inductive declarations,
    /// or `all[0]` for any member (inductive type, constructor, original/auxiliary recursor)
    /// of an inductive block.
    fn unit(&self, n: Name) -> Result<Name> {
        let d = self.decl(n)?;
        match &d.kind {
            Kind::Inductive { all, .. } => {
                let first = *all.first().ok_or(HashError::MalformedDeclaration(n))?;
                let _ = self.decl(first)?;
                Ok(first)
            }
            Kind::Constructor { induct, .. } => {
                let ind = self.decl(*induct)?;
                let Kind::Inductive { all, .. } = &ind.kind else {
                    return Err(HashError::MalformedDeclaration(n));
                };
                let first = *all.first().ok_or(HashError::MalformedDeclaration(*induct))?;
                let _ = self.decl(first)?;
                Ok(first)
            }
            Kind::Recursor { .. } => {
                let (family, slot) = super::cert::recursor_key(self.env, n)
                    .ok_or(HashError::MalformedDeclaration(n))?;
                let ind = self.decl(family)?;
                let Kind::Inductive { all, nested, .. } = &ind.kind else {
                    return Err(HashError::MalformedDeclaration(n));
                };
                if !(slot == 0 || (all.first() == Some(&family) && slot <= *nested)) {
                    return Err(HashError::MalformedDeclaration(n));
                }
                let first = *all.first().ok_or(HashError::MalformedDeclaration(family))?;
                let _ = self.decl(first)?;
                Ok(first)
            }
            _ => Ok(n),
        }
    }

    fn original_two_part_name(&self, n: Name) -> Result<Option<(&'a str, Option<&'a str>)>> {
        let t1 = match self.original_names.get(&n) {
            Some(&orig) => orig,
            None => n,
        };
        if (t1 as usize) >= self.env.name_keys().len() {
            return Err(HashError::UnknownConstant(n));
        }
        match self.env.name_key(t1) {
            NameKey::Root => Ok(None),
            NameKey::Str(pre, s1) => {
                if *pre == 0 {
                    return Ok(Some((s1.as_ref(), None)));
                }
                let t0 = match self.original_names.get(pre) {
                    Some(&orig) => orig,
                    None => *pre,
                };
                if (t0 as usize) >= self.env.name_keys().len() {
                    return Err(HashError::UnknownConstant(*pre));
                }
                match self.env.name_key(t0) {
                    NameKey::Str(0, s0) => Ok(Some((s0.as_ref(), Some(s1.as_ref())))),
                    _ => Ok(None),
                }
            }
            NameKey::Num(_, _) => Ok(None),
        }
    }

    /// Single unified iterative dependency resolver and hasher.
    ///
    /// When `check_target` is true (target statement cone), every reached declaration member is
    /// checked against target name collisions, permitted axioms, and canonical 4.36 pins (including
    /// full `INFO_QUOT` headers for `Kind::Quot` pins). When false (permission-axiom closure or
    /// standalone address lookup), declarations are resolved and hashed without target-cone checks.
    #[allow(clippy::too_many_arguments)]
    fn resolve_cone(
        &mut self,
        wanted: Vec<Name>,
        check_target: bool,
        target_name_digest: Digest,
        claim_name: &[NamePart],
        allowed_mask: u8,
        use_implicit_pins: bool,
        implicit_pins: ImplicitPins,
        budget: &mut Budget,
    ) -> Result<()> {
        let mut stack: Vec<(Name, bool)> = Vec::with_capacity(wanted.len());
        let mut i = wanted.len();
        while i > 0 {
            i -= 1;
            stack.push((wanted[i], false));
        }
        let mut active: FxHashSet<Name> = FxHashSet::default();
        let mut done: FxHashSet<Name> = FxHashSet::default();
        let mut ticks = 0u32;
        while let Some((n, ready)) = stack.pop() {
            ticks = ticks.wrapping_add(1);
            if (ticks & 63) == 0 {
                poll_cancel(budget)?;
            }
            if check_target {
                if done.contains(&n) {
                    continue;
                }
            } else if self.addresses.contains_key(&n) {
                continue;
            }
            let unit = self.unit(n)?;
            if check_target {
                if done.contains(&unit) {
                    done.insert(n);
                    continue;
                }
            } else if self.addresses.contains_key(&unit) {
                continue;
            }
            if ready {
                if !self.addresses.contains_key(&unit) {
                    self.define(unit, budget)?;
                }
                if check_target {
                    self.check_certified_unit(
                        unit,
                        target_name_digest,
                        claim_name,
                        allowed_mask,
                        &mut done,
                        budget,
                    )?;
                    done.insert(unit);
                }
                active.remove(&unit);
                continue;
            }
            if !active.insert(unit) {
                return Err(HashError::CyclicDependency(unit));
            }
            stack.push((unit, true));
            let deps = self.dependencies(unit, use_implicit_pins, implicit_pins, budget)?;
            let mut j = deps.len();
            while j > 0 {
                j -= 1;
                let dep = deps[j];
                let skip = if check_target {
                    done.contains(&dep)
                } else {
                    self.addresses.contains_key(&dep)
                };
                if !skip {
                    stack.push((dep, false));
                }
            }
        }
        Ok(())
    }

    fn check_certified_unit(
        &mut self,
        unit: Name,
        target_name_digest: Digest,
        claim_name: &[NamePart],
        allowed_mask: u8,
        done: &mut FxHashSet<Name>,
        budget: &mut Budget,
    ) -> Result<()> {
        let is_ind = matches!(self.decl(unit)?.kind, Kind::Inductive { .. });
        if is_ind {
            let members = self.block_members(unit)?;
            let mut i = 0;
            while i < members.len() {
                let member_name = members[i].name;
                self.check_certified_member(
                    member_name,
                    target_name_digest,
                    claim_name,
                    allowed_mask,
                    budget,
                )?;
                done.insert(member_name);
                i += 1;
            }
            return Ok(());
        }
        self.check_certified_member(unit, target_name_digest, claim_name, allowed_mask, budget)
    }

    fn check_certified_member(
        &mut self,
        name: Name,
        target_name_digest: Digest,
        claim_name: &[NamePart],
        allowed_mask: u8,
        budget: &mut Budget,
    ) -> Result<()> {
        let d = self.decl(name)?;
        let decl_name = d.name;
        let is_axiom = matches!(d.kind, Kind::Axiom);
        let is_quot = matches!(d.kind, Kind::Quot(_));
        if decl_name == 0 {
            return Err(HashError::AnonymousName);
        }
        let name_digest = self.hash_name_with_budget(decl_name, budget)?;
        if name_digest == target_name_digest
            || decl_name_equals_parts(self.env, self.original_names, decl_name, claim_name)?
        {
            return Err(HashError::TargetNameCollision(decl_name));
        }
        let two_part = self.original_two_part_name(decl_name)?;
        if let Some((first, second)) = two_part {
            if first == "sorryAx" && second.is_none() {
                return Err(HashError::ForbiddenAxiom(decl_name));
            }
            if is_axiom {
                let Some((pin, bit)) = pins::standard_axiom_bit(first, second) else {
                    return Err(HashError::ForbiddenAxiom(decl_name));
                };
                if (allowed_mask & bit) == 0 {
                    return Err(HashError::ForbiddenAxiom(decl_name));
                }
                let expected = pin.address();
                let actual = self
                    .addresses
                    .get(&decl_name)
                    .copied()
                    .ok_or(HashError::UnknownConstant(decl_name))?;
                if actual != expected {
                    return Err(HashError::PinMismatch(pin));
                }
            } else if pins::is_checked_pin(first, second) {
                let Some((pin, expected)) = pins::match_pinned_two_part(first, second) else {
                    return Err(HashError::MalformedDeclaration(decl_name));
                };
                let actual = self
                    .addresses
                    .get(&decl_name)
                    .copied()
                    .ok_or(HashError::UnknownConstant(decl_name))?;
                if actual != expected {
                    return Err(HashError::PinMismatch(pin));
                }
                if is_quot {
                    self.check_quot_header_pin(decl_name, pin, budget)?;
                }
            }
        } else if is_axiom {
            return Err(HashError::ForbiddenAxiom(decl_name));
        }
        Ok(())
    }

    /// Verify a `Kind::Quot` pin's full `INFO_QUOT(u, ty)` digest in addition to `ADDR_QUOT(kind, eq)`.
    fn check_quot_header_pin(
        &mut self,
        decl_name: Name,
        pin: pins::PinId,
        budget: &mut Budget,
    ) -> Result<()> {
        let Some(expected_info) = pin.quot_info() else {
            return Err(HashError::PinMismatch(pin));
        };
        let d = self.decl(decl_name)?;
        let Kind::Quot(kind_str) = &d.kind else {
            return Err(HashError::PinMismatch(pin));
        };
        let kind_id = quot_kind_id(kind_str).ok_or(HashError::MalformedDeclaration(decl_name))?;
        let eq = self.eq_name.ok_or(HashError::UnknownConstant(decl_name))?;
        let eq_addr = self
            .addresses
            .get(&eq)
            .copied()
            .ok_or(HashError::UnknownConstant(eq))?;
        let ty_digest = self.hash_expr(d.ty, &d.params, budget)?;
        let pkg = encoding::quot_package(&eq_addr);
        let actual_info =
            encoding::quot_member(&pkg, kind_id, d.params.len() as u64, &ty_digest)?.info;
        if actual_info != expected_info {
            return Err(HashError::PinMismatch(pin));
        }
        Ok(())
    }

    /// Direct constant dependencies bound by the address of `unit`, excluding members of `unit`'s own block.
    fn dependencies(
        &self,
        unit: Name,
        use_implicit_pins: bool,
        implicit_pins: ImplicitPins,
        budget: &mut Budget,
    ) -> Result<Vec<Name>> {
        let d = self.decl(unit)?;
        check_safe(d)?;
        match &d.kind {
            Kind::Axiom => {
                self.collect_constants_for_roots(&[d.ty], use_implicit_pins, implicit_pins, budget)
            }
            Kind::Definition { value, .. } => self.collect_constants_for_roots(
                &[d.ty, *value],
                use_implicit_pins,
                implicit_pins,
                budget,
            ),
            Kind::Opaque => match d.identity.as_deref() {
                Some(Identity::Body { theorem: true, .. }) | Some(Identity::Theorem { .. }) => self
                    .collect_constants_for_roots(&[d.ty], use_implicit_pins, implicit_pins, budget),
                Some(Identity::Body { value, theorem: false }) => self
                    .collect_constants_for_roots(
                        &[d.ty, *value],
                        use_implicit_pins,
                        implicit_pins,
                        budget,
                    ),
                _ => Err(HashError::MissingIdentity(d.name)),
            },
            Kind::Quot(kind_str) => {
                let mut found = self.collect_constants_for_roots(
                    &[d.ty],
                    use_implicit_pins,
                    implicit_pins,
                    budget,
                )?;
                let eq = self.eq_name.ok_or(HashError::UnknownConstant(d.name))?;
                found.push(eq);
                if kind_str == "lift" && use_implicit_pins {
                    let qmk = implicit_pins
                        .quot_mk
                        .ok_or(HashError::PinMismatch(pins::PinId::QuotMk))?;
                    found.push(qmk);
                }
                found.sort_unstable();
                found.dedup();
                Ok(found)
            }
            Kind::Inductive { .. } => {
                self.block_dependencies(unit, use_implicit_pins, implicit_pins, budget)
            }
            Kind::Constructor { .. } | Kind::Recursor { .. } => {
                Err(HashError::MalformedDeclaration(unit))
            }
        }
    }

    fn block_dependencies(
        &self,
        unit: Name,
        use_implicit_pins: bool,
        implicit_pins: ImplicitPins,
        budget: &mut Budget,
    ) -> Result<Vec<Name>> {
        let members = self.block_members(unit)?;
        let mut own: FxHashSet<Name> = FxHashSet::default();
        let mut seen: FxHashSet<Expr> = FxHashSet::default();
        let mut stack: Vec<Expr> = Vec::new();
        let mut raw_found: Vec<Name> = Vec::new();
        let mut saw_nat = false;
        let mut saw_str = false;
        let mut i = 0;
        while i < members.len() {
            let member_name = members[i].name;
            self.collect_member_constants(
                member_name,
                &mut own,
                &mut seen,
                &mut stack,
                &mut raw_found,
                &mut saw_nat,
                &mut saw_str,
                budget,
            )?;
            i += 1;
        }
        if use_implicit_pins {
            push_literal_pins(&mut raw_found, saw_nat, saw_str, implicit_pins)?;
        }
        let mut filtered = Vec::with_capacity(raw_found.len());
        let mut f = 0;
        while f < raw_found.len() {
            if !own.contains(&raw_found[f]) {
                filtered.push(raw_found[f]);
            }
            f += 1;
        }
        filtered.sort_unstable();
        filtered.dedup();
        Ok(filtered)
    }

    #[allow(clippy::too_many_arguments)]
    fn collect_member_constants(
        &self,
        member_name: Name,
        own: &mut FxHashSet<Name>,
        seen: &mut FxHashSet<Expr>,
        stack: &mut Vec<Expr>,
        found: &mut Vec<Name>,
        saw_nat: &mut bool,
        saw_str: &mut bool,
        budget: &mut Budget,
    ) -> Result<()> {
        let c = self.decl(member_name)?;
        check_safe(c)?;
        own.insert(c.name);
        self.collect_expr_constants(c.ty, seen, stack, found, saw_nat, saw_str, budget)?;
        if let Kind::Recursor { rules, .. } = &c.kind {
            let mut r = 0;
            while r < rules.len() {
                found.push(rules[r].ctor);
                self.collect_expr_constants(
                    rules[r].rhs,
                    seen,
                    stack,
                    found,
                    saw_nat,
                    saw_str,
                    budget,
                )?;
                r += 1;
            }
        }
        Ok(())
    }

    fn collect_constants_for_roots(
        &self,
        roots: &[Expr],
        use_implicit_pins: bool,
        implicit_pins: ImplicitPins,
        budget: &mut Budget,
    ) -> Result<Vec<Name>> {
        let mut found = Vec::new();
        let mut seen: FxHashSet<Expr> = FxHashSet::default();
        let mut stack: Vec<Expr> = Vec::new();
        let mut saw_nat = false;
        let mut saw_str = false;
        let mut r = 0;
        while r < roots.len() {
            self.collect_expr_constants(
                roots[r],
                &mut seen,
                &mut stack,
                &mut found,
                &mut saw_nat,
                &mut saw_str,
                budget,
            )?;
            r += 1;
        }
        if use_implicit_pins {
            push_literal_pins(&mut found, saw_nat, saw_str, implicit_pins)?;
        }
        found.sort_unstable();
        found.dedup();
        Ok(found)
    }

    #[allow(clippy::too_many_arguments)]
    fn collect_expr_constants(
        &self,
        root: Expr,
        seen: &mut FxHashSet<Expr>,
        stack: &mut Vec<Expr>,
        found: &mut Vec<Name>,
        saw_nat: &mut bool,
        saw_str: &mut bool,
        budget: &mut Budget,
    ) -> Result<()> {
        stack.push(root);
        let mut ticks = 0u32;
        while let Some(e) = stack.pop() {
            ticks = ticks.wrapping_add(1);
            if (ticks & 255) == 0 {
                poll_cancel(budget)?;
            }
            if !seen.insert(e) {
                continue;
            }
            match self.terms.view_node(e) {
                NodeView::Const(n, _) => found.push(n),
                NodeView::Proj(n, _, x) => {
                    found.push(n);
                    stack.push(x);
                }
                NodeView::App(a, b) | NodeView::Lam(a, b) | NodeView::Pi(a, b) => {
                    stack.push(a);
                    stack.push(b);
                }
                NodeView::Let(a, v, b) => {
                    stack.push(a);
                    stack.push(v);
                    stack.push(b);
                }
                NodeView::Nat => *saw_nat = true,
                NodeView::Str => *saw_str = true,
                NodeView::Bound(_) | NodeView::Free(_) | NodeView::Sort(_) => {}
            }
        }
        Ok(())
    }

    /// Compute and record the addresses of `unit` (all dependencies are already in `self.addresses`).
    fn define(&mut self, unit: Name, budget: &mut Budget) -> Result<()> {
        let d = self.decl(unit)?;
        if matches!(d.kind, Kind::Inductive { .. }) {
            return self.define_block(unit, budget);
        }
        let name_digest = self.hash_name_with_budget(unit, budget)?;
        self.record_decl_name(unit, name_digest)?;
        let u = d.params.len() as u64;
        let ty_digest = self.hash_expr(d.ty, &d.params, budget)?;
        let addr = match &d.kind {
            Kind::Axiom => encoding::axiom(u, &name_digest, &ty_digest)?.address,
            Kind::Definition { value, .. } => {
                let val_digest = self.hash_expr(*value, &d.params, budget)?;
                encoding::definition(u, &name_digest, &ty_digest, &val_digest)?.address
            }
            Kind::Opaque => match d.identity.as_deref() {
                Some(Identity::Body { theorem: true, .. }) | Some(Identity::Theorem { .. }) => {
                    encoding::theorem(u, &name_digest, &ty_digest)?.address
                }
                Some(Identity::Body { value, theorem: false }) => {
                    let val_digest = self.hash_expr(*value, &d.params, budget)?;
                    encoding::opaque(u, &name_digest, &ty_digest, &val_digest)?.address
                }
                _ => return Err(HashError::MissingIdentity(unit)),
            },
            Kind::Quot(kind_str) => {
                let kind_id = quot_kind_id(kind_str).ok_or(HashError::MalformedDeclaration(unit))?;
                let eq = self.eq_name.ok_or(HashError::UnknownConstant(unit))?;
                let eq_addr = self
                    .addresses
                    .get(&eq)
                    .copied()
                    .ok_or(HashError::UnknownConstant(eq))?;
                let pkg = encoding::quot_package(&eq_addr);
                encoding::quot_member(&pkg, kind_id, u, &ty_digest)?.address
            }
            Kind::Inductive { .. } | Kind::Constructor { .. } | Kind::Recursor { .. } => {
                return Err(HashError::MalformedDeclaration(unit));
            }
        };
        self.addresses.insert(unit, addr);
        Ok(())
    }

    /// Look up the pre-captured recursor `Name`s of the block starting at `first` (`all[0]`), in order:
    /// `all[0].rec, ..., all[m-1].rec, all[0].rec_1, ..., all[0].rec_nested`.
    fn lookup_block_recursors(&self, first: Name, all: &[Name], nested: usize) -> Result<Vec<Name>> {
        let recs = self
            .block_recursors
            .get(&first)
            .ok_or(HashError::MalformedDeclaration(first))?;
        if recs.len() != all.len() + nested {
            return Err(HashError::MalformedDeclaration(first));
        }
        Ok(recs.clone())
    }

    /// Collect all members of the inductive block whose first type is `first`, ordered by ascending `(role, i, j)`.
    fn block_members(&self, first: Name) -> Result<Vec<BlockMember>> {
        let (all, nested) = {
            let first_decl = self.decl(first)?;
            let Kind::Inductive { all, nested, .. } = &first_decl.kind else {
                return Err(HashError::MalformedDeclaration(first));
            };
            (all.clone(), *nested)
        };
        if all.is_empty() || all[0] != first {
            return Err(HashError::MalformedDeclaration(first));
        }
        let rec_names = self.lookup_block_recursors(first, &all, nested)?;
        let mut types = Vec::with_capacity(all.len());
        let mut ctors = Vec::new();
        let mut i = 0;
        while i < all.len() {
            let ind_name = all[i];
            let (ind_decl_name, own_ctors) = {
                let ind_decl = self.decl(ind_name)?;
                let Kind::Inductive { ctors: own_ctors, .. } = &ind_decl.kind else {
                    return Err(HashError::MalformedDeclaration(ind_name));
                };
                (ind_decl.name, own_ctors.clone())
            };
            types.push(BlockMember {
                role: role::INDUCTIVE,
                i: i as u64,
                j: 0,
                name: ind_decl_name,
            });
            self.push_block_ctors(&own_ctors, i as u64, &mut ctors)?;
            i += 1;
        }
        let mut recs = Vec::with_capacity(rec_names.len());
        self.push_block_recs(&rec_names, &mut recs)?;
        let mut out = Vec::with_capacity(types.len() + ctors.len() + recs.len());
        out.extend(types);
        out.extend(ctors);
        out.extend(recs);
        Ok(out)
    }

    fn push_block_recs(&self, rec_names: &[Name], recs: &mut Vec<BlockMember>) -> Result<()> {
        let mut r = 0;
        while r < rec_names.len() {
            let rec_name = rec_names[r];
            let rec_decl = self.decl(rec_name)?;
            if !matches!(rec_decl.kind, Kind::Recursor { .. }) {
                return Err(HashError::MalformedDeclaration(rec_name));
            }
            recs.push(BlockMember {
                role: role::RECURSOR,
                i: r as u64,
                j: 0,
                name: rec_decl.name,
            });
            r += 1;
        }
        Ok(())
    }

    fn push_block_ctors(
        &self,
        own_ctors: &[Name],
        type_idx: u64,
        ctors: &mut Vec<BlockMember>,
    ) -> Result<()> {
        let mut j = 0;
        while j < own_ctors.len() {
            let ctor_name = own_ctors[j];
            let ctor_decl = self.decl(ctor_name)?;
            if !matches!(ctor_decl.kind, Kind::Constructor { .. }) {
                return Err(HashError::MalformedDeclaration(ctor_name));
            }
            ctors.push(BlockMember {
                role: role::CONSTRUCTOR,
                i: type_idx,
                j: j as u64,
                name: ctor_decl.name,
            });
            j += 1;
        }
        Ok(())
    }

    /// Hash an entire inductive block (including nested blocks) and record every member's address.
    fn define_block(&mut self, first: Name, budget: &mut Budget) -> Result<()> {
        let members = self.block_members(first)?;
        let structure = self.build_block_structure(first, &members, budget)?;
        let iface_root = self.build_block_interface(&members, budget)?;
        let block_addr = encoding::bind_block(&structure, &iface_root);
        self.record_block_addresses(&block_addr, &members)
    }

    fn build_block_structure(
        &mut self,
        first: Name,
        members: &[BlockMember],
        budget: &mut Budget,
    ) -> Result<Digest> {
        let mut type_indices: FxHashMap<Name, u64> = FxHashMap::default();
        let mut num_types = 0usize;
        let mut i = 0;
        while i < members.len() {
            if members[i].role == role::INDUCTIVE {
                type_indices.insert(members[i].name, members[i].i);
                num_types += 1;
            }
            i += 1;
        }
        let no_members: FxHashMap<Name, Digest> = FxHashMap::default();
        let mut spec_names: Vec<Digest> = Vec::with_capacity(num_types);
        let mut spec_tys: Vec<Digest> = Vec::with_capacity(num_types);
        let mut spec_ctors: Vec<Vec<(Digest, Digest)>> = Vec::with_capacity(num_types);
        let mut i = 0;
        while i < members.len() {
            self.define_block_spec_member(
                members[i],
                &type_indices,
                &no_members,
                &mut spec_names,
                &mut spec_tys,
                &mut spec_ctors,
                budget,
            )?;
            i += 1;
        }
        let mut specs = Vec::with_capacity(num_types);
        let mut t = 0;
        while t < num_types {
            specs.push(encoding::ind_spec(
                &spec_names[t],
                &spec_tys[t],
                &spec_ctors[t],
            )?);
            t += 1;
        }
        let first_decl = self.decl(members[0].name)?;
        let Kind::Inductive { params: num_params, .. } = first_decl.kind else {
            return Err(HashError::MalformedDeclaration(first));
        };
        encoding::block_structure(first_decl.params.len() as u64, num_params as u64, &specs)
    }

    fn build_block_interface(
        &mut self,
        members: &[BlockMember],
        budget: &mut Budget,
    ) -> Result<Digest> {
        let no_types: FxHashMap<Name, u64> = FxHashMap::default();
        let mut references: FxHashMap<Name, Digest> = FxHashMap::default();
        let mut i = 0;
        while i < members.len() {
            let m = members[i];
            references.insert(m.name, encoding::member_reference(m.role, m.i, m.j)?);
            i += 1;
        }
        let mut interfaces = Vec::with_capacity(members.len());
        let mut i = 0;
        while i < members.len() {
            let m = members[i];
            let rel_info = self.relative_member_info(m.name, &no_types, &references, budget)?;
            interfaces.push(encoding::member_interface(m.role, m.i, m.j, &rel_info)?);
            i += 1;
        }
        encoding::interface_root(&interfaces)
    }

    fn record_block_addresses(
        &mut self,
        block_addr: &Digest,
        members: &[BlockMember],
    ) -> Result<()> {
        let mut i = 0;
        while i < members.len() {
            let m = members[i];
            let addr = encoding::member_address(block_addr, m.role, m.i, m.j)?;
            self.addresses.insert(m.name, addr);
            i += 1;
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn define_block_spec_member(
        &mut self,
        m: BlockMember,
        type_indices: &FxHashMap<Name, u64>,
        no_members: &FxHashMap<Name, Digest>,
        spec_names: &mut Vec<Digest>,
        spec_tys: &mut Vec<Digest>,
        spec_ctors: &mut Vec<Vec<(Digest, Digest)>>,
        budget: &mut Budget,
    ) -> Result<()> {
        let d = self.decl(m.name)?;
        let name_digest = self.hash_name_with_budget(d.name, budget)?;
        self.record_decl_name(d.name, name_digest)?;
        if m.role == role::INDUCTIVE {
            let ty_digest =
                self.hash_expr_with_own(d.ty, &d.params, type_indices, no_members, budget)?;
            spec_names.push(name_digest);
            spec_tys.push(ty_digest);
            spec_ctors.push(Vec::new());
        } else if m.role == role::CONSTRUCTOR {
            let ty_digest =
                self.hash_expr_with_own(d.ty, &d.params, type_indices, no_members, budget)?;
            spec_ctors[m.i as usize].push((name_digest, ty_digest));
        }
        Ok(())
    }

    fn relative_member_info(
        &mut self,
        name: Name,
        no_types: &FxHashMap<Name, u64>,
        references: &FxHashMap<Name, Digest>,
        budget: &mut Budget,
    ) -> Result<Digest> {
        let d = self.decl(name)?;
        let name_digest = self.hash_name_with_budget(d.name, budget)?;
        let u = d.params.len() as u64;
        let ty_digest = self.hash_expr_with_own(d.ty, &d.params, no_types, references, budget)?;
        match &d.kind {
            Kind::Inductive {
                params,
                indices,
                ctors,
                recursive,
                ..
            } => encoding::inductive_info(
                &name_digest,
                u,
                *params as u64,
                *indices as u64,
                ctors.len() as u64,
                *recursive,
                &ty_digest,
            ),
            Kind::Constructor { params, fields, .. } => {
                encoding::constructor_info(&name_digest, u, *params as u64, *fields as u64, &ty_digest)
            }
            Kind::Recursor {
                params,
                indices,
                motives,
                minors,
                rules,
                k,
                ..
            } => {
                let mut rule_digests = Vec::with_capacity(rules.len());
                let mut i = 0;
                while i < rules.len() {
                    let r = &rules[i];
                    let ctor_ref = self.ref_address(r.ctor, references)?;
                    let rhs_digest =
                        self.hash_expr_with_own(r.rhs, &d.params, no_types, references, budget)?;
                    rule_digests.push(encoding::rec_rule(&ctor_ref, r.nfields as u64, &rhs_digest)?);
                    i += 1;
                }
                encoding::recursor_info(
                    &name_digest,
                    u,
                    *params as u64,
                    *indices as u64,
                    *motives as u64,
                    *minors as u64,
                    *k,
                    &ty_digest,
                    &rule_digests,
                )
            }
            _ => Err(HashError::MalformedDeclaration(d.name)),
        }
    }

    fn ref_address(&self, n: Name, own_members: &FxHashMap<Name, Digest>) -> Result<Digest> {
        if let Some(&d) = own_members.get(&n) {
            return Ok(d);
        }
        self.addresses
            .get(&n)
            .copied()
            .ok_or(HashError::UnknownConstant(n))
    }

    /// Hash a universe level `root` iteratively under ordered parameter list `lparams`, polling `budget`.
    fn hash_level(
        &mut self,
        root: Level,
        lparams: &[Name],
        poly_idx: usize,
        budget: &mut Budget,
    ) -> Result<Digest> {
        if let Some(&d) = self.poly_caches[poly_idx].levels.get(&root) {
            return Ok(d);
        }
        let mut stack: Vec<(Level, bool)> = vec![(root, false)];
        let mut ticks = 0u32;
        while let Some((l, ready)) = stack.pop() {
            ticks = ticks.wrapping_add(1);
            if (ticks & 255) == 0 {
                poll_cancel(budget)?;
            }
            if self.poly_caches[poly_idx].levels.contains_key(&l) {
                continue;
            }
            let node = self.terms.u.levels[l as usize];
            if !ready {
                stack.push((l, true));
                match node {
                    Univ::Succ(a) => stack.push((a, false)),
                    Univ::Max(a, b) | Univ::IMax(a, b) => {
                        stack.push((b, false));
                        stack.push((a, false));
                    }
                    Univ::Zero | Univ::Param(_) => {}
                }
                continue;
            }
            let d = match node {
                Univ::Zero => encoding::level_zero(),
                Univ::Succ(a) => {
                    let da = self.poly_caches[poly_idx].levels[&a];
                    encoding::level_succ(&da)
                }
                Univ::Max(a, b) => {
                    let levels = &self.poly_caches[poly_idx].levels;
                    encoding::level_max(&levels[&a], &levels[&b])
                }
                Univ::IMax(a, b) => {
                    let levels = &self.poly_caches[poly_idx].levels;
                    encoding::level_imax(&levels[&a], &levels[&b])
                }
                Univ::Param(p) => {
                    let pos = find_param(lparams, p).ok_or(HashError::UnboundLevelParam(p))?;
                    encoding::level_param(pos as u64)?
                }
            };
            self.poly_caches[poly_idx].levels.insert(l, d);
        }
        Ok(self.poly_caches[poly_idx].levels[&root])
    }

    fn hash_level_list(
        &mut self,
        levels: &[Level],
        lparams: &[Name],
        poly_idx: usize,
        budget: &mut Budget,
    ) -> Result<Digest> {
        let mut digests = Vec::with_capacity(levels.len());
        let mut i = 0;
        while i < levels.len() {
            if (i & 255) == 0 {
                poll_cancel(budget)?;
            }
            digests.push(self.hash_level(levels[i], lparams, poly_idx, budget)?);
            i += 1;
        }
        encoding::level_list(&digests)
    }

    /// Iteratively hash expression `root` under `lparams` in normal (non-block-relative) mode.
    fn hash_expr(&mut self, root: Expr, lparams: &[Name], budget: &mut Budget) -> Result<Digest> {
        let no_types: FxHashMap<Name, u64> = FxHashMap::default();
        let no_members: FxHashMap<Name, Digest> = FxHashMap::default();
        self.hash_expr_with_own(root, lparams, &no_types, &no_members, budget)
    }

    /// Iteratively hash expression `root` under `lparams` and block-relative maps.
    ///
    /// Only expressions that do not touch `own_types`/`own_members` enter the shared
    /// `mono_exprs`/`poly_caches` tables; block-relative subterms stay in the local `own_terms` map.
    fn hash_expr_with_own(
        &mut self,
        root: Expr,
        lparams: &[Name],
        own_types: &FxHashMap<Name, u64>,
        own_members: &FxHashMap<Name, Digest>,
        budget: &mut Budget,
    ) -> Result<Digest> {
        let poly_idx = self.poly_cache_index(lparams);
        let mut own_terms: FxHashMap<Expr, Digest> = FxHashMap::default();
        if let Some(hit) = self.lookup_expr(root, poly_idx, &own_terms) {
            return Ok(hit);
        }
        let mut stack: Vec<(Expr, bool)> = vec![(root, false)];
        let mut ticks = 0u32;
        while let Some((id, ready)) = stack.pop() {
            ticks = ticks.wrapping_add(1);
            if (ticks & 255) == 0 {
                poll_cancel(budget)?;
            }
            if self.lookup_expr(id, poly_idx, &own_terms).is_some() {
                continue;
            }
            let view = self.terms.view_node(id);
            if !ready {
                stack.push((id, true));
                push_expr_children(view, &mut stack);
                continue;
            }
            let (digest, touches_own) = self.hash_expr_ready(
                id,
                view,
                lparams,
                poly_idx,
                own_types,
                own_members,
                &own_terms,
                budget,
            )?;
            if touches_own {
                own_terms.insert(id, digest);
            } else if !self.terms.polymorphic_at(id) {
                self.mono_exprs.insert(id, digest);
            } else {
                self.poly_caches[poly_idx].exprs.insert(id, digest);
            }
        }
        self.lookup_expr(root, poly_idx, &own_terms)
            .ok_or(HashError::MalformedDeclaration(0))
    }

    #[allow(clippy::too_many_arguments)]
    fn hash_expr_ready(
        &mut self,
        id: Expr,
        view: NodeView,
        lparams: &[Name],
        poly_idx: usize,
        own_types: &FxHashMap<Name, u64>,
        own_members: &FxHashMap<Name, Digest>,
        own_terms: &FxHashMap<Expr, Digest>,
        budget: &mut Budget,
    ) -> Result<(Digest, bool)> {
        match view {
            NodeView::Bound(i) => Ok((encoding::expr_bvar(i as u64)?, false)),
            NodeView::Free(_) => Err(HashError::FreeVariable),
            NodeView::Sort(l) => {
                let dl = self.hash_level(l, lparams, poly_idx, budget)?;
                Ok((encoding::expr_sort(&dl), false))
            }
            NodeView::Const(n, empty_levels) => {
                let us = if empty_levels {
                    encoding::level_list(&[])?
                } else {
                    let args = self.terms.const_universe_args(id);
                    self.hash_level_list(&args, lparams, poly_idx, budget)?
                };
                let touches = own_types.contains_key(&n) || own_members.contains_key(&n);
                let d = if let Some(&type_idx) = own_types.get(&n) {
                    encoding::expr_self(type_idx, &us)?
                } else {
                    encoding::expr_const(&self.ref_address(n, own_members)?, &us)
                };
                Ok((d, touches))
            }
            NodeView::App(f, a) => {
                let df = self
                    .lookup_expr(f, poly_idx, own_terms)
                    .ok_or(HashError::MalformedDeclaration(0))?;
                let da = self
                    .lookup_expr(a, poly_idx, own_terms)
                    .ok_or(HashError::MalformedDeclaration(0))?;
                let touches = !own_terms.is_empty()
                    && (own_terms.contains_key(&f) || own_terms.contains_key(&a));
                Ok((encoding::expr_app(&df, &da), touches))
            }
            NodeView::Lam(t, b) => {
                let dt = self
                    .lookup_expr(t, poly_idx, own_terms)
                    .ok_or(HashError::MalformedDeclaration(0))?;
                let db = self
                    .lookup_expr(b, poly_idx, own_terms)
                    .ok_or(HashError::MalformedDeclaration(0))?;
                let touches = !own_terms.is_empty()
                    && (own_terms.contains_key(&t) || own_terms.contains_key(&b));
                Ok((encoding::expr_lam(&dt, &db), touches))
            }
            NodeView::Pi(t, b) => {
                let dt = self
                    .lookup_expr(t, poly_idx, own_terms)
                    .ok_or(HashError::MalformedDeclaration(0))?;
                let db = self
                    .lookup_expr(b, poly_idx, own_terms)
                    .ok_or(HashError::MalformedDeclaration(0))?;
                let touches = !own_terms.is_empty()
                    && (own_terms.contains_key(&t) || own_terms.contains_key(&b));
                Ok((encoding::expr_pi(&dt, &db), touches))
            }
            NodeView::Let(t, v, b) => {
                let dt = self
                    .lookup_expr(t, poly_idx, own_terms)
                    .ok_or(HashError::MalformedDeclaration(0))?;
                let dv = self
                    .lookup_expr(v, poly_idx, own_terms)
                    .ok_or(HashError::MalformedDeclaration(0))?;
                let db = self
                    .lookup_expr(b, poly_idx, own_terms)
                    .ok_or(HashError::MalformedDeclaration(0))?;
                let touches = !own_terms.is_empty()
                    && (own_terms.contains_key(&t)
                        || own_terms.contains_key(&v)
                        || own_terms.contains_key(&b));
                Ok((encoding::expr_let(&dt, &dv, &db), touches))
            }
            NodeView::Proj(n, idx, x) => {
                if own_types.contains_key(&n) {
                    return Err(HashError::SelfProjection(n));
                }
                let dx = self
                    .lookup_expr(x, poly_idx, own_terms)
                    .ok_or(HashError::MalformedDeclaration(n))?;
                let touches = own_members.contains_key(&n)
                    || (!own_terms.is_empty() && own_terms.contains_key(&x));
                let s_addr = self.ref_address(n, own_members)?;
                Ok((encoding::expr_proj(&s_addr, idx as u64, &dx)?, touches))
            }
            NodeView::Nat => Ok((encoding::expr_nat(self.terms.nat_literal(id))?, false)),
            NodeView::Str => Ok((encoding::expr_str(self.terms.str_literal(id))?, false)),
        }
    }

    #[inline(always)]
    fn lookup_expr(
        &self,
        id: Expr,
        poly_idx: usize,
        own_terms: &FxHashMap<Expr, Digest>,
    ) -> Option<Digest> {
        if !own_terms.is_empty()
            && let Some(&v) = own_terms.get(&id)
        {
            return Some(v);
        }
        if !self.terms.polymorphic_at(id) {
            return self.mono_exprs.get(&id).copied();
        }
        self.poly_caches[poly_idx].exprs.get(&id).copied()
    }
}

fn poll_cancel(budget: &mut Budget) -> Result<()> {
    match budget.check_cancel() {
        Ok(()) => Ok(()),
        Err(_) => Err(HashError::Cancelled),
    }
}

fn push_expr_children(view: NodeView, stack: &mut Vec<(Expr, bool)>) {
    match view {
        NodeView::App(a, b) | NodeView::Lam(a, b) | NodeView::Pi(a, b) => {
            stack.push((b, false));
            stack.push((a, false));
        }
        NodeView::Let(t, v, b) => {
            stack.push((b, false));
            stack.push((v, false));
            stack.push((t, false));
        }
        NodeView::Proj(_, _, x) => {
            stack.push((x, false));
        }
        NodeView::Bound(_)
        | NodeView::Free(_)
        | NodeView::Sort(_)
        | NodeView::Const(..)
        | NodeView::Nat
        | NodeView::Str => {}
    }
}

fn push_opt_pin_required(
    found: &mut Vec<Name>,
    handle: Option<Name>,
    pin: pins::PinId,
) -> Result<()> {
    let h = handle.ok_or(HashError::PinMismatch(pin))?;
    found.push(h);
    Ok(())
}

fn push_literal_pins(
    found: &mut Vec<Name>,
    saw_nat: bool,
    saw_str: bool,
    implicit_pins: ImplicitPins,
) -> Result<()> {
    if saw_str {
        push_opt_pin_required(found, implicit_pins.string, pins::PinId::String)?;
        push_opt_pin_required(found, implicit_pins.string_of_list, pins::PinId::StringOfList)?;
        push_opt_pin_required(found, implicit_pins.list_nil, pins::PinId::ListNil)?;
        push_opt_pin_required(found, implicit_pins.list_cons, pins::PinId::ListCons)?;
        push_opt_pin_required(found, implicit_pins.char_ty, pins::PinId::Char)?;
        push_opt_pin_required(found, implicit_pins.char_of_nat, pins::PinId::CharOfNat)?;
        push_opt_pin_required(found, implicit_pins.nat, pins::PinId::Nat)?;
    } else if saw_nat {
        push_opt_pin_required(found, implicit_pins.nat, pins::PinId::Nat)?;
    }
    Ok(())
}

fn decl_name_equals_parts(
    env: &Environment,
    original_names: &FxHashMap<Name, Name>,
    n: Name,
    claim_name: &[NamePart],
) -> Result<bool> {
    let mut cur = n;
    let mut idx = claim_name.len();
    loop {
        let target = match original_names.get(&cur) {
            Some(&orig) => orig,
            None => cur,
        };
        if (target as usize) >= env.name_keys().len() {
            return Err(HashError::UnknownConstant(cur));
        }
        match match_name_key_step(env.name_key(target), claim_name, idx) {
            StepMatch::Done => return Ok(true),
            StepMatch::Mismatch => return Ok(false),
            StepMatch::Next(pre) => {
                idx -= 1;
                cur = pre;
            }
        }
    }
}

fn match_name_key_step(key: &NameKey, claim_name: &[NamePart], idx: usize) -> StepMatch {
    match key {
        NameKey::Root => {
            if idx == 0 {
                StepMatch::Done
            } else {
                StepMatch::Mismatch
            }
        }
        NameKey::Str(pre, s) => {
            if idx == 0 {
                return StepMatch::Mismatch;
            }
            match &claim_name[idx - 1] {
                NamePart::Str(cs) if cs.as_str() == s.as_ref() => StepMatch::Next(*pre),
                _ => StepMatch::Mismatch,
            }
        }
        NameKey::Num(pre, num) => {
            if idx == 0 {
                return StepMatch::Mismatch;
            }
            match &claim_name[idx - 1] {
                NamePart::Num(cn) if cn == num => StepMatch::Next(*pre),
                _ => StepMatch::Mismatch,
            }
        }
    }
}

fn claim_two_part_name(parts: &[NamePart]) -> Option<(&str, Option<&str>)> {
    if parts.len() == 1 {
        if let NamePart::Str(s) = &parts[0] {
            return Some((s.as_str(), None));
        }
    } else if parts.len() == 2 {
        if let (NamePart::Str(s0), NamePart::Str(s1)) = (&parts[0], &parts[1]) {
            return Some((s0.as_str(), Some(s1.as_str())));
        }
    }
    None
}

fn hash_name_parts(parts: &[NamePart]) -> Result<Digest> {
    let mut d = encoding::name_anon();
    let mut i = 0;
    while i < parts.len() {
        d = match &parts[i] {
            NamePart::Str(s) => encoding::name_str(&d, s)?,
            NamePart::Num(n) => encoding::name_num(&d, n)?,
        };
        i += 1;
    }
    Ok(d)
}

fn check_safe(d: &Decl) -> Result<()> {
    if d.unsafe_ || d.partial {
        return Err(HashError::UnsafeDeclaration(d.name));
    }
    Ok(())
}

fn check_distinct_params(params: &[Name]) -> Result<()> {
    let mut i = 0;
    while i < params.len() {
        let mut j = i + 1;
        while j < params.len() {
            if params[i] == params[j] {
                return Err(HashError::UnboundLevelParam(params[j]));
            }
            j += 1;
        }
        i += 1;
    }
    Ok(())
}

fn find_param(lparams: &[Name], p: Name) -> Option<usize> {
    let mut i = 0;
    while i < lparams.len() {
        if lparams[i] == p {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn quot_kind_id(kind: &str) -> Option<u64> {
    match kind {
        "type" => Some(encoding::quot_kind::QUOT),
        "ctor" => Some(encoding::quot_kind::MK),
        "lift" => Some(encoding::quot_kind::LIFT),
        "ind" => Some(encoding::quot_kind::IND),
        _ => None,
    }
}
