//! Lean's `Meta/Match/SimpH`: the hypothesis `∀ xs, eqs → False` that an earlier alternative of a `match` does not match,
//! simplified by tactics on a goal of that type, whose local context has the variables and equations that are left.
use super::super::Elab;
use super::super::goal::FVarSubst;
use super::super::solve_overlap::Injections;
use crate::core::Core;
use crate::expr::{E, Expr};
use crate::meta::{MKind, R, Transparency, catch};
use rustc_hash::FxHashSet;
use std::collections::VecDeque;

/// Lean's `SimpH.State`.
struct State {
    /// The goal representing the hypothesis.
    g: u32,
    /// The pattern variables of the earlier alternative.
    xs: Vec<u32>,
    /// The equations to be processed.
    eqs: VecDeque<u32>,
    /// The simplified equations, in the order they were processed.
    eqs_new: Vec<u32>,
}

impl<C: Core> Elab<C> {
    /// Lean's `simpH?`: the simplified form of the hypothesis `h` with `num_eqs` equations, `None` when it is redundant.
    pub(in crate::elab) fn simp_h(&mut self, h: Expr, num_eqs: usize) -> R<Option<Expr>> {
        let saved = self.m.lctx();
        let r = self.with_transparency(Transparency::Default, |me| {
            let goal = me.m.new_mvar(h, MKind::SyntheticOpaque);
            let goal = me.mvar_id(goal);
            let Some(g) = me.simp_h_goal(goal, num_eqs)? else { return Ok(None) };
            Ok(Some(me.goal_type(g)))
        });
        self.m.set_lctx(saved);
        r
    }

    /// Lean's `simpH`.
    fn simp_h_goal(&mut self, g: u32, num_eqs: usize) -> R<Option<u32>> {
        let mut t = self.goal_type(g);
        let mut binders = 0;
        while let E::Pi(_, _, _, b) = self.m.st_ref().get(t) {
            t = b;
            binders += 1;
        }
        let g = self.mvar_cleanup(g, false)?;
        let (xs, g) = self.intro_n(g, binders - num_eqs, &[], false, false)?;
        let (eqs, g) = self.intro_n(g, num_eqs, &[], false, false)?;
        let mut s = State { g, xs, eqs: eqs.into(), eqs_new: Vec::new() };
        while let Some(eq) = s.eqs.pop_front() {
            if !self.simp_h_eq(&mut s, eq)? { return Ok(None); }
        }
        let (_, g) = self.revert(s.g, &s.eqs_new, false)?;
        // Only the variables that what is left depends on.
        let target = self.goal_type(g);
        let xs: Vec<u32> = s.xs.iter().rev().copied().filter(|&x| self.depends_on(target, x)).collect();
        Ok(Some(self.revert(g, &xs, false)?.1))
    }

    /// Lean's `processNextEq` for the equation `eq`: whether the hypothesis isn't redundant yet.
    fn simp_h_eq(&mut self, s: &mut State, eq: u32) -> R<bool> {
        self.goal_type(s.g);
        let ty = self.m.fdecl(eq).ty;
        if let Some((_, lhs, rhs)) = self.match_eq(ty)? {
            if self.m.is_def_eq(lhs, rhs)? {
                s.g = self.clear(s.g, eq)?;
                return Ok(true);
            }
            if self.close_if_distinct_float_lits(s.g, eq, lhs, rhs)? { return Ok(false); }
            if let E::FVar(x) = self.m.st_ref().get(rhs) && s.xs.contains(&x) {
                // `substRHS`: the variable replaced everywhere by the other side.
                let (sub, g) = self.subst_core(s.g, eq, true, FVarSubst::default(), false)?;
                s.g = g;
                s.xs.retain(|&y| y != x);
                let kept = |me: &mut Self, y: u32| {
                    let e = me.fsub_get(&sub, y);
                    if let E::FVar(z) = me.m.st_ref().get(e) { Some(z) } else { None }
                };
                s.xs = s.xs.iter().filter_map(|&y| kept(self, y)).collect();
                s.eqs = s.eqs.iter().filter_map(|&y| kept(self, y)).collect();
                s.eqs_new = s.eqs_new.iter().filter_map(|&y| kept(self, y)).collect();
                return Ok(true);
            }
        }
        if self.match_heq(ty)?.is_some() {
            let (eq_new, g) = self.heq_to_eq(s.g, eq)?;
            if g != s.g {
                s.g = g;
                s.eqs.push_front(eq_new);
                return Ok(true);
            }
            // It can still show that the hypothesis is redundant, by variables that are not in `xs`.
            if self.subst_vars_and_contradiction(s.g)? { return Ok(false); }
        }
        let saved = self.m.save();
        let g = s.g;
        let done = catch(self.injection(g, eq).map(Some), |_| Ok(None))?;
        match done {
            Some(None) => return Ok(false),
            Some(Some((eqs, g))) => {
                s.g = g;
                for &e in eqs.iter().rev() { s.eqs.push_front(e); }
            }
            None => {
                self.m.restore(saved);
                s.eqs_new.push(eq);
            }
        }
        Ok(true)
    }

    /// Lean's `trySubstVarsAndContradiction`: whether the goal closes once every variable that an equation determines is
    /// replaced and the equations between constructors are split. What it did is undone when it doesn't.
    fn subst_vars_and_contradiction(&mut self, g: u32) -> R<bool> {
        let saved = self.m.save();
        let lctx = self.m.lctx();
        let mut forbidden = FxHashSet::default();
        let mut g = g;
        let closed = loop {
            let step = self.subst_vars(g).and_then(|g| Ok((g, self.injections(g, &mut forbidden)?)));
            match step {
                Ok((_, Injections::Solved)) => break Ok(true),
                Ok((before, Injections::Subgoal(after))) if after == before => {
                    // `genDiseq := false, emptyType := false`.
                    break self.contradiction_with_opts(before, true, false, false);
                }
                Ok((_, Injections::Subgoal(after))) => g = after,
                Err(e) => break Err(e),
            }
        };
        if !matches!(closed, Ok(true)) {
            self.m.restore(saved);
            self.m.set_lctx(lctx);
        }
        closed
    }
}
