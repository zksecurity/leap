//! Lean's `grind` attributes (`grind`, `grind!`, `grind?`, `grind!?`, `lia`, …; `mkGrindAttr`) in a file build.
//! Ports `Lean/Meta/Tactic/Grind/Attr.lean` + `EMatchTheorem.lean` + `Injective.lean` natively, emitting the
//! exact elaboration-data records stock writes (`TermElab.lean meta`'s `emitGrindEntries`). Interactive/rare paths
//! (`local`, `?` display, `hom`/`hom_pred`, bare `@[grind]` `TryThis` suggestions on theorems, non-default
//! `backward.grind.normalizer = false` / `checkInferPatternDiscrepancy` / `trace.grind.*`) delegate to Lean's handler.
#![forbid(unsafe_code)]
use super::Elab;
use super::grind_ematch::EMatchKind;
use super::instances::AttrKind;
use crate::core::Core;
use crate::env::Kind;
use crate::meta::{Ex, R, err};
use crate::name::Name;
use crate::syntax::Syntax;

/// Mirror of `Lean.Meta.Grind.AttrKind` (`Attr.lean:18`).
enum GrindAttrMod {
    Ematch(EMatchKind),
    Cases(bool),
    Intro,
    Infer,
    Ext,
    Symbol(u32),
    Inj,
    FunCC,
    Norm { post: bool, inv: bool },
    Unfold,
    Homo,
}

impl<C: Core> Elab<C> {
    fn parse_grind_mod(&mut self, modifier_opt: &Syntax) -> R<GrindAttrMod> {
        if modifier_opt.nargs() == 0 {
            return Ok(GrindAttrMod::Infer);
        }
        let mod_node = modifier_opt.arg(0);
        let inner = if self.m.st_ref().names.last_str(mod_node.kind()) == Some("grindMod") && mod_node.nargs() > 0 {
            mod_node.arg(0)
        } else {
            mod_node.clone()
        };
        let leaf = self.m.st_ref().names.last_str(inner.kind()).unwrap_or("");
        let has_gen = |idx: usize| inner.nargs() > idx && inner.arg(idx).nargs() > 0;
        Ok(match leaf {
            "grindEq" => GrindAttrMod::Ematch(EMatchKind::EqLhs(has_gen(1))),
            "grindEqRhs" => GrindAttrMod::Ematch(EMatchKind::EqRhs(has_gen(2))),
            "grindEqBoth" => GrindAttrMod::Ematch(EMatchKind::EqBoth(has_gen(3))),
            "grindEqBwd" => GrindAttrMod::Ematch(EMatchKind::EqBwd),
            "grindBwd" => GrindAttrMod::Ematch(EMatchKind::Bwd(has_gen(1))),
            "grindFwd" => GrindAttrMod::Ematch(EMatchKind::Fwd),
            "grindRL" => GrindAttrMod::Ematch(EMatchKind::RightLeft),
            "grindLR" => GrindAttrMod::Ematch(EMatchKind::LeftRight),
            "grindDef" => GrindAttrMod::Ematch(EMatchKind::Default(has_gen(1))),
            "grindGen" => GrindAttrMod::Ematch(EMatchKind::Default(true)),
            "grindUsr" => GrindAttrMod::Ematch(EMatchKind::User),
            "grindCases" => GrindAttrMod::Cases(false),
            "grindCasesEager" => GrindAttrMod::Cases(true),
            "grindIntro" => GrindAttrMod::Intro,
            "grindExt" => GrindAttrMod::Ext,
            "grindInj" => GrindAttrMod::Inj,
            "grindFunCC" => GrindAttrMod::FunCC,
            "grindUnfold" => GrindAttrMod::Unfold,
            "grindHom" | "grindHomFallback" | "grindHomPred" => GrindAttrMod::Homo,
            "grindNorm" => {
                let post = !(inner.nargs() > 1 && inner.arg(1).nargs() > 0 && inner.arg(1).has_atom("↓"));
                let inv = inner.nargs() > 2 && inner.arg(2).nargs() > 0;
                GrindAttrMod::Norm { post, inv }
            }
            "grindSym" => {
                if inner.nargs() < 2 {
                    return err("priority expected");
                }
                let p = self.priority(&inner.arg(1))?;
                GrindAttrMod::Symbol(p)
            }
            _ => {
                // Fallback for non-standard/macro-produced syntax: parse token sequence as before.
                let m = self.text(&mod_node);
                let toks: Vec<&str> = m.split_whitespace().collect();
                match toks.as_slice() {
                    ["="] => GrindAttrMod::Ematch(EMatchKind::EqLhs(false)),
                    ["=", "gen"] => GrindAttrMod::Ematch(EMatchKind::EqLhs(true)),
                    ["=_"] | ["=", "_"] => GrindAttrMod::Ematch(EMatchKind::EqRhs(false)),
                    ["=_", "gen"] | ["=", "_", "gen"] => GrindAttrMod::Ematch(EMatchKind::EqRhs(true)),
                    ["_=_"] | ["_", "=", "_"] => GrindAttrMod::Ematch(EMatchKind::EqBoth(false)),
                    ["_=_", "gen"] | ["_", "=", "_", "gen"] => GrindAttrMod::Ematch(EMatchKind::EqBoth(true)),
                    ["←="] | ["←", "="] | ["<-="] | ["<-", "="] => GrindAttrMod::Ematch(EMatchKind::EqBwd),
                    ["→"] | ["->"] => GrindAttrMod::Ematch(EMatchKind::Fwd),
                    ["←"] | ["<-"] => GrindAttrMod::Ematch(EMatchKind::Bwd(false)),
                    ["←", "gen"] | ["<-", "gen"] => GrindAttrMod::Ematch(EMatchKind::Bwd(true)),
                    ["=>"] | ["⇒"] => GrindAttrMod::Ematch(EMatchKind::LeftRight),
                    ["<="] | ["⇐"] => GrindAttrMod::Ematch(EMatchKind::RightLeft),
                    ["."] | ["·"] => GrindAttrMod::Ematch(EMatchKind::Default(false)),
                    [".", "gen"] | ["·", "gen"] => GrindAttrMod::Ematch(EMatchKind::Default(true)),
                    ["gen"] => GrindAttrMod::Ematch(EMatchKind::Default(true)),
                    ["usr"] => GrindAttrMod::Ematch(EMatchKind::User),
                    ["cases"] => GrindAttrMod::Cases(false),
                    ["cases", "eager"] => GrindAttrMod::Cases(true),
                    ["intro"] => GrindAttrMod::Intro,
                    ["ext"] => GrindAttrMod::Ext,
                    ["inj"] => GrindAttrMod::Inj,
                    ["funCC"] => GrindAttrMod::FunCC,
                    ["unfold"] => GrindAttrMod::Unfold,
                    ["hom"] | ["hom", "fallback"] | ["hom_pred"] => GrindAttrMod::Homo,
                    ["norm", rest @ ..] => GrindAttrMod::Norm {
                        post: !rest.contains(&"↓"),
                        inv: rest.contains(&"←") || rest.contains(&"<-"),
                    },
                    ["symbol", prio @ ..] => {
                        let p: u32 = match prio.join(" ").as_str() {
                            "default" => 1000,
                            "low" => 100,
                            "mid" => 500,
                            "high" => 10000,
                            s => s.parse().map_err(|_| Ex::error("priority expected"))?,
                        };
                        GrindAttrMod::Symbol(p)
                    }
                    _ => return err(format!("unexpected `grind` theorem kind: `{m}`")),
                }
            }
        })
    }

    /// A `grind`-family attribute `inst`, written `name`, on the constant `decl` (hook in `apply_attr`).
    pub(super) fn grind_attr(&mut self, decl: Name, inst: &Syntax, name: &str) -> R<()> {
        self.m.set_hidden(&[]);
        let kind = AttrKind::of(&inst.arg(0));
        let min_indexable = name.contains('!');
        let show_info = name.contains('?');
        let ext = name.trim_end_matches(['!', '?']);
        let attr_mod = match self.parse_grind_mod(&inst.arg(1).arg(1)) {
            Ok(m) => m,
            Err(e) if !e.is_runtime() && self.in_file => {
                return self.lean_meta_grind_attribute(decl, inst, name);
            }
            Err(e) => return Err(e),
        };

        // Delegate local attributes, `hom`/`hom_pred`, and `?` info display to Lean's handler.
        if kind == AttrKind::Local || matches!(attr_mod, GrindAttrMod::Homo) {
            return self.lean_meta_grind_attribute(decl, inst, name);
        }
        let is_pattern_or_inj = matches!(
            attr_mod,
            GrindAttrMod::Ematch(_) | GrindAttrMod::Intro | GrindAttrMod::Infer | GrindAttrMod::Inj
        );
        if is_pattern_or_inj {
            if show_info
                || !super::lean_meta::options::read_bool_option(self, "backward.grind.normalizer", true)
                || super::lean_meta::options::read_bool_option(self, "backward.grind.checkInferPatternDiscrepancy", false)
                || super::lean_meta::options::trace_enabled(self, "grind.ematch.pattern")
                || super::lean_meta::options::trace_enabled(self, "grind.debug.ematch.pattern")
                || super::lean_meta::options::trace_enabled(self, "grind.inj")
            {
                return self.lean_meta_grind_attribute(decl, inst, name);
            }
        }

        // Bare `@[grind]` on a non-inductive theorem/ctor/axiom emits `TryThis` suggestions unless
        // `backward.grind.inferPattern` is true; delegate that interactive path for exact TryThis + LSP info.
        // Run this classification inside `withoutExporting` so private theorems/inductives match stock (`Attr.lean:183`).
        let use_old_infer = super::lean_meta::options::read_bool_option(self, "backward.grind.inferPattern", false);
        if matches!(attr_mod, GrindAttrMod::Infer) && !use_old_infer {
            let needs_suggest = self.with_exporting(false, |me| {
                if me.grind_is_cases_candidate(decl, false).is_some() {
                    return Ok(false);
                }
                Ok(me.grind_was_originally_theorem(decl)?
                    || matches!(me.m.find(decl).map(|c| &c.kind), Some(Kind::Ctor { .. } | Kind::Axiom)))
            })?;
            if needs_suggest {
                return self.lean_meta_grind_attribute(decl, inst, name);
            }
        }

        let set = self.m.st().names.str(Name::ANON, ext);
        let scope = (kind == AttrKind::Scoped).then_some(self.command.scope.ns);
        let only_grind = |what: &str| {
            if ext == "grind" {
                Ok(())
            } else {
                err(format!("{what} must be set using the default `[grind]` attribute"))
            }
        };

        // `Norm` and `Unfold` emit directly through `grind_norm`/`grind_unfold` (which already
        // produce stock diagnostics natively and do not delegate after partial writes).
        match attr_mod {
            GrindAttrMod::Norm { post, inv } => {
                only_grind("normalizer")?;
                self.record_extra_mod_use_from_decl(decl, false)?;
                let norm_set = self.m.n("Lean.Meta.Grind.normExt");
                return self.with_exporting(false, |me| me.grind_norm(norm_set, decl, post, inv, kind));
            }
            GrindAttrMod::Unfold => {
                only_grind("declaration to unfold")?;
                self.record_extra_mod_use_from_decl(decl, false)?;
                let norm_set = self.m.n("Lean.Meta.Grind.normExt");
                return self.with_exporting(false, |me| me.grind_unfold(norm_set, decl, kind));
            }
            _ => {}
        }

        let barriers = self.realization_barriers.len();
        let saved_block = self.realizations_off.remove(&decl);
        if let Some(block) = saved_block.as_ref() {
            self.realization_barriers.push(block.clone());
        }
        let mut records = Vec::new();
        let res = self.with_exporting(false, |me| {
            match attr_mod {
                GrindAttrMod::Cases(eager) => {
                    let Some(ind_decl) = me.grind_is_cases_candidate(decl, eager) else {
                        let d = me.m.st_ref().names.display(decl);
                        return err(if eager {
                            format!("invalid `[grind cases eager]`, `{d}` is not a non-recursive inductive datatype or an alias for one")
                        } else {
                            format!("invalid `[grind cases]`, `{d}` is not an inductive datatype or an alias for one")
                        });
                    };
                    records.push(crate::record::Record::GrindCases { set, cases: ind_decl, eager, scope });
                    Ok(())
                }
                GrindAttrMod::Ext => {
                    let active = &me.command.scope.active;
                    let ext_thm = !me.command.scope.ext_erased(decl)
                        && (me.new_entries.iter().any(|r| {
                            matches!(r, crate::record::Record::Ext { name, scope, .. }
                                if *name == decl && scope.is_none_or(|ns| active.contains(&ns)))
                        }) || me.m.info().ext_theorems.iter().any(|(e, _)| {
                            e.name == decl && e.scope.is_none_or(|ns| active.contains(&ns))
                        }) || me.command.scope.local_ext.iter().any(|e| e.name == decl));
                    if !ext_thm && !me.m.info().structures.contains_key(&decl) {
                        return err(format!(
                            "invalid `[grind ext]`, `{}` is neither tagged with `[ext]` nor is a structure",
                            me.m.st_ref().names.display(decl)
                        ));
                    }
                    records.push(crate::record::Record::GrindExt { set, ext: decl, scope });
                    Ok(())
                }
                GrindAttrMod::FunCC => {
                    records.push(crate::record::Record::GrindFunCC { set, fun_cc: decl, scope });
                    Ok(())
                }
                GrindAttrMod::Symbol(prio) => {
                    only_grind("symbol priorities")?;
                    records.push(crate::record::Record::GrindSymbolPrio { name: decl, prio, scope });
                    Ok(())
                }
                GrindAttrMod::Ematch(EMatchKind::User) => {
                    err("the modifier `usr` is only relevant in parameters for `grind only`")
                }
                GrindAttrMod::Ematch(k) => {
                    let prios = me.grind_symbol_prios()?;
                    me.grind_add_ematch_attr(set, decl, scope, k, &prios, min_indexable, use_old_infer, &mut records)
                }
                GrindAttrMod::Intro => {
                    let Some(ctors) = me.grind_is_inductive_predicate(decl)? else {
                        return err(format!(
                            "invalid `[{ext} intro]`, `{}` is not an inductive predicate",
                            me.m.st_ref().names.display(decl)
                        ));
                    };
                    let prios = me.grind_symbol_prios()?;
                    for ctor in ctors {
                        me.grind_add_ematch_attr(set, ctor, scope, EMatchKind::Default(false), &prios, min_indexable, use_old_infer, &mut records)?;
                    }
                    Ok(())
                }
                GrindAttrMod::Infer => {
                    if let Some(ind_decl) = me.grind_is_cases_candidate(decl, false) {
                        records.push(crate::record::Record::GrindCases { set, cases: ind_decl, eager: false, scope });
                        if let Some(ctors) = me.grind_is_inductive_predicate(ind_decl)? {
                            let prios = me.grind_symbol_prios()?;
                            for ctor in ctors {
                                me.grind_add_ematch_attr(set, ctor, scope, EMatchKind::Default(false), &prios, min_indexable, use_old_infer, &mut records)?;
                            }
                        }
                        return Ok(());
                    }
                    let is_thm_ctor_ax = me.grind_was_originally_theorem(decl)?
                        || matches!(me.m.find(decl).map(|c| &c.kind), Some(Kind::Ctor { .. } | Kind::Axiom));
                    if !is_thm_ctor_ax {
                        if min_indexable {
                            return err("redundant modifier `!` in `grind` attribute");
                        }
                        me.grind_add_eq_attr(set, decl, scope, EMatchKind::Default(false), true, &mut records)
                    } else {
                        // `backward.grind.inferPattern = true` path.
                        let prios = me.grind_symbol_prios()?;
                        me.grind_add_ematch_attr(set, decl, scope, EMatchKind::Default(false), &prios, min_indexable, use_old_infer, &mut records)
                    }
                }
                GrindAttrMod::Inj => me.grind_add_injective_attr(set, decl, scope, &mut records),
                GrindAttrMod::Norm { .. } | GrindAttrMod::Unfold | GrindAttrMod::Homo => unreachable!("handled above"),
            }
        });
        self.realization_barriers.truncate(barriers);
        match res {
            Ok(()) => {
                // `Attr.lean:177`: record extra module use outside `withoutExporting`, then publish
                // all generated records atomically so a failed attribute never leaks logged entries.
                self.record_extra_mod_use_from_decl(decl, false)?;
                for rec in records {
                    self.pend_entry(rec);
                }
                Ok(())
            }
            Err(e) => {
                if !e.is_runtime() && self.in_file {
                    if let Some(block) = saved_block {
                        self.realizations_off.insert(decl, block);
                    }
                    self.lean_meta_grind_attribute(decl, inst, name)
                } else {
                    Err(e)
                }
            }
        }
    }
}
