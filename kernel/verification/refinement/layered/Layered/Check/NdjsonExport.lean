import Layered.Check.ExportMetalean

/-!
# The Admission Premise of an Export Inductive Record

`inductive_add_export_metalean_sound` (`ExportMetalean.lean`) admits a safe block with supplied recursors
once the binding obligations of its logical entry hold for the run's intermediate states. `ExportIndAdmit`
states those obligations for every run of `inductive.add` from `input` to `out`, as the typed
`declareInductive` step states them (`hIndAdmit`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean Metalean.Checker.Value CategoryTheory
open Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- The binding obligations of a safe Export inductive record, for every run of `inductive.add` from `input`
to `out` (`inductive.rs:474-482`): the block is safe and not nested, and its logical entry `I`, binding table
`B₁` and target generation context `g₁` satisfy the obligations of `inductive_add_export_metalean_sound`. -/
def ExportIndAdmit (input out : parse.Input) (rows : U32 → Option env.Decl) (kn knOut : nbe.Known)
    (g₀ : GenContextC) (L₀ : LogicalWorld) {ι : IndSig} (I : Inductive L₀.ζ ι)
    (g₁ : GenContextC) (K₁ : U32 → Prop) (B₁ B₂ : BindingTable (L₀.E.snoc (.inductive I)) L₀.pre.step) :
    Prop :=
    ∀ (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor)
      (header : inductive.BlockHeader) (recs : alloc.vec.Vec inductive.Rec) (input1 input3 : parse.Input)
      (recnames : alloc.vec.Vec U32) (i0 : inductive.Ind),
      inductive.check_block input1 inds ctors header (.Export recs) = Result.ok (.Ok (), out) →
      header.names.val = inds.val.map (·.d.name) → input1 = { input with t := input1.t } →
      inds.val[0]? = some i0 → (∀ r ∈ recs.val, r.d.«partial» = false ∧ r.d.params.val.Nodup) →
      (blockNames inds.val ctors.val recs.val).Nodup →
      (∀ i ∈ inds.val, TermClosed input.t i.d.ty) → (∀ c ∈ ctors.val, TermClosed input.t c.d.ty) →
      (∀ rc ∈ recs.val, TermClosed input.t rc.d.ty ∧ ∀ np ni nm nmin rules k ind,
        rc.d.kind = .Recursor np ni nm nmin rules k ind → ∀ rule ∈ rules.val, TermClosed input.t rule.rhs) →
      recnames.val.Nodup → (∀ rn ∈ recnames.val, rn ∉ header.names.val ∧ ∀ c ∈ ctors.val, c.d.name ≠ rn) →
      (∀ i ∈ inds.val, i.d.unsafe_ = i0.d.unsafe_ ∧ i.params = header.np ∧ i.d.params.val = header.ps.val ∧
        i.all.val = header.names.val) →
      (∀ c ∈ ctors.val, c.d.unsafe_ = i0.d.unsafe_ ∧ c.d.params.val = header.ps.val ∧ c.params = header.np) →
      input3.t = input1.t → input3.checks = input1.checks →
      (∃ input1' : parse.Input, input1'.t = input1.t ∧ input1'.env = input1.env ∧ input1'.checks = input1.checks ∧
        inductive.reserved_recursor_names input1' (alloc.vec.Vec.deref header.names) = Result.ok (recnames, input3)) →
      ((∀ i ∈ inds.val, i.d.unsafe_ = false) ∧ (∀ c ∈ ctors.val, c.d.unsafe_ = false) ∧
      (∀ r ∈ recs.val, r.d.unsafe_ = false) ∧
        ∀ nst1 : inductive.Nested,
          (∃ (nst : inductive.Nested) (inp1' inp2_0 : parse.Input),
            inductive.Nested.new input3 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) =
              Result.ok (.Ok nst, inp1') ∧
            inductive.Nested.replace_ctors nst inp1' = Result.ok (.Ok (), nst1, inp2_0)) →
          -- Non-nested branch (`nst1.mapping.val = []`):
          (nst1.mapping.val = [] ∧
            ∀ (inp2 out4 : parse.Input) (decls : alloc.vec.Vec env.Decl)
              (recursive reflexive : Bool) (nested : Usize) (res : U32) (ils : alloc.vec.Vec U32),
            nested = 0#usize →
            inductive.generate_nested input3 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
              (alloc.vec.Vec.deref recnames) .Generated =
              Result.ok (.Ok (decls, recursive, reflexive, nested, res, ils), out4) →
            (∃ (nst : inductive.Nested) (inp1' : parse.Input),
              inductive.Nested.new input3 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) =
                Result.ok (.Ok nst, inp1') ∧
              inductive.Nested.replace_ctors nst inp1' = Result.ok (.Ok (), nst1, inp2)) →
            inductive.generate_inner inp2 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
              (alloc.vec.Vec.deref recnames) = Result.ok (.Ok (decls, recursive, reflexive, res, ils), out4) →
            inp2.env = input3.env →
            ArenaExtends input.t.scope.nodes inp2.t.scope.nodes →
            ArenaExtends input.t.u.levels inp2.t.u.levels →
            ArenaExtends input.env.names inp2.env.names →
            StoreOK inp2.t.u.levels inp2.t.scope → LevelArenaWF inp2.t.u.levels → InstOK inp2.t →
            EnvOK inp2.t inp2.env synthetic.Context.LIVE rows →
            nbe.Known.new inp2.env synthetic.Context.LIVE = Result.ok kn →
            StoreInvAt inp2.t inp2.env kn inp2.checks →
            NameTablesOK inp2.env →
            (∀ rn ∈ recnames.val, rn.val < arenaLen inp2.env.names ∧
              ∀ text, arenaCell inp2.env.names rn.val = some text → text ∉ reservedTexts) →
            -- Phase 1–3 certificates:
            (∀ (ck1 : check.Checker) (G1 : Ghost) (Δ1 : Ctx) (ul : Lvl) (params : alloc.vec.Vec U32)
                (pqs : List (U32 × RawTerm)) (names levels : alloc.vec.Vec U32) (ds : List env.Decl)
                (ck3 : check.Checker) (G3 : Ghost) (Δ3 : Ctx)
                (shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize))))
                (ck5 : check.Checker) (G5 : Ghost) (Δ5 : Ctx) (b : Bool) (t7 : term.Terms),
                Inv (engineWorld ck1.en) G1 Δ1 ck1.en →
                WorldExtends (staticWorld inp2.t inp2.env synthetic.Context.LIVE kn) (engineWorld ck1.en) →
                EnvOK ck1.en.t ck1.en.env ck1.en.context rows →
                (ck1.en.env = inp2.env ∧ ck3.en.env.name_map = inp2.env.name_map) →
                Δ1.params = i0.d.params.val → Δ1.unsafe_ = i0.d.unsafe_ → Δ1.partial_ = false →
                LvlEval (arenaCell ck1.en.t.u.levels) res ul →
                List.Forall₂ (LvlEval (arenaCell ck1.en.t.u.levels)) levels.val (paramLevels i0.d.params.val) →
                (∀ ind ∈ inds.val, FormerCert (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets params
                  i0.params.val ind.d.ty (i0.params.val + ind.indices.val) ul) →
                (∀ S, NamesFresh (engineWorld ck1.en) S →
                  (∀ ind ∈ inds.val, ∀ c, CTermNames (engineWorld ck1.en).node ind.d.ty c → S c = false) →
                  ∀ (s : Fin inds.val.length),
                  ∃ xs, xs.length = i0.params.val + (inds.val[s.val]'s.isLt).indices.val ∧
                    FormerCertClean (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets params (fun c => S c = false)
                      (inds.val[s.val]'s.isLt).d.ty i0.params.val xs ul ∧
                    (∀ k (hk : k < xs.length) xi, arenaCell ck1.en.t.scope.nodes (xs[k]'hk).1.val = some (.Free xi) →
                      ∀ lid l, G1.locals Δ1.context lid = some l → l.index = xi.val → l.ty.Below 0 ∧ l.value = none) ∧
                    ∀ k (hk : k < xs.length), BinderPolarity (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets
                      (decide (s.val = 0)) i0.params.val k (xs[k]'hk)) →
                (∀ (s : Fin inds.val.length),
                  ∀ i, ¬ CTermFrees (engineWorld ck1.en).node (inds.val[s.val]'s.isLt).d.ty i) →
                GadgetsInv ck1.en.t rows ck1.gadgets →
                OpenedRun ck1.en.t.scope.nodes ck1.en.locals params.val pqs →
                params.val.length = i0.params.val →
                (∀ i ∈ inds.val.take ils.val.length,
                  i.ctors.val = (ctors.val.filter fun c => decide (c.induct = i.d.name)).map (·.d.name)) →
                List.Forall₂ (IndRow i0.params recursive (alloc.vec.Vec.deref names) res) (inds.val.zip ils.val) ds →
                ils.val.length = inds.val.length →
                (Inv (engineWorld ck3.en) G3 Δ3 ck3.en ∧ OuterOK (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) ck3.en ∧ ck3.en.context = synthetic.Context.LIVE ∧ ck3.en.known = ck1.en.known ∧ ck3.en.env.names = ck1.en.env.names ∧ (∃ added, ck3.en.locals.val = ck1.en.locals.val ++ added)) →
                WorldExtends (engineWorld ck1.en) (engineWorld ck3.en) →
                LevelArenaWF ck3.en.t.u.levels →
                ArenaExtends ck1.en.t.scope.nodes ck3.en.t.scope.nodes →
                ArenaExtends ck1.en.t.u.levels ck3.en.t.u.levels →
                Δ3.params = i0.d.params.val → Δ3.unsafe_ = i0.d.unsafe_ → Δ3.partial_ = false →
                List.Forall₂ (fun x sh => ∃ ck0 : check.Checker, ck0.en.env = ck3.en.env ∧
                  ck0.en.context = synthetic.Context.LIVE ∧
                  CtorCert (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows)
                    (engineWorld ck3.en) G3.locals Δ3 ck0 ck3 x inds.slice
                    (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels) ul .Positive sh) ctors.val shapes.val →
                Inv (engineWorld ck5.en) G5 Δ5 ck5.en →
                WorldExtends (engineWorld ck3.en) (engineWorld ck5.en) →
                LevelArenaWF ck5.en.t.u.levels →
                ArenaExtends ck3.en.t.scope.nodes ck5.en.t.scope.nodes →
                ArenaExtends ck3.en.t.u.levels ck5.en.t.u.levels →
                Δ5.params = i0.d.params.val → Δ5.unsafe_ = i0.d.unsafe_ → Δ5.partial_ = false →
                (b = false → term.Terms.positive ck3.en.t res = Result.ok true ∨ (inds.val.length = 1 ∧ ctors.val = []) ∨
                  (inds.val.length = 1 ∧ ∃ c0 rc, ctors.val = [c0] ∧
                    RawTermDenotes (arenaCell ck3.en.t.scope.nodes) c0.d.ty rc ∧
                    FieldsFixedOrProp (engineWorld ck5.en) G5.locals Δ5 ck5.en rc params.val.length pqs)) →
                t7.scope = ck5.en.t.scope → t7.instance_params = ck5.en.t.instance_params →
                ArenaExtends ck5.en.t.u.levels t7.u.levels →
                names.val = inds.val.map (·.d.name) →
                (∃ (t0 : term.Terms) (ck0 : check.Checker) (input1' : parse.Input) (ck2 : check.Checker)
                    (input2' : parse.Input) (ck4 : check.Checker),
                  term.Terms.param_levels inp2.t (alloc.vec.Vec.deref i0.d.params) = Result.ok (levels, t0) ∧
                  check.Checker.with_safety t0 inp2.env synthetic.Context.LIVE inp2.checks i0.d.params i0.d.unsafe_ =
                    Result.ok ck0 ∧
                  inductive.check_formers_and_domains ck0 inds.slice ctors.slice i0.params (alloc.vec.Vec.new U32) =
                    Result.ok (.Ok (res, ils), ck1, params) ∧
                  inductive.has_recursive_ctor ck1.en.t inp2.env synthetic.Context.LIVE ctors.slice
                    (alloc.vec.Vec.deref names) = Result.ok recursive ∧
                  inductive.declare_checked_inductives { inp2 with t := ck1.en.t, checks := ck1.en.s } inds.slice
                    ctors.slice (alloc.vec.Vec.deref names) recursive res (alloc.vec.Vec.deref ils) =
                    Result.ok (.Ok (), input1') ∧
                  check.Checker.continuing input1'.t input1'.env synthetic.Context.LIVE input1'.checks i0.d.params
                    i0.d.unsafe_ ck1.en.locals ck1.en.local_binders = Result.ok ck2 ∧
                  inductive.check_ctors ck2 ctors.slice inds.slice (alloc.vec.Vec.deref params)
                    (alloc.vec.Vec.deref levels) res (alloc.vec.Vec.deref names) .Positive =
                    Result.ok (.Ok (reflexive, shapes), ck3) ∧
                  inductive.declare_constructors { input1' with t := ck3.en.t, checks := ck3.en.s } ctors.slice
                    i0.params = Result.ok (.Ok (), input2') ∧
                  check.Checker.continuing input2'.t input2'.env synthetic.Context.LIVE input2'.checks i0.d.params
                    i0.d.unsafe_ ck3.en.locals ck3.en.local_binders = Result.ok ck4 ∧
                  inductive.eliminates_only_into_prop ck4 inds.slice ctors.slice (alloc.vec.Vec.deref params) res =
                    Result.ok (.Ok b, ck5)) →
                -- Phase 4–5 recursors & metadata:
                (∀ (ck7 : check.Checker) (G7 : Ghost) (Δ7 : Ctx) (ck8 : check.Checker) (recps : alloc.vec.Vec U32)
                    (kLike : Bool) (elim : U32) (selfRec : inductive.Recursors)
                    (Pv Mv Miv : List (U32 × RawTerm))
                    (Rs : List (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec))
                    (Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm))),
                    Inv (engineWorld ck7.en) G7 Δ7 ck7.en →
                    WorldExtends (engineWorld ck5.en) (engineWorld ck7.en) →
                    ck7.en.t = t7 →
                    (∃ e7, ck7.en.env = e7 ∧
                      check.Checker.with_safety t7 e7 synthetic.Context.LIVE ck5.en.s recps i0.d.unsafe_ = Result.ok ck7 ∧
                      (b = true → e7 = ck5.en.env ∧ t7 = ck5.en.t) ∧
                      (b = false → ∃ n, inductive.fresh_universe ck5.en.env (alloc.vec.Vec.deref i0.d.params) =
                        Result.ok (n, e7) ∧ term.Terms.level ck5.en.t (level_ast.Univ.Param n) = Result.ok (elim, t7))) →
                    inductive.recursor_declarations ck7 inds.slice ctors.slice
                      (alloc.vec.Vec.deref shapes) recnames.slice
                      (alloc.vec.Vec.deref recps) (alloc.vec.Vec.deref levels) kLike elim = Result.ok (.Ok decls, ck8) →
                    selfRec.names = recnames.slice →
                    selfRec.universes = recps.slice →
                    selfRec.k = kLike →
                    RecDeclCerts rows ds ck5 ck7 ck8 selfRec out4.t.scope.nodes out4.t.u.levels Δ7 inds.val ctors.val i0
                      (alloc.vec.Vec.deref levels) elim Pv Mv Miv Rs Is →
                    List.Forall₂ (DeclOut selfRec inds.val ck8.en.t.scope.nodes Pv Mv Miv
                      (Pv.map fun q => RawTerm.free q.1) (Mv.map fun q => RawTerm.free q.1)
                      (Miv.map fun q => RawTerm.free q.1) Rs Is i0.params (Slice.len inds.slice) kLike)
                      decls.val (inds.val.zipIdx 0) →
                    (kLike = true ↔ inds.val.length = 1 ∧ universe.Terms.level_eq ck5.en.t res 0#u32 = Result.ok true ∧
                      ∃ c, ctors.val = [c] ∧ c.fields = 0#usize) →
                    (b = true → elim = 0#u32 ∧ recps = i0.d.params) →
                    (b = false → ∃ n, arenaCell ck7.en.t.u.levels elim.val = some (level_ast.Univ.Param n) ∧
                      recps.val = n :: i0.d.params.val ∧ n ∉ i0.d.params.val) →
                    (∀ (dsSup dsMeta : List env.Decl),
                      List.Forall₂ (SuppliedRow decls.val) recs.val dsSup →
                      List.Forall₂ (MetaRow recursive reflexive 0#usize res) (inds.val.zip ils.val) dsMeta →
                      StoreOK out.t.u.levels out.t.scope → LevelArenaWF out.t.u.levels → InstOK out.t →
                      NameTablesOK out.env →
                      ArenaExtends out4.t.scope.nodes out.t.scope.nodes → ArenaExtends out4.t.u.levels out.t.u.levels →
                      out.env.names = out4.env.names → out.checks = out4.checks →
                      (∀ W', StoreInv W' Ghost.init out.checks out.env) →
                      EnvOK out.t out.env synthetic.Context.LIVE
                        (dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
                          (fun n => if n ∈ omittedNames decls.val recs.val then none else
                            dsSup.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
                              (decls.val.foldl
                                (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
                                (ctors.val.foldl (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
                                    Function.update r c.d.name (some (ctorRow i0.params c)))
                                  (ds.foldl
                                    (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
                                    rows))) n)) →
                      (∀ actual ∈ recs.val, SuppliedRecCert (arenaCell out4.t.scope.nodes) out.t decls.val actual) →
                      (∀ actual ∈ recs.val, ∀ np ni nm nmin rules k ind,
                        actual.d.kind = .Recursor np ni nm nmin rules k ind →
                        ∀ r ∈ rules.val, ∀ raw, RawTermDenotes (arenaCell out4.t.scope.nodes) r.rhs raw →
                          ∀ c, ConstIn c raw → c ∉ omittedNames decls.val recs.val) →
                  (∀ n ∈ blockNames inds.val ctors.val recs.val, ∀ d,
                    env.Environment.get out.env n = Result.ok (.Ok d) →
                    (∀ raw, RawTermDenotes (arenaCell out.t.scope.nodes) d.ty raw → ∀ c, ConstIn c raw →
                      c ∉ omittedNames decls.val recs.val) ∧
                    ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val,
                      ∀ raw, RawTermDenotes (arenaCell out.t.scope.nodes) r.rhs raw → ∀ c, ConstIn c raw →
                        c ∉ omittedNames decls.val recs.val) →
                  DepClosed out →
                  (MarksBelow input (arenaLen input.t.scope.nodes) → MarksBelow out (arenaLen input.t.scope.nodes)) →
                  ArenaExtends input.t.scope.nodes out4.t.scope.nodes → ArenaExtends input.t.u.levels out4.t.u.levels →
                  ArenaExtends ck5.en.t.scope.nodes out4.t.scope.nodes → ArenaExtends ck5.en.t.u.levels out4.t.u.levels →
                  (∀ d ∈ decls.val, rows d.name = none) →
                  (∀ d ∈ decls.val, ∃ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind) →
                  (∀ (j : Nat) (hj : j < decls.val.length), recnames.val[j]? = some (decls.val[j]'hj).name) →
                  (∀ d ∈ decls.val, d.«partial» = false ∧ ∀ np ni nm nmin rules k ind,
                    d.kind = .Recursor np ni nm nmin rules k ind → ind ∈ inds.val.map (·.d.name) ∧
                      ∀ r ∈ rules.val, r.ctor ∈ ctors.val.map (·.d.name)) →
                  InputOuterEq out input →
                  (∀ n d, env.Environment.get out.env n = Result.ok (.Ok d) →
                    TermClosed input.t d.ty ∧ (∀ val hints, d.kind = .Definition val hints → TermClosed input.t val) ∧
                    ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val,
                      TermClosed input.t r.rhs) →
                  ArenaExtends input.env.names out.env.names →
                  nbe.Known.new out.env synthetic.Context.LIVE = Result.ok knOut →
                    
                    B₁.drop (· ∈ omittedNames decls.val recs.val)
                      (DroppedSpelling g₁ (· ∈ omittedNames decls.val recs.val)) = B₂ ∧
                    ∃ (g_ck1 : GenContextC) (hnd0 : i0.d.params.val.Nodup),
                      GenKnownMatch (engineWorld ck1.en) g_ck1 ∧
                      (∀ n d, CFootprint (engineWorld ck1.en) g_ck1 (fun c => ∃ occ, L₀.B.resolve c = some occ) n →
                        (engineWorld ck1.en).decl n = some d → d.Safe → ∃ occ, L₀.B.resolve n = some occ) ∧
                      (∀ ind ∈ inds.val, ∀ c, CTermNames (engineWorld ck1.en).node ind.d.ty c →
                        CFootprint (engineWorld ck1.en) g_ck1 (fun c => ∃ occ, L₀.B.resolve c = some occ) c) ∧
                      (∀ sp ∈ fixedSpellings,
                        match g_ck1.resolve sp with
                        | none => L₀.B.support sp = none
                        | some n =>
                          match (engineWorld ck1.en).decl n with
                          | some d =>
                            if d.unsafe_ = false ∧ d.partial_ = false then
                              ∃ occ, L₀.B.resolve n = some occ ∧ L₀.B.support sp = some occ
                            else L₀.B.support sp = none
                          | none => L₀.B.support sp = none) ∧
                      ((∀ n d, g_ck1.resolve `Nat = some n → (engineWorld ck1.en).decl n = some d → d.Safe →
                          g₀.resolve `Nat = some n ∧ (staticWorld input.t input.env synthetic.Context.LIVE kn).decl n = some d) ∧
                       (∀ n d, g_ck1.resolve `Nat.zero = some n → (engineWorld ck1.en).decl n = some d → d.Safe →
                          g₀.resolve `Nat.zero = some n ∧ (staticWorld input.t input.env synthetic.Context.LIVE kn).decl n = some d) ∧
                       (∀ n d, g_ck1.resolve `Nat.succ = some n → (engineWorld ck1.en).decl n = some d → d.Safe →
                          g₀.resolve `Nat.succ = some n ∧ (staticWorld input.t input.env synthetic.Context.LIVE kn).decl n = some d) ∧
                       (∀ n d, g_ck1.resolve `Bool = some n → (engineWorld ck1.en).decl n = some d → d.Safe →
                          g₀.resolve `Bool = some n ∧ (staticWorld input.t input.env synthetic.Context.LIVE kn).decl n = some d)) ∧
                      (∀ cname op x y r occ rc,
                        (engineWorld ck1.en).ClassIs cname .Definition → (engineWorld ck1.en).natOp cname = some op →
                        (engineWorld ck1.en).authorized cname → NativeResult (engineWorld ck1.en) op x y r →
                        L₀.B.resolve cname = some occ → L₀.B.coord occ = some rc →
                        (staticWorld input.t input.env synthetic.Context.LIVE kn).natOp cname = some op ∧
                        (staticWorld input.t input.env synthetic.Context.LIVE kn).authorized cname ∧
                        NativeResult (staticWorld input.t input.env synthetic.Context.LIVE kn) op x y r) ∧
                      ∃ (h0 : ι.nnested = 0)
                        (hnsorts : ι.nsorts = inds.val.length)
                        (hnparams : ι.nparams = i0.params.val)
                        (hnlevels : ι.nlevels = i0.d.params.val.length)
                        (hnindices : ∀ s : Fin ι.nsorts, ι.nindices s = (inds.val[s.val]'(hnsorts ▸ s.isLt)).indices.val),
                      Fin.sum ι.nctors = ctors.val.length ∧
                      (inds.val.length = 1 → ctors.val = [] → ∀ s : Fin ι.nsorts, ι.nctors s = 0) ∧
                      (∀ (h0' : 0 < ι.nsorts) (c : inductive.Ctor),
                        inds.val.length = 1 → ctors.val = [c] →
                        ι.nctors ⟨0, h0'⟩ = 1 ∧
                          ∀ hc0 : 0 < ι.nctors ⟨0, h0'⟩, ι.allCtorArity (.inl ⟨0, h0'⟩) ⟨0, hc0⟩ = c.fields.val) ∧
                      (∀ c0 rc, b = false → inds.val.length = 1 → ctors.val = [c0] →
                        RawTermDenotes (arenaCell ck3.en.t.scope.nodes) c0.d.ty rc →
                        FieldsFixedOrProp (engineWorld ck5.en) G5.locals Δ5 ck5.en rc params.val.length pqs →
                        (∀ s : Fin ι.nsorts, ι.nctors s ≤ 1) ∧
                        (∀ s c (f : Fin (ι.ctors s c).nfields),
                          ((I.ctors s c).ordinary f).level = .zero ∨
                            ∃ i, ((I.ctors s c).targetIndices i).isVar = some (ι.nparams + f.val)) ∧
                        (∀ s c (_ : Fin (ι.ctors s c).nrecFields), I.level = .zero)) ∧
                      (∀ (Δ_params₀ : Metalean.Ctx L₀.ζ i0.d.params.val.length 0 i0.params.val)
                          (lv₀ : Level i0.d.params.val.length),
                          TeleWF L₀.E (fun _ => True) .nil Δ_params₀ →
                          LvlDenotes i0.d.params.val ul lv₀ →
                          (∀ (s : Fin inds.val.length),
                            ∃ (Δ_idx : Metalean.Ctx L₀.ζ i0.d.params.val.length i0.params.val
                                (i0.params.val + (inds.val[s.val]'s.isLt).indices.val))
                              (ty' : Expr L₀.ζ i0.d.params.val.length 0),
                              TeleWF L₀.E (fun _ => True) Δ_params₀ Δ_idx ∧
                              ExprDenotes L₀.E .all L₀.B (arenaCell ck1.en.t.scope.nodes) (arenaCell ck1.en.t.u.levels)
                                i0.d.params.val hnd0 .nil (fun _ => none) (inds.val[s.val]'s.isLt).d.ty ty' ∧
                              ExprProjTeleOK L₀.E L₀.B (arenaCell ck1.en.t.scope.nodes) (inds.val[s.val]'s.isLt).d.ty ty' ∧
                              (L₀.E[.nil] ⊢ ty' ≡ (Δ_params₀ ++ Δ_idx).pi (.sort lv₀) typ)) →
                          (∀ ν, (hnlevels ▸ I.level).eval ν = lv₀.eval ν) ∧
                          CtxEquiv L₀.E Δ_params₀ (hnlevels ▸ hnparams ▸ I.params) ∧
                          (∀ (s : Fin ι.nsorts),
                            let s' : Fin inds.val.length := ⟨s.val, hnsorts ▸ s.isLt⟩
                            ∀ (Δ_idx : Metalean.Ctx L₀.ζ i0.d.params.val.length i0.params.val
                                (i0.params.val + (inds.val[s'.val]'s'.isLt).indices.val))
                              (ty' : Expr L₀.ζ i0.d.params.val.length 0),
                              TeleWF L₀.E (fun _ => True) Δ_params₀ Δ_idx →
                              ExprDenotes L₀.E .all L₀.B (arenaCell ck1.en.t.scope.nodes) (arenaCell ck1.en.t.u.levels)
                                i0.d.params.val hnd0 .nil (fun _ => none) (inds.val[s'.val]'s'.isLt).d.ty ty' →
                              (L₀.E[.nil] ⊢ ty' ≡ (Δ_params₀ ++ Δ_idx).pi (.sort lv₀) typ) →
                              CtxEquiv L₀.E (Δ_params₀ ++ Δ_idx)
                                (hnlevels ▸ (by rw [hnparams, hnindices s] :
                                  ι.nparams + ι.nindices s = i0.params.val + (inds.val[s'.val]'s'.isLt).indices.val) ▸
                                  (I.params ++ I.indices s)) ∧
                              TeleWF L₀.E (fun _ => True) I.params (I.indices s))) ∧
                      BlockNamesFresh (engineWorld ck1.en) (fun c => ∃ occ, L₀.B.resolve c = some occ) inds.val ∧
                      KnownSlotPath (engineWorld ck1.en) L₀.E I h0 inds.val ∧
                      (∀ m occ, L₀.B.resolve m = some occ → (engineWorld ck3.en).authorized m →
                        (engineWorld ck1.en).authorized m) ∧
                      (∀ ct ∈ ctors.val, ∀ c, CTermNames (engineWorld ck3.en).node ct.d.ty c →
                        CFootprint (engineWorld ck1.en) g_ck1 (fun c => ∃ occ, L₀.B.resolve c = some occ) c ∨
                          c ∈ inds.val.map (·.d.name)) ∧
                      (∀ ct ∈ ctors.val, ∃ rc, RawTermDenotes (arenaCell ck3.en.t.scope.nodes) ct.d.ty rc ∧
                        rc.maxBound = 0 ∧ rc.freeBound = 0) ∧
                      ((∀ m ∈ inds.val.map (·.d.name), ¬ KnownSlot (engineWorld ck1.en) m) → ∀ nm : alloc.vec.Vec U32, nm.val = inds.val.map (·.d.name) →
                        inductive.literal_has_occ ck3.en.env ck3.en.context (Array.to_slice term.NAT_LITERAL_NAMES)
                            (alloc.vec.Vec.deref nm) ≠ Result.ok true ∧
                          inductive.literal_has_occ ck3.en.env ck3.en.context (Array.to_slice term.STRING_LITERAL_NAMES)
                            (alloc.vec.Vec.deref nm) ≠ Result.ok true) ∧
                      CtorsOrdMatch L₀.B ck3 G3.locals Δ3 i0.d.params.val hnd0 I hnlevels i0.params.val ctors.val shapes.val (inds.val.map fun i : inductive.Ind => i.d.name) h0 levels.val (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) i0.params (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels) ul inds.slice ∧
                      ∃ (dec : IndBlockDecor (L₀.E.snoc (.inductive I)) .here),
                      B₁.indDecor .here = some dec ∧
                      dec.onlyProp = b ∧
                      BindingTableExtends L₀.B B₁ (.step .refl) ∧
                      (∀ {ι' : IndSig} (η : Head L₀.ζ (.inductive ι'))
                        (dec₁ : IndBlockDecor (L₀.E.snoc (.inductive I)) (η.map (.step .refl))),
                        B₁.indDecor (η.map (.step .refl)) = some dec₁ →
                        ∃ dec₀ : IndBlockDecor L₀.E η, L₀.B.indDecor η = some dec₀ ∧ dec₁ = dec₀.map (.step .refl)) ∧
                      IndRowsOblig B₁ dec recursive inds.val hnsorts ctors.val ∧
                      (∀ (j : Nat) (hj : j < ctors.val.length) (occ : Occurrence),
                        CtorRowBind B₁ dec
                          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows)
                          ck3 G3 Δ3 inds.slice (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels) ul
                          (arenaCell out.t.scope.nodes) i0.d.params.val hnd0 hnlevels (ctors.val[j]'hj) occ) ∧
                      RecrRowsOblig B₁ dec ck1.en.t.scope.nodes out.t.scope.nodes out.t.u.levels recps.val Pv Mv Miv i0.params
                        (Slice.len inds.slice) (Slice.len selfRec.minors) kLike inds.val hnsorts ctors.val decls.val ∧
                      (∀ n dRaw occ, rows n = some dRaw →
                        B₁.resolve n = some occ → L₀.B.resolve n = some occ) ∧
                      (∀ sp ∈ builtinSpellings, ¬ DroppedSpelling g₁ (· ∈ omittedNames decls.val recs.val) sp) ∧
                      (∀ n occ, B₁.resolve n = some occ →
                        ∃ d, (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)).decl n = some d ∧ d.Safe) ∧
                      (∀ n d, CFootprint (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)) g₁ K₁ n →
                        (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)).decl n = some d → d.Safe →
                        ∃ occ, B₁.resolve n = some occ) ∧
                      (∀ sp ∈ fixedSpellings,
                        match g₁.resolve sp with
                        | none => B₁.support sp = none
                        | some n =>
                          match (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)).decl n with
                          | some d =>
                            if d.unsafe_ = false ∧ d.partial_ = false then
                              ∃ occ, B₁.resolve n = some occ ∧ B₁.support sp = some occ
                            else B₁.support sp = none
                          | none => B₁.support sp = none) ∧
                      GenKnownMatch (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)) g₁ ∧
                      (∀ n d occ {ι'} (η : Head (L₀.ζ.snoc (.inductive ι)) (.inductive ι'))
                        (sSort : Fin ι'.nsorts) (c : Fin (ι'.nctors sSort)),
                        (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)).decl n = some d →
                        B₁.resolve n = some occ → B₁.coord occ = some (.ctor η sSort c) →
                        ¬ ((staticWorld input.t input.env synthetic.Context.LIVE kn).decl n = some d ∧ L₀.B.resolve n = some occ) →
                        ∃ ind np nf, d.kind = .Constructor ind np nf) ∧
                      (∀ n d, g₁.resolve `Nat = some n →
                        (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)).decl n = some d → d.Safe →
                        (g₀.resolve `Nat = some n ∧ ∃ d₀, (staticWorld input.t input.env synthetic.Context.LIVE kn).decl n = some d₀ ∧ d₀.Safe) ∨
                        ∃ natT : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                          litC (L₀.E.snoc (.inductive I)) B₁ `Nat List.nil = some natT ∧
                          (∀ k : Nat, ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                            litN (L₀.E.snoc (.inductive I)) B₁ k = some t ∧ ((L₀.E.snoc (.inductive I))[.nil] ⊢ t : natT))) ∧
                      (∀ n d, g₁.resolve `Nat.zero = some n →
                        (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)).decl n = some d → d.Safe →
                        (g₀.resolve `Nat.zero = some n ∧ ∃ d₀, (staticWorld input.t input.env synthetic.Context.LIVE kn).decl n = some d₀ ∧ d₀.Safe) ∨
                        ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                          litC (L₀.E.snoc (.inductive I)) B₁ `Nat.zero List.nil = some t) ∧
                      (∀ n d, g₁.resolve `Nat.succ = some n →
                        (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)).decl n = some d → d.Safe →
                        (g₀.resolve `Nat.succ = some n ∧ ∃ d₀, (staticWorld input.t input.env synthetic.Context.LIVE kn).decl n = some d₀ ∧ d₀.Safe) ∨
                        ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                          litC (L₀.E.snoc (.inductive I)) B₁ `Nat.succ List.nil = some t) ∧
                      (∀ n d, g₁.resolve `Bool = some n →
                        (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)).decl n = some d → d.Safe →
                        (g₀.resolve `Bool = some n ∧ ∃ d₀, (staticWorld input.t input.env synthetic.Context.LIVE kn).decl n = some d₀ ∧ d₀.Safe) ∨
                        ∃ boolT bt bf : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                          litC (L₀.E.snoc (.inductive I)) B₁ `Bool List.nil = some boolT ∧
                          litC (L₀.E.snoc (.inductive I)) B₁ `Bool.true List.nil = some bt ∧
                          litC (L₀.E.snoc (.inductive I)) B₁ `Bool.false List.nil = some bf ∧
                          ((L₀.E.snoc (.inductive I))[.nil] ⊢ bt : boolT) ∧ ((L₀.E.snoc (.inductive I))[.nil] ⊢ bf : boolT)) ∧
                      (∀ ofL : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                        litC (L₀.E.snoc (.inductive I)) B₁ `String.ofList List.nil = some ofL →
                        (∃ ofL₀ : Expr L₀.ζ 0 0, litC L₀.E L₀.B `String.ofList List.nil = some ofL₀ ∧
                          ofL = ofL₀.map (.step .refl)) ∨
                        ∃ strT A : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                          litC (L₀.E.snoc (.inductive I)) B₁ `String List.nil = some strT ∧
                          ((L₀.E.snoc (.inductive I))[.nil] ⊢ ofL : .forallE A strT.wk)) ∧
                      (∀ cname op x y r occ rc,
                        (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)).ClassIs cname .Definition →
                        (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)).natOp cname = some op →
                        (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)).authorized cname →
                        NativeResult (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)) op x y r →
                        B₁.resolve cname = some occ → B₁.coord occ = some rc →
                        (∃ rc₀, (staticWorld input.t input.env synthetic.Context.LIVE kn).ClassIs cname .Definition ∧
                          (staticWorld input.t input.env synthetic.Context.LIVE kn).natOp cname = some op ∧
                          (staticWorld input.t input.env synthetic.Context.LIVE kn).authorized cname ∧
                          NativeResult (staticWorld input.t input.env synthetic.Context.LIVE kn) op x y r ∧
                          L₀.B.resolve cname = some occ ∧ L₀.B.coord occ = some rc₀ ∧ rc = rc₀.map (.step .refl)) ∨
                        ∃ (h' a' b' T r' : Expr (L₀.ζ.snoc (.inductive ι)) 0 0),
                          denoteCoord (L₀.E.snoc (.inductive I)) B₁ rc List.nil = some h' ∧
                          litN (L₀.E.snoc (.inductive I)) B₁ x = some a' ∧
                          litN (L₀.E.snoc (.inductive I)) B₁ y = some b' ∧
                          (∀ z, r = .nat z → litN (L₀.E.snoc (.inductive I)) B₁ z = some r') ∧
                          (∀ bname cls, r = .neutral (.const bname List.nil cls) List.nil →
                            ∃ bocc brc, B₁.resolve bname = some bocc ∧ B₁.coord bocc = some brc ∧
                              denoteCoord (L₀.E.snoc (.inductive I)) B₁ brc List.nil = some r') ∧
                          ((L₀.E.snoc (.inductive I))[.nil] ⊢ .app (.app h' a') b' ≡ r' : T)) ∧
                      (∀ {ι' : IndSig} (η₀ : Head L₀.ζ (.inductive ι')) (sSort : Fin ι'.nsorts)
                        (c : Fin (ι'.nctors sSort)) (hi : IsEmpty (Fin (ι'.nindices sSort)))
                        {ℓ : Nat} (ls : Fin ι'.nlevels → Level ℓ) (j : Fin (ι'.ctors sSort c).nfields),
                        GenericProjOK (L₀.E.snoc (.inductive I)) (η₀.map (.step .refl)) (Head.here.map (L₀.pre.step (entry := .inductive I)).sigs)
                          sSort c hi ls
                          (((((L₀.E.snoc (.inductive I)).get (η₀.map (.step .refl))).block.ctors sSort c).ordinary j).level{ls}) (.inl j) →
                        GenericProjOK L₀.E η₀ (Head.here.map L₀.pre.sigs) sSort c hi ls
                          ((((L₀.E.get η₀).block.ctors sSort c).ordinary j).level{ls}) (.inl j)) ∧
                      NewIndPropProjOblig (pre₀ := L₀.pre) I)))))

/-- `inductive_add_export_metalean_sound` with its binding obligations given for every run
(`ExportIndAdmit`): the safe Export block is admitted as `I`, the read leaves the physical facts of its output,
and the logical world moves by a declaration-stream step to the block's world with the omitted recursors
dropped from the binding table `B₂`. -/
theorem inductive_add_export_step
    (hNP : NestedPassFrame) (hRA : RecursorNamesAuthFrame)
    (hbv : BuiltinsValidateFrame)
    (hccr : ComputationRulesFrame) (hNR : AuthorizedNatReserved)
    {rows : U32 → Option env.Decl} {input out : parse.Input} {v : json.Value} {kn knOut : nbe.Known}
    (hokI : StoreOK input.t.u.levels input.t.scope) (hlwI : LevelArenaWF input.t.u.levels)
    (hinstI : InstOK input.t) (hEI : EnvOK input.t input.env synthetic.Context.LIVE rows)
    (hKI : nbe.Known.new input.env synthetic.Context.LIVE = Result.ok kn)
    (hstI : StoreInvAt input.t input.env kn input.checks) (hntI : NameTablesOK input.env)
    (hT : IngestTablesOK input) (hV : VisibleOK input)
    (hdcI : DepClosed input) (h : inductive.add input v = Result.ok (.Ok (), out))
    (hKOut : nbe.Known.new out.env synthetic.Context.LIVE = Result.ok knOut)
    {g₀ : GenContextC} {K₀ : U32 → Prop} {L₀ : LogicalWorld}
    (hL₀ : WorldAgreesC (staticWorld input.t input.env synthetic.Context.LIVE kn) g₀ K₀ L₀)
    (hL₀nd : L₀.nodes = arenaCell input.t.scope.nodes)
    (hL₀src : L₀.srcLevels = arenaCell input.t.u.levels)
    {ι : IndSig} (I : Inductive L₀.ζ ι) (g₁ : GenContextC) (K₁ : U32 → Prop) (ps₁ : List U32) (hnodup₁ : ps₁.Nodup)
    (u₁ p₁ : Bool) (B₁ B₂ : BindingTable (L₀.E.snoc (.inductive I)) L₀.pre.step)
    (hAdmit : ExportIndAdmit input out rows kn knOut g₀ L₀ I g₁ K₁ B₁ B₂) :
    (∃ rowsOut, EnvOK out.t out.env synthetic.Context.LIVE rowsOut) ∧
      StoreOK out.t.u.levels out.t.scope ∧ LevelArenaWF out.t.u.levels ∧ InstOK out.t ∧ NameTablesOK out.env ∧
      (∀ W', StoreInv W' Ghost.init out.checks out.env) ∧ DepClosed out ∧
      (MarksBelow input (arenaLen input.t.scope.nodes) → MarksBelow out (arenaLen input.t.scope.nodes)) ∧
      ArenaExtends input.t.scope.nodes out.t.scope.nodes ∧ ArenaExtends input.t.u.levels out.t.u.levels ∧
      InputOuterEq out input ∧
      (∀ n d, env.Environment.get out.env n = Result.ok (.Ok d) →
        TermClosed input.t d.ty ∧ (∀ val hints, d.kind = .Definition val hints → TermClosed input.t val) ∧
        ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val,
          TermClosed input.t r.rhs) ∧ ArenaExtends input.env.names out.env.names ∧ InductiveBlockWF L₀.E I ∧ Entry.SetSupported L₀.E (.inductive I) ∧
      (∀ n occ d, env.Environment.get input.env n = Result.ok (.Ok d) → B₁.resolve n = some occ →
        B₂.resolve n = some occ) ∧
      ∃ hE₁ : EnvWF (L₀.E.snoc (.inductive I)),
        WorldAgreesC (staticWorld out.t out.env synthetic.Context.LIVE knOut) g₁ K₁
          (LogicalWorld.mk (L₀.ζ.snoc (.inductive ι)) (L₀.E.snoc (.inductive I)) hE₁ L₀.pre.step B₂
            (arenaCell out.t.scope.nodes) (arenaCell out.t.u.levels) ps₁ hnodup₁ u₁ p₁) ∧
        ∃ st : DeclStreamStep ⟨staticWorld input.t input.env synthetic.Context.LIVE kn, g₀, K₀, L₀⟩
            ⟨staticWorld out.t out.env synthetic.Context.LIVE knOut, g₁, K₁,
              LogicalWorld.mk (L₀.ζ.snoc (.inductive ι)) (L₀.E.snoc (.inductive I)) hE₁ L₀.pre.step B₂
                (arenaCell out.t.scope.nodes) (arenaCell out.t.u.levels) ps₁ hnodup₁ u₁ p₁⟩,
          Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) st.stepPre := by
  unfold ExportIndAdmit at hAdmit
  obtain ⟨inds, ctors, header, recs, input1, input3, recnames, i0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13,
    a14, a15, a16, Hsafe⟩ :=
    inductive_add_export_metalean_sound hNP hRA hbv hccr hNR hokI hlwI hinstI hEI hKI hstI hntI hT hV hdcI h hKOut
      hL₀ hL₀nd hL₀src
  obtain ⟨s1, s2, s3, A1⟩ := hAdmit inds ctors header recs input1 input3 recnames i0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
    a14 a15 a16
  obtain ⟨nst1, b1, H1⟩ := Hsafe s1 s2 s3
  obtain ⟨m0, A2⟩ := A1 nst1 b1
  obtain ⟨inp2, out4, decls, recursive, reflexive, nested, res, ils, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, H3⟩ := H1 m0
  have A3 := A2 inp2 out4 decls recursive reflexive nested res ils c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16
  obtain ⟨ck1, G1, Δ1, ul, params, pqs, names, levels, ds, ck3, G3, Δ3, shapes, ck5, G5, Δ5, b, t7, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31, d32, d33, d34, d35, d36, d37, d38, d39, d40, d41, H4⟩ := H3
  have A4 := A3 ck1 G1 Δ1 ul params pqs names levels ds ck3 G3 Δ3 shapes ck5 G5 Δ5 b t7 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 d29 d30 d31 d32 d33 d34 d35 d36 d37 d38 d39 d40 d41
  obtain ⟨ck7, G7, Δ7, ck8, recps, kLike, elim, selfRec, Pv, Mv, Miv, Rs, Is, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, H5⟩ := H4
  have A5 := A4 ck7 G7 Δ7 ck8 recps kLike elim selfRec Pv Mv Miv Rs Is e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13
  obtain ⟨dsSup, dsMeta, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, HFIN⟩ := H5
  obtain ⟨hnoOm, g_ck1, hnd0, hGkm, hFoot, hBlockFoot, hSpell, hRes, hNat, h0, hnsorts, hnparams, hnlevels, hnindices,
    o1, o2, o3, o4, o5, o6, o6k, o6a, o6b, o6c, o6d, o7, dec, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22⟩ := A5 dsSup dsMeta f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 f29
  have hDeclEqCk1 : ∀ n, (engineWorld ck1.en).decl n =
      (staticWorld input.t input.env synthetic.Context.LIVE kn).decl n := fun n => by
    have hEW := engineWorld_eq_staticWorld (en := ck1.en) rfl rfl rfl rfl
    rw [hEW, staticWorld_decl_eq_rows d3, staticWorld_decl_eq_rows hEI]
  have hWACk1 : WorldAgreesC (engineWorld ck1.en) g_ck1 (fun c => ∃ occ, L₀.B.resolve c = some occ)
      (LogicalWorld.mk L₀.ζ L₀.E L₀.hE L₀.pre L₀.B
        (arenaCell ck1.en.t.scope.nodes) (arenaCell ck1.en.t.u.levels) i0.d.params.val hnd0 false false) := by
    let nodes₁' : Nat → Option expr_ast.Node := fun k =>
      if k < 2 ^ 32 then arenaCell ck1.en.t.scope.nodes k else arenaCell input.t.scope.nodes k
    let src₁' : Nat → Option level_ast.Univ := fun k =>
      if k < 2 ^ 32 then arenaCell ck1.en.t.u.levels k else arenaCell input.t.u.levels k
    have hN' : ∀ e : U32, arenaCell ck1.en.t.scope.nodes e.val = nodes₁' e.val := fun e => by
      have hlt : e.val < 2 ^ 32 := e.hBounds
      simp only [nodes₁', hlt, ↓reduceIte]
    have hS' : ∀ l : U32, arenaCell ck1.en.t.u.levels l.val = src₁' l.val := fun l => by
      have hlt : l.val < 2 ^ 32 := l.hBounds
      simp only [src₁', hlt, ↓reduceIte]
    have hW' := worldAgreesC_retarget hL₀ nodes₁' src₁' i0.d.params.val hnd0 false false
      (fun k nd hk => by
        rw [hL₀nd] at hk
        dsimp only [nodes₁']
        split
        · rename_i hlt
          have h2 := d2.node ⟨k, hlt⟩ nd (c6 k nd hk)
          rw [engineWorld_eq_staticWorld (en := ck1.en) rfl rfl rfl rfl] at h2; exact h2
        · exact hk)
      (fun k v hk => by
        rw [hL₀src] at hk
        dsimp only [src₁']
        split
        · rename_i hlt
          have h2 := d2.srcLevel ⟨k, hlt⟩ v (c7 k v hk)
          rw [engineWorld_eq_staticWorld (en := ck1.en) rfl rfl rfl rfl] at h2; exact h2
        · exact hk)
      (fun n _ _ hd _ => by rw [← hDeclEqCk1 n]; exact hd)
      (fun n occ hres => by rw [hDeclEqCk1 n]; exact hL₀.resolveSafe n occ hres)
      hFoot hSpell hGkm
      (fun e nd h => by rw [← hN' e]; rw [engineWorld_eq_staticWorld rfl rfl rfl rfl] at h; exact h)
      (fun e nd h => by rw [← hN' e] at h; rw [engineWorld_eq_staticWorld rfl rfl rfl rfl]; exact h)
      (fun l v h => by rw [← hS' l]; rw [engineWorld_eq_staticWorld rfl rfl rfl rfl] at h; exact h)
      (fun l v h => by
        rw [engineWorld_eq_staticWorld rfl rfl rfl rfl] at h
        exact rawUnivEval_congr_u32 (fun x => (hS' x).symm) (staticWorld_levels_eval l v h))
      hRes hNat
    exact worldAgreesC_congr_u32 hW' hN' hS'
  obtain ⟨-, hWF, hSS, hE₁, hWA₁, st, hst⟩ := HFIN (g₁ := g₁) (g_ck1 := g_ck1) (K₁ := K₁) hnd0 hGkm hWACk1 hBlockFoot I h0 hnsorts
    hnparams hnlevels hnindices o1 o2 o3 o4 o5 o6 o6k o6a o6b o6c o6d o7 ps₁ hnodup₁ u₁ p₁ B₁ dec q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22
  have hdn : (LogicalWorld.mk (L₀.ζ.snoc (.inductive ι)) (L₀.E.snoc (.inductive I)) hE₁ L₀.pre.step B₁
      (arenaCell out.t.scope.nodes) (arenaCell out.t.u.levels) ps₁ hnodup₁ u₁ p₁).drop (· ∈ omittedNames decls.val recs.val)
      (DroppedSpelling g₁ (· ∈ omittedNames decls.val recs.val)) =
      LogicalWorld.mk (L₀.ζ.snoc (.inductive ι)) (L₀.E.snoc (.inductive I)) hE₁ L₀.pre.step B₂
        (arenaCell out.t.scope.nodes) (arenaCell out.t.u.levels) ps₁ hnodup₁ u₁ p₁ := by
    rw [← hnoOm]; rfl
  rw [hdn] at hWA₁
  have hOld : ∀ n occ d, env.Environment.get input.env n = Result.ok (.Ok d) → B₁.resolve n = some occ →
      B₂.resolve n = some occ := by
    intro n occ d hg hr
    have hnot : n ∉ omittedNames decls.val recs.val := by
      intro hm
      unfold omittedNames at hm
      obtain ⟨hm, -⟩ := List.mem_filter.mp hm
      obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hm
      have := (env_get_rows hEI.table _ d).mp hg
      rw [f22 d' hd'] at this
      cases this
    rw [← hnoOm, drop_resolve hnot]
    exact hr
  refine ⟨⟨_, f12⟩, f3, f4, f5, f6, f11, f16, f17, ArenaExtends.trans f18 f7, ArenaExtends.trans f19 f8, f26, f27, f28, hWF, hSS,
    hOld, hE₁, hWA₁, ⟨st.stepPre, st.preEq, fun hW => ?_⟩, hst⟩
  have := st.preserves hW
  dsimp only at this
  rw [hdn] at this
  exact this

#print axioms inductive_add_export_step

end Layered.Check
