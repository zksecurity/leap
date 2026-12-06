import Layered.Check.InductiveEndToEnd
import Layered.Check.VerifyRecsOk
import Layered.Check.NdjsonInductive
import Layered.Check.ValidateAllDeps

/-!
# Admitting an Inductive Block with Supplied Recursors (`inductive.rs:474-482`, `inductive.rs:559-602`)

An NDJSON inductive record runs `check_block` with the recursors the stream supplies. The block's front and
the generation are those of a block with generated recursors (`generate_nested_export`); `verify_recs` then
writes the certified supplied recursors over the generated ones and removes the omitted ones, and the
metadata rows and `validate_all` finish the block.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check

/-- The cached heads of an initial store name opaque rows, so the store invariant survives a change of rows
that keeps every opaque row. -/
theorem storeInv_of_opaque_rows {t t' : term.Terms} {ev ev' : env.Environment} {ck : nbe.Store}
    {R R' : U32 → Option env.Decl} (hst : ∀ W', StoreInv W' Ghost.init ck ev)
    (hE : EnvOK t ev synthetic.Context.LIVE R) (hE' : EnvOK t' ev' synthetic.Context.LIVE R')
    (hkeep : ∀ n d, R n = some d → classOf (some (declInfo d)) = .Opaque → R' n = some d) :
    ∀ W', StoreInv W' Ghost.init ck ev' := by
  intro W'
  have hbase := hst W'
  refine hbase.transport hbase.clearable (fun _ _ h => h) rfl rfl (fun _ _ h => h)
    hbase.cache.scopes hbase.scopesValid hbase.scopesBound hbase.lastScopeValid (hheadsEnv := fun hh => ?_)
  intro k v n ls hpack hhas
  obtain ⟨c, hslot, hcls4, hcont4⟩ := hh k v n ls hpack hhas
  have hcOp : c = .Opaque := by
    let dDef : DeclInfo := ⟨[], 0#u32, .Definition 0#u32 .Opaque, false, false⟩
    let dRec : DeclInfo :=
      ⟨[], 0#u32, .Recursor 0#usize 0#usize 0#usize 0#usize (alloc.vec.Vec.new _) false 0#u32, false, false⟩
    let Wdef : Layered.Nbe.World := { W' with decl := fun _ => some dDef }
    let Wrec : Layered.Nbe.World := { W' with decl := fun _ => some dRec }
    have h1 := (hst Wdef).valsClass v _ _ n ls c hslot rfl
    have h2 := (hst Wrec).valsClass v _ _ n ls c hslot rfl
    have hc1 : Wdef.cls n = .Definition := rfl
    have hc2 : Wrec.cls n = .Recursor := rfl
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · rw [hc1] at h1; rw [hc2] at h2; rw [h1] at h2; cases h2
      · exact h2
    · exact h1
  subst hcOp
  have ⟨d4, hr4⟩ : ∃ d4, R n = some d4 := by
    have hsome : (R n).isSome = true := (contains_decl_rows hE.table hcont4).mp rfl
    cases hr : R n with
    | none => rw [hr] at hsome; simp at hsome
    | some d4 => exact ⟨d4, rfl⟩
  have hCls4Eq : classOf ((R n).map declInfo) = .Opaque := by
    let vw0 : nbe.View :=
      ⟨t, ck, alloc.vec.Vec.deref (alloc.vec.Vec.new _),
        alloc.vec.Vec.deref (alloc.vec.Vec.new _), ev, synthetic.Context.LIVE, emptyKnown⟩
    exact (view_class_rows_env hE.table (vw := vw0) rfl (hcls4 vw0 rfl)).symm
  rw [hr4] at hCls4Eq
  have hrFin : R' n = some d4 := hkeep n d4 hr4 hCls4Eq
  refine ⟨.Opaque, hslot, ?_, ?_⟩
  · intro vw hvw
    obtain ⟨c', hc'⟩ := view_class_total hE' (vw := vw) hvw n
    have hcEq := view_class_rows_env hE'.table hvw hc'
    change c' = classOf ((R' n).map declInfo) at hcEq
    rw [hrFin] at hcEq
    rw [hcEq, hCls4Eq] at hc'
    exact hc'
  · obtain ⟨b, hb⟩ := contains_decl_total hE'.table n
    have hiff := contains_decl_rows hE'.table hb
    change b = true ↔ (R' n).isSome at hiff
    rw [hrFin] at hiff
    have hbt : b = true := by simpa using hiff
    rwa [hbt] at hb

#print axioms storeInv_of_opaque_rows

/-- The generated recursors no supplied recursor names (`inductive.rs:1881-1885`). -/
def omittedNames (generated : List env.Decl) (recs : List inductive.Rec) : List U32 :=
  (generated.map (·.name)).filter (fun n => recs.all (·.d.name != n))

/-- The end of a block with supplied recursors (`inductive.rs:593-602`): once the omitted recursors are
removed and the metadata rows written, `validate_all` checks the dependencies of every name of the block
against an environment that lacks the omitted names, so no type and no rule right-hand side of a block row
mentions an omitted recursor. -/
theorem export_validate_avoid (hbv : BuiltinsValidateFrame) {input input5 input6 out : parse.Input}
    {inds : alloc.vec.Vec inductive.Ind} {recursive reflexive : Bool} {nested : Usize} {res : U32}
    {ils : alloc.vec.Vec U32} {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {R0 R5 : U32 → Option env.Decl} {omitted : List U32}
    (hdc : DepClosed input) (hokI : StoreOK input.t.u.levels input.t.scope) (hrowsI : EnvRows input.env R0)
    (hd5 : DepFields input5 input) (hxN5 : ArenaExtends input.t.scope.nodes input5.t.scope.nodes)
    (hok5 : StoreOK input5.t.u.levels input5.t.scope) (hlw5 : LevelArenaWF input5.t.u.levels)
    (hinst5 : InstOK input5.t) (hE5 : EnvOK input5.t input5.env synthetic.Context.LIVE R5)
    (hres5 : res.val < arenaLen input5.t.u.levels) (hfs5 : ∀ i ∈ inds.val, DeclFacts input5.t input5.env i.d)
    (hR0 : ∀ n d, R0 n = some d → ∃ d', R5 n = some d')
    (hom5 : ∀ n ∈ omitted, R5 n = none) (hindom : ∀ i ∈ inds.val, i.d.name ∉ omitted)
    (hmeta : inductive.install_inductive_metadata input5 (alloc.vec.Vec.deref inds) recursive reflexive nested res
      (alloc.vec.Vec.deref ils) = Result.ok input6)
    (hval : inductive.validate_all input6 used = Result.ok (.Ok (), out)) :
    ∀ n, SetMem used n → ∀ d, env.Environment.get out.env n = Result.ok (.Ok d) →
      (∀ raw, RawTermDenotes (arenaCell out.t.scope.nodes) d.ty raw → ∀ c, ConstIn c raw → c ∉ omitted) ∧
      ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val, ∀ raw,
        RawTermDenotes (arenaCell out.t.scope.nodes) r.rhs raw → ∀ c, ConstIn c raw → c ∉ omitted := by
  obtain ⟨hinp6, -, -, -, -, dsm, hdsm, hE6⟩ := install_inductive_metadata_ok hmeta hE5 hres5
    (fun i hi => hfs5 i (by rw [vec_deref_val] at hi; exact hi))
  rw [vec_deref_val, vec_deref_val] at hdsm
  have ht6 : input6.t = input5.t := by rw [hinp6]
  have hd6 : DepFields input6 input := by rw [hinp6]; exact hd5
  obtain ⟨hev, -, hch, -⟩ := validate_all_safe hval hE6.table hE6.namesWF
  obtain ⟨-, -, -, hxNv, -⟩ := hch.grow hbv (by rw [ht6]; exact hok5) (by rw [ht6]; exact hlw5)
    (by rw [ht6]; exact hinst5)
  have hdc6 : DepClosed input6 :=
    DepClosed.grow hdc hokI (by rw [ht6]; exact hxN5)
      (fun n hn => declared_of_rows hE6.table hd6.1 hn
        (foldl_update_isSome (·.name) (fun x => x) dsm (let ⟨d, hd⟩ := declared_rows hrowsI hn; hR0 n d hd)))
      hd6.2.1 hd6.2.2.2 hd6.2.2.1
  have hdeps := validate_all_deps hbv hval hE6.table (by rw [ht6]; exact hok5) (by rw [ht6]; exact hlw5)
    (by rw [ht6]; exact hinst5) hdc6
  have hnotom : ∀ c, Declared input6 c → c ∉ omitted := by
    intro c hc hcm
    obtain ⟨d, hd⟩ := declared_rows hE6.table hc
    rcases foldl_update_mem_or (·.name) (fun x => x) dsm R5 c d hd with ⟨x, hx, hxn, -⟩ | ⟨hr5, -⟩
    · obtain ⟨ik, hik, ident, hxe⟩ := forall₂_left_exists hdsm.flip _ hx
      subst hxe
      rw [← hxn] at hcm
      exact hindom ik.1 (List.of_mem_zip hik).1 hcm
    · rw [hom5 c hcm] at hr5
      cases hr5
  intro n hn d hd
  have hRm := (env_get_rows hE6.table n d).mp (by rw [← hev]; exact hd)
  obtain ⟨hty, hrules⟩ := hdeps n hn d hRm
  refine ⟨fun raw hr c hc => ?_, fun np ni nm nmin rules k ind hk r hr raw hraw c hc => ?_⟩
  · obtain ⟨raw6, hr6, -⟩ := hE6.tyClosed n d hRm
    have hx6 : ArenaExtends input5.t.scope.nodes out.t.scope.nodes := by rw [← ht6]; exact hxNv
    cases RawTermDenotes.functional (hr6.mono hx6) hr
    exact hnotom c (hty c (by rw [ht6]; exact constReach_of_constIn hr6 hc))
  · obtain ⟨raw6, hr6, -⟩ := hE6.rhsClosed n d np ni nm nmin rules k ind r hRm hk hr
    have hx6 : ArenaExtends input5.t.scope.nodes out.t.scope.nodes := by rw [← ht6]; exact hxNv
    cases RawTermDenotes.functional (hr6.mono hx6) hraw
    exact hnotom c (hrules np ni nm nmin rules k ind hk r hr c (by rw [ht6]; exact constReach_of_constIn hr6 hc))

#print axioms export_validate_avoid

theorem withInduct_eq_recursor {k g : env.Kind} {np ni nm nmin : Usize} {rules : alloc.vec.Vec env.Rule} {kk : Bool}
    {ind : U32} (h : withInduct k g = .Recursor np ni nm nmin rules kk ind) :
    ∃ ind', k = .Recursor np ni nm nmin rules kk ind' := by
  unfold withInduct at h
  split at h
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := env.Kind.Recursor.inj h
    exact ⟨_, rfl⟩
  · exact ⟨_, h⟩

theorem DepFields.marksBelow {a b : parse.Input} {N : Nat} (hd : DepFields a b) (h : MarksBelow b N) :
    MarksBelow a N := fun u hu => h u (by
  unfold DepMarked at hu ⊢
  rw [hd.2.1, hd.2.2.1, hd.2.2.2] at hu
  exact hu)

/-- The tail of `check_block` with supplied recursors (`inductive.rs:593-602`), from the generation's
output `out4`: `verify_recs` writes the certified supplied recursors over the generated ones and removes the
omitted ones, the metadata rows replace the formers' and `validate_all` revisits the block. The output
satisfies every physical invariant over the rows with the supplied recursors written, the omitted removed
and the metadata written. -/
theorem export_tail_ok (hbv : BuiltinsValidateFrame) {rows : U32 → Option env.Decl}
    {input out4 input5 input6 out : parse.Input} {inds : alloc.vec.Vec inductive.Ind}
    {ctors : alloc.vec.Vec inductive.Ctor} {recs : alloc.vec.Vec inductive.Rec} {hnames : Slice U32}
    {decls : alloc.vec.Vec env.Decl} {recursive reflexive : Bool} {nested : Usize} {res : U32}
    {ils : alloc.vec.Vec U32} {i0 : inductive.Ind} {ds : List env.Decl} {names : alloc.vec.Vec U32}
    {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    (hntI : NameTablesOK input.env)
    (hcl : ∀ rc ∈ recs.val, TermClosed input.t rc.d.ty ∧
      ∀ np ni nm nmin rules k ind, rc.d.kind = .Recursor np ni nm nmin rules k ind →
        ∀ rule ∈ rules.val, TermClosed input.t rule.rhs)
    (hrfs : ∀ r ∈ recs.val, DeclFacts input.t input.env r.d)
    (hok4 : StoreOK out4.t.u.levels out4.t.scope) (hlw4 : LevelArenaWF out4.t.u.levels) (hinst4 : InstOK out4.t)
    (hresLt : res.val < arenaLen out4.t.u.levels)
    (hxN4 : ArenaExtends input.t.scope.nodes out4.t.scope.nodes)
    (hxNm4 : ArenaExtends input.env.names out4.env.names) (hnt4 : NameTablesOK out4.env)
    (hst4 : ∀ W', StoreInv W' Ghost.init out4.checks out4.env)
    (hds : List.Forall₂ (IndRow i0.params recursive (alloc.vec.Vec.deref names) res) (inds.val.zip ils.val) ds)
    (hDeclRec : ∀ d ∈ decls.val, ∃ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind)
    (hRow4 : ∀ d ∈ decls.val, RowOK out4.t out4.env d)
    (hindF4 : ∀ i ∈ inds.val, DeclFacts out4.t out4.env i.d)
    (hE4 : EnvOK out4.t out4.env synthetic.Context.LIVE
      (decls.val.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
          (ctors.val.foldl (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
              Function.update r c.d.name (some (ctorRow i0.params c)))
            (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows))))
    (hdcI : DepClosed input) (hokI : StoreOK input.t.u.levels input.t.scope) (hrowsI : EnvRows input.env rows)
    (hd4 : DepFields out4 input) (hfresh : ∀ d ∈ decls.val, rows d.name = none)
    (hdi : ∀ d ∈ decls.val, ∀ i ∈ inds.val, d.name ≠ i.d.name)
    (hvr : inductive.verify_recs out4 (alloc.vec.Vec.deref recs) (alloc.vec.Vec.deref decls) hnames =
      Result.ok (.Ok (), input5))
    (hmeta : inductive.install_inductive_metadata input5 (alloc.vec.Vec.deref inds) recursive reflexive nested res
      (alloc.vec.Vec.deref ils) = Result.ok input6)
    (hval : inductive.validate_all input6 used = Result.ok (.Ok (), out))
    (hcI : ∀ i ∈ inds.val, TermClosed input.t i.d.ty) (hcC : ∀ c ∈ ctors.val, TermClosed input.t c.d.ty)
    (hEI : EnvOK input.t input.env synthetic.Context.LIVE rows) :
    ∃ (dsSup dsMeta : List env.Decl),
      List.Forall₂ (SuppliedRow decls.val) recs.val dsSup ∧
      List.Forall₂ (MetaRow recursive reflexive nested res) (inds.val.zip ils.val) dsMeta ∧
      StoreOK out.t.u.levels out.t.scope ∧ LevelArenaWF out.t.u.levels ∧ InstOK out.t ∧ NameTablesOK out.env ∧
      ArenaExtends out4.t.scope.nodes out.t.scope.nodes ∧ ArenaExtends out4.t.u.levels out.t.u.levels ∧
      out.env.names = out4.env.names ∧ out.checks = out4.checks ∧
      (∀ W', StoreInv W' Ghost.init out.checks out.env) ∧
      EnvOK out.t out.env synthetic.Context.LIVE
        (dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
          (fun n => if n ∈ omittedNames decls.val recs.val then none else
            dsSup.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
              (decls.val.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
                (ctors.val.foldl (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
                    Function.update r c.d.name (some (ctorRow i0.params c)))
                  (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
                    rows))) n)) ∧
      (∀ actual ∈ recs.val, SuppliedRecCert (arenaCell out4.t.scope.nodes) out.t decls.val actual) ∧
      (∀ actual ∈ recs.val, ∀ np ni nm nmin rules k ind, actual.d.kind = .Recursor np ni nm nmin rules k ind →
        ∀ r ∈ rules.val, ∀ raw, RawTermDenotes (arenaCell out4.t.scope.nodes) r.rhs raw → ∀ c, ConstIn c raw →
          c ∉ omittedNames decls.val recs.val) ∧
      (∀ n, SetMem used n → ∀ d, env.Environment.get out.env n = Result.ok (.Ok d) →
        (∀ raw, RawTermDenotes (arenaCell out.t.scope.nodes) d.ty raw → ∀ c, ConstIn c raw →
          c ∉ omittedNames decls.val recs.val) ∧
        ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val, ∀ raw,
          RawTermDenotes (arenaCell out.t.scope.nodes) r.rhs raw → ∀ c, ConstIn c raw →
            c ∉ omittedNames decls.val recs.val) ∧
      DepClosed out ∧ (MarksBelow input (arenaLen input.t.scope.nodes) → MarksBelow out (arenaLen input.t.scope.nodes)) ∧
      ∀ n d, env.Environment.get out.env n = Result.ok (.Ok d) →
        TermClosed input.t d.ty ∧ (∀ val hints, d.kind = .Definition val hints → TermClosed input.t val) ∧
        ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val,
          TermClosed input.t r.rhs := by
  have hgen : GeneratedReads (arenaCell out4.t.scope.nodes) (alloc.vec.Vec.deref decls).val := by
    rw [vec_deref_val]
    intro d hd
    obtain ⟨⟨raw, hr, -⟩, -, hrhs, -⟩ := hRow4 d hd
    exact ⟨⟨raw, hr⟩, fun np ni nm nmin rules k ind hk r hr' =>
      let ⟨raw', h', _⟩ := hrhs np ni nm nmin rules k ind r hk hr'
      ⟨raw', h'⟩⟩
  obtain ⟨dsSup, hdsSup, htab5, hinp5, hn5, hm5, hk5, hi5, hxN5, hxL5, hok5, hlw5, hinst5, hcert, havoid⟩ :=
    verify_recs_ok hok4 hlw4 hinst4 hgen hE4.table hvr
  rw [vec_deref_val, vec_deref_val] at hdsSup hcert havoid
  simp only [vec_deref_val] at htab5
  have ht5 : ∀ {x : env.Decl}, x ∈ dsSup → ∃ a ∈ recs.val, SuppliedRow decls.val a x := fun hx =>
    forall₂_left_exists hdsSup.flip _ hx
  have hck5 : input5.checks = out4.checks := by rw [hinp5]
  have hdf5 : ∀ a ∈ recs.val, DeclFacts input5.t out4.env a.d := fun a ha =>
    (hrfs a ha).grow (hxN4.trans hxN5) hntI.1 hE4.namesWF hxNm4
  have hrow5 : ∀ x ∈ dsSup, RowOK input5.t out4.env x := by
    intro x hx
    obtain ⟨a, ha, g, hg, hgn, rfl⟩ := ht5 hx
    obtain ⟨-, -, -, -, -, ap, ai, am, an, rules, ak, i3, er, i4, hka, -⟩ := hcert a ha
    obtain ⟨gp, gi, gm, gn, grules, gk, gind, hkg⟩ := hDeclRec g hg
    have hkd : withInduct a.d.kind g.kind = .Recursor ap ai am an rules ak gind := by rw [hka, hkg]; rfl
    obtain ⟨hty, hsafe, hlt⟩ := hdf5 a ha
    refine ⟨hty, fun val hints hk => ?_, fun np ni nm nmin rules' k ind r hk hr => ?_,
      fun np ni ctors' rec refl nst all res' idx hk => ?_, fun parent cparams fields hk => ?_, hsafe, hlt,
      fun q hk => ?_⟩
    all_goals simp only [hkd] at hk
    · cases hk
    · obtain ⟨-, -, -, -, rfl, -, -⟩ := hk
      exact termClosed_mono ((hcl a ha).2 ap ai am an rules ak i3 hka r hr) (hxN4.trans hxN5)
    · cases hk
    · cases hk
    · cases hk
  have hE5 := (hE4.grow hxN5 hlw4.mem hlw5.mem hxL5).of_rows htab5 hn5 hm5 (fun n d hd => by
    split at hd
    · cases hd
    · rcases foldl_update_mem_or (·.name) (fun x => x) dsSup _ n d hd with ⟨x, hx, -, hdx⟩ | ⟨hb, -⟩
      · rw [hdx]
        exact .inr (hrow5 x hx)
      · exact .inl hb)
  have hres5 := Nat.lt_of_lt_of_le hresLt (arenaLen_le_of_extends hlw4.mem hlw5.mem hxL5)
  have hfs5 : ∀ i ∈ inds.val, DeclFacts input5.t input5.env i.d := fun i hi =>
    (hindF4 i hi).grow hxN5 hE4.namesWF hE5.namesWF (by rw [hn5]; exact ArenaExtends.refl _)
  obtain ⟨dsMeta, hdsMeta, hckOut, hnmOut, -, -, -, hntOut, hokOut, hlwOut, hinstOut, hxNOut, hxLOut, hEOut, -⟩ :=
    block_tail_ok hbv hmeta hval _ hok5 hlw5 hinst5 hE5 hres5 hfs5
  have hav := export_validate_avoid (omitted := omittedNames decls.val recs.val) hbv hdcI hokI hrowsI
    (by rw [hinp5]; exact hd4) (hxN4.trans hxN5) hok5 hlw5 hinst5 hE5 hres5 hfs5
    (fun n d hd => by
      have hnom : n ∉ omittedNames decls.val recs.val := fun hm => by
        obtain ⟨x, hx, hxn⟩ := List.mem_map.mp (List.mem_filter.mp hm).1
        rw [← hxn, hfresh x hx] at hd
        cases hd
      simp only [omittedNames] at hnom
      simp only [hnom, ↓reduceIte]
      exact foldl_update_isSome _ _ _ (foldl_update_isSome _ _ _ (foldl_update_isSome _ _ _
        (foldl_update_isSome _ _ _ ⟨d, hd⟩))))
    (fun n hn => by simp only [omittedNames] at hn ⊢; simp [hn])
    (fun i hi hm => by
      obtain ⟨x, hx, hxn⟩ := List.mem_map.mp (List.mem_filter.mp hm).1
      exact hdi x hx i hi hxn) hmeta hval
  have hstOut := storeInv_of_opaque_rows hst4 hE4 hEOut (fun n d hR4 hop => by
    rcases foldl_update_mem_or (·.name) (fun x => x) decls.val _ n d hR4 with ⟨x, hx, -, hdx⟩ | ⟨h2, hneD⟩
    · obtain ⟨_, _, _, _, _, _, _, hk⟩ := hDeclRec x hx
      rw [hdx] at hop
      simp [classOf, declInfo, hk] at hop
    rcases foldl_update_mem_or (·.d.name) (ctorRow i0.params) ctors.val _ n d h2 with ⟨c, -, -, hdc⟩ | ⟨h1, -⟩
    · rw [hdc] at hop
      simp [classOf, declInfo, ctorRow] at hop
    rcases foldl_update_mem_or (·.name) (fun x => x) ds rows n d h1 with ⟨x, hx, -, hdx⟩ | ⟨-, hneS⟩
    · obtain ⟨ik, -, nv, ident, -, hxe⟩ := forall₂_left_exists hds.flip _ hx
      rw [hdx, hxe] at hop
      simp [classOf, declInfo] at hop
    have hnom : ¬ n ∈ omittedNames decls.val recs.val := fun hm => by
      obtain ⟨x, hx, hxn⟩ := List.mem_map.mp (List.mem_filter.mp hm).1
      exact hneD x hx hxn
    have hnsup : ∀ x ∈ dsSup, x.name ≠ n := fun x hx => by
      obtain ⟨a, -, g, hg, hgn, hxe⟩ := ht5 hx
      rw [hxe]
      exact hgn ▸ hneD g hg
    have hnmeta : ∀ dm ∈ dsMeta, dm.name ≠ n := fun dm hdm => by
      obtain ⟨ik, hik, ident, hdme⟩ := forall₂_left_exists hdsMeta.flip _ hdm
      obtain ⟨x, hx, nv, ident', -, hxe⟩ := forall₂_left_exists hds _ hik
      have := hneS x hx
      rw [hxe] at this
      rw [hdme]
      exact this
    unfold omittedNames at hnom
    rw [foldl_update_eq_of_forall_ne (·.name) (fun x => x) dsMeta _ n hnmeta]
    simp only [hnom, ↓reduceIte]
    rw [foldl_update_eq_of_forall_ne (·.name) (fun x => x) dsSup _ n hnsup]
    exact hR4)
  rw [hck5] at hckOut
  obtain ⟨hinp6, -, -, -, -, dsm, hdsm, hE6⟩ := install_inductive_metadata_ok hmeta hE5 hres5
    (fun i hi => hfs5 i (by rw [vec_deref_val] at hi; exact hi))
  rw [vec_deref_val, vec_deref_val] at hdsm
  have ht6 : input6.t = input5.t := by rw [hinp6]
  have hd6 : DepFields input6 input := by rw [hinp6, hinp5]; exact hd4
  have hxN6 : ArenaExtends input.t.scope.nodes input6.t.scope.nodes := by rw [ht6]; exact hxN4.trans hxN5
  have hdc6 : DepClosed input6 :=
    DepClosed.grow hdcI hokI hxN6
      (fun n hn => declared_of_rows hE6.table hd6.1 hn (foldl_update_isSome (·.name) (fun x => x) dsm (by
        obtain ⟨d, hd⟩ := declared_rows hrowsI hn
        have hnom : n ∉ omittedNames decls.val recs.val := fun hm => by
          obtain ⟨x, hx, hxn⟩ := List.mem_map.mp (List.mem_filter.mp hm).1
          rw [← hxn, hfresh x hx] at hd
          cases hd
        simp only [omittedNames] at hnom
        simp only [hnom, ↓reduceIte]
        exact foldl_update_isSome _ _ _ (foldl_update_isSome _ _ _ (foldl_update_isSome _ _ _
          (foldl_update_isSome _ _ _ ⟨d, hd⟩))))))
      hd6.2.1 hd6.2.2.2 hd6.2.2.1
  obtain ⟨hdcOut, hmkOut⟩ := validate_all_dep_marks hbv hval hE6.table (by rw [ht6]; exact hok5)
    (by rw [ht6]; exact hlw5) (by rw [ht6]; exact hinst5) hdc6
  have hclAll : ∀ n d, env.Environment.get input6.env n = Result.ok (.Ok d) →
      TermClosed input.t d.ty ∧ (∀ val hints, d.kind = .Definition val hints → TermClosed input.t val) ∧
      ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val,
        TermClosed input.t r.rhs := by
    intro n d hget
    have hd := (env_get_rows hE6.table n d).mp hget
    rcases foldl_update_mem_or (·.name) (fun x => x) dsm _ n d hd with ⟨x, hx, -, hdx⟩ | ⟨hb, -⟩
    · obtain ⟨ik, hik, ident, hxe⟩ := forall₂_left_exists hdsm.flip _ hx
      subst hdx
      rw [hxe]
      exact ⟨hcI ik.1 (List.of_mem_zip hik).1, fun _ _ hk => (by cases hk), fun _ _ _ _ _ _ _ hk => (by cases hk)⟩
    split at hb
    · cases hb
    rename_i hnom
    rcases foldl_update_mem_or (·.name) (fun x => x) dsSup _ n d hb with ⟨x, hx, -, hdx⟩ | ⟨hb, hneSup⟩
    · obtain ⟨a, ha, g, -, -, hxe⟩ := ht5 hx
      subst hdx
      rw [hxe]
      obtain ⟨-, -, -, -, -, ap, ai, am, an, rules0, ak, i3, er, i4, hak, -⟩ := hcert a ha
      refine ⟨(hcl a ha).1, fun val hints hk => ?_, fun np ni nm nmin rules k ind hk r hr => ?_⟩
      · simp only [hak] at hk
        unfold withInduct at hk
        split at hk <;> cases hk
      · obtain ⟨ind', hka⟩ := withInduct_eq_recursor hk
        exact (hcl a ha).2 np ni nm nmin rules k ind' hka r hr
    rcases foldl_update_mem_or (·.name) (fun x => x) decls.val _ n d hb with ⟨x, hx, hxn, -⟩ | ⟨hb, -⟩
    · exfalso
      have hrec : ∃ a ∈ recs.val, a.d.name = n := by
        by_contra hno
        apply hnom
        refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨x, hx, hxn⟩, ?_⟩
        rw [List.all_eq_true]
        intro a ha
        exact bne_iff_ne.mpr fun he => hno ⟨a, ha, he⟩
      obtain ⟨a, ha, han⟩ := hrec
      obtain ⟨y, hy, g, -, -, hye⟩ := forall₂_left_exists hdsSup _ ha
      exact hneSup y hy (by rw [hye]; exact han)
    rcases foldl_update_mem_or (·.d.name) (ctorRow i0.params) ctors.val _ n d hb with ⟨c, hc, -, hdc⟩ | ⟨hb, -⟩
    · subst hdc
      exact ⟨hcC c hc, fun _ _ hk => (by simp [ctorRow] at hk), fun _ _ _ _ _ _ _ hk => (by simp [ctorRow] at hk)⟩
    rcases foldl_update_mem_or (·.name) (fun x => x) ds rows n d hb with ⟨x, hx, -, hdx⟩ | ⟨hb, -⟩
    · obtain ⟨ik, hik, nv, ident, -, hxe⟩ := forall₂_left_exists hds.flip _ hx
      subst hdx
      rw [hxe]
      exact ⟨hcI ik.1 (List.of_mem_zip hik).1, fun _ _ hk => (by cases hk), fun _ _ _ _ _ _ _ hk => (by cases hk)⟩
    exact ⟨hEI.tyClosed n d hb, fun val hints hk => hEI.valueClosed n d val hints hb hk,
      fun np ni nm nmin rules k ind hk r hr => hEI.rhsClosed n d np ni nm nmin rules k ind r hb hk hr⟩
  obtain ⟨hevOut, -⟩ := validate_all_safe hval hE6.table hE6.namesWF
  refine ⟨dsSup, dsMeta, hdsSup, hdsMeta, hokOut, hlwOut, hinstOut, hntOut (hnt4.congr hn5 hm5 hk5 hi5),
    hxN5.trans hxNOut, hxL5.trans hxLOut, hnmOut.trans hn5, hckOut, by rw [hckOut]; exact hstOut, hEOut,
    fun a ha => (hcert a ha).mono hxNOut hxLOut, havoid, hav, hdcOut,
    fun hm => hmkOut input.t.scope.nodes hokI.terms.nodesWF hxN6 (fun n _ d hd => ?_) (hd6.marksBelow hm),
    fun n d hget => hclAll n d (by rw [← hevOut]; exact hget)⟩
  obtain ⟨⟨raw, hraw, -⟩, -, hrules⟩ := hclAll n d ((env_get_rows hE6.table n d).mpr hd)
  exact ⟨⟨raw, hraw⟩, fun np ni nm nmin rules k ind hk r hr =>
    let ⟨raw', h', _⟩ := hrules np ni nm nmin rules k ind hk r hr
    ⟨raw', h'⟩⟩

#print axioms export_tail_ok

/-- `inductive::reserved_recursor_names`' loop (`inductive.rs:796-802`) gives each name the structural
name `X.rec` keyed by it. -/
theorem reserved_recursor_names_loop_keys :
    ∀ (iter : core.slice.iter.Iter U32) (inp : parse.Input) (recnames : alloc.vec.Vec U32)
      (out : alloc.vec.Vec U32 × parse.Input),
      inductive.reserved_recursor_names_loop iter inp recnames = Result.ok out → NameTablesOK inp.env →
      ∃ new : List U32, out.1.val = recnames.val ++ new ∧
        List.Forall₂ (fun n rn => arenaCell out.2.env.name_keys rn.val = some (.Str n (toStr "rec")))
          (sliceRest iter) new ∧ ArenaExtends inp.env.name_keys out.2.env.name_keys := by
  partial_induct inductive.reserved_recursor_names_loop
  intro loop ih iter inp recnames out h hnt
  obtain ⟨⟨o, iter1⟩, hnext, h1⟩ := bind_eq_ok h
  obtain ⟨ho1, hrest⟩ := slice_next_rest hnext
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none =>
    simp only at h1
    cases Result.ok_injective h1
    have hnil : sliceRest iter = [] := List.head?_eq_none_iff.mp ho1.symm
    rw [hnil]
    exact ⟨[], by simp, .nil, ArenaExtends.refl _⟩
  | some n =>
    simp only at h1
    have hcons : sliceRest iter = n :: sliceRest iter1 := by
      rw [hrest]; exact (List.cons_head?_tail ho1.symm).symm
    obtain ⟨⟨i, e⟩, hsn, h2⟩ := bind_eq_ok h1
    try simp only [Aeneas.Std.uncurry_apply_pair] at h2
    obtain ⟨recnames1, hpush, h3⟩ := bind_eq_ok h2
    obtain ⟨hnt', -, hcell, hxk⟩ := str_name_tables hnt hsn
    obtain ⟨new, heq, hf, hx⟩ := ih iter1 { inp with env := e } recnames1 out h3 hnt'
    refine ⟨i :: new, by rw [heq, Layered.Nbe.vec_push hpush]; simp, ?_, hxk.trans hx⟩
    rw [hcons]
    exact .cons (hx _ _ hcell) hf

theorem forall₂_key_nodup {α β γ : Type} {f : β → Option γ} {g : α → γ} (hg : ∀ a a', g a = g a' → a = a') :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ (fun a b => f b = some (g a)) xs ys → xs.Nodup → ys.Nodup
  | _, _, .nil, _ => .nil
  | _, _, @List.Forall₂.cons _ _ _ a b as' bs' hab hrest, hnd => by
    refine .cons (fun hb' => ?_) (forall₂_key_nodup hg hrest (List.nodup_cons.mp hnd).2)
    obtain ⟨a', ha', hab'⟩ := forall₂_left_exists hrest.flip _ hb'
    rw [hab] at hab'
    exact (List.nodup_cons.mp hnd).1 (hg _ _ (Option.some.inj hab') ▸ ha')

/-- `inductive::reserved_recursor_names` (`inductive.rs:796-802`) gives distinct names distinct recursor
names. -/
theorem reserved_recursor_names_nodup {inp inp' : parse.Input} {names : Slice U32} {recnames : alloc.vec.Vec U32}
    (hnt : NameTablesOK inp.env) (hnd : names.val.Nodup)
    (h : inductive.reserved_recursor_names inp names = Result.ok (recnames, inp')) : recnames.val.Nodup := by
  unfold inductive.reserved_recursor_names at h
  obtain ⟨iter, hiter, h1⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  obtain ⟨new, heq, hf, -⟩ := reserved_recursor_names_loop_keys _ inp _ (recnames, inp') h1 hnt
  have hnew : recnames.val = new := by
    simpa [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] using heq
  rw [hnew]
  have hsr : sliceRest ({ slice := names, i := 0 } : core.slice.iter.Iter U32) = names.val := by simp [sliceRest]
  rw [hsr] at hf
  exact forall₂_key_nodup (fun a a' h => by cases h; rfl) hf hnd

/-- **Admission of an NDJSON inductive record with supplied recursors** (`inductive::add`,
`inductive.rs:474-482` → `check_block` → `generate_nested` → `verify_recs` → metadata → `validate_all`):
the record runs `check_block` with its supplied recursors on the input with the header's levels interned,
and every supplied recursor is total with distinct universe parameters. For a safe block whose string-named
types and constructors are parameterless and total, the generation is that of the block with generated
recursors, with every certificate `inductive_generate_inner_of_front` gives, and on the non-nested run the
output satisfies every physical invariant over the rows with the supplied recursors written, the omitted
ones removed and the metadata written; every supplied recursor is certified against the generated one of
its name, and its rules mention no omitted recursor. -/
theorem inductive_add_export_generate_inner
    (hF : NativeAuthorizedFrame) (hNP : NestedPassFrame) (hRA : RecursorNamesAuthFrame)
    (hbv : BuiltinsValidateFrame) (hauth : AuthorizedMono)
    (hccr : ComputationRulesFrame) (hNR : AuthorizedNatReserved)
    {rows : U32 → Option env.Decl} {input out : parse.Input} {v : json.Value} {kn : nbe.Known}
    (hokI : StoreOK input.t.u.levels input.t.scope) (hlwI : LevelArenaWF input.t.u.levels)
    (hinstI : InstOK input.t) (hEI : EnvOK input.t input.env synthetic.Context.LIVE rows)
    (hKI : nbe.Known.new input.env synthetic.Context.LIVE = Result.ok kn)
    (hstI : StoreInvAt input.t input.env kn input.checks) (hntI : NameTablesOK input.env)
    (hT : IngestTablesOK input) (hV : VisibleOK input)
    (hdcI : DepClosed input) (h : inductive.add input v = Result.ok (.Ok (), out)) :
    ∃ (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor)
      (header : inductive.BlockHeader) (recs : alloc.vec.Vec inductive.Rec) (input1 input3 : parse.Input)
      (recnames : alloc.vec.Vec U32) (i0 : inductive.Ind),
      inductive.check_block input1 inds ctors header (.Export recs) = Result.ok (.Ok (), out) ∧
      header.names.val = inds.val.map (·.d.name) ∧ input1 = { input with t := input1.t } ∧
      inds.val[0]? = some i0 ∧ (∀ r ∈ recs.val, r.d.«partial» = false ∧ r.d.params.val.Nodup) ∧
      (blockNames inds.val ctors.val recs.val).Nodup ∧
      (∀ i ∈ inds.val, TermClosed input.t i.d.ty) ∧ (∀ c ∈ ctors.val, TermClosed input.t c.d.ty) ∧
      (∀ rc ∈ recs.val, TermClosed input.t rc.d.ty ∧ ∀ np ni nm nmin rules k ind,
        rc.d.kind = .Recursor np ni nm nmin rules k ind → ∀ rule ∈ rules.val, TermClosed input.t rule.rhs) ∧
      recnames.val.Nodup ∧ (∀ rn ∈ recnames.val, rn ∉ header.names.val ∧ ∀ c ∈ ctors.val, c.d.name ≠ rn) ∧
      (∀ i ∈ inds.val, i.d.unsafe_ = i0.d.unsafe_ ∧ i.params = header.np ∧ i.d.params.val = header.ps.val ∧
        i.all.val = header.names.val) ∧
      (∀ c ∈ ctors.val, c.d.unsafe_ = i0.d.unsafe_ ∧ c.d.params.val = header.ps.val ∧ c.params = header.np) ∧
      input3.t = input1.t ∧ input3.checks = input1.checks ∧
      (∃ input1' : parse.Input, input1'.t = input1.t ∧ input1'.env = input1.env ∧ input1'.checks = input1.checks ∧
        inductive.reserved_recursor_names input1' (alloc.vec.Vec.deref header.names) = Result.ok (recnames, input3)) ∧
      ((∀ i ∈ inds.val, i.d.unsafe_ = false) → (∀ c ∈ ctors.val, c.d.unsafe_ = false) →
      (∀ r ∈ recs.val, r.d.unsafe_ = false) →
        ∃ nst1 : inductive.Nested,
          (∃ (nst : inductive.Nested) (inp1' inp2_0 : parse.Input),
            inductive.Nested.new input3 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) =
              Result.ok (.Ok nst, inp1') ∧
            inductive.Nested.replace_ctors nst inp1' = Result.ok (.Ok (), nst1, inp2_0)) ∧
          -- Non-nested branch (`nst1.mapping.val = []`):
          (nst1.mapping.val = [] →
            ∃ (inp2 out4 : parse.Input) (decls : alloc.vec.Vec env.Decl)
              (recursive reflexive : Bool) (nested : Usize) (res : U32) (ils : alloc.vec.Vec U32),
            nested = 0#usize ∧
            inductive.generate_nested input3 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
              (alloc.vec.Vec.deref recnames) .Generated =
              Result.ok (.Ok (decls, recursive, reflexive, nested, res, ils), out4) ∧
            (∃ (nst : inductive.Nested) (inp1' : parse.Input),
              inductive.Nested.new input3 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) =
                Result.ok (.Ok nst, inp1') ∧
              inductive.Nested.replace_ctors nst inp1' = Result.ok (.Ok (), nst1, inp2)) ∧
            inductive.generate_inner inp2 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
              (alloc.vec.Vec.deref recnames) = Result.ok (.Ok (decls, recursive, reflexive, res, ils), out4) ∧
            inp2.env = input3.env ∧
            ArenaExtends input.t.scope.nodes inp2.t.scope.nodes ∧
            ArenaExtends input.t.u.levels inp2.t.u.levels ∧
            ArenaExtends input.env.names inp2.env.names ∧
            StoreOK inp2.t.u.levels inp2.t.scope ∧ LevelArenaWF inp2.t.u.levels ∧ InstOK inp2.t ∧
            EnvOK inp2.t inp2.env synthetic.Context.LIVE rows ∧
            nbe.Known.new inp2.env synthetic.Context.LIVE = Result.ok kn ∧
            StoreInvAt inp2.t inp2.env kn inp2.checks ∧
            NameTablesOK inp2.env ∧
            (∀ rn ∈ recnames.val, rn.val < arenaLen inp2.env.names ∧
              ∀ text, arenaCell inp2.env.names rn.val = some text → text ∉ reservedTexts) ∧
            -- Phase 1–3 certificates:
            (∃ (ck1 : check.Checker) (G1 : Ghost) (Δ1 : Ctx) (ul : Lvl) (params : alloc.vec.Vec U32)
                (pqs : List (U32 × RawTerm)) (names levels : alloc.vec.Vec U32) (ds : List env.Decl)
                (ck3 : check.Checker) (G3 : Ghost) (Δ3 : Ctx)
                (shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize))))
                (ck5 : check.Checker) (G5 : Ghost) (Δ5 : Ctx) (b : Bool) (t7 : term.Terms),
                Inv (engineWorld ck1.en) G1 Δ1 ck1.en ∧
                WorldExtends (staticWorld inp2.t inp2.env synthetic.Context.LIVE kn) (engineWorld ck1.en) ∧
                EnvOK ck1.en.t ck1.en.env ck1.en.context rows ∧
                (ck1.en.env = inp2.env ∧ ck3.en.env.name_map = inp2.env.name_map) ∧
                Δ1.params = i0.d.params.val ∧ Δ1.unsafe_ = i0.d.unsafe_ ∧ Δ1.partial_ = false ∧
                LvlEval (arenaCell ck1.en.t.u.levels) res ul ∧
                List.Forall₂ (LvlEval (arenaCell ck1.en.t.u.levels)) levels.val (paramLevels i0.d.params.val) ∧
                (∀ ind ∈ inds.val, FormerCert (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets params
                  i0.params.val ind.d.ty (i0.params.val + ind.indices.val) ul) ∧
                (∀ S, NamesFresh (engineWorld ck1.en) S →
                  (∀ ind ∈ inds.val, ∀ c, CTermNames (engineWorld ck1.en).node ind.d.ty c → S c = false) →
                  ∀ (s : Fin inds.val.length),
                  ∃ xs, xs.length = i0.params.val + (inds.val[s.val]'s.isLt).indices.val ∧
                    FormerCertClean (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets params (fun c => S c = false)
                      (inds.val[s.val]'s.isLt).d.ty i0.params.val xs ul ∧
                    (∀ k (hk : k < xs.length) xi, arenaCell ck1.en.t.scope.nodes (xs[k]'hk).1.val = some (.Free xi) →
                      ∀ lid l, G1.locals Δ1.context lid = some l → l.index = xi.val → l.ty.Below 0 ∧ l.value = none) ∧
                    ∀ k (hk : k < xs.length), BinderPolarity (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets
                      (decide (s.val = 0)) i0.params.val k (xs[k]'hk)) ∧
                (∀ (s : Fin inds.val.length),
                  ∀ i, ¬ CTermFrees (engineWorld ck1.en).node (inds.val[s.val]'s.isLt).d.ty i) ∧
                GadgetsInv ck1.en.t rows ck1.gadgets ∧
                OpenedRun ck1.en.t.scope.nodes ck1.en.locals params.val pqs ∧
                params.val.length = i0.params.val ∧
                (∀ i ∈ inds.val.take ils.val.length,
                  i.ctors.val = (ctors.val.filter fun c => decide (c.induct = i.d.name)).map (·.d.name)) ∧
                List.Forall₂ (IndRow i0.params recursive (alloc.vec.Vec.deref names) res) (inds.val.zip ils.val) ds ∧
                ils.val.length = inds.val.length ∧
                (Inv (engineWorld ck3.en) G3 Δ3 ck3.en ∧ OuterOK (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) ck3.en ∧ ck3.en.context = synthetic.Context.LIVE ∧ ck3.en.known = ck1.en.known ∧ ck3.en.env.names = ck1.en.env.names ∧ (∃ added, ck3.en.locals.val = ck1.en.locals.val ++ added)) ∧
                WorldExtends (engineWorld ck1.en) (engineWorld ck3.en) ∧
                LevelArenaWF ck3.en.t.u.levels ∧
                ArenaExtends ck1.en.t.scope.nodes ck3.en.t.scope.nodes ∧
                ArenaExtends ck1.en.t.u.levels ck3.en.t.u.levels ∧
                Δ3.params = i0.d.params.val ∧ Δ3.unsafe_ = i0.d.unsafe_ ∧ Δ3.partial_ = false ∧
                List.Forall₂ (fun x sh => ∃ ck0 : check.Checker, ck0.en.env = ck3.en.env ∧
                  ck0.en.context = synthetic.Context.LIVE ∧
                  CtorCert (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows)
                    (engineWorld ck3.en) G3.locals Δ3 ck0 ck3 x inds.slice
                    (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels) ul .Positive sh) ctors.val shapes.val ∧
                Inv (engineWorld ck5.en) G5 Δ5 ck5.en ∧
                WorldExtends (engineWorld ck3.en) (engineWorld ck5.en) ∧
                LevelArenaWF ck5.en.t.u.levels ∧
                ArenaExtends ck3.en.t.scope.nodes ck5.en.t.scope.nodes ∧
                ArenaExtends ck3.en.t.u.levels ck5.en.t.u.levels ∧
                Δ5.params = i0.d.params.val ∧ Δ5.unsafe_ = i0.d.unsafe_ ∧ Δ5.partial_ = false ∧
                (b = false → term.Terms.positive ck3.en.t res = Result.ok true ∨ (inds.val.length = 1 ∧ ctors.val = []) ∨
                  (inds.val.length = 1 ∧ ∃ c0 rc, ctors.val = [c0] ∧
                    RawTermDenotes (arenaCell ck3.en.t.scope.nodes) c0.d.ty rc ∧
                    FieldsFixedOrProp (engineWorld ck5.en) G5.locals Δ5 ck5.en rc params.val.length pqs)) ∧
                t7.scope = ck5.en.t.scope ∧ t7.instance_params = ck5.en.t.instance_params ∧
                ArenaExtends ck5.en.t.u.levels t7.u.levels ∧
                names.val = inds.val.map (·.d.name) ∧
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
                    Result.ok (.Ok b, ck5)) ∧
                -- Phase 4–5 recursors & metadata:
                (∃ (ck7 : check.Checker) (G7 : Ghost) (Δ7 : Ctx) (ck8 : check.Checker) (recps : alloc.vec.Vec U32)
                    (kLike : Bool) (elim : U32) (selfRec : inductive.Recursors)
                    (Pv Mv Miv : List (U32 × RawTerm))
                    (Rs : List (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec))
                    (Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm))),
                    Inv (engineWorld ck7.en) G7 Δ7 ck7.en ∧
                    WorldExtends (engineWorld ck5.en) (engineWorld ck7.en) ∧
                    ck7.en.t = t7 ∧
                    (∃ e7, ck7.en.env = e7 ∧
                      check.Checker.with_safety t7 e7 synthetic.Context.LIVE ck5.en.s recps i0.d.unsafe_ = Result.ok ck7 ∧
                      (b = true → e7 = ck5.en.env ∧ t7 = ck5.en.t) ∧
                      (b = false → ∃ n, inductive.fresh_universe ck5.en.env (alloc.vec.Vec.deref i0.d.params) =
                        Result.ok (n, e7) ∧ term.Terms.level ck5.en.t (level_ast.Univ.Param n) = Result.ok (elim, t7))) ∧
                    inductive.recursor_declarations ck7 inds.slice ctors.slice
                      (alloc.vec.Vec.deref shapes) recnames.slice
                      (alloc.vec.Vec.deref recps) (alloc.vec.Vec.deref levels) kLike elim = Result.ok (.Ok decls, ck8) ∧
                    selfRec.names = recnames.slice ∧
                    selfRec.universes = recps.slice ∧
                    selfRec.k = kLike ∧
                    RecDeclCerts rows ds ck5 ck7 ck8 selfRec out4.t.scope.nodes out4.t.u.levels Δ7 inds.val ctors.val i0
                      (alloc.vec.Vec.deref levels) elim Pv Mv Miv Rs Is ∧
                    List.Forall₂ (DeclOut selfRec inds.val ck8.en.t.scope.nodes Pv Mv Miv
                      (Pv.map fun q => RawTerm.free q.1) (Mv.map fun q => RawTerm.free q.1)
                      (Miv.map fun q => RawTerm.free q.1) Rs Is i0.params (Slice.len inds.slice) kLike)
                      decls.val (inds.val.zipIdx 0) ∧
                    (kLike = true ↔ inds.val.length = 1 ∧ universe.Terms.level_eq ck5.en.t res 0#u32 = Result.ok true ∧
                      ∃ c, ctors.val = [c] ∧ c.fields = 0#usize) ∧
                    (b = true → elim = 0#u32 ∧ recps = i0.d.params) ∧
                    (b = false → ∃ n, arenaCell ck7.en.t.u.levels elim.val = some (level_ast.Univ.Param n) ∧
                      recps.val = n :: i0.d.params.val ∧ n ∉ i0.d.params.val) ∧
                    (∃ (dsSup dsMeta : List env.Decl),
                      List.Forall₂ (SuppliedRow decls.val) recs.val dsSup ∧
                      List.Forall₂ (MetaRow recursive reflexive 0#usize res) (inds.val.zip ils.val) dsMeta ∧
                      StoreOK out.t.u.levels out.t.scope ∧ LevelArenaWF out.t.u.levels ∧ InstOK out.t ∧
                      NameTablesOK out.env ∧
                      ArenaExtends out4.t.scope.nodes out.t.scope.nodes ∧ ArenaExtends out4.t.u.levels out.t.u.levels ∧
                      out.env.names = out4.env.names ∧ out.checks = out4.checks ∧
                      (∀ W', StoreInv W' Ghost.init out.checks out.env) ∧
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
                                    rows))) n)) ∧
                      (∀ actual ∈ recs.val, SuppliedRecCert (arenaCell out4.t.scope.nodes) out.t decls.val actual) ∧
                      (∀ actual ∈ recs.val, ∀ np ni nm nmin rules k ind,
                        actual.d.kind = .Recursor np ni nm nmin rules k ind →
                        ∀ r ∈ rules.val, ∀ raw, RawTermDenotes (arenaCell out4.t.scope.nodes) r.rhs raw →
                          ∀ c, ConstIn c raw → c ∉ omittedNames decls.val recs.val) ∧
                  (∀ n ∈ blockNames inds.val ctors.val recs.val, ∀ d,
                    env.Environment.get out.env n = Result.ok (.Ok d) →
                    (∀ raw, RawTermDenotes (arenaCell out.t.scope.nodes) d.ty raw → ∀ c, ConstIn c raw →
                      c ∉ omittedNames decls.val recs.val) ∧
                    ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val,
                      ∀ raw, RawTermDenotes (arenaCell out.t.scope.nodes) r.rhs raw → ∀ c, ConstIn c raw →
                        c ∉ omittedNames decls.val recs.val) ∧
                  DepClosed out ∧
                  (MarksBelow input (arenaLen input.t.scope.nodes) → MarksBelow out (arenaLen input.t.scope.nodes)) ∧
                  ArenaExtends input.t.scope.nodes out4.t.scope.nodes ∧ ArenaExtends input.t.u.levels out4.t.u.levels ∧
                  ArenaExtends ck5.en.t.scope.nodes out4.t.scope.nodes ∧ ArenaExtends ck5.en.t.u.levels out4.t.u.levels ∧
                  (∀ d ∈ decls.val, rows d.name = none) ∧
                  (∀ d ∈ decls.val, ∃ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind) ∧
                  (∀ (j : Nat) (hj : j < decls.val.length), recnames.val[j]? = some (decls.val[j]'hj).name) ∧
                  (∀ d ∈ decls.val, d.«partial» = false ∧ ∀ np ni nm nmin rules k ind,
                    d.kind = .Recursor np ni nm nmin rules k ind → ind ∈ inds.val.map (·.d.name) ∧
                      ∀ r ∈ rules.val, r.ctor ∈ ctors.val.map (·.d.name)) ∧
                  (∀ n d, env.Environment.get out.env n = Result.ok (.Ok d) →
                    TermClosed input.t d.ty ∧ (∀ val hints, d.kind = .Definition val hints → TermClosed input.t val) ∧
                    ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val,
                      TermClosed input.t r.rhs) ∧
                  ArenaExtends input.env.names out4.env.names ∧
                  out4 = { input3 with t := out4.t, env := out4.env, checks := out4.checks } ∧
                  (∃ (input5 input6 : parse.Input)
                      (used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global),
                    inductive.verify_recs out4 (alloc.vec.Vec.deref recs) (alloc.vec.Vec.deref decls)
                      (alloc.vec.Vec.deref header.names) = Result.ok (.Ok (), input5) ∧
                    input5 = { out4 with t := input5.t, env := input5.env } ∧
                    inductive.install_inductive_metadata input5 (alloc.vec.Vec.deref inds) recursive reflexive 0#usize res
                      (alloc.vec.Vec.deref ils) = Result.ok input6 ∧
                    inductive.validate_all input6 used = Result.ok (.Ok (), out)) ∧
                  ∃ (input1' : parse.Input) (s2 : Slice inductive.Ind) (s3 : Slice inductive.Ctor)
                    (r : core.result.Result Unit (error_ast.Error error.Diagnostic)),
                    inductive.check_block_literals input1 s2 s3 (.Export recs) = Result.ok (r, input1') ∧
                    inductive.reserved_recursor_names input1' (alloc.vec.Vec.deref header.names) =
                      Result.ok (recnames, input3)))))) := by
  obtain ⟨inds, ctors, header, recs, input1, hcb, hfsI, hcfsI, hrfsI, hrnd, hnames, hnp, hinp1, hsc1, hxN1, hxL1,
    hok1, hlw1, hinst1, hE1, hK1, hst1, hnt1, -, -⟩ :=
    add_export_block_ok hF hokI hlwI hinstI hEI hKI hstI hntI hT hV h
  obtain ⟨input3, recnames, out4, decls, recursive, reflexive, nested, res, ils, i0, used, hi0, hcI, hcC, hcR, hNodup,
    -, hIndU, hCtorU, hrecLen, hRecTaken, ht3, hck3, hxNm3, hE3, hK3, hst3, hgn, hrrn, hnt3, hrecR, hused, -, hExp, hd3, hlitF⟩ :=
    check_block_front hRA hok1 hlw1 hE1 hK1 hst1 hnt1 hnp hcb
  obtain ⟨-, input5, input6, hvr, hmeta, hval⟩ := hExp recs rfl
  have hev1 : input1.env = input.env := by rw [hinp1]
  have hxs : ArenaExtends input1.t.scope.nodes input.t.scope.nodes := by rw [hsc1]; exact ArenaExtends.refl _
  have hrnNodup : recnames.val.Nodup := by
    obtain ⟨input1', -, he1, -, hr⟩ := hrrn
    have hnd : (alloc.vec.Vec.deref header.names).val.Nodup := by
      rw [vec_deref_val, hnames]
      exact (List.nodup_append.mp (List.nodup_append.mp hNodup).1).1
    exact reserved_recursor_names_nodup (by rw [he1]; exact hnt1) hnd hr
  refine ⟨inds, ctors, header, recs, input1, input3, recnames, i0, hcb, hnames, hinp1, hi0, hrnd, hNodup,
    fun i hi => termClosed_mono (hcI i hi) hxs, fun c hc => termClosed_mono (hcC c hc) hxs,
    fun rc hrc => ⟨termClosed_mono (hcR rc hrc).1 hxs,
      fun np ni nm nmin rules k ind hk r hr => termClosed_mono ((hcR rc hrc).2 np ni nm nmin rules k ind hk r hr) hxs⟩,
    hrnNodup,
    fun rn hrn => ⟨(hRecTaken rn hrn).2.1, (hRecTaken rn hrn).2.2⟩, hIndU,
    fun c hc => ⟨(hCtorU c hc).1, (hCtorU c hc).2.1, (hCtorU c hc).2.2.1⟩, ht3, hck3, hrrn, fun hsI hsC hsR => ?_⟩
  exact inductive_generate_inner_of_front hF hNP hauth hccr hNR _ hnames hinp1 hxN1 hxL1 hok1 hlw1 hinst1
    hnt1 hi0 hrecLen ht3 hck3 hxNm3 hE3 hK3 hst3 (generate_nested_export hgn) hnt3 hrecR
    (fun i hi => hfsI i hi (hsI i hi)) (fun c hc => ⟨⟨(hcfsI c hc).1 (hsC c hc), (hcfsI c hc).2⟩, hsC c hc⟩)
    (fun ds ck5 names hok4 hlw4 hinst4 hresLt hxN4 hxL4 hxN54 hxL54 hxNm4 hnt4 hst4 hds1 hDeclRec hRow4 hfr4 hDNj hdF hindF4
      hE4 hnest0 => by
      subst hnest0
      have hDN : ∀ d ∈ decls.val, d.name ∈ recnames.val := fun d hd => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
        exact List.mem_of_getElem? (hDNj j hj)
      have hd4 : DepFields out4 input := by
        rw [hfr4]
        exact hd3.trans (by rw [hinp1]; exact DepFields.refl _)
      have hfresh : ∀ d ∈ decls.val, rows d.name = none := fun d hd =>
        taken_false_rows hE3.table (hRecTaken _ (hDN d hd)).1
      have hdi : ∀ d ∈ decls.val, ∀ i ∈ inds.val, d.name ≠ i.d.name := fun d hd i hi he =>
        (hRecTaken _ (hDN d hd)).2.1 (by rw [hnames, he]; exact List.mem_map_of_mem hi)
      obtain ⟨dsSup, dsMeta, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, hav, hdcOut, hmkOut, hclOut⟩ :=
        export_tail_ok hbv hntI
        (fun rc hrc => ⟨termClosed_mono (hcR rc hrc).1 hxs,
          fun np ni nm nmin rules k ind hk r hr => termClosed_mono ((hcR rc hrc).2 np ni nm nmin rules k ind hk r hr) hxs⟩)
        (fun r hr => (hrfsI r hr (hsR r hr)).grow hxs hnt1.1 hntI.1 (by rw [hev1]; exact ArenaExtends.refl _))
        hok4 hlw4 hinst4 hresLt hxN4 hxNm4 hnt4 hst4 hds1 hDeclRec hRow4 hindF4 hE4 hdcI hokI hEI.table hd4 hfresh hdi
        hvr hmeta hval (fun i hi => termClosed_mono (hcI i hi) hxs) (fun c hc => termClosed_mono (hcC c hc) hxs) hEI
      refine ⟨dsSup, dsMeta, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14,
        fun n hn => hav n ((hused n).mpr hn), hdcOut, hmkOut, hxN4, hxL4, hxN54, hxL54, hfresh, hDeclRec, hDNj, hdF,
        fun n d hg => hclOut n d hg, hxNm4, hfr4, ⟨input5, input6, used, hvr, ?_, hmeta, hval⟩, hlitF⟩
      have hgen : GeneratedReads (arenaCell out4.t.scope.nodes) (alloc.vec.Vec.deref decls).val := by
        rw [vec_deref_val]
        intro d hd
        obtain ⟨⟨raw, hr, -⟩, -, hrhs, -⟩ := hRow4 d hd
        exact ⟨⟨raw, hr⟩, fun np ni nm nmin rules k ind hk r hr' =>
          let ⟨raw', h', _⟩ := hrhs np ni nm nmin rules k ind r hk hr'
          ⟨raw', h'⟩⟩
      obtain ⟨-, -, -, hinp5, -⟩ := verify_recs_ok hok4 hlw4 hinst4 hgen hE4.table hvr
      exact hinp5)

#print axioms inductive_add_export_generate_inner

/-- A term decoded in a node arena whose nodes mention only levels satisfying `P` has only such levels. -/
theorem rawTermDenotes_levelsOK {nodes : Nat → Option expr_ast.Node} {P : U32 → Prop}
    (hlv : ∀ i x, nodes i = some x → NodeLevelsOK P x) {e : U32} {raw : RawTerm}
    (hr : RawTermDenotes nodes e raw) : raw.LevelsOK P := by
  induction hr with
  | sort h => exact hlv _ _ h
  | const h => exact hlv _ _ h
  | app _ _ _ ihf iha | lam _ _ _ ihf iha | pi _ _ _ ihf iha => exact ⟨ihf, iha⟩
  | letE _ _ _ _ iht ihv ihb => exact ⟨iht, ihv, ihb⟩
  | proj _ _ ihs => exact ihs
  | _ => trivial

theorem substOf_paramLevels_self (ps : List U32) (φ : Assign) : substOf ps (paramLevels ps) φ = φ := by
  funext p
  unfold substOf paramLevels
  induction ps with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.find?_cons]
    cases hap : (a == p)
    · exact ih
    · have : a = p := by simpa using hap
      subst this
      rfl

/-- Substituting parameters by themselves maps a term whose levels evaluate to itself. -/
theorem rawLvlMap_params_self {levels : Nat → Option level_ast.Univ} {ps : List U32} :
    ∀ {raw : RawTerm}, raw.LevelsOK (fun l => ∃ lv, LvlEval levels l lv) →
      RawLvlMap (LevelSubst levels ps (paramLevels ps)) raw raw := by
  have hR : ∀ l, (∃ lv, LvlEval levels l lv) → LevelSubst levels ps (paramLevels ps) l l := fun l ⟨lv, h⟩ =>
    ⟨lv, h, by simp only [substOf_paramLevels_self]; exact h⟩
  intro raw
  induction raw with
  | sort l => exact fun h => .sort (hR l h)
  | const n ls => exact fun h => .const (List.forall₂_same.mpr fun l hl => hR l (h l hl))
  | app f a ihf iha => exact fun h => .app (ihf h.1) (iha h.2)
  | lam f a ihf iha => exact fun h => .lam (ihf h.1) (iha h.2)
  | pi f a ihf iha => exact fun h => .pi (ihf h.1) (iha h.2)
  | letE t v b iht ihv ihb => exact fun h => .letE (iht h.1) (ihv h.2.1) (ihb h.2.2)
  | proj n i s ihs => exact fun h => .proj (ihs h)
  | bound => exact fun _ => .bound
  | free => exact fun _ => .free
  | natLit => exact fun _ => .natLit
  | strLit => exact fun _ => .strLit
/-- Mapping levels keeps the constants a term mentions. -/
theorem rawLvlMap_constIn {R : U32 → U32 → Prop} {a b : RawTerm} (h : RawLvlMap R a b) (c : U32) :
    ConstIn c a ↔ ConstIn c b := by
  induction h with
  | bound | free | sort _ | natLit | strLit => exact Iff.rfl
  | const _ => exact Iff.rfl
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 => exact or_congr ih1 ih2
  | letE _ _ _ ih1 ih2 ih3 => exact or_congr ih1 (or_congr ih2 ih3)
  | proj _ ih => exact or_congr Iff.rfl ih

#print axioms rawLvlMap_params_self

end Layered.Check
