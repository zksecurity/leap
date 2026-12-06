import Layered.Check.ExportAdmission
import Layered.Check.DropRecs

/-!
# The World after Supplied Recursors

A block with supplied recursors ends with the rows of the same block with generated recursors, except that
every supplied recursor replaces the generated one of its name and the omitted recursors are gone. The
logical world of the generated block, with the omitted names dropped from its binding table, agrees with
the world the block leaves.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- Rows that agree at a name before a `foldl` of updates agree there after it. -/
theorem foldl_update_at_congr (ds : List env.Decl) {r r' : U32 → Option env.Decl} {n : U32} (h : r n = r' n) :
    ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) r n =
      ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) r' n := by
  induction ds generalizing r r' with
  | nil => exact h
  | cons x xs ih =>
    refine ih ?_
    by_cases hx : n = x.name
    · subst hx
      simp
    · simp only [Function.update_of_ne hx]
      exact h

/-- A `foldl` of updates with distinct names holds each written row at its name. -/
theorem foldl_update_nodup_get {r : U32 → Option env.Decl} :
    ∀ (ds : List env.Decl), (ds.map (·.name)).Nodup → ∀ d ∈ ds,
      ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) r d.name =
        some d := by
  intro ds hnd d hd
  induction ds generalizing r with
  | nil => cases hd
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hd with rfl | hd
    · rw [List.foldl_cons, foldl_update_eq_of_forall_ne (·.name) (fun x => x) xs _ d.name
        (fun y hy he => hnd.1 (he ▸ List.mem_map_of_mem hy))]
      simp
    · exact ih hnd.2 hd

/-- The rows a block with supplied recursors ends with, against those of the same block with generated
recursors, name by name: an omitted name has no row, a supplied name has the supplied row where the generated
block has the generated recursor of its name, and every other name has the same row. -/
theorem export_rows_cases {R4 : U32 → Option env.Decl} {dsSup dsMeta decls : List env.Decl}
    {recs : List inductive.Rec} {omitted : List U32}
    (hSup : List.Forall₂ (SuppliedRow decls) recs dsSup) (hsupNodup : (recs.map (·.d.name)).Nodup)
    (hmeta : ∀ dm ∈ dsMeta, dm.name ∉ omitted ∧ ∀ a ∈ recs, dm.name ≠ a.d.name)
    (hR4 : ∀ g ∈ decls, R4 g.name = some g) (n : U32) :
    (n ∈ omitted ∧
      dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
        (fun n => if n ∈ omitted then none else
          dsSup.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R4 n) n
        = none) ∨
    (n ∉ omitted ∧
      ((∃ a ∈ recs, ∃ g ∈ decls, ∃ d, SuppliedRow decls a d ∧ g.name = a.d.name ∧ n = a.d.name ∧
          dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R4 n
            = some g ∧
          dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
            (fun n => if n ∈ omitted then none else
              dsSup.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
                R4 n) n = some d) ∨
       ((∀ a ∈ recs, a.d.name ≠ n) ∧
          dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
            (fun n => if n ∈ omitted then none else
              dsSup.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
                R4 n) n =
          dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R4 n))) := by
  have key : ∀ {l₁ : List inductive.Rec} {l₂ : List env.Decl}, List.Forall₂ (SuppliedRow decls) l₁ l₂ →
      l₂.map (·.name) = l₁.map (·.d.name) := by
    intro l₁ l₂ h
    induction h with
    | nil => rfl
    | cons hab _ ih =>
      obtain ⟨g, -, -, rfl⟩ := hab
      simp only [List.map_cons]
      exact congrArg _ ih
  have hsupNames : dsSup.map (·.name) = recs.map (·.d.name) := key hSup
  by_cases hom : n ∈ omitted
  · refine .inl ⟨hom, ?_⟩
    rw [foldl_update_eq_of_forall_ne (·.name) (fun x => x) dsMeta _ n
      (fun dm hdm he => (hmeta dm hdm).1 (he ▸ hom))]
    simp [hom]
  refine .inr ⟨hom, ?_⟩
  by_cases hsup : ∃ a ∈ recs, a.d.name = n
  · obtain ⟨a, ha, rfl⟩ := hsup
    obtain ⟨d, hd, hrow⟩ := forall₂_left_exists hSup a ha
    obtain ⟨g, hg, hgn, hde⟩ := hrow
    have hnm : ∀ dm ∈ dsMeta, dm.name ≠ a.d.name := fun dm hdm => (hmeta dm hdm).2 a ha
    refine .inl ⟨a, ha, g, hg, d, ⟨g, hg, hgn, hde⟩, hgn, rfl, ?_, ?_⟩
    · rw [foldl_update_eq_of_forall_ne (·.name) (fun x => x) dsMeta _ _ hnm, ← hgn]
      exact hR4 g hg
    · rw [foldl_update_eq_of_forall_ne (·.name) (fun x => x) dsMeta _ _ hnm]
      simp only [hom, ↓reduceIte]
      have hdn : d.name = a.d.name := by rw [hde]
      rw [← hdn]
      exact foldl_update_nodup_get dsSup (by rw [hsupNames]; exact hsupNodup) d hd
  · simp only [not_exists, not_and] at hsup
    refine .inr ⟨fun a ha => hsup a ha, foldl_update_at_congr dsMeta ?_⟩
    simp only [hom, ↓reduceIte]
    refine foldl_update_eq_of_forall_ne (·.name) (fun x => x) dsSup _ n (fun d hd he => ?_)
    have hm : d.name ∈ recs.map (·.d.name) := hsupNames ▸ List.mem_map_of_mem hd
    obtain ⟨a, ha, han⟩ := List.mem_map.mp hm
    exact hsup a ha (han.trans he)

/-- A supplied recursor's row against the generated recursor of its name: they are equally safe, of the
same class, and the supplied row reads, in the binding table without the omitted names, as the generated
row reads. -/
theorem export_supplied_row {L : LogicalWorld} {S : Lean.Name → Prop} {omitted : List U32}
    {decls : List env.Decl} {R4 : U32 → Option env.Decl} {T₀ : verified_arena.Arena expr_ast.Node}
    {t : term.Terms}
    {a : inductive.Rec} {gd d : env.Decl}
    (hLn : L.nodes = arenaCell t.scope.nodes) (hLs : L.srcLevels = arenaCell t.u.levels)
    (hN₀ : ArenaExtends T₀ t.scope.nodes)
    (hS : ∀ sp ∈ litSpellings, ¬ S sp) (hR4 : ∀ g ∈ decls, R4 g.name = some g)
    (hgd : gd ∈ decls) (hd : SuppliedRow decls a d) (hgn : gd.name = a.d.name)
    (hcert : SuppliedRecCert (arenaCell T₀) t decls a) (hrec : a.d.«partial» = false ∧ a.d.params.val.Nodup)
    (hgF : gd.«partial» = false ∧ ∀ np ni nm nmin rules k ind, gd.kind = .Recursor np ni nm nmin rules k ind →
      ind ∉ omitted ∧ ∀ r ∈ rules.val, r.ctor ∉ omitted)
    (havoid : (∀ raw, RawTermDenotes (arenaCell T₀) a.d.ty raw → ∀ c, ConstIn c raw → c ∉ omitted) ∧
      ∀ np ni nm nmin rules k ind, a.d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val, ∀ raw,
        RawTermDenotes (arenaCell T₀) r.rhs raw → ∀ c, ConstIn c raw → c ∉ omitted)
    (hdec : (∃ raw, RawTermDenotes (arenaCell T₀) a.d.ty raw) ∧
      ∀ np ni nm nmin rules k ind, a.d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val, ∃ raw,
        RawTermDenotes (arenaCell T₀) r.rhs raw) :
    ((declInfo d).Safe ↔ (declInfo gd).Safe) ∧ classOf (some (declInfo d)) = classOf (some (declInfo gd)) ∧
      ∀ occ, RowReadsAsC L (declInfo gd) occ → RowReadsAsC (L.drop (· ∈ omitted) S) (declInfo d) occ := by
  obtain ⟨val, hv, hname, hus, hlen, ap, ai, am, an, rules, ak, i3, er, i4, hka, hvk, hrl, hpairs, hty, hrules, hbr⟩ :=
    hcert
  have hvg : val = gd := by
    have h1 := hR4 val hv
    rw [hname, ← hgn, hR4 gd hgd] at h1
    exact (Option.some.inj h1).symm
  subst hvg
  obtain ⟨g', hg', hg'n, rfl⟩ := hd
  have hg'g : g' = val := by
    have h1 := hR4 g' hg'
    rw [hg'n, ← hgn, hR4 val hgd] at h1
    exact (Option.some.inj h1).symm
  subst hg'g
  have hkd : withInduct a.d.kind g'.kind = .Recursor ap ai am an rules ak i4 := by rw [hka, hvk]; rfl
  refine ⟨?_, ?_, fun occ hgR => ?_⟩
  · simp only [declInfo, DeclInfo.Safe, hus, hrec.1, hgF.1]
  · simp only [declInfo, classOf]
    rw [hkd, hvk]
  obtain ⟨hind, hctors⟩ := hgF.2 ap ai am an er ak i4 hvk
  obtain ⟨rcg, hndg, ty₀, u, hco, hden, hpt, htyp, hcoord, hdef, hindC, hctorC, hrecC, hquot⟩ := hgR
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrs⟩ := hrecC ap ai am an er ak i4 hvk
  dsimp only at hrs
  have hgR : RowReadsAsC L (declInfo g') occ :=
    ⟨rcg, hndg, ty₀, u, hco, hden, hpt, htyp, hcoord, hdef, hindC, hctorC, hrecC, hquot⟩
  have hmono : ∀ {e : U32} {raw : RawTerm}, RawTermDenotes (arenaCell T₀) e raw → RawTermDenotes L.nodes e raw :=
    fun hr => by rw [hLn]; exact hr.mono hN₀
  refine rowReadsAsC_supplied_drop (D := (· ∈ omitted)) hS hgR (by simpa [declInfo] using hlen.symm) hrec.2 ?_ ?_
  · obtain ⟨raw, hraw⟩ := hdec.1
    obtain ⟨rawg, hrg, hmap⟩ := hty raw hraw
    refine ⟨raw, rawg, hmono hraw, by rw [hLn]; exact hrg, by rw [hLs]; exact hmap, ?_, havoid.1 raw hraw⟩
    rcases hbr with ⟨heq, htyeq, -⟩ | hpw
    · have hr' : RawTermDenotes L.nodes g'.ty raw := by rw [hLn]; exact htyeq raw hraw
      have hlv := exprDenotes_levelsOK hden hr'
      rw [hLs] at hlv ⊢
      exact RawTerm.LevelsOK.mono (fun l ⟨u, hu⟩ => univDenotes_params_congr heq.symm hu) raw hlv
    · rw [hLs]
      exact (hpw hrec.2).1 raw hraw
  · refine ⟨ap, ai, am, an, rules, er, ak, i4, hkd, hvk, hind, List.forall₂_iff_zip.mpr ⟨hrl, fun {rs rg} hp => ?_⟩⟩
    have hrs_mem : rs ∈ rules.val := (List.of_mem_zip hp).1
    have hrg_mem : rg ∈ er.val := (List.of_mem_zip hp).2
    obtain ⟨hc, hnf⟩ := hpairs (rs, rg) hp
    obtain ⟨raw, hraw⟩ := hdec.2 ap ai am an rules ak i3 hka rs hrs_mem
    obtain ⟨rawg, hrg, hmap⟩ := hrules (rs, rg) hp raw hraw
    refine ⟨hc, hnf, by rw [hc]; exact hctors rg hrg_mem, raw, rawg, hmono hraw, by rw [hLn]; exact hrg,
      by rw [hLs]; exact hmap, ?_, havoid.2 ap ai am an rules ak i3 hka rs hrs_mem raw hraw⟩
    rcases hbr with ⟨heq, -, hreq⟩ | hpw
    · obtain ⟨_, _, _, _, _, _, hdenR, _⟩ := hrs rg hrg_mem
      have hr' : RawTermDenotes L.nodes rg.rhs raw := by rw [hLn]; exact hreq (rs, rg) hp raw hraw
      have hlv := exprDenotes_levelsOK hdenR hr'
      rw [hLs] at hlv ⊢
      exact RawTerm.LevelsOK.mono (fun l ⟨u, hu⟩ => univDenotes_params_congr heq.symm hu) raw hlv
    · rw [hLs]
      exact (hpw hrec.2).2 rs hrs_mem raw hraw

/-- Every name a supplied recursor's row mentions, the generated recursor of its name mentions in the same
place. -/
theorem export_supplied_edges {node : U32 → Option expr_ast.Node} {decls : List env.Decl}
    {R4 : U32 → Option env.Decl} {T₀ : verified_arena.Arena expr_ast.Node} {t : term.Terms}
    {a : inductive.Rec} {gd d : env.Decl}
    (hWn : ∀ e, node e = arenaCell t.scope.nodes e.val) (hN₀ : ArenaExtends T₀ t.scope.nodes)
    (hR4 : ∀ g ∈ decls, R4 g.name = some g) (hgd : gd ∈ decls) (hd : SuppliedRow decls a d)
    (hgn : gd.name = a.d.name) (hcert : SuppliedRecCert (arenaCell T₀) t decls a)
    (hdec : (∃ raw, RawTermDenotes (arenaCell T₀) a.d.ty raw) ∧
      ∀ np ni nm nmin rules k ind, a.d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val, ∃ raw,
        RawTermDenotes (arenaCell T₀) r.rhs raw) :
    (∀ m, CTermNames node d.ty m → CTermNames node gd.ty m) ∧
    ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind →
      ∃ er : alloc.vec.Vec env.Rule, gd.kind = .Recursor np ni nm nmin er k ind ∧
        ∀ r ∈ rules.val, ∃ r' ∈ er.val, r'.ctor = r.ctor ∧ ∀ m, CTermNames node r.rhs m → CTermNames node r'.rhs m := by
  obtain ⟨val, hv, hname, -, -, ap, ai, am, an, rules, ak, i3, er, i4, hka, hvk, hrl, hpairs, hty, hrules, -⟩ :=
    hcert
  have hvg : val = gd := by
    have h1 := hR4 val hv
    rw [hname, ← hgn, hR4 gd hgd] at h1
    exact (Option.some.inj h1).symm
  subst hvg
  obtain ⟨g', hg', hg'n, rfl⟩ := hd
  have hg'g : g' = val := by
    have h1 := hR4 g' hg'
    rw [hg'n, ← hgn, hR4 val hgd] at h1
    exact (Option.some.inj h1).symm
  subst hg'g
  have hkd : withInduct a.d.kind g'.kind = .Recursor ap ai am an rules ak i4 := by rw [hka, hvk]; rfl
  have xfer : ∀ {e e' : U32} {raw rawg : RawTerm} {R : U32 → U32 → Prop}, RawTermDenotes (arenaCell T₀) e raw →
      RawTermDenotes (arenaCell t.scope.nodes) e' rawg → RawLvlMap R raw rawg →
      ∀ m, CTermNames node e m → CTermNames node e' m := fun hr hrg hmap m hm =>
    cTermNames_of_constIn hWn hrg ((rawLvlMap_constIn hmap m).mp (constIn_of_cTermNames hWn hm (hr.mono hN₀)))
  refine ⟨fun m hm => ?_, fun np ni nm nmin rules' k ind hk => ?_⟩
  · obtain ⟨raw, hraw⟩ := hdec.1
    obtain ⟨rawg, hrg, hmap⟩ := hty raw hraw
    exact xfer hraw hrg hmap m hm
  · have he : withInduct a.d.kind g'.kind = .Recursor np ni nm nmin rules' k ind := hk
    rw [hkd] at he
    cases he
    refine ⟨er, hvk, fun r hr => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
    have hj' : j < er.val.length := by rw [← hrl]; exact hj
    have hp : (rules.val[j], er.val[j]'hj') ∈ rules.val.zip er.val := by
      rw [List.mem_iff_getElem]
      exact ⟨j, by simp; omega, by simp⟩
    obtain ⟨hc, -⟩ := hpairs _ hp
    refine ⟨er.val[j]'hj', List.getElem_mem _, hc.symm, fun m hm => ?_⟩
    obtain ⟨raw, hraw⟩ := hdec.2 ap ai am an rules ak i3 hka _ hr
    obtain ⟨rawg, hrg, hmap⟩ := hrules _ hp raw hraw
    exact xfer hraw hrg hmap m hm

theorem CRowEdge.decl_some {W : Layered.Nbe.World} {n m : U32} (h : CRowEdge W n m) : ∃ d, W.decl n = some d := by
  cases h <;> exact ⟨_, by assumption⟩

theorem CRowEdge.of_decl_eq {W W' : Layered.Nbe.World} {n m : U32} (hnode : W'.node = W.node)
    (hdecl : W'.decl n = W.decl n) (h : CRowEdge W' n m) : CRowEdge W n m := by
  cases h with
  | ty hd hc => exact .ty (hdecl ▸ hd) (hnode ▸ hc)
  | defVal hd hs hk hc => exact .defVal (hdecl ▸ hd) hs hk (hnode ▸ hc)
  | recRuleCtor hd hk hr => exact .recRuleCtor (hdecl ▸ hd) hk hr
  | recRuleRhs hd hk hr hc => exact .recRuleRhs (hdecl ▸ hd) hk hr (hnode ▸ hc)
  | ctorInduct hd hk => exact .ctorInduct (hdecl ▸ hd) hk
  | recInduct hd hk => exact .recInduct (hdecl ▸ hd) hk
  | indCtor hd hk hc => exact .indCtor (hdecl ▸ hd) hk hc
  | indAll hd hk hm => exact .indAll (hdecl ▸ hd) hk hm

theorem withInduct_recursor {k k' : env.Kind} {np ni nm nmin : Usize} {rules : alloc.vec.Vec env.Rule} {b : Bool}
    {ind : U32} (h : k = .Recursor np ni nm nmin rules b ind) :
    ∃ ind', withInduct k k' = .Recursor np ni nm nmin rules b ind' := by
  subst h
  cases k' <;> exact ⟨_, rfl⟩

theorem genKnownMatch_known {W W' : Layered.Nbe.World} {g : GenContextC} (hk : W'.known = W.known)
    (h : GenKnownMatch W g) : GenKnownMatch W' g := by
  cases h
  constructor <;> (rw [hk]; assumption)

/-- **The world after supplied recursors.** The world `W` of the block with generated recursors agrees with
the logical world `L`; the world `Wo` the block with supplied recursors leaves differs from `W` only in its
rows, which are `W`'s with every supplied recursor written over the generated one of its name and the
omitted recursors removed. Then `Wo` agrees with `L` once the omitted names are dropped from its binding
table, given that the rows kept from `W` and the supplied rows mention no omitted name. -/
theorem export_world_agrees {W Wo : Layered.Nbe.World} {g : GenContextC} {K : U32 → Prop} {L : LogicalWorld}
    {R4 : U32 → Option env.Decl} {dsSup dsMeta decls : List env.Decl} {recs : List inductive.Rec}
    {omitted : List U32} {T₀ : verified_arena.Arena expr_ast.Node} {t : term.Terms}
    (hL : WorldAgreesC W g K L)
    (hnode : Wo.node = W.node) (hsrc : Wo.srcLevel = W.srcLevel) (hlev : Wo.level = W.level)
    (hnatOp : Wo.natOp = W.natOp) (hauth : Wo.authorized = W.authorized) (hkn : Wo.known = W.known)
    (hW : ∀ n, W.decl n = (dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R4 n).map declInfo)
    (hWo : ∀ n, Wo.decl n = (dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
      (fun n => if n ∈ omitted then none else dsSup.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R4 n) n).map declInfo)
    (hWn : ∀ e, W.node e = arenaCell t.scope.nodes e.val)
    (hLn : L.nodes = arenaCell t.scope.nodes) (hLs : L.srcLevels = arenaCell t.u.levels)
    (hN₀ : ArenaExtends T₀ t.scope.nodes)
    (hSup : List.Forall₂ (SuppliedRow decls) recs dsSup) (hsupNodup : (recs.map (·.d.name)).Nodup)
    (hmeta : ∀ dm ∈ dsMeta, dm.name ∉ omitted ∧ ∀ a ∈ recs, dm.name ≠ a.d.name)
    (hR4 : ∀ g ∈ decls, R4 g.name = some g)
    (hcert : ∀ a ∈ recs, SuppliedRecCert (arenaCell T₀) t decls a)
    (hrecs : ∀ a ∈ recs, a.d.«partial» = false ∧ a.d.params.val.Nodup)
    (hdeclF : ∀ g ∈ decls, g.«partial» = false ∧ ∀ np ni nm nmin rules k ind,
      g.kind = .Recursor np ni nm nmin rules k ind → ind ∉ omitted ∧ ∀ r ∈ rules.val, r.ctor ∉ omitted)
    (hsupAvoid : ∀ a ∈ recs, (∀ raw, RawTermDenotes (arenaCell T₀) a.d.ty raw → ∀ c, ConstIn c raw → c ∉ omitted) ∧
      ∀ np ni nm nmin rules k ind, a.d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val, ∀ raw,
        RawTermDenotes (arenaCell T₀) r.rhs raw → ∀ c, ConstIn c raw → c ∉ omitted)
    (hsupDec : ∀ a ∈ recs, (∃ raw, RawTermDenotes (arenaCell T₀) a.d.ty raw) ∧
      ∀ np ni nm nmin rules k ind, a.d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val, ∃ raw,
        RawTermDenotes (arenaCell T₀) r.rhs raw)
    (hkept : ∀ n d occ, (∀ a ∈ recs, a.d.name ≠ n) → n ∉ omitted → dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R4 n = some d →
      L.B.resolve n = some occ →
      (∃ raw, RawTermDenotes L.nodes d.ty raw ∧ ∀ c, ConstIn c raw → c ∉ omitted) ∧
      (∀ val hints, d.kind = .Definition val hints →
        ∃ raw, RawTermDenotes L.nodes val raw ∧ ∀ c, ConstIn c raw → c ∉ omitted) ∧
      (∀ np ni ctors rec refl nst all res idx, d.kind = .Inductive np ni ctors rec refl nst all res idx →
        ∀ c ∈ ctors.val, c ∉ omitted) ∧
      (∀ ind np nf, d.kind = .Constructor ind np nf → ind ∉ omitted) ∧
      (∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind →
        ind ∉ omitted ∧ ∀ r ∈ rules.val, r.ctor ∉ omitted ∧
          ∃ raw, RawTermDenotes L.nodes r.rhs raw ∧ ∀ c, ConstIn c raw → c ∉ omitted))
    (hspell : ∀ sp ∈ builtinSpellings, ¬ DroppedSpelling g (· ∈ omitted) sp)
    (hnativeName : ∀ op x y bname cls, NativeResult Wo op x y (.neutral (.const bname List.nil cls) List.nil) →
      bname ∉ omitted) :
    WorldAgreesC Wo g K (L.drop (· ∈ omitted) (DroppedSpelling g (· ∈ omitted))) := by
  have hS : ∀ sp ∈ litSpellings, ¬ DroppedSpelling g (· ∈ omitted) sp := fun sp h =>
    hspell sp (List.mem_append_left _ h)
  have hcase := fun n => export_rows_cases (omitted := omitted) hSup hsupNodup hmeta hR4 n
  have hsup := fun {a gd d} (ha : a ∈ recs) (hgd : gd ∈ decls) (hd : SuppliedRow decls a d)
      (hgn : gd.name = a.d.name) =>
    export_supplied_row (S := DroppedSpelling g (· ∈ omitted)) hLn hLs hN₀ hS hR4 hgd hd hgn (hcert a ha)
      (hrecs a ha) (hdeclF gd hgd) (hsupAvoid a ha) (hsupDec a ha)
  have hrelD : ∀ n d, Wo.decl n = some d → n ∉ omitted ∧ ∃ d₀, W.decl n = some d₀ ∧ (d.Safe ↔ d₀.Safe) ∧
      classOf (some d) = classOf (some d₀) := by
    intro n d hd
    rcases hcase n with ⟨hom, hro⟩ | ⟨hom, ⟨a, ha, gd, hgd, d', hd', hgn, rfl, hrg, hro⟩ | ⟨hns, hre⟩⟩
    · rw [hWo, hro] at hd; cases hd
    · rw [hWo, hro] at hd
      cases hd
      obtain ⟨hsafe, hcl, -⟩ := hsup ha hgd hd' hgn
      exact ⟨hom, declInfo gd, by rw [hW, hrg]; rfl, hsafe, hcl⟩
    · rw [hWo, hre] at hd
      exact ⟨hom, d, by rw [hW]; exact hd, Iff.rfl, rfl⟩
  have hcls : ∀ n, n ∉ omitted → Wo.cls n = W.cls n := by
    intro n hn
    unfold Layered.Nbe.World.cls
    cases hdn : Wo.decl n with
    | some d =>
      obtain ⟨-, d₀, hd₀, -, hcl⟩ := hrelD n d hdn
      rw [hd₀, hcl]
    | none =>
      rcases hcase n with ⟨hom, -⟩ | ⟨-, ⟨a, ha, gd, hgd, d', hd', hgn, rfl, hrg, hro⟩ | ⟨-, hre⟩⟩
      · exact absurd hom hn
      · rw [hWo, hro] at hdn; cases hdn
      · rw [hWo, hre] at hdn
        rw [hW]
        cases hrg : dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R4 n with
        | none => rfl
        | some x => rw [hrg] at hdn; cases hdn
  refine worldAgreesC_drop (D := (· ∈ omitted)) hL hnode hsrc hlev hnatOp hauth (fun n => ?_) hcls
    (fun n m he => ?_) (genKnownMatch_known hkn hL.knownMatch) (fun op x y r h => ?_) hnativeName hspell
  · rcases hcase n with ⟨hom, hro⟩ | ⟨hom, ⟨a, ha, gd, hgd, d, hd, hgn, rfl, hrg, hro⟩ | ⟨hns, hre⟩⟩
    · exact .inl ⟨hom, by rw [hWo, hro]; rfl⟩
    · obtain ⟨hsafe, -, htr⟩ := hsup ha hgd hd hgn
      exact .inr ⟨hom, .inr ⟨declInfo gd, declInfo d, by rw [hW, hrg]; rfl, by rw [hWo, hro]; rfl, hsafe,
        fun occ _ h => htr occ h⟩⟩
    · cases hrg : dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R4 n with
      | none => exact .inr ⟨hom, .inl ⟨by rw [hW, hrg]; rfl, by rw [hWo, hre, hrg]; rfl⟩⟩
      | some d =>
        refine .inr ⟨hom, .inr ⟨declInfo d, declInfo d, by rw [hW, hrg]; rfl, by rw [hWo, hre, hrg]; rfl, Iff.rfl,
          fun occ hres h => ?_⟩⟩
        obtain ⟨a1, a2, a3, a4, a5⟩ := hkept n d occ hns hom hrg hres
        exact rowReadsAsC_drop (D := (· ∈ omitted)) hS h a1 a2 a3 a4 a5
  · rcases hcase n with ⟨hom, hro⟩ | ⟨hom, ⟨a, ha, gd, hgd, d, hd, hgn, rfl, hrg, hro⟩ | ⟨hns, hre⟩⟩
    · obtain ⟨_, hd⟩ := CRowEdge.decl_some he
      rw [hWo, hro] at hd
      cases hd
    · have hWg : W.decl a.d.name = some (declInfo gd) := by rw [hW, hrg]; rfl
      have hWod : Wo.decl a.d.name = some (declInfo d) := by rw [hWo, hro]; rfl
      obtain ⟨hty, hrec⟩ := export_supplied_edges (node := W.node) hWn hN₀ hR4 hgd hd hgn (hcert a ha) (hsupDec a ha)
      have hdk : ∃ ap ai am an rules ak ind', (declInfo d).kind = .Recursor ap ai am an rules ak ind' := by
        obtain ⟨g', -, -, rfl⟩ := hd
        obtain ⟨_, _, _, _, _, ap, ai, am, an, rules, ak, i3, -, -, hka, -⟩ := hcert a ha
        obtain ⟨ind', hi⟩ := withInduct_recursor (k' := g'.kind) hka
        exact ⟨ap, ai, am, an, rules, ak, ind', hi⟩
      obtain ⟨ap, ai, am, an, rules, ak, ind', hdk⟩ := hdk
      cases he with
      | ty hd' hc =>
        rw [hWod] at hd'
        cases hd'
        exact .ty hWg (hty m (hnode ▸ hc))
      | defVal hd' _ hk _ =>
        rw [hWod] at hd'
        cases hd'
        rw [hdk] at hk
        cases hk
      | recRuleCtor hd' hk hr =>
        rw [hWod] at hd'
        cases hd'
        obtain ⟨er, hgk, hrs⟩ := hrec _ _ _ _ _ _ _ hk
        obtain ⟨r', hr', hc, -⟩ := hrs _ hr
        exact hc ▸ .recRuleCtor hWg hgk hr'
      | recRuleRhs hd' hk hr hc =>
        rw [hWod] at hd'
        cases hd'
        obtain ⟨er, hgk, hrs⟩ := hrec _ _ _ _ _ _ _ hk
        obtain ⟨r', hr', -, hrhs⟩ := hrs _ hr
        exact .recRuleRhs hWg hgk hr' (hrhs m (hnode ▸ hc))
      | recInduct hd' hk =>
        rw [hWod] at hd'
        cases hd'
        obtain ⟨er, hgk, -⟩ := hrec _ _ _ _ _ _ _ hk
        exact .recInduct hWg hgk
      | ctorInduct hd' hk =>
        rw [hWod] at hd'
        cases hd'
        rw [hdk] at hk
        cases hk
      | indCtor hd' hk _ =>
        rw [hWod] at hd'
        cases hd'
        rw [hdk] at hk
        cases hk
      | indAll hd' hk _ =>
        rw [hWod] at hd'
        cases hd'
        rw [hdk] at hk
        cases hk
    · exact CRowEdge.of_decl_eq hnode (by rw [hWo, hW, hre]) he
  · have hRS : ∀ k b, Wo.ReservedSafe k b → W.ReservedSafe k b := fun k b ⟨hk, d, hd, hs⟩ =>
      let ⟨_, d₀, hd₀, hsafe, _⟩ := hrelD b d hd
      ⟨hk, d₀, hd₀, hsafe.mp hs⟩
    have hNm : ∀ b us v, Wo.ReservedSafe (Wo.known.bool_true) b ∨ Wo.ReservedSafe (Wo.known.bool_false) b →
        Wo.Named b us v → W.Named b us v := by
      intro b us v hrs ⟨c, hc, hv⟩
      have hb : ∃ d, Wo.decl b = some d := by
        rcases hrs with ⟨-, d, hd, -⟩ | ⟨-, d, hd, -⟩ <;> exact ⟨d, hd⟩
      obtain ⟨d, hd⟩ := hb
      exact ⟨c, hc.imp (fun h => h.trans (hcls b (hrelD b d hd).1)) id, hv⟩
    cases op <;> simp only [NativeResult] at h ⊢ <;> try exact h
    all_goals
      split at h <;> rename_i hc <;> simp only [hc, ↓reduceIte] <;> obtain ⟨b, hrs, hnm⟩ := h
    · exact ⟨b, hkn ▸ hRS _ _ hrs, hNm _ _ _ (.inl hrs) hnm⟩
    · exact ⟨b, hkn ▸ hRS _ _ hrs, hNm _ _ _ (.inr hrs) hnm⟩
    · exact ⟨b, hkn ▸ hRS _ _ hrs, hNm _ _ _ (.inl hrs) hnm⟩
    · exact ⟨b, hkn ▸ hRS _ _ hrs, hNm _ _ _ (.inr hrs) hnm⟩

#print axioms export_world_agrees
#print axioms export_supplied_edges
#print axioms export_supplied_row
#print axioms export_rows_cases
#print axioms foldl_update_nodup_get

end Layered.Check
