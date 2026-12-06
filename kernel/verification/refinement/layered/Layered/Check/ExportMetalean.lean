import Layered.Check.EntryPointsSoundness
import Layered.Check.ExportWorld
import Layered.Check.InductiveEndToEnd

/-!
# Logical Soundness of a Block with Supplied Recursors

A block with supplied recursors is admitted logically as the block with generated recursors: the declaration
step of the generated block carries over to the world the block leaves, read with the omitted recursors
dropped from the binding table (`ExportWorld.lean`). The rows the block keeps avoid the omitted names: a kind
names only inductive types and constructors, which the binding table never resolves to an omitted recursor;
an old row reads over the binding table before the block, which resolves no fresh name; and the block's own
rows are validated after the omitted recursors are removed.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean Metalean.Checker.Value CategoryTheory
open Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- A name the binding table resolves to a coordinate other than a recursor's is none of the names `D` that
all have recursor rows. -/
theorem not_omitted_of_coord {W : Layered.Nbe.World} {g : GenContextC} {K : U32 → Prop} {L : LogicalWorld}
    (hL : WorldAgreesC W g K L) {D : U32 → Prop}
    (hrec : ∀ c, D c → ∃ d, W.decl c = some d ∧
      ∃ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind)
    {m : U32} {occ : Occurrence} {rc : RoleCoord (ζ := L.ζ)} (hres : L.B.resolve m = some occ)
    (hco : L.B.coord occ = some rc) (hnr : ∀ {ι : IndSig} (η : Head L.ζ (.inductive ι)) (s : ι.SortIdx), rc ≠ .recr η s) :
    ¬ D m := by
  intro hm
  obtain ⟨d, hd, np, ni, nm, nmin, rules, k, ind, hk⟩ := hrec m hm
  have hrr : RowReadsAsC L d occ := hL.declSound m d occ hd hres
  obtain ⟨rc', _, _, _, hco', _, _, _, _, _, _, _, hrecC, _⟩ := hrr
  obtain ⟨ι, η, s, -, -, -, hrc, -⟩ := hrecC np ni nm nmin rules k ind hk
  rw [hco] at hco'
  cases hco'
  exact hnr η s hrc

/-- The rows a block with supplied recursors keeps, other than supplied and omitted recursors, avoid the
omitted names `D` in their terms and kinds, given the readings of the world of the generated block and of
the world before the block. -/
theorem export_kept {W₀ W : Layered.Nbe.World} {g₀ g : GenContextC} {K₀ K : U32 → Prop} {L₀ L : LogicalWorld}
    {T₀ T : term.Terms} {ev₀ : env.Environment} {rows RG : U32 → Option env.Decl} {recs : List inductive.Rec}
    {omitted : List U32}
    (hL₀ : WorldAgreesC W₀ g₀ K₀ L₀) (hL : WorldAgreesC W g K L)
    (hE₀ : EnvOK T₀ ev₀ synthetic.Context.LIVE rows)
    (hW₀ : ∀ n, W₀.decl n = (rows n).map declInfo) (hW : ∀ n, W.decl n = (RG n).map declInfo)
    (hL₀n : L₀.nodes = arenaCell T₀.scope.nodes) (hLn : L.nodes = arenaCell T.scope.nodes)
    (hx : ArenaExtends T₀.scope.nodes T.scope.nodes)
    (hOld : ∀ n dRaw occ, rows n = some dRaw → L.B.resolve n = some occ → L₀.B.resolve n = some occ)
    (hfresh : ∀ c ∈ omitted, rows c = none)
    (hrec : ∀ c ∈ omitted, ∃ d, RG c = some d ∧
      ∃ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind)
    (hnew : ∀ n d, RG n = some d → rows n ≠ some d → (∀ a ∈ recs, a.d.name ≠ n) → n ∉ omitted →
      (∃ raw, RawTermDenotes L.nodes d.ty raw) ∧
      (∀ raw, RawTermDenotes L.nodes d.ty raw → ∀ c, ConstIn c raw → c ∉ omitted) ∧
      (∀ val hints, d.kind ≠ .Definition val hints) ∧
      (∀ np ni nm nmin rules k ind, d.kind ≠ .Recursor np ni nm nmin rules k ind)) :
    ∀ n d occ, (∀ a ∈ recs, a.d.name ≠ n) → n ∉ omitted → RG n = some d →
      L.B.resolve n = some occ →
      (∃ raw, RawTermDenotes L.nodes d.ty raw ∧ ∀ c, ConstIn c raw → c ∉ omitted) ∧
      (∀ val hints, d.kind = .Definition val hints →
        ∃ raw, RawTermDenotes L.nodes val raw ∧ ∀ c, ConstIn c raw → c ∉ omitted) ∧
      (∀ np ni ctors rec refl nst all res idx, d.kind = .Inductive np ni ctors rec refl nst all res idx →
        ∀ c ∈ ctors.val, c ∉ omitted) ∧
      (∀ ind np nf, d.kind = .Constructor ind np nf → ind ∉ omitted) ∧
      (∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind →
        ind ∉ omitted ∧ ∀ r ∈ rules.val, r.ctor ∉ omitted ∧
          ∃ raw, RawTermDenotes L.nodes r.rhs raw ∧ ∀ c, ConstIn c raw → c ∉ omitted) := by
  intro n d occ hnr hno hd hres
  have hrecW : ∀ c, c ∈ omitted → ∃ d, W.decl c = some d ∧
      ∃ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind := fun c hc => by
    obtain ⟨d, hd, hk⟩ := hrec c hc
    exact ⟨declInfo d, by rw [hW, hd]; rfl, hk⟩
  have hWd : W.decl n = some (declInfo d) := by rw [hW, hd]; rfl
  obtain ⟨rc, _, _, _, _, _, _, _, _, _, hind, hctor, hrecC, _⟩ := hL.declSound n _ occ hWd hres
  -- a term of an old row avoids the omitted names: it reads over the binding table before the block
  have avoidOld : ∀ {e : U32} {ps : List U32} {hnd' : ps.Nodup} {e₀ : Expr L₀.ζ ps.length 0},
      ExprDenotes L₀.E .all L₀.B L₀.nodes L₀.srcLevels ps hnd' .nil (fun _ => none) e e₀ → TermClosed T₀ e →
      ∃ raw, RawTermDenotes L.nodes e raw ∧ ∀ c, ConstIn c raw → c ∉ omitted := by
    rintro e ps hnd' e₀ hde ⟨raw, hr, -⟩
    refine ⟨raw, by rw [hLn]; exact hr.mono hx, fun c hc hco => ?_⟩
    obtain ⟨occc, hoc⟩ := exprDenotes_constIn_resolve hde raw (by rw [hL₀n]; exact hr) c hc
    obtain ⟨dc, hdc, -⟩ := hL₀.resolveSafe c occc hoc
    rw [hW₀, hfresh c hco] at hdc
    cases hdc
  have notOm : ∀ {m : U32} {occ' : Occurrence} {rc' : RoleCoord (ζ := L.ζ)}, L.B.resolve m = some occ' →
      L.B.coord occ' = some rc' →
      (∀ {ι : IndSig} (η : Head L.ζ (.inductive ι)) (s : ι.SortIdx), rc' ≠ .recr η s) → m ∉ omitted :=
    fun hr hc hn => not_omitted_of_coord hL (D := (· ∈ omitted)) hrecW hr hc hn
  by_cases hold : rows n = some d
  · -- an old row
    have hres₀ := hOld n d occ hold hres
    have hW₀d : W₀.decl n = some (declInfo d) := by rw [hW₀, hold]; rfl
    obtain ⟨d', hd', hsafe⟩ := hL₀.resolveSafe n occ hres₀
    rw [hW₀d] at hd'
    cases hd'
    obtain ⟨rc₀, hnd₀, ty₀, u₀, _, hden₀, _, _, _, hdef₀, _, _, hrec₀, _⟩ := hL₀.declSound n _ occ hW₀d hres₀
    refine ⟨avoidOld hden₀ (hE₀.tyClosed n d hold), fun val hints hk => ?_, ?_, ?_, ?_⟩
    · obtain ⟨v₀, hdv, -⟩ := hdef₀ val hints hk hsafe
      exact avoidOld hdv (hE₀.valueClosed n d val hints hold hk)
    · intro np ni ctors rec refl nst all res idx hk c hc
      obtain ⟨ι, η, s, dec, -, -, -, -, -, ⟨hct, hcs⟩, -⟩ := hind np ni ctors rec refl nst all res idx hk
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
      obtain ⟨occC, hrC, hcC⟩ := hcs j hj
      exact notOm hrC hcC (fun _ _ h => by cases h)
    · intro ind np nf hk
      obtain ⟨ι, η, s, c, occInd, -, hrI, hcI, -⟩ := hctor ind np nf hk
      exact notOm hrI hcI (fun _ _ h => by cases h)
    · intro np ni nm nmin rules k ind hk
      obtain ⟨ι, η, sSort, dec, occInd, hps, -, -, hrI, hcI, -, -, -, -, -, hrules⟩ :=
        hrecC np ni nm nmin rules k ind hk
      obtain ⟨ι₀, η₀, sSort₀, dec₀, occInd₀, hps₀, -, -, -, -, -, -, -, -, -, hrules₀⟩ :=
        hrec₀ np ni nm nmin rules k ind hk
      refine ⟨?_, fun r hr => ⟨?_, ?_⟩⟩
      · rcases sSort with s | a
        · exact notOm hrI hcI (fun _ _ h => by cases h)
        · exact notOm hrI hcI (fun _ _ h => by cases h)
      · obtain ⟨c, occC, -, -, hrC, hcC, -⟩ := hrules r hr
        rcases sSort with s | a
        · exact notOm hrC hcC (fun _ _ h => by cases h)
        · exact notOm hrC hcC.1 (fun _ _ h => by cases h)
      · obtain ⟨c, occC, rhs₀, -, -, -, hdr, -⟩ := hrules₀ r hr
        exact avoidOld hdr (hE₀.rhsClosed n d np ni nm nmin rules k ind r hold hk hr)
  · -- a row of the block
    obtain ⟨⟨raw, hr⟩, hav, hndef, hnrec⟩ := hnew n d hd hold hnr hno
    refine ⟨⟨raw, hr, hav raw hr⟩, fun val hints hk => absurd hk (hndef val hints), ?_, ?_,
      fun np ni nm nmin rules k ind hk => absurd hk (hnrec np ni nm nmin rules k ind)⟩
    · intro np ni ctors rec refl nst all res idx hk c hc
      obtain ⟨ι, η, s, dec, -, -, -, -, -, ⟨hct, hcs⟩, -⟩ := hind np ni ctors rec refl nst all res idx hk
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
      obtain ⟨occC, hrC, hcC⟩ := hcs j hj
      exact notOm hrC hcC (fun _ _ h => by cases h)
    · intro ind np nf hk
      obtain ⟨ι, η, s, c, occInd, -, hrI, hcI, -⟩ := hctor ind np nf hk
      exact notOm hrI hcI (fun _ _ h => by cases h)

#print axioms export_kept

/-- A native result names only constants the world declares safely: the reserved `Bool` constructors. -/
theorem nativeResult_name_declared {W : Layered.Nbe.World} {op : nbe.NatOp} {x y : Nat} {bname : U32}
    {cls : nbe.Class} (h : NativeResult W op x y (.neutral (.const bname List.nil cls) List.nil)) :
    ∃ d, W.decl bname = some d := by
  cases op <;> simp only [NativeResult] at h <;> try (cases h)
  all_goals
    split at h <;>
    · obtain ⟨b, ⟨-, d, hd, -⟩, c, -, hv⟩ := h
      cases hv
      exact ⟨d, hd⟩

/-- The world a block with supplied recursors leaves agrees with the logical world of the block with
generated recursors once the omitted recursors are dropped, given that the world of the generated block
agrees with it and the rows the block keeps avoid the omitted names. -/
theorem export_world_agrees_of_gen {W₀ Wo : Layered.Nbe.World} {g₀ g : GenContextC} {K₀ K : U32 → Prop}
    {L₀ L : LogicalWorld} {T₀ T4 T : term.Terms} {ev₀ : env.Environment}
    {rows R4 : U32 → Option env.Decl} {dsSup dsMeta decls : List env.Decl} {recs : List inductive.Rec}
    (hL₀ : WorldAgreesC W₀ g₀ K₀ L₀)
    (hL : WorldAgreesC { Wo with decl := fun n => (dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) =>
      Function.update r d.name (some d)) R4 n).map declInfo } g K L)
    (hE₀ : EnvOK T₀ ev₀ synthetic.Context.LIVE rows) (hW₀ : ∀ n, W₀.decl n = (rows n).map declInfo)
    (hWo : ∀ n, Wo.decl n = (dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
      (fun n => if n ∈ omittedNames decls recs then none else
        dsSup.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R4 n) n).map declInfo)
    (hWn : ∀ e, Wo.node e = arenaCell T.scope.nodes e.val)
    (hL₀n : L₀.nodes = arenaCell T₀.scope.nodes) (hLn : L.nodes = arenaCell T.scope.nodes)
    (hLs : L.srcLevels = arenaCell T.u.levels)
    (hx : ArenaExtends T₀.scope.nodes T.scope.nodes) (hN4 : ArenaExtends T4.scope.nodes T.scope.nodes)
    (hOld : ∀ n dRaw occ, rows n = some dRaw → L.B.resolve n = some occ → L₀.B.resolve n = some occ)
    (hfresh : ∀ g ∈ decls, rows g.name = none)
    (hDeclRec : ∀ g ∈ decls, ∃ np ni nm nmin rules k ind, g.kind = .Recursor np ni nm nmin rules k ind)
    (hSup : List.Forall₂ (SuppliedRow decls) recs dsSup) (hsupNodup : (recs.map (·.d.name)).Nodup)
    (hmeta : ∀ dm ∈ dsMeta, dm.name ∉ omittedNames decls recs ∧ ∀ a ∈ recs, dm.name ≠ a.d.name)
    (hR4 : ∀ g ∈ decls, R4 g.name = some g)
    (hcert : ∀ a ∈ recs, SuppliedRecCert (arenaCell T4.scope.nodes) T decls a)
    (hrecs : ∀ a ∈ recs, a.d.«partial» = false ∧ a.d.params.val.Nodup)
    (hdeclF : ∀ g ∈ decls, g.«partial» = false ∧ ∀ np ni nm nmin rules k ind,
      g.kind = .Recursor np ni nm nmin rules k ind →
        ind ∉ omittedNames decls recs ∧ ∀ r ∈ rules.val, r.ctor ∉ omittedNames decls recs)
    (hsupAvoid : ∀ a ∈ recs, (∀ raw, RawTermDenotes (arenaCell T4.scope.nodes) a.d.ty raw → ∀ c, ConstIn c raw →
        c ∉ omittedNames decls recs) ∧
      ∀ np ni nm nmin rules k ind, a.d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val, ∀ raw,
        RawTermDenotes (arenaCell T4.scope.nodes) r.rhs raw → ∀ c, ConstIn c raw → c ∉ omittedNames decls recs)
    (hsupDec : ∀ a ∈ recs, (∃ raw, RawTermDenotes (arenaCell T4.scope.nodes) a.d.ty raw) ∧
      ∀ np ni nm nmin rules k ind, a.d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val, ∃ raw,
        RawTermDenotes (arenaCell T4.scope.nodes) r.rhs raw)
    (hnew : ∀ n d, dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
        R4 n = some d → rows n ≠ some d → (∀ a ∈ recs, a.d.name ≠ n) → n ∉ omittedNames decls recs →
      (∃ raw, RawTermDenotes L.nodes d.ty raw) ∧
      (∀ raw, RawTermDenotes L.nodes d.ty raw → ∀ c, ConstIn c raw → c ∉ omittedNames decls recs) ∧
      (∀ val hints, d.kind ≠ .Definition val hints) ∧
      (∀ np ni nm nmin rules k ind, d.kind ≠ .Recursor np ni nm nmin rules k ind))
    (hspell : ∀ sp ∈ builtinSpellings, ¬ DroppedSpelling g (· ∈ omittedNames decls recs) sp) :
    WorldAgreesC Wo g K (L.drop (· ∈ omittedNames decls recs) (DroppedSpelling g (· ∈ omittedNames decls recs))) := by
  have hom : ∀ c ∈ omittedNames decls recs, ∃ gd ∈ decls, gd.name = c := fun c hc => by
    obtain ⟨hc1, -⟩ := List.mem_filter.mp hc
    obtain ⟨gd, hgd, rfl⟩ := List.mem_map.mp hc1
    exact ⟨gd, hgd, rfl⟩
  have hgen : ∀ c ∈ omittedNames decls recs,
      dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R4 c =
        R4 c := fun c hc =>
    foldl_update_eq_of_forall_ne (·.name) id dsMeta R4 c (fun dm hdm he => (hmeta dm hdm).1 (he ▸ hc))
  refine export_world_agrees hL rfl rfl rfl rfl rfl rfl (fun _ => rfl) hWo (fun e => by rw [← hWn]) hLn hLs hN4
    hSup hsupNodup hmeta hR4 hcert hrecs hdeclF hsupAvoid hsupDec ?_ hspell ?_
  · exact export_kept (recs := recs) hL₀ hL hE₀ hW₀ (fun _ => rfl) hL₀n hLn hx hOld
      (fun c hc => by obtain ⟨gd, hgd, rfl⟩ := hom c hc; exact hfresh gd hgd)
      (fun c hc => by
        obtain ⟨gd, hgd, rfl⟩ := hom c hc
        exact ⟨gd, by rw [hgen _ hc]; exact hR4 gd hgd, hDeclRec gd hgd⟩)
      hnew
  · intro op x y bname cls hres hbo
    obtain ⟨d, hd⟩ := nativeResult_name_declared hres
    rw [hWo] at hd
    have hfe := foldl_update_eq_of_forall_ne (fun d : env.Decl => d.name) id dsMeta
      (fun n => if n ∈ omittedNames decls recs then none else
        dsSup.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R4 n)
      bname (fun dm hdm he => (hmeta dm hdm).1 (he ▸ hbo))
    simp only [id] at hfe
    rw [hfe] at hd
    simp [hbo] at hd

/-- The declaration step of a block with generated recursors carries over to the world the block with
supplied recursors leaves, read with the omitted recursors dropped, when the agreement of the generated
world gives that of the supplied one. -/
def exportStep {S₀ : CheckedWorld} {W Wo : Layered.Nbe.World} {g : GenContextC} {K : U32 → Prop}
    {L : LogicalWorld} {D : U32 → Prop} {S : Lean.Name → Prop} (st : DeclStreamStep S₀ ⟨W, g, K, L⟩)
    (hwa : WorldAgreesC S₀.W S₀.g S₀.K S₀.L → WorldAgreesC W g K L → WorldAgreesC Wo g K (L.drop D S)) :
    DeclStreamStep S₀ ⟨Wo, g, K, L.drop D S⟩ :=
  ⟨st.stepPre, st.preEq, fun h => hwa h (st.preserves h)⟩

#print axioms export_world_agrees_of_gen

/-- The rows the block keeps that are neither old nor recursors are its types and constructors: their types
decode and avoid the omitted names, as `validate_all` checked them after the omitted recursors were
removed, and they are no definitions or recursors. -/
theorem export_new_rows {T₀ T : term.Terms} {outEnv : env.Environment} {rows : U32 → Option env.Decl}
    {inds : List inductive.Ind} {ctors : List inductive.Ctor} {recs : List inductive.Rec}
    {ds dsMeta dsSup decls : List env.Decl} {np : Usize} {recursive reflexive : Bool} {nested : Usize}
    {names : Slice U32} {res : U32} {ils : List U32}
    (hds : List.Forall₂ (IndRow np recursive names res) (inds.zip ils) ds)
    (hMeta : List.Forall₂ (MetaRow recursive reflexive nested res) (inds.zip ils) dsMeta)
    (hSup : List.Forall₂ (SuppliedRow decls) recs dsSup) (hsupNodup : (recs.map (·.d.name)).Nodup)
    (hmeta : ∀ dm ∈ dsMeta, dm.name ∉ omittedNames decls recs ∧ ∀ a ∈ recs, dm.name ≠ a.d.name)
    (hR4 : ∀ g ∈ decls, (decls.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
      (ctors.foldl (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) => Function.update r c.d.name (some (ctorRow np c)))
        (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows))) g.name =
          some g)
    (hrowsE : EnvRows outEnv (dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
      (fun n => if n ∈ omittedNames decls recs then none else
        dsSup.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
          (decls.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
            (ctors.foldl (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
                Function.update r c.d.name (some (ctorRow np c)))
              (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows))) n)))
    (hav : ∀ n ∈ blockNames inds ctors recs, ∀ d, env.Environment.get outEnv n = Result.ok (.Ok d) →
      ∀ raw, RawTermDenotes (arenaCell T.scope.nodes) d.ty raw → ∀ c, ConstIn c raw → c ∉ omittedNames decls recs)
    (hcI : ∀ i ∈ inds, TermClosed T₀ i.d.ty) (hcC : ∀ c ∈ ctors, TermClosed T₀ c.d.ty)
    (hx : ArenaExtends T₀.scope.nodes T.scope.nodes) :
    ∀ n d, dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
        (decls.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
          (ctors.foldl (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
              Function.update r c.d.name (some (ctorRow np c)))
            (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows))) n =
          some d →
      rows n ≠ some d → (∀ a ∈ recs, a.d.name ≠ n) → n ∉ omittedNames decls recs →
      (∃ raw, RawTermDenotes (arenaCell T.scope.nodes) d.ty raw) ∧
      (∀ raw, RawTermDenotes (arenaCell T.scope.nodes) d.ty raw → ∀ c, ConstIn c raw → c ∉ omittedNames decls recs) ∧
      (∀ val hints, d.kind ≠ .Definition val hints) ∧
      (∀ np ni nm nmin rules k ind, d.kind ≠ .Recursor np ni nm nmin rules k ind) := by
  intro n d hd hold hnr hno
  have hRE := export_rows_cases (omitted := omittedNames decls recs) hSup hsupNodup hmeta hR4 n
  have hget : env.Environment.get outEnv n = Result.ok (.Ok d) := by
    refine (env_get_rows hrowsE n d).mpr ?_
    rcases hRE with ⟨hom, -⟩ | ⟨-, ⟨a, ha, -, -, -, -, -, rfl, -⟩ | ⟨-, heq⟩⟩
    · exact absurd hom hno
    · exact absurd rfl (hnr a ha)
    · rw [heq]; exact hd
  have fin : ∀ (ty : U32) (k : env.Kind), d.ty = ty → d.kind = k → n ∈ blockNames inds ctors recs →
      TermClosed T₀ ty → (∀ val hints, k ≠ .Definition val hints) →
      (∀ np ni nm nmin rules kk ind, k ≠ .Recursor np ni nm nmin rules kk ind) →
      (∃ raw, RawTermDenotes (arenaCell T.scope.nodes) d.ty raw) ∧
      (∀ raw, RawTermDenotes (arenaCell T.scope.nodes) d.ty raw → ∀ c, ConstIn c raw → c ∉ omittedNames decls recs) ∧
      (∀ val hints, d.kind ≠ .Definition val hints) ∧
      (∀ np ni nm nmin rules k ind, d.kind ≠ .Recursor np ni nm nmin rules k ind) := by
    rintro ty k rfl rfl hbn ⟨raw, hr, -⟩ hk1 hk2
    exact ⟨⟨raw, hr.mono hx⟩, hav n hbn d hget, hk1, hk2⟩
  have hbI : ∀ i ∈ inds, i.d.name ∈ blockNames inds ctors recs := fun i hi =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hi))
  rcases foldl_update_mem_or (fun d : env.Decl => d.name) id dsMeta _ n d hd with ⟨dm, hdm, hdn, rfl⟩ | ⟨hR4n, -⟩
  · obtain ⟨⟨i, il⟩, hik, ident, rfl⟩ := forall₂_left_exists hMeta.flip _ hdm
    have hi : i ∈ inds := (List.of_mem_zip hik).1
    subst hdn
    exact fin _ _ rfl rfl (hbI i hi) (hcI i hi) (fun _ _ h => by cases h) (fun _ _ _ _ _ _ _ h => by cases h)
  rcases foldl_update_mem_or (fun d : env.Decl => d.name) id decls _ n d hR4n with ⟨g, hg, hgn, rfl⟩ | ⟨hC, -⟩
  · refine absurd (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_, hg, hgn⟩, ?_⟩) hno
    exact List.all_eq_true.mpr fun a ha => bne_iff_ne.mpr (hnr a ha)
  rcases foldl_update_mem_or (fun c : inductive.Ctor => c.d.name) (ctorRow np) ctors _ n d hC with
    ⟨c, hc, hcn, rfl⟩ | ⟨hD, -⟩
  · subst hcn
    exact fin _ _ rfl rfl (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hc))) (hcC c hc)
      (fun _ _ h => by cases h) (fun _ _ _ _ _ _ _ h => by cases h)
  rcases foldl_update_mem_or (fun d : env.Decl => d.name) id ds rows n d hD with ⟨dd, hdd, hddn, rfl⟩ | ⟨hrow, -⟩
  · obtain ⟨⟨i, il⟩, hik, nv, ident, -, rfl⟩ := forall₂_left_exists hds.flip _ hdd
    have hi : i ∈ inds := (List.of_mem_zip hik).1
    subst hddn
    exact fin _ _ rfl rfl (hbI i hi) (hcI i hi) (fun _ _ h => by cases h) (fun _ _ _ _ _ _ _ h => by cases h)
  · exact absurd hrow hold

#print axioms export_new_rows

/-- The rows a block with generated recursors writes over `rows`: its types, constructors, recursors and
metadata rows. -/
def blockRows (rows : U32 → Option env.Decl) (ds : List env.Decl) (np : Usize) (ctors : List inductive.Ctor)
    (decls dsMeta : List env.Decl) : U32 → Option env.Decl :=
  dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
    (decls.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
      (ctors.foldl (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
          Function.update r c.d.name (some (ctorRow np c)))
        (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows)))

/-- The world `W` with the declaration rows `R`. -/
noncomputable def withRows (W : Layered.Nbe.World) (R : U32 → Option env.Decl) : Layered.Nbe.World :=
  { W with decl := fun n => (R n).map declInfo }

/-- **End-to-end soundness of an NDJSON inductive record with supplied recursors** (`inductive::add` with
`BlockRecords::Export`): on a safe non-nested block, besides every certificate and physical invariant of
`inductive_add_export_generate_inner`, given the Metalean block data of the block with generated recursors
over the world of its generated rows (as `inductive_add_typed_metalean_sound` takes it), and that every
builtin spelling resolves to an old row or to one of the block's types and constructors, the world the block
leaves agrees with the logical world that adds the block, with the omitted recursors dropped from its binding
table, and the declaration stream steps to it. -/
theorem inductive_add_export_metalean_sound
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
    (hL₀src : L₀.srcLevels = arenaCell input.t.u.levels) :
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
                  InputOuterEq out input ∧
                  (∀ n d, env.Environment.get out.env n = Result.ok (.Ok d) →
                    TermClosed input.t d.ty ∧ (∀ val hints, d.kind = .Definition val hints → TermClosed input.t val) ∧
                    ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val,
                      TermClosed input.t r.rhs) ∧
                  ArenaExtends input.env.names out.env.names ∧
                  nbe.Known.new out.env synthetic.Context.LIVE = Result.ok knOut ∧
                    ∀ {g₁ g_ck1 : GenContextC} {K₁ : U32 → Prop}
                      (hnd0 : i0.d.params.val.Nodup),
                      GenKnownMatch (engineWorld ck1.en) g_ck1 →
                      WorldAgreesC (engineWorld ck1.en) g_ck1 (fun c => ∃ occ, L₀.B.resolve c = some occ)
                        (LogicalWorld.mk L₀.ζ L₀.E L₀.hE L₀.pre L₀.B
                          (arenaCell ck1.en.t.scope.nodes) (arenaCell ck1.en.t.u.levels) i0.d.params.val hnd0 false false) →
                      (∀ ind ∈ inds.val, ∀ c, CTermNames (engineWorld ck1.en).node ind.d.ty c →
                        CFootprint (engineWorld ck1.en) g_ck1 (fun c => ∃ occ, L₀.B.resolve c = some occ) c) →
                      ∀ {ι : IndSig} (I : Inductive L₀.ζ ι)
                        (h0 : ι.nnested = 0)
                        (hnsorts : ι.nsorts = inds.val.length)
                        (hnparams : ι.nparams = i0.params.val)
                        (hnlevels : ι.nlevels = i0.d.params.val.length)
                        (hnindices : ∀ s : Fin ι.nsorts, ι.nindices s = (inds.val[s.val]'(hnsorts ▸ s.isLt)).indices.val),
                      Fin.sum ι.nctors = ctors.val.length →
                      (inds.val.length = 1 → ctors.val = [] → ∀ s : Fin ι.nsorts, ι.nctors s = 0) →
                      (∀ (h0' : 0 < ι.nsorts) (c : inductive.Ctor),
                        inds.val.length = 1 → ctors.val = [c] →
                        ι.nctors ⟨0, h0'⟩ = 1 ∧
                          ∀ hc0 : 0 < ι.nctors ⟨0, h0'⟩, ι.allCtorArity (.inl ⟨0, h0'⟩) ⟨0, hc0⟩ = c.fields.val) →
                      (∀ c0 rc, b = false → inds.val.length = 1 → ctors.val = [c0] →
                        RawTermDenotes (arenaCell ck3.en.t.scope.nodes) c0.d.ty rc →
                        FieldsFixedOrProp (engineWorld ck5.en) G5.locals Δ5 ck5.en rc params.val.length pqs →
                        (∀ s : Fin ι.nsorts, ι.nctors s ≤ 1) ∧
                        (∀ s c (f : Fin (ι.ctors s c).nfields),
                          ((I.ctors s c).ordinary f).level = .zero ∨
                            ∃ i, ((I.ctors s c).targetIndices i).isVar = some (ι.nparams + f.val)) ∧
                        (∀ s c (_ : Fin (ι.ctors s c).nrecFields), I.level = .zero)) →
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
                              TeleWF L₀.E (fun _ => True) I.params (I.indices s))) →
                      BlockNamesFresh (engineWorld ck1.en) (fun c => ∃ occ, L₀.B.resolve c = some occ) inds.val →
                      KnownSlotPath (engineWorld ck1.en) L₀.E I h0 inds.val →
                      (∀ m occ, L₀.B.resolve m = some occ → (engineWorld ck3.en).authorized m →
                        (engineWorld ck1.en).authorized m) →
                      (∀ ct ∈ ctors.val, ∀ c, CTermNames (engineWorld ck3.en).node ct.d.ty c →
                        CFootprint (engineWorld ck1.en) g_ck1 (fun c => ∃ occ, L₀.B.resolve c = some occ) c ∨
                          c ∈ inds.val.map (·.d.name)) →
                      (∀ ct ∈ ctors.val, ∃ rc, RawTermDenotes (arenaCell ck3.en.t.scope.nodes) ct.d.ty rc ∧
                        rc.maxBound = 0 ∧ rc.freeBound = 0) →
                      ((∀ m ∈ inds.val.map (·.d.name), ¬ KnownSlot (engineWorld ck1.en) m) → ∀ nm : alloc.vec.Vec U32, nm.val = inds.val.map (·.d.name) →
                        inductive.literal_has_occ ck3.en.env ck3.en.context (Array.to_slice term.NAT_LITERAL_NAMES)
                            (alloc.vec.Vec.deref nm) ≠ Result.ok true ∧
                          inductive.literal_has_occ ck3.en.env ck3.en.context (Array.to_slice term.STRING_LITERAL_NAMES)
                            (alloc.vec.Vec.deref nm) ≠ Result.ok true) →
                      CtorsOrdMatch L₀.B ck3 G3.locals Δ3 i0.d.params.val hnd0 I hnlevels i0.params.val ctors.val shapes.val (inds.val.map fun i : inductive.Ind => i.d.name) h0 levels.val (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) i0.params (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels) ul inds.slice →
                      ∀ (ps₁ : List U32) (hnodup₁ : ps₁.Nodup) (u₁ p₁ : Bool)
                        (B₁ : BindingTable (L₀.E.snoc (.inductive I)) L₀.pre.step)
                        (dec : IndBlockDecor (L₀.E.snoc (.inductive I)) .here),
                      B₁.indDecor .here = some dec →
                      dec.onlyProp = b →
                      BindingTableExtends L₀.B B₁ (.step .refl) →
                      (∀ {ι' : IndSig} (η : Head L₀.ζ (.inductive ι'))
                        (dec₁ : IndBlockDecor (L₀.E.snoc (.inductive I)) (η.map (.step .refl))),
                        B₁.indDecor (η.map (.step .refl)) = some dec₁ →
                        ∃ dec₀ : IndBlockDecor L₀.E η, L₀.B.indDecor η = some dec₀ ∧ dec₁ = dec₀.map (.step .refl)) →
                      IndRowsOblig B₁ dec recursive inds.val hnsorts ctors.val →
                      (∀ (j : Nat) (hj : j < ctors.val.length) (occ : Occurrence),
                        CtorRowBind B₁ dec
                          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows)
                          ck3 G3 Δ3 inds.slice (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels) ul
                          (arenaCell out.t.scope.nodes) i0.d.params.val hnd0 hnlevels (ctors.val[j]'hj) occ) →
                      RecrRowsOblig B₁ dec ck1.en.t.scope.nodes out.t.scope.nodes out.t.u.levels recps.val Pv Mv Miv i0.params
                        (Slice.len inds.slice) (Slice.len selfRec.minors) kLike inds.val hnsorts ctors.val decls.val →
                      (∀ n dRaw occ, rows n = some dRaw →
                        B₁.resolve n = some occ → L₀.B.resolve n = some occ) →
                      (∀ sp ∈ builtinSpellings, ¬ DroppedSpelling g₁ (· ∈ omittedNames decls.val recs.val) sp) →
                      (∀ n occ, B₁.resolve n = some occ →
                        ∃ d, (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)).decl n = some d ∧ d.Safe) →
                      (∀ n d, CFootprint (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)) g₁ K₁ n →
                        (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)).decl n = some d → d.Safe →
                        ∃ occ, B₁.resolve n = some occ) →
                      (∀ sp ∈ fixedSpellings,
                        match g₁.resolve sp with
                        | none => B₁.support sp = none
                        | some n =>
                          match (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)).decl n with
                          | some d =>
                            if d.unsafe_ = false ∧ d.partial_ = false then
                              ∃ occ, B₁.resolve n = some occ ∧ B₁.support sp = some occ
                            else B₁.support sp = none
                          | none => B₁.support sp = none) →
                      GenKnownMatch (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)) g₁ →
                      (∀ n d occ {ι'} (η : Head (L₀.ζ.snoc (.inductive ι)) (.inductive ι'))
                        (sSort : Fin ι'.nsorts) (c : Fin (ι'.nctors sSort)),
                        (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)).decl n = some d →
                        B₁.resolve n = some occ → B₁.coord occ = some (.ctor η sSort c) →
                        ¬ ((staticWorld input.t input.env synthetic.Context.LIVE kn).decl n = some d ∧ L₀.B.resolve n = some occ) →
                        ∃ ind np nf, d.kind = .Constructor ind np nf) →
                      (∀ n d, g₁.resolve `Nat = some n →
                        (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)).decl n = some d → d.Safe →
                        (g₀.resolve `Nat = some n ∧ ∃ d₀, (staticWorld input.t input.env synthetic.Context.LIVE kn).decl n = some d₀ ∧ d₀.Safe) ∨
                        ∃ natT : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                          litC (L₀.E.snoc (.inductive I)) B₁ `Nat List.nil = some natT ∧
                          (∀ k : Nat, ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                            litN (L₀.E.snoc (.inductive I)) B₁ k = some t ∧ ((L₀.E.snoc (.inductive I))[.nil] ⊢ t : natT))) →
                      (∀ n d, g₁.resolve `Nat.zero = some n →
                        (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)).decl n = some d → d.Safe →
                        (g₀.resolve `Nat.zero = some n ∧ ∃ d₀, (staticWorld input.t input.env synthetic.Context.LIVE kn).decl n = some d₀ ∧ d₀.Safe) ∨
                        ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                          litC (L₀.E.snoc (.inductive I)) B₁ `Nat.zero List.nil = some t) →
                      (∀ n d, g₁.resolve `Nat.succ = some n →
                        (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)).decl n = some d → d.Safe →
                        (g₀.resolve `Nat.succ = some n ∧ ∃ d₀, (staticWorld input.t input.env synthetic.Context.LIVE kn).decl n = some d₀ ∧ d₀.Safe) ∨
                        ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                          litC (L₀.E.snoc (.inductive I)) B₁ `Nat.succ List.nil = some t) →
                      (∀ n d, g₁.resolve `Bool = some n →
                        (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)).decl n = some d → d.Safe →
                        (g₀.resolve `Bool = some n ∧ ∃ d₀, (staticWorld input.t input.env synthetic.Context.LIVE kn).decl n = some d₀ ∧ d₀.Safe) ∨
                        ∃ boolT bt bf : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                          litC (L₀.E.snoc (.inductive I)) B₁ `Bool List.nil = some boolT ∧
                          litC (L₀.E.snoc (.inductive I)) B₁ `Bool.true List.nil = some bt ∧
                          litC (L₀.E.snoc (.inductive I)) B₁ `Bool.false List.nil = some bf ∧
                          ((L₀.E.snoc (.inductive I))[.nil] ⊢ bt : boolT) ∧ ((L₀.E.snoc (.inductive I))[.nil] ⊢ bf : boolT)) →
                      (∀ ofL : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                        litC (L₀.E.snoc (.inductive I)) B₁ `String.ofList List.nil = some ofL →
                        (∃ ofL₀ : Expr L₀.ζ 0 0, litC L₀.E L₀.B `String.ofList List.nil = some ofL₀ ∧
                          ofL = ofL₀.map (.step .refl)) ∨
                        ∃ strT A : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                          litC (L₀.E.snoc (.inductive I)) B₁ `String List.nil = some strT ∧
                          ((L₀.E.snoc (.inductive I))[.nil] ⊢ ofL : .forallE A strT.wk)) →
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
                          ((L₀.E.snoc (.inductive I))[.nil] ⊢ .app (.app h' a') b' ≡ r' : T)) →
                      (∀ {ι' : IndSig} (η₀ : Head L₀.ζ (.inductive ι')) (sSort : Fin ι'.nsorts)
                        (c : Fin (ι'.nctors sSort)) (hi : IsEmpty (Fin (ι'.nindices sSort)))
                        {ℓ : Nat} (ls : Fin ι'.nlevels → Level ℓ) (j : Fin (ι'.ctors sSort c).nfields),
                        GenericProjOK (L₀.E.snoc (.inductive I)) (η₀.map (.step .refl)) (Head.here.map (L₀.pre.step (entry := .inductive I)).sigs)
                          sSort c hi ls
                          (((((L₀.E.snoc (.inductive I)).get (η₀.map (.step .refl))).block.ctors sSort c).ordinary j).level{ls}) (.inl j) →
                        GenericProjOK L₀.E η₀ (Head.here.map L₀.pre.sigs) sSort c hi ls
                          ((((L₀.E.get η₀).block.ctors sSort c).ordinary j).level{ls}) (.inl j)) →
                      NewIndPropProjOblig (pre₀ := L₀.pre) I →
                      let W₀ := staticWorld input.t input.env synthetic.Context.LIVE kn
                      let W₁ := staticWorld out.t out.env synthetic.Context.LIVE knOut
                      let L_ck1 : LogicalWorld :=
                        LogicalWorld.mk L₀.ζ L₀.E L₀.hE L₀.pre L₀.B
                          (arenaCell ck1.en.t.scope.nodes) (arenaCell ck1.en.t.u.levels) i0.d.params.val hnd0 false false
                      (∀ g, ck1.gadgets = some g → GadgetsSound L_ck1 g.unary.val g.binary.val) ∧
                      InductiveBlockWF L₀.E I ∧
                      Entry.SetSupported L₀.E (.inductive I) ∧
                      ∃ (hE₁ : EnvWF (L₀.E.snoc (.inductive I))),
                        let L₁ : LogicalWorld := LogicalWorld.mk (L₀.ζ.snoc (.inductive ι))
                          (L₀.E.snoc (.inductive I)) hE₁ L₀.pre.step B₁
                          (arenaCell out.t.scope.nodes) (arenaCell out.t.u.levels) ps₁ hnodup₁ u₁ p₁
                        WorldAgreesC W₁ g₁ K₁
                          (L₁.drop (· ∈ omittedNames decls.val recs.val) (DroppedSpelling g₁ (· ∈ omittedNames decls.val recs.val))) ∧
                        ∃ st : DeclStreamStep ⟨W₀, g₀, K₀, L₀⟩ ⟨W₁, g₁, K₁,
                            L₁.drop (· ∈ omittedNames decls.val recs.val) (DroppedSpelling g₁ (· ∈ omittedNames decls.val recs.val))⟩,
                          Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) st.stepPre))))) := by
  obtain ⟨inds, ctors, header, recs, input1, input3, recnames, i0, hcb, hnames, hinp1, hi0, hrnd, hNodup, hcI, hcC,
    hcR, hrnNodup, hrnFresh, hIndU, hCtorU, ht3, hck3, hrrn, hSafe⟩ :=
    inductive_add_export_generate_inner nativeAuthorizedFrame hNP hRA hbv authorizedMono hccr hNR hokI hlwI hinstI hEI hKI hstI hntI hT hV hdcI h
  refine ⟨inds, ctors, header, recs, input1, input3, recnames, i0, hcb, hnames, hinp1, hi0, hrnd, hNodup, hcI, hcC,
    hcR, hrnNodup, hrnFresh, hIndU, hCtorU, ht3, hck3, hrrn, fun hsI hsC hsR => ?_⟩
  obtain ⟨nst1, hNstProv, hNN⟩ := hSafe hsI hsC hsR
  refine ⟨nst1, hNstProv, fun hnstNil => ?_⟩
  obtain ⟨inp2, out4, decls, recursive, reflexive, nested, res, ils, hnest0, hgn, hNstProv2, hgen, hEnv2, hxN12,
    hxL12, hxNm12, hok2, hlw2, hinst2, hE2, hK2, hst2, hnt2, hrecBnd, hPhase13⟩ := hNN hnstNil
  refine ⟨inp2, out4, decls, recursive, reflexive, nested, res, ils, hnest0, hgn, hNstProv2, hgen, hEnv2, hxN12,
    hxL12, hxNm12, hok2, hlw2, hinst2, hE2, hK2, hst2, hnt2, hrecBnd, ?_⟩
  obtain ⟨ck1, G1, Δ1, ul, params, pqs, names, levels, ds, ck3, G3, Δ3, shapes, ck5, G5, Δ5, b, t7,
    hinv1, hX1, hE_ck1, hEnvCk1, hΔ1p, hΔ1u, hΔ1pa, hlv1, hlvls1, hall1, hClean1, hNoFree1, hgI1, hrun1, hplen1, hCtorsFilt,
    hds1, hilsLen, hinv3, hX3, hlw3, hxN13, hxL13, hΔ3p, hΔ3u, hΔ3pa, hcerts3,
    hinv5, hX5, hlw5, hxN35, hxL35, hΔ5p, hΔ5u, hΔ5pa, hb5, ht7Sc, ht7Ip, ht7Lv, hNamesMap, hGenProv, hPhase45⟩ :=
    hPhase13
  refine ⟨ck1, G1, Δ1, ul, params, pqs, names, levels, ds, ck3, G3, Δ3, shapes, ck5, G5, Δ5, b, t7,
    hinv1, hX1, hE_ck1, hEnvCk1, hΔ1p, hΔ1u, hΔ1pa, hlv1, hlvls1, hall1, hClean1, hNoFree1, hgI1, hrun1, hplen1, hCtorsFilt,
    hds1, hilsLen, hinv3, hX3, hlw3, hxN13, hxL13, hΔ3p, hΔ3u, hΔ3pa, hcerts3,
    hinv5, hX5, hlw5, hxN35, hxL35, hΔ5p, hΔ5u, hΔ5pa, hb5, ht7Sc, ht7Ip, ht7Lv, hNamesMap, hGenProv, ?_⟩
  obtain ⟨ck7, G7, Δ7, ck8, recps, kLike, elim, selfRec, Pv, Mv, Miv, Rs, Is,
    hinv7, hX7, hck7t, hCk7Prov, hrd, hsn, hsu, hsk, hCerts, hDeclOut, hkEq, hbt, hbf, hClosed⟩ := hPhase45
  refine ⟨ck7, G7, Δ7, ck8, recps, kLike, elim, selfRec, Pv, Mv, Miv, Rs, Is,
    hinv7, hX7, hck7t, hCk7Prov, hrd, hsn, hsu, hsk, hCerts, hDeclOut, hkEq, hbt, hbf, ?_⟩
  have hMinLen := hCerts.minLen
  obtain ⟨dsSup, dsMeta, hSup, hMetaRows, hokOut, hlwOut, hinstOut, hntOut, hxN4Out, hxL4Out, hnmOut, hckOut, hstOut,
    hEOut, hcert, hrulesAv, hav, hdcOut, hmkOut, hxN4, hxL4, hxN54, hxL54, hfresh, hDeclRec, hDNj, hdF, hclOut, hxNm4', hfr4, hVMV,
    hLitR⟩ := hClosed
  refine ⟨dsSup, dsMeta, hSup, hMetaRows, hokOut, hlwOut, hinstOut, hntOut, hxN4Out, hxL4Out, hnmOut, hckOut, hstOut,
    hEOut, hcert, hrulesAv, hav, hdcOut, hmkOut, hxN4, hxL4, hxN54, hxL54, hfresh, hDeclRec, hDNj, hdF, ?_, hclOut, by rw [hnmOut]; exact hxNm4', hKOut, ?_⟩
  · obtain ⟨input5, input6, used', hvr', hinp5, hmeta', hval'⟩ := hVMV
    obtain ⟨input1', s2, s3, r, hlit', hres'⟩ := hLitR
    have h3 : InputOuterEq input5 out4 := by
      rw [hinp5]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have h4 : InputOuterEq out4 input3 := by
      rw [hfr4]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have h7 : InputOuterEq input1 input := by
      rw [hinp1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (validate_all_outer_eq hval').trans ((install_inductive_metadata_outer_eq hmeta').trans (h3.trans
      (h4.trans ((reserved_recursor_names_outer_eq hres').trans ((check_block_literals_outer_eq hlit').trans h7)))))
  intro g₁ g_ck1 K₁ hnd0 hkm1 hL_ck1 hBlockFoot ι I h0 hnsorts hnparams hnlevels hnindices hTotalCtors hEmptyCtors hKLikeMatch
    hSingleSub hFormerMatch hFootFresh hKnownPath hAuthBack hCtorFoot hCtorClosed hLitFresh hCtorMatch ps₁ hnodup₁ u₁ p₁ B₁ dec hdecSome
    hDecOnlyProp hext hdecInj hIndRows hCtorRowBind hRecrRows hOldResolve hBuiltin hResolveSafe hResolvesFoot
    hSpellings hKnown hCtorNew hNatNew hNatZeroNew hNatSuccNew hBoolNew hStrNew hNativeSplit hReflect hPropNew
  -- the generated block: the logical step of the block with generated recursors
  have hi0m : i0 ∈ inds.val := List.mem_of_getElem? hi0
  have hi0Unif := hIndU i0 hi0m
  have hi0Safe : i0.d.unsafe_ = false := hsI i0 hi0m
  have hIndUnif0 : ∀ i ∈ inds.val, i.d.unsafe_ = i0.d.unsafe_ ∧ i.params = i0.params ∧
      i.d.params.val = i0.d.params.val ∧ i.all.val = inds.val.map (·.d.name) := fun i hi => by
    obtain ⟨h1, h2, h3, h4⟩ := hIndU i hi
    exact ⟨h1, h2.trans hi0Unif.2.1.symm, h3.trans hi0Unif.2.2.1.symm, h4.trans hnames⟩
  have hCtorUnif0 : ∀ c ∈ ctors.val, c.d.unsafe_ = i0.d.unsafe_ ∧ c.d.params.val = i0.d.params.val ∧
      c.params = i0.params := fun c hc => by
    obtain ⟨h1, h2, h3⟩ := hCtorU c hc
    exact ⟨h1, h2.trans hi0Unif.2.2.1.symm, h3.trans hi0Unif.2.1.symm⟩
  have hxNOut : ArenaExtends input.t.scope.nodes out.t.scope.nodes := hxN4.trans hxN4Out
  have hxLOut : ArenaExtends input.t.u.levels out.t.u.levels := hxL4.trans hxL4Out
  have hxN3Out : ArenaExtends ck3.en.t.scope.nodes out.t.scope.nodes := hxN35.trans (hxN54.trans hxN4Out)
  have hxL3Out : ArenaExtends ck3.en.t.u.levels out.t.u.levels := hxL35.trans (hxL54.trans hxL4Out)
  have hxN1Out : ArenaExtends ck1.en.t.scope.nodes out.t.scope.nodes := hxN13.trans hxN3Out
  have hxL1Out : ArenaExtends ck1.en.t.u.levels out.t.u.levels := hxL13.trans hxL3Out
  have hSubW1 : WorldSubClosed (engineWorld ck1.en) (engineWorld ck1.en) (fun _ => false) :=
    worldSubClosed_engine hE_ck1
  have hRowW1 : ∀ n row, rows n = some row → (engineWorld ck1.en).decl n = some (declInfo row) :=
    fun n row hr => hX1.decl n (declInfo row) (by rw [staticWorld_decl_eq_rows hE2, hr]; rfl)
  obtain ⟨hGS, hWF, hSS, hE₁, hL₁, st, hst⟩ := inductive_generate_inner_to_metalean_rows hEI hi0 hIndUnif0 hCtorUnif0
    hΔ1p (hΔ1u.trans hi0Safe) hinv1 hlv1 hClean1 hNoFree1 hgI1 hds1 hilsLen hCtorsFilt hcerts3 hinv3 hX3 hΔ3p (hΔ3u.trans hi0Safe) hrun1 hE_ck1 hlvls1
    (hNodup.sublist ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))) hlw3 hlw5
    hxN13 hxL13 hxL35 hxN1Out hxL1Out hxN3Out hxL3Out hb5 hsu hMinLen hDeclOut (hCerts.mono hxN4Out hxL4Out) hkEq
    hbt hbf hMetaRows hxNOut hxLOut
    (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta))
    (fun _ => rfl) (fun _ => rfl)
    (fun l u hl => by
      classical
      simp only [withRows, staticWorld] at hl
      split at hl
      · rename_i hex; cases Option.some.inj hl
        exact rawUnivEval_of_lvlEval hex.choose_spec
      · cases hl)
    (fun n d hd => by
      simp only [withRows, blockRows] at hd
      obtain ⟨dRaw, h1, h2⟩ := Option.map_eq_some_iff.mp hd
      exact ⟨dRaw, h1, h2.symm⟩)
    hL₀ hL₀nd hL₀src hnd0 hSubW1 hkm1 hL_ck1 hBlockFoot hRowW1
    I h0 hnsorts hnparams hnlevels hnindices hTotalCtors hEmptyCtors hKLikeMatch hSingleSub hFormerMatch hFootFresh hKnownPath hAuthBack hCtorFoot hCtorClosed hLitFresh hCtorMatch
    ps₁ hnodup₁ u₁ p₁ B₁ dec hdecSome hDecOnlyProp hext hdecInj
    hIndRows hCtorRowBind hRecrRows hOldResolve hResolveSafe hResolvesFoot hSpellings hKnown
    hCtorNew hNatNew hNatZeroNew hNatSuccNew hBoolNew hStrNew hNativeSplit hReflect hPropNew
  -- the omitted recursors are fresh recursor names
  have hom : ∀ c ∈ omittedNames decls.val recs.val, c ∈ recnames.val := fun c hc => by
    obtain ⟨hc1, -⟩ := List.mem_filter.mp hc
    obtain ⟨gd, hgd, rfl⟩ := List.mem_map.mp hc1
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hgd
    exact List.mem_of_getElem? (hDNj j hj)
  have hIndNot : ∀ i ∈ inds.val, i.d.name ∉ omittedNames decls.val recs.val := fun i hi ho =>
    (hrnFresh _ (hom _ ho)).1 (by rw [hnames]; exact List.mem_map_of_mem hi)
  have hCtorNot : ∀ c ∈ ctors.val, c.d.name ∉ omittedNames decls.val recs.val := fun c hc ho =>
    (hrnFresh _ (hom _ ho)).2 c hc rfl
  have hRowsNot : ∀ n, (rows n).isSome → n ∉ omittedNames decls.val recs.val := fun n hn ho => by
    obtain ⟨hc1, -⟩ := List.mem_filter.mp ho
    obtain ⟨gd, hgd, rfl⟩ := List.mem_map.mp hc1
    rw [hfresh gd hgd] at hn
    cases hn
  have hRecNot : ∀ a ∈ recs.val, a.d.name ∉ omittedNames decls.val recs.val := fun a ha ho => by
    have h2 := (List.mem_filter.mp ho).2
    rw [List.all_eq_true] at h2
    simp at h2
    exact h2 a ha rfl
  obtain ⟨hnd12, hndR, hdisj⟩ := List.nodup_append.mp hNodup
  have hsupNodup : (recs.val.map (·.d.name)).Nodup := hndR
  have hmeta : ∀ dm ∈ dsMeta, dm.name ∉ omittedNames decls.val recs.val ∧ ∀ a ∈ recs.val, dm.name ≠ a.d.name := by
    intro dm hdm
    obtain ⟨⟨i, il⟩, hik, ident, rfl⟩ := forall₂_left_exists hMetaRows.flip _ hdm
    have hi : i ∈ inds.val := (List.of_mem_zip hik).1
    refine ⟨hIndNot i hi, fun a ha he => ?_⟩
    exact hdisj _ (List.mem_append_left _ (List.mem_map_of_mem hi)) _ (List.mem_map_of_mem ha) he
  have hdeclNodup : (decls.val.map (·.name)).Nodup := by
    have heq : decls.val.map (·.name) = recnames.val.take decls.val.length := by
      apply List.ext_getElem?
      intro j
      rcases Nat.lt_or_ge j decls.val.length with hj | hj
      · rw [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_take_of_lt hj, hDNj j hj]
        rfl
      · rw [List.getElem?_eq_none (by simpa using hj), List.getElem?_eq_none (by simp; omega)]
    rw [heq]
    exact hrnNodup.sublist (List.take_sublist _ _)
  have hR4 : ∀ g ∈ decls.val, (decls.val.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) =>
      Function.update r d.name (some d))
      (ctors.val.foldl (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
          Function.update r c.d.name (some (ctorRow i0.params c)))
        (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows)))
      g.name = some g := fun g hg => foldl_update_nodup_get decls.val hdeclNodup g hg
  have hdeclF : ∀ g ∈ decls.val, g.«partial» = false ∧ ∀ np ni nm nmin rules k ind,
      g.kind = .Recursor np ni nm nmin rules k ind →
        ind ∉ omittedNames decls.val recs.val ∧ ∀ r ∈ rules.val, r.ctor ∉ omittedNames decls.val recs.val := by
    intro g hg
    obtain ⟨hp, hk⟩ := hdF g hg
    refine ⟨hp, fun np ni nm nmin rules k ind hgk => ?_⟩
    obtain ⟨hind, hrs⟩ := hk np ni nm nmin rules k ind hgk
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hind
    refine ⟨hIndNot i hi, fun r hr => ?_⟩
    obtain ⟨c, hc, he⟩ := List.mem_map.mp (hrs r hr)
    rw [← he]
    exact hCtorNot c hc
  have hsupAvoid : ∀ a ∈ recs.val, (∀ raw, RawTermDenotes (arenaCell out4.t.scope.nodes) a.d.ty raw → ∀ c,
        ConstIn c raw → c ∉ omittedNames decls.val recs.val) ∧
      ∀ np ni nm nmin rules k ind, a.d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val, ∀ raw,
        RawTermDenotes (arenaCell out4.t.scope.nodes) r.rhs raw → ∀ c, ConstIn c raw →
          c ∉ omittedNames decls.val recs.val := by
    intro a ha
    refine ⟨fun raw hr c hc => ?_, hrulesAv a ha⟩
    rcases export_rows_cases (omitted := omittedNames decls.val recs.val) hSup hsupNodup hmeta hR4 a.d.name with
      ⟨hom', -⟩ | ⟨-, ⟨a', ha', g, hg, d, hsr, hgn, hna, -, hRE⟩ | ⟨hne, -⟩⟩
    · exact absurd hom' (hRecNot a ha)
    · have haa : a' = a := List.inj_on_of_nodup_map hsupNodup ha' ha hna.symm
      subst haa
      obtain ⟨g', -, -, rfl⟩ := hsr
      have hget : env.Environment.get out.env a'.d.name = Result.ok (.Ok _) :=
        (env_get_rows hEOut.table a'.d.name _).mpr hRE
      exact (hav a'.d.name (List.mem_append_right _ (List.mem_map_of_mem ha')) _ hget).1 raw (hr.mono hxN4Out) c hc
    · exact absurd rfl (hne a ha)
  have hsupDec : ∀ a ∈ recs.val, (∃ raw, RawTermDenotes (arenaCell out4.t.scope.nodes) a.d.ty raw) ∧
      ∀ np ni nm nmin rules k ind, a.d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val, ∃ raw,
        RawTermDenotes (arenaCell out4.t.scope.nodes) r.rhs raw := by
    intro a ha
    obtain ⟨⟨raw, hr, -⟩, hrules⟩ := hcR a ha
    refine ⟨⟨raw, hr.mono hxN4⟩, fun np ni nm nmin rules k ind hk r hr' => ?_⟩
    obtain ⟨raw', hr'', -⟩ := hrules np ni nm nmin rules k ind hk r hr'
    exact ⟨raw', hr''.mono hxN4⟩
  have hnew := export_new_rows (T₀ := input.t) (T := out.t) hds1 hMetaRows hSup hsupNodup hmeta hR4 hEOut.table
    (fun n hn d hd => (hav n hn d hd).1) hcI hcC hxNOut
  refine ⟨hGS, hWF, hSS, hE₁, ?_, exportStep st ?_, hst⟩
  · exact export_world_agrees_of_gen hL₀ hL₁ hEI (staticWorld_decl_eq_rows hEI) (staticWorld_decl_eq_rows hEOut)
      (fun _ => rfl) hL₀nd rfl rfl hxNOut hxN4Out hOldResolve hfresh hDeclRec hSup hsupNodup hmeta hR4 hcert hrnd
      hdeclF hsupAvoid hsupDec hnew hBuiltin
  · exact fun h₀ hL => export_world_agrees_of_gen h₀ hL hEI (staticWorld_decl_eq_rows hEI)
      (staticWorld_decl_eq_rows hEOut) (fun _ => rfl) hL₀nd rfl rfl hxNOut hxN4Out hOldResolve hfresh hDeclRec hSup
      hsupNodup hmeta hR4 hcert hrnd hdeclF hsupAvoid hsupDec hnew hBuiltin

#print axioms inductive_add_export_metalean_sound

end Layered.Check
