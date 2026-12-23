module

public import Model.Inductive.CtorValid
public import Model.Inductive.Exports
public import SessionTheory.ListLemmas

/-!
# Replacement runs agree where their container catalogues agree

Two runs of nested discovery and replacement (`ReplaceBodyAt`, `ReplaceCtorsAt`, `ReplaceQueueAt`)
from the same state, whose container lookups agree on every constant head the runs meet, have the
same outputs and the same final state (`replaceQueueAt_agree`). The heads a run meets are those of
its queue: `DExprHeadsIn Q` of every queued tree, closed under the sibling constructors of a
container found at a head in `Q`.
-/

@[expose] public section

namespace Model

open Leap.SessionTheory
open Leap.EndStatement (RawUniv)

section ReplaceAgree

variable {Hd Pl : Type}

/-- Every constant head of the tree satisfies `Q`. -/
def DExprHeadsIn (Q : Hd → Prop) : DExpr Hd → Prop
  | .const hd _ => Q hd
  | .app f a => DExprHeadsIn Q f ∧ DExprHeadsIn Q a
  | .lam t b | .pi t b => DExprHeadsIn Q t ∧ DExprHeadsIn Q b
  | .letE t v b => DExprHeadsIn Q t ∧ DExprHeadsIn Q v ∧ DExprHeadsIn Q b
  | .proj _ _ s => DExprHeadsIn Q s
  | _ => True

variable {Q : Hd → Prop}

theorem DExprHeadsIn.spine :
    ∀ {e : DExpr Hd} {hd : Hd} {ls : List RawUniv} {args : List (DExpr Hd)},
      DExprHeadsIn Q e → e.spine = (.const hd ls, args) → Q hd ∧ ∀ x ∈ args, DExprHeadsIn Q x
  | .app f a, hd, ls, args, ⟨hf, ha⟩, hs => by
    simp only [DExpr.spine] at hs
    obtain ⟨h1, h2⟩ := Prod.mk.inj hs
    obtain ⟨hq, hxs⟩ := DExprHeadsIn.spine (e := f) (args := f.spine.2) hf (by rw [← h1])
    refine ⟨hq, fun x hx => ?_⟩
    rw [← h2] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hxs x hx
    · simp only [List.mem_singleton] at hx; subst hx; exact ha
  | .const hd' _, hd, ls, args, h, hs => by
    simp only [DExpr.spine, Prod.mk.injEq, DExpr.const.injEq] at hs
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs
    exact ⟨h, fun x hx => by cases hx⟩
  | .bound _, _, _, _, _, hs | .sort _, _, _, _, _, hs | .lam _ _, _, _, _, _, hs
  | .pi _ _, _, _, _, _, hs | .letE _ _ _, _, _, _, _, hs | .proj _ _ _, _, _, _, _, hs
  | .natLit _, _, _, _, _, hs | .strLit _, _, _, _, _, hs | .byteArrayLit _, _, _, _, _, hs => by simp [DExpr.spine] at hs

theorem DExprHeadsIn.lift (k : Nat) :
    ∀ {e : DExpr Hd} (d : Nat), DExprHeadsIn Q e → DExprHeadsIn Q (DExpr.lift k d e)
  | .bound _, _, _ | .sort _, _, _ | .natLit _, _, _ | .strLit _, _, _ | .byteArrayLit _, _, _ => trivial
  | .const _ _, _, h => h
  | .app _ _, d, ⟨hf, ha⟩ => ⟨DExprHeadsIn.lift k d hf, DExprHeadsIn.lift k d ha⟩
  | .lam _ _, d, ⟨ht, hb⟩ => ⟨DExprHeadsIn.lift k d ht, DExprHeadsIn.lift k (d + 1) hb⟩
  | .pi _ _, d, ⟨ht, hb⟩ => ⟨DExprHeadsIn.lift k d ht, DExprHeadsIn.lift k (d + 1) hb⟩
  | .letE _ _ _, d, ⟨ht, hv, hb⟩ =>
    ⟨DExprHeadsIn.lift k d ht, DExprHeadsIn.lift k d hv, DExprHeadsIn.lift k (d + 1) hb⟩
  | .proj _ _ s, d, h => DExprHeadsIn.lift k d (e := s) h

theorem DExprHeadsIn.instTerms {ds : List (DExpr Hd)} (hds : ∀ x ∈ ds, DExprHeadsIn Q x) :
    ∀ {e : DExpr Hd} (depth : Nat), DExprHeadsIn Q e → DExprHeadsIn Q (DExpr.instTerms ds depth e)
  | .bound i, depth, _ => by
    simp only [DExpr.instTerms]
    split
    · trivial
    · split
      · exact DExprHeadsIn.lift _ _ (hds _ (List.getElem_mem _))
      · trivial
  | .sort _, _, _ | .natLit _, _, _ | .strLit _, _, _ | .byteArrayLit _, _, _ => trivial
  | .const _ _, _, h => h
  | .app f a, d, ⟨hf, ha⟩ => ⟨DExprHeadsIn.instTerms hds d hf, DExprHeadsIn.instTerms hds d ha⟩
  | .lam t b, d, ⟨ht, hb⟩ => ⟨DExprHeadsIn.instTerms hds d ht, DExprHeadsIn.instTerms hds (d + 1) hb⟩
  | .pi t b, d, ⟨ht, hb⟩ => ⟨DExprHeadsIn.instTerms hds d ht, DExprHeadsIn.instTerms hds (d + 1) hb⟩
  | .letE t v b, d, ⟨ht, hv, hb⟩ =>
    ⟨DExprHeadsIn.instTerms hds d ht, DExprHeadsIn.instTerms hds d hv,
      DExprHeadsIn.instTerms hds (d + 1) hb⟩
  | .proj _ _ s, d, h => DExprHeadsIn.instTerms hds d (e := s) h

theorem DExprHeadsIn.copyLevels {ps : List Lean.Name} {ls : List RawUniv} :
    ∀ {e e' : DExpr Hd}, DExpr.copyLevels ps ls e = some e' → DExprHeadsIn Q e → DExprHeadsIn Q e'
  | .bound _, e', h, _ => by simp only [DExpr.copyLevels, Option.some.injEq] at h; subst h; trivial
  | .sort _, e', h, _ => by
    simp only [DExpr.copyLevels, Option.map_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h; trivial
  | .natLit _, e', h, _ | .strLit _, e', h, _ | .byteArrayLit _, e', h, _ => by
    simp only [DExpr.copyLevels, Option.some.injEq] at h; subst h; trivial
  | .const _ _, e', h, hq => by
    simp only [DExpr.copyLevels, Option.map_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h; exact hq
  | .app f a, e', h, ⟨hf, ha⟩ => by
    simp only [DExpr.copyLevels, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨f', hf', a', ha', rfl⟩ := h
    exact ⟨DExprHeadsIn.copyLevels hf' hf, DExprHeadsIn.copyLevels ha' ha⟩
  | .lam t b, e', h, ⟨ht, hb⟩ => by
    simp only [DExpr.copyLevels, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨t', ht', b', hb', rfl⟩ := h
    exact ⟨DExprHeadsIn.copyLevels ht' ht, DExprHeadsIn.copyLevels hb' hb⟩
  | .pi t b, e', h, ⟨ht, hb⟩ => by
    simp only [DExpr.copyLevels, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨t', ht', b', hb', rfl⟩ := h
    exact ⟨DExprHeadsIn.copyLevels ht' ht, DExprHeadsIn.copyLevels hb' hb⟩
  | .letE t v b, e', h, ⟨ht, hv, hb⟩ => by
    simp only [DExpr.copyLevels, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨t', ht', v', hv', b', hb', rfl⟩ := h
    exact ⟨DExprHeadsIn.copyLevels ht' ht, DExprHeadsIn.copyLevels hv' hv,
      DExprHeadsIn.copyLevels hb' hb⟩
  | .proj o i s, e', h, hs => by
    simp only [DExpr.copyLevels, Option.map_eq_some_iff] at h
    obtain ⟨s', hs', rfl⟩ := h
    exact DExprHeadsIn.copyLevels (e := s) (e' := s') hs' hs

theorem DExprHeadsIn.abstractParam {np cb : Nat} :
    ∀ {e e' : DExpr Hd} {inner : Nat}, DExpr.abstractParam np cb inner e = some e' →
      DExprHeadsIn Q e → DExprHeadsIn Q e'
  | .bound _, e', inner, h, _ => by
    simp only [DExpr.abstractParam] at h
    split at h
    · cases h; trivial
    · split at h
      · cases h
      · split at h
        · cases h; trivial
        · cases h
  | .sort _, e', _, h, _ | .natLit _, e', _, h, _ | .strLit _, e', _, h, _ | .byteArrayLit _, e', _, h, _ => by
    simp only [DExpr.abstractParam, Option.some.injEq] at h; subst h; trivial
  | .const _ _, e', _, h, hq => by
    simp only [DExpr.abstractParam, Option.some.injEq] at h; subst h; exact hq
  | .app f a, e', _, h, ⟨hf, ha⟩ => by
    simp only [DExpr.abstractParam, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨f', hf', a', ha', rfl⟩ := h
    exact ⟨DExprHeadsIn.abstractParam hf' hf, DExprHeadsIn.abstractParam ha' ha⟩
  | .lam t b, e', _, h, ⟨ht, hb⟩ => by
    simp only [DExpr.abstractParam, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨t', ht', b', hb', rfl⟩ := h
    exact ⟨DExprHeadsIn.abstractParam ht' ht, DExprHeadsIn.abstractParam hb' hb⟩
  | .pi t b, e', _, h, ⟨ht, hb⟩ => by
    simp only [DExpr.abstractParam, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨t', ht', b', hb', rfl⟩ := h
    exact ⟨DExprHeadsIn.abstractParam ht' ht, DExprHeadsIn.abstractParam hb' hb⟩
  | .letE t v b, e', _, h, ⟨ht, hv, hb⟩ => by
    simp only [DExpr.abstractParam, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨t', ht', v', hv', b', hb', rfl⟩ := h
    exact ⟨DExprHeadsIn.abstractParam ht' ht, DExprHeadsIn.abstractParam hv' hv,
      DExprHeadsIn.abstractParam hb' hb⟩
  | .proj o i s, e', _, h, hs => by
    simp only [DExpr.abstractParam, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨s', hs', rfl⟩ := h
    exact DExprHeadsIn.abstractParam (e := s) (e' := s') hs' hs

theorem DExprHeadsIn.peelPis :
    ∀ (n : Nat) {e e' : DExpr Hd}, DExpr.peelPis n e = some e' → DExprHeadsIn Q e → DExprHeadsIn Q e'
  | 0, e, e', h, hq => by simp only [DExpr.peelPis, Option.some.injEq] at h; subst h; exact hq
  | n + 1, .pi _ b, e', h, ⟨_, hb⟩ => DExprHeadsIn.peelPis n h hb
  | n + 1, .bound _, _, h, _ | n + 1, .sort _, _, h, _ | n + 1, .const _ _, _, h, _
  | n + 1, .app _ _, _, h, _ | n + 1, .lam _ _, _, h, _ | n + 1, .letE _ _ _, _, h, _
  | n + 1, .proj _ _ _, _, h, _ | n + 1, .natLit _, _, h, _ | n + 1, .strLit _, _, h, _ | n + 1, .byteArrayLit _, _, h, _ => by
    simp [DExpr.peelPis] at h

theorem forall₂_det {α β : Type _} {R : α → β → Prop}
    (hR : ∀ a b₁ b₂, R a b₁ → R a b₂ → b₁ = b₂) :
    ∀ {l : List α} {l₁ l₂ : List β}, List.Forall₂ R l l₁ → List.Forall₂ R l l₂ → l₁ = l₂
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons h₁ t₁, .cons h₂ t₂ => by rw [hR _ _ _ h₁ h₂, forall₂_det hR t₁ t₂]

theorem siblingsAt_det {ls : List RawUniv} {ci : ContainerAt Hd Pl} {absDs : List (DExpr Hd)}
    {entries₁ entries₂ : List (AuxEntryAt Hd Pl)}
    (h₁ : SiblingsAt ls ci absDs entries₁) (h₂ : SiblingsAt ls ci absDs entries₂) :
    entries₁ = entries₂ := by
  obtain ⟨hso, hsc, hne₁, hper₁⟩ := h₁
  obtain ⟨_, _, hne₂, hper₂⟩ := h₂
  apply List.ext_getElem (by rw [hne₁, hne₂])
  intro i hi₁ hi₂
  obtain ⟨hk₁, hb₁⟩ := hper₁ ⟨i, by omega⟩
  obtain ⟨hk₂, hb₂⟩ := hper₂ ⟨i, by omega⟩
  dsimp only at hk₁ hk₂ hb₁ hb₂
  have hbodies := forall₂_det (fun ctor s₁ s₂ h₁ h₂ => by
    obtain ⟨p₁, c₁, hp₁, hc₁, rfl⟩ := h₁
    obtain ⟨p₂, c₂, hp₂, hc₂, rfl⟩ := h₂
    rw [hp₁] at hp₂; cases hp₂
    rw [hc₁] at hc₂; cases hc₂
    rfl) hb₁ hb₂
  cases he₁ : entries₁[i]
  cases he₂ : entries₂[i]
  rw [he₁] at hk₁ hbodies
  rw [he₂] at hk₂ hbodies
  simp only at hk₁ hk₂ hbodies
  rw [hk₁, hk₂, hbodies]

/-- The heads of the bodies a run allocates at a hit. -/
theorem siblingsAt_heads {ls : List RawUniv} {ci : ContainerAt Hd Pl} {absDs : List (DExpr Hd)}
    {entries : List (AuxEntryAt Hd Pl)} (h : SiblingsAt ls ci absDs entries)
    (hcs : ∀ cs ∈ ci.siblingCtors, ∀ ct ∈ cs, DExprHeadsIn Q ct)
    (hds : ∀ x ∈ absDs, DExprHeadsIn Q x) :
    ∀ ent ∈ entries, ∀ bd ∈ ent.specializedCtorBodies, DExprHeadsIn Q bd := by
  obtain ⟨hso, hsc, hne, hper⟩ := h
  intro ent hent bd hbd
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hent
  obtain ⟨_, hb⟩ := hper ⟨i, by omega⟩
  dsimp only at hb
  obtain ⟨ct, hct, ⟨peeled, copied, hp, hc, rfl⟩⟩ := List.Forall₂.mem_right hb _ hbd
  exact DExprHeadsIn.instTerms hds 0
    (DExprHeadsIn.copyLevels hc (DExprHeadsIn.peelPis _ hp
      (hcs _ (List.getElem_mem _) ct hct)))

variable {c₁ c₂ : Hd → Option (ContainerAt Hd Pl)} {primary : List Hd} {privAt : Nat → Hd}
  {litSupport : Leap.SessionTheory.LiteralKind → Hd → Prop} {np : Nat} {lsB : List RawUniv}

theorem containerHit_agree (hA : ∀ hd, Q hd → c₁ hd = c₂ hd) {reg : List (AuxEntryAt Hd Pl)}
    {e : DExpr Hd} (he : DExprHeadsIn Q e) {hd : Hd} {ls : List RawUniv} {args : List (DExpr Hd)}
    {ci : ContainerAt Hd Pl} :
    ContainerHit c₁ primary privAt litSupport reg e hd ls args ci ↔
      ContainerHit c₂ primary privAt litSupport reg e hd ls args ci := by
  constructor
  · rintro ⟨hs, hc, rest⟩
    exact ⟨hs, (hA hd (DExprHeadsIn.spine he hs).1) ▸ hc, rest⟩
  · rintro ⟨hs, hc, rest⟩
    exact ⟨hs, (hA hd (DExprHeadsIn.spine he hs).1).symm ▸ hc, rest⟩

/-- The arguments of a hit have their heads in `Q`. -/
theorem containerHit_args_heads {reg : List (AuxEntryAt Hd Pl)} {e : DExpr Hd}
    (he : DExprHeadsIn Q e) {hd : Hd} {ls : List RawUniv} {args : List (DExpr Hd)}
    {ci : ContainerAt Hd Pl} (h : ContainerHit c₁ primary privAt litSupport reg e hd ls args ci) :
    Q hd ∧ ∀ x ∈ args, DExprHeadsIn Q x :=
  DExprHeadsIn.spine he h.1

theorem absDs_heads {np cb : Nat} {args : List (DExpr Hd)} {k : Nat} {absDs : List (DExpr Hd)}
    (hargs : ∀ x ∈ args, DExprHeadsIn Q x)
    (h : (args.take k).mapM (DExpr.abstractParam np cb 0) = some absDs) :
    ∀ x ∈ absDs, DExprHeadsIn Q x := by
  intro x hx
  obtain ⟨hlen, hget⟩ := list_mapM_getElem h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  exact DExprHeadsIn.abstractParam (hget i (by omega) hi)
    (hargs _ (List.mem_of_mem_take (List.getElem_mem _)))

theorem containerHit_isApp {c : Hd → Option (ContainerAt Hd Pl)} {reg : List (AuxEntryAt Hd Pl)}
    {e : DExpr Hd} {hd : Hd} {ls : List RawUniv} {args : List (DExpr Hd)} {ci : ContainerAt Hd Pl}
    (h : ContainerHit c primary privAt litSupport reg e hd ls args ci) : ∃ f a, e = .app f a := by
  obtain ⟨hs, _, _, _, d, hd', _⟩ := h
  cases e with
  | app f a => exact ⟨f, a, rfl⟩
  | _ =>
    simp only [DExpr.spine, Prod.mk.injEq] at hs
    obtain ⟨_, rfl⟩ := hs
    simp at hd'

/-- Two hits at one tree, read through agreeing catalogues, are the same hit. -/
theorem containerHit_unique (hA : ∀ hd, Q hd → c₁ hd = c₂ hd) {reg reg' : List (AuxEntryAt Hd Pl)}
    {e : DExpr Hd} (he : DExprHeadsIn Q e)
    {hd hd' : Hd} {ls ls' : List RawUniv} {args args' : List (DExpr Hd)} {ci ci' : ContainerAt Hd Pl}
    (h₁ : ContainerHit c₁ primary privAt litSupport reg e hd ls args ci)
    (h₂ : ContainerHit c₂ primary privAt litSupport reg' e hd' ls' args' ci') :
    hd = hd' ∧ ls = ls' ∧ args = args' ∧ ci = ci' := by
  have hs := h₁.1.symm.trans h₂.1
  simp only [Prod.mk.injEq, DExpr.const.injEq] at hs
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs
  have hq := (DExprHeadsIn.spine he h₁.1).1
  have h1 := h₁.2.1
  rw [hA hd hq, h₂.2.1] at h1
  exact ⟨rfl, rfl, rfl, (Option.some.inj h1).symm⟩

theorem mapM_det {α β : Type _} {f : α → Option β} {l : List α} {l₁ l₂ : List β}
    (h₁ : l.mapM f = some l₁) (h₂ : l.mapM f = some l₂) : l₁ = l₂ := by
  rw [h₁] at h₂; exact Option.some.inj h₂

theorem key_index_unique {reg : List (AuxEntryAt Hd Pl)} (hnd : (reg.map (·.key)).Nodup)
    {a a' : Fin reg.length} {k : AuxKeyAt Hd Pl} (ha : reg[a].key = k) (ha' : reg[a'].key = k) :
    a = a' := by
  have ha2 : reg[a.val].key = k := ha
  have ha'2 : reg[a'.val].key = k := ha'
  apply Fin.ext
  exact (List.Nodup.getElem_inj_iff hnd (i := a.val) (j := a'.val)
    (hi := by simp) (hj := by simp)).mp (by simp only [List.getElem_map, ha2, ha'2])

/-- Two runs of one tree from one state, through catalogues that agree on the tree's heads and the
sibling constructors of every container found there, give the same output and state. -/
theorem replaceBodyAt_agree (hA : ∀ hd, Q hd → c₁ hd = c₂ hd)
    (hself : ∀ hd ci, c₁ hd = some ci → ci.siblingOccs[ci.sortIdx]? = some ci.occ)
    (huniq : ∀ hd₁ ci₁ hd₂ ci₂, c₁ hd₁ = some ci₁ → c₁ hd₂ = some ci₂ →
      ∀ (j : Nat), (∃ h2, ci₁.siblingOccs[j]? = some (ci₂.siblingOccs[j]'h2)) →
      ci₁.siblingOccs = ci₂.siblingOccs)
    {cb : Nat} {e : DExpr Hd} {σ τ₁ : RunState Hd Pl} {e₁ : DExpr Hd}
    (h₁ : ReplaceBodyAt c₁ primary privAt litSupport np lsB cb e σ e₁ τ₁)
    (hinv : RegAllocInv c₁ σ.1) (he : DExprHeadsIn Q e) :
    ∀ {e₂ : DExpr Hd} {τ₂ : RunState Hd Pl},
      ReplaceBodyAt c₂ primary privAt litSupport np lsB cb e σ e₂ τ₂ → e₁ = e₂ ∧ τ₁ = τ₂ := by
  induction h₁ with
  | existing hhit hmap a hkey =>
    intro e₂ τ₂ h₂
    cases h₂ with
    | existing hhit' hmap' a' hkey' =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := containerHit_unique hA he hhit hhit'
      obtain rfl := mapM_det hmap hmap'
      obtain rfl := key_index_unique hinv.1 hkey hkey'
      exact ⟨rfl, rfl⟩
    | allocate hhit' hmap' hfresh' _ _ =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := containerHit_unique hA he hhit hhit'
      obtain rfl := mapM_det hmap hmap'
      exact absurd hkey (hfresh' _ (List.getElem_mem _))
    | app hno _ _ =>
      exact absurd ⟨_, _, _, _, (containerHit_agree hA he).mp hhit⟩ hno
    | pi _ _ | lam _ _ | letE _ _ _ | proj _ =>
      obtain ⟨_, _, h⟩ := containerHit_isApp hhit; cases h
    | leaf hl =>
      obtain ⟨_, _, h⟩ := containerHit_isApp hhit; subst h; exact hl.elim
  | allocate hhit hmap hfresh hsib hlt =>
    intro e₂ τ₂ h₂
    cases h₂ with
    | existing hhit' hmap' a' hkey' =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := containerHit_unique hA he hhit hhit'
      obtain rfl := mapM_det hmap hmap'
      exact absurd hkey' (hfresh _ (List.getElem_mem _))
    | allocate hhit' hmap' _ hsib' _ =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := containerHit_unique hA he hhit hhit'
      obtain rfl := mapM_det hmap hmap'
      obtain rfl := siblingsAt_det hsib hsib'
      exact ⟨rfl, rfl⟩
    | app hno _ _ =>
      exact absurd ⟨_, _, _, _, (containerHit_agree hA he).mp hhit⟩ hno
    | pi _ _ | lam _ _ | letE _ _ _ | proj _ =>
      obtain ⟨_, _, h⟩ := containerHit_isApp hhit; cases h
    | leaf hl =>
      obtain ⟨_, _, h⟩ := containerHit_isApp hhit; subst h; exact hl.elim
  | app hno hf ha ihf iha =>
    intro e₂ τ₂ h₂
    cases h₂ with
    | existing hhit' _ _ _ =>
      exact absurd ⟨_, _, _, _, (containerHit_agree hA he).mpr hhit'⟩ hno
    | allocate hhit' _ _ _ _ =>
      exact absurd ⟨_, _, _, _, (containerHit_agree hA he).mpr hhit'⟩ hno
    | leaf hl => exact hl.elim
    | app _ hf' ha' =>
      obtain ⟨rfl, rfl⟩ := ihf hinv he.1 hf'
      obtain ⟨rfl, rfl⟩ := iha (replaceBodyAt_regAllocInv hself huniq hf hinv) he.2 ha'
      exact ⟨rfl, rfl⟩
  | pi hA' hB ihA ihB =>
    intro e₂ τ₂ h₂
    cases h₂ with
    | existing hhit' _ _ _ => obtain ⟨_, _, h⟩ := containerHit_isApp hhit'; cases h
    | allocate hhit' _ _ _ _ => obtain ⟨_, _, h⟩ := containerHit_isApp hhit'; cases h
    | leaf hl => exact hl.elim
    | pi hA₂ hB₂ =>
      obtain ⟨rfl, rfl⟩ := ihA hinv he.1 hA₂
      obtain ⟨rfl, rfl⟩ := ihB (replaceBodyAt_regAllocInv hself huniq hA' hinv) he.2 hB₂
      exact ⟨rfl, rfl⟩
  | lam hA' hB ihA ihB =>
    intro e₂ τ₂ h₂
    cases h₂ with
    | existing hhit' _ _ _ => obtain ⟨_, _, h⟩ := containerHit_isApp hhit'; cases h
    | allocate hhit' _ _ _ _ => obtain ⟨_, _, h⟩ := containerHit_isApp hhit'; cases h
    | leaf hl => exact hl.elim
    | lam hA₂ hB₂ =>
      obtain ⟨rfl, rfl⟩ := ihA hinv he.1 hA₂
      obtain ⟨rfl, rfl⟩ := ihB (replaceBodyAt_regAllocInv hself huniq hA' hinv) he.2 hB₂
      exact ⟨rfl, rfl⟩
  | letE hA' hv hB ihA ihv ihB =>
    intro e₂ τ₂ h₂
    cases h₂ with
    | existing hhit' _ _ _ => obtain ⟨_, _, h⟩ := containerHit_isApp hhit'; cases h
    | allocate hhit' _ _ _ _ => obtain ⟨_, _, h⟩ := containerHit_isApp hhit'; cases h
    | leaf hl => exact hl.elim
    | letE hA₂ hv₂ hB₂ =>
      have hinv₁ := replaceBodyAt_regAllocInv hself huniq hA' hinv
      obtain ⟨rfl, rfl⟩ := ihA hinv he.1 hA₂
      obtain ⟨rfl, rfl⟩ := ihv hinv₁ he.2.1 hv₂
      obtain ⟨rfl, rfl⟩ := ihB (replaceBodyAt_regAllocInv hself huniq hv hinv₁) he.2.2 hB₂
      exact ⟨rfl, rfl⟩
  | proj hx ihx =>
    intro e₂ τ₂ h₂
    cases h₂ with
    | existing hhit' _ _ _ => obtain ⟨_, _, h⟩ := containerHit_isApp hhit'; cases h
    | allocate hhit' _ _ _ _ => obtain ⟨_, _, h⟩ := containerHit_isApp hhit'; cases h
    | leaf hl => exact hl.elim
    | proj hx₂ =>
      obtain ⟨rfl, rfl⟩ := ihx hinv he hx₂
      exact ⟨rfl, rfl⟩
  | leaf hleaf =>
    intro e₂ τ₂ h₂
    cases h₂ with
    | existing hhit' _ _ _ =>
      obtain ⟨_, _, h⟩ := containerHit_isApp hhit'; subst h; exact hleaf.elim
    | allocate hhit' _ _ _ _ =>
      obtain ⟨_, _, h⟩ := containerHit_isApp hhit'; subst h; exact hleaf.elim
    | app _ _ _ => exact hleaf.elim
    | pi _ _ => exact hleaf.elim
    | lam _ _ => exact hleaf.elim
    | letE _ _ _ => exact hleaf.elim
    | proj _ => exact hleaf.elim
    | leaf _ => exact ⟨rfl, rfl⟩

/-- The trees a run queues have their heads in `Q`. -/
theorem replaceBodyAt_queue_heads
    (hcl : ∀ hd ci, Q hd → c₁ hd = some ci → ∀ cs ∈ ci.siblingCtors, ∀ ct ∈ cs, DExprHeadsIn Q ct)
    {cb : Nat} {e : DExpr Hd} {σ τ : RunState Hd Pl} {e' : DExpr Hd}
    (h : ReplaceBodyAt c₁ primary privAt litSupport np lsB cb e σ e' τ) (he : DExprHeadsIn Q e)
    (hσ : ∀ item ∈ σ.2, ∀ ct ∈ item, DExprHeadsIn Q ct) :
    ∀ item ∈ τ.2, ∀ ct ∈ item, DExprHeadsIn Q ct := by
  induction h with
  | existing => exact hσ
  | allocate hhit hmap _ hsib _ =>
    intro item hitem ct hct
    rcases List.mem_append.mp hitem with h1 | h1
    · exact hσ item h1 ct hct
    · obtain ⟨ent, hent, rfl⟩ := List.mem_map.mp h1
      obtain ⟨hq, hargs⟩ := containerHit_args_heads he hhit
      exact siblingsAt_heads hsib (hcl _ _ hq hhit.2.1) (absDs_heads hargs hmap) ent hent ct hct
  | app _ _ _ ihf iha => exact iha he.2 (ihf he.1 hσ)
  | pi _ _ ihA ihB | lam _ _ ihA ihB => exact ihB he.2 (ihA he.1 hσ)
  | letE _ _ _ ihA ihv ihB => exact ihB he.2.2 (ihv he.2.1 (ihA he.1 hσ))
  | proj _ ihx => exact ihx he hσ
  | leaf => exact hσ

theorem replaceCtorsAt_queue_heads
    (hcl : ∀ hd ci, Q hd → c₁ hd = some ci → ∀ cs ∈ ci.siblingCtors, ∀ ct ∈ cs, DExprHeadsIn Q ct)
    {cs : List (DExpr Hd)} {σ τ : RunState Hd Pl} {outs : List (DExpr Hd)}
    (h : ReplaceCtorsAt c₁ primary privAt litSupport np lsB cs σ outs τ)
    (hcs : ∀ ct ∈ cs, DExprHeadsIn Q ct)
    (hσ : ∀ item ∈ σ.2, ∀ ct ∈ item, DExprHeadsIn Q ct) :
    ∀ item ∈ τ.2, ∀ ct ∈ item, DExprHeadsIn Q ct := by
  induction h with
  | nil => exact hσ
  | cons hb _ ih =>
    exact ih (fun ct hct => hcs ct (List.mem_cons_of_mem _ hct))
      (replaceBodyAt_queue_heads hcl hb (hcs _ (by simp)) hσ)

theorem replaceCtorsAt_agree (hA : ∀ hd, Q hd → c₁ hd = c₂ hd)
    (hself : ∀ hd ci, c₁ hd = some ci → ci.siblingOccs[ci.sortIdx]? = some ci.occ)
    (huniq : ∀ hd₁ ci₁ hd₂ ci₂, c₁ hd₁ = some ci₁ → c₁ hd₂ = some ci₂ →
      ∀ (j : Nat), (∃ h2, ci₁.siblingOccs[j]? = some (ci₂.siblingOccs[j]'h2)) →
      ci₁.siblingOccs = ci₂.siblingOccs)
    {cs : List (DExpr Hd)} {σ τ₁ : RunState Hd Pl} {outs₁ : List (DExpr Hd)}
    (h₁ : ReplaceCtorsAt c₁ primary privAt litSupport np lsB cs σ outs₁ τ₁)
    (hinv : RegAllocInv c₁ σ.1) (hcs : ∀ ct ∈ cs, DExprHeadsIn Q ct) :
    ∀ {outs₂ : List (DExpr Hd)} {τ₂ : RunState Hd Pl},
      ReplaceCtorsAt c₂ primary privAt litSupport np lsB cs σ outs₂ τ₂ → outs₁ = outs₂ ∧ τ₁ = τ₂ := by
  induction h₁ with
  | nil => intro outs₂ τ₂ h₂; cases h₂; exact ⟨rfl, rfl⟩
  | cons hb _ ih =>
    intro outs₂ τ₂ h₂
    cases h₂ with
    | cons hb₂ hr₂ =>
      obtain ⟨rfl, rfl⟩ := replaceBodyAt_agree hA hself huniq hb hinv (hcs _ (by simp)) hb₂
      obtain ⟨rfl, rfl⟩ := ih (replaceBodyAt_regAllocInv hself huniq hb hinv)
        (fun ct hct => hcs ct (List.mem_cons_of_mem _ hct)) hr₂
      exact ⟨rfl, rfl⟩

/-- Two queue runs from one registry and queue, through catalogues that agree on the queued heads
and are closed on their containers' sibling constructors, have the same outputs and registry. -/
theorem replaceQueueAt_agree (hA : ∀ hd, Q hd → c₁ hd = c₂ hd)
    (hcl : ∀ hd ci, Q hd → c₁ hd = some ci → ∀ cs ∈ ci.siblingCtors, ∀ ct ∈ cs, DExprHeadsIn Q ct)
    (hself : ∀ hd ci, c₁ hd = some ci → ci.siblingOccs[ci.sortIdx]? = some ci.occ)
    (huniq : ∀ hd₁ ci₁ hd₂ ci₂, c₁ hd₁ = some ci₁ → c₁ hd₂ = some ci₂ →
      ∀ (j : Nat), (∃ h2, ci₁.siblingOccs[j]? = some (ci₂.siblingOccs[j]'h2)) →
      ci₁.siblingOccs = ci₂.siblingOccs)
    {reg : List (AuxEntryAt Hd Pl)} {q outss₁ : List (List (DExpr Hd))} {regF₁ : List (AuxEntryAt Hd Pl)}
    (h₁ : ReplaceQueueAt c₁ primary privAt litSupport np lsB reg q outss₁ regF₁)
    (hinv : RegAllocInv c₁ reg) (hq : ∀ item ∈ q, ∀ ct ∈ item, DExprHeadsIn Q ct) :
    ∀ {outss₂ : List (List (DExpr Hd))} {regF₂ : List (AuxEntryAt Hd Pl)},
      ReplaceQueueAt c₂ primary privAt litSupport np lsB reg q outss₂ regF₂ →
      outss₁ = outss₂ ∧ regF₁ = regF₂ := by
  induction h₁ with
  | done => intro outss₂ regF₂ h₂; cases h₂; exact ⟨rfl, rfl⟩
  | step hc _ ih =>
    intro outss₂ regF₂ h₂
    cases h₂ with
    | step hc₂ hr₂ =>
      have hitem := hq _ List.mem_cons_self
      have hrest : ∀ item ∈ _, ∀ ct ∈ item, DExprHeadsIn Q ct :=
        fun item hitem' => hq item (List.mem_cons_of_mem _ hitem')
      obtain ⟨rfl, hst⟩ := replaceCtorsAt_agree hA hself huniq hc hinv hitem hc₂
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hst
      obtain ⟨rfl, rfl⟩ := ih (replaceCtorsAt_regAllocInv hself huniq hc hinv)
        (replaceCtorsAt_queue_heads hcl hc hitem hrest) hr₂
      exact ⟨rfl, rfl⟩

end ReplaceAgree

/-! ### Two container catalogues over nested row lists agree on what both query -/

section CatalogueAgree

/-- The names a catalogue queries. -/
def catalogueQueried (containers : List (Name × ContainerAt SessionHead Name))
    (seeds : List (List (DExpr SessionHead))) : List Name :=
  (seeds.flatten ++ containers.flatMap fun (_, ci) => ci.siblingCtors.flatten).flatMap DExpr.constNames

theorem dexprHeadsIn_of_constNames {Q : Name → Prop} :
    ∀ (e : DExpr SessionHead), (∀ n ∈ DExpr.constNames e, Q n) →
      DExprHeadsIn (fun hd => match hd with | .name n => Q n | .priv _ => True) e
  | .const (.name n) _, h => h n (by simp [DExpr.constNames])
  | .const (.priv _) _, _ => trivial
  | .bound _, _ | .sort _, _ | .natLit _, _ | .strLit _, _ | .byteArrayLit _, _ => trivial
  | .app f a, h => ⟨dexprHeadsIn_of_constNames f fun n hn => h n (by simp [DExpr.constNames, hn]),
      dexprHeadsIn_of_constNames a fun n hn => h n (by simp [DExpr.constNames, hn])⟩
  | .lam t b, h => ⟨dexprHeadsIn_of_constNames t fun n hn => h n (by simp [DExpr.constNames, hn]),
      dexprHeadsIn_of_constNames b fun n hn => h n (by simp [DExpr.constNames, hn])⟩
  | .pi t b, h => ⟨dexprHeadsIn_of_constNames t fun n hn => h n (by simp [DExpr.constNames, hn]),
      dexprHeadsIn_of_constNames b fun n hn => h n (by simp [DExpr.constNames, hn])⟩
  | .letE t v b, h => ⟨dexprHeadsIn_of_constNames t fun n hn => h n (by simp [DExpr.constNames, hn]),
      dexprHeadsIn_of_constNames v fun n hn => h n (by simp [DExpr.constNames, hn]),
      dexprHeadsIn_of_constNames b fun n hn => h n (by simp [DExpr.constNames, hn])⟩
  | .proj _ _ s, h => dexprHeadsIn_of_constNames s fun n hn => h n (by simp [DExpr.constNames, hn])

theorem find?_fst_eq_some {containers : List (Name × ContainerAt SessionHead Name)}
    (hnd : (containers.map Prod.fst).Nodup) {n : Name} {ci : ContainerAt SessionHead Name}
    (hmem : (n, ci) ∈ containers) : (containers.find? (·.1 == n)).map Prod.snd = some ci := by
  induction containers with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with rfl | hmem
    · rw [List.find?_cons_of_pos (by simp)]; rfl
    · have hne : x.1 ≠ n := fun h => hnd.1 (h ▸ List.mem_map_of_mem hmem)
      rw [List.find?_cons_of_neg (by simpa using hne)]
      exact ih hnd.2 hmem

theorem find?_fst_none {containers : List (Name × ContainerAt SessionHead Name)} {n : Name}
    (h : n ∉ containers.map Prod.fst) : (containers.find? (·.1 == n)).map Prod.snd = none := by
  induction containers with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [List.find?_cons_of_neg (by simpa using Ne.symm h.1)]
    exact ih h.2

theorem find?_fst_mem {containers : List (Name × ContainerAt SessionHead Name)} {n : Name}
    {ci : ContainerAt SessionHead Name}
    (h : (containers.find? (·.1 == n)).map Prod.snd = some ci) : (n, ci) ∈ containers := by
  induction containers with
  | nil => cases h
  | cons x xs ih =>
    by_cases hx : x.1 = n
    · rw [List.find?_cons_of_pos (by simpa using hx)] at h
      simp only [Option.map_some, Option.some.injEq] at h
      obtain ⟨xn, xci⟩ := x
      simp only at hx h; subst hx h
      exact List.mem_cons_self
    · rw [List.find?_cons_of_neg (by simpa using hx)] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem row_eq_of_name {rows : List Row} (hnd : (rows.map (·.name)).Nodup) {r₁ r₂ : Row}
    (h₁ : r₁ ∈ rows) (h₂ : r₂ ∈ rows) (hnm : r₁.name = r₂.name) : r₁ = r₂ :=
  row_eq_of_name_eq_nodup hnd h₁ h₂ hnm

/-- Two catalogue entries at one name, over nested row lists with distinct names, are equal. -/
theorem catalogue_entry_eq {rows₁ rows₂ : List Row} (hsub : ∀ r ∈ rows₁, r ∈ rows₂)
    (hnd : (rows₂.map (·.name)).Nodup)
    (hallnd : ∀ r ∈ rows₂, ∀ np ni cs rec nst all res idx imp isK hasProj hasEta large,
      r.kind = .former np ni cs rec nst all res idx imp isK hasProj hasEta large → all.Nodup)
    {prim₁ prim₂ : List Name} {cont₁ cont₂ : List (Name × ContainerAt SessionHead Name)}
    {seeds₁ seeds₂ : List (List (DExpr SessionHead))}
    (h₁ : ContainerCatalogueT rows₁ prim₁ cont₁ seeds₁) (h₂ : ContainerCatalogueT rows₂ prim₂ cont₂ seeds₂)
    {n : Name} {ci₁ ci₂ : ContainerAt SessionHead Name}
    (hm₁ : (n, ci₁) ∈ cont₁) (hm₂ : (n, ci₂) ∈ cont₂) : ci₁ = ci₂ := by
  have hc₁ := h₁.2.2.1 _ hm₁
  have hc₂ := h₂.2.2.1 _ hm₂
  dsimp only at hc₁ hc₂
  obtain ⟨ho₁, hso₁, hsc₁, hlp₁, hsi₁, hself₁, ⟨r₁, hr₁, hn₁, hp₁, _, _, ni₁, cs₁, rc₁, nst₁, res₁, id₁, imp₁, isK₁, hp1, he1, lg1, hk₁⟩,
    hsib₁⟩ := hc₁
  obtain ⟨ho₂, hso₂, hsc₂, hlp₂, hsi₂, hself₂, ⟨r₂, hr₂, hn₂, hp₂, _, _, ni₂, cs₂, rc₂, nst₂, res₂, id₂, imp₂, isK₂, hp2, he2, lg2, hk₂⟩,
    hsib₂⟩ := hc₂
  have hrr : r₁ = r₂ := row_eq_of_name hnd (hsub _ hr₁) hr₂ (hn₁.trans hn₂.symm)
  subst hrr
  rw [hk₁] at hk₂
  simp only [Kind.former.injEq] at hk₂
  obtain ⟨hnp, -, -, -, -, hocc, -⟩ := hk₂
  have hlev : ci₁.levelParams = ci₂.levelParams := hp₁.symm.trans hp₂
  have hallNd := hallnd _ (hsub _ hr₁) _ _ _ _ _ _ _ _ _ _ _ _ _ hk₁
  have hsort : ci₁.sortIdx = ci₂.sortIdx := by
    have e₁ := List.getElem?_eq_some_iff.mp hself₁
    have e₂ := List.getElem?_eq_some_iff.mp hself₂
    obtain ⟨l₁, g₁⟩ := e₁
    obtain ⟨l₂, g₂⟩ := e₂
    have : ci₁.siblingOccs[ci₁.sortIdx] = ci₁.siblingOccs[ci₂.sortIdx]'(by rw [hocc]; exact l₂) := by
      rw [g₁]; simp only [hocc]; exact g₂.symm
    exact (List.Nodup.getElem_inj_iff hallNd).mp this
  have hns : ci₁.nsorts = ci₂.nsorts := by rw [← hso₁, ← hso₂, hocc]
  have hctors : ci₁.siblingCtors = ci₂.siblingCtors := by
    apply List.ext_getElem (by rw [hsc₁, hsc₂, hns])
    intro j hj₁ hj₂
    obtain ⟨hsb₁, hct₁, rs₁, hrs₁, hrsn₁, _, _, _, ni₁', cs₁', _, _, _, _, _, _, _, _, _, hrk₁, hcl₁, hcs₁⟩ :=
      hsib₁ ⟨j, by omega⟩
    obtain ⟨hsb₂, hct₂, rs₂, hrs₂, hrsn₂, _, _, _, ni₂', cs₂', _, _, _, _, _, _, _, _, _, hrk₂, hcl₂, hcs₂⟩ :=
      hsib₂ ⟨j, by omega⟩
    have hsibEq : rs₁ = rs₂ := row_eq_of_name hnd (hsub _ hrs₁) hrs₂ (by
      rw [hrsn₁, hrsn₂]; simp only [hocc])
    subst hsibEq
    rw [hrk₁] at hrk₂
    simp only [Kind.former.injEq] at hrk₂
    obtain ⟨-, -, hcsEq, -⟩ := hrk₂
    subst hcsEq
    apply List.ext_getElem (by rw [← hcl₁, ← hcl₂])
    intro k hk₁' hk₂'
    obtain ⟨rc₁', hrc₁, hrcn₁, _, _, _, nf₁, _, ht₁⟩ := hcs₁ ⟨k, by rw [hcl₁]; exact hk₁'⟩
    obtain ⟨rc₂', hrc₂, hrcn₂, _, _, _, nf₂, _, ht₂⟩ := hcs₂ ⟨k, by rw [hcl₂]; exact hk₂'⟩
    have hrc : rc₁' = rc₂' := row_eq_of_name hnd (hsub _ hrc₁) hrc₂ (hrcn₁.trans hrcn₂.symm)
    subst hrc
    rw [ht₁] at ht₂
    exact Option.some.inj ht₂
  have hnl : ci₁.nlevels = ci₂.nlevels := by rw [← hlp₁, ← hlp₂, hlev]
  have hoc : ci₁.occ = ci₂.occ := ho₁.trans ho₂.symm
  cases ci₁; cases ci₂
  rw [ContainerAt.mk.injEq]
  exact ⟨hoc, hsort, hns, hnl, hnp, hocc, hlev, hctors⟩

/-- Two catalogues over nested row lists with distinct names look up the same container at every
name both query. -/
theorem catalogue_find_agree {rows₁ rows₂ : List Row} (hsub : ∀ r ∈ rows₁, r ∈ rows₂)
    (hnd : (rows₂.map (·.name)).Nodup)
    (hallnd : ∀ r ∈ rows₂, ∀ np ni cs rec nst all res idx imp isK hasProj hasEta large,
      r.kind = .former np ni cs rec nst all res idx imp isK hasProj hasEta large → all.Nodup)
    {prim : List Name} {cont₁ cont₂ : List (Name × ContainerAt SessionHead Name)}
    {seeds₁ seeds₂ : List (List (DExpr SessionHead))}
    (h₁ : ContainerCatalogueT rows₁ prim cont₁ seeds₁) (h₂ : ContainerCatalogueT rows₂ prim cont₂ seeds₂)
    {n : Name} (hq₁ : n ∈ catalogueQueried cont₁ seeds₁) (hq₂ : n ∈ catalogueQueried cont₂ seeds₂) :
    (cont₁.find? (·.1 == n)).map Prod.snd = (cont₂.find? (·.1 == n)).map Prod.snd := by
  by_cases hk₁ : n ∈ cont₁.map Prod.fst <;> by_cases hk₂ : n ∈ cont₂.map Prod.fst
  · obtain ⟨⟨_, ci₁⟩, hm₁, rfl⟩ := List.mem_map.mp hk₁
    obtain ⟨⟨n₂, ci₂⟩, hm₂, hn₂⟩ := List.mem_map.mp hk₂
    simp only at hn₂; subst hn₂
    rw [find?_fst_eq_some h₁.1 hm₁, find?_fst_eq_some h₂.1 hm₂,
      catalogue_entry_eq hsub hnd hallnd h₁ h₂ hm₁ hm₂]
  · exfalso
    obtain ⟨⟨_, ci₁⟩, hm₁, rfl⟩ := List.mem_map.mp hk₁
    have hnp : _ ∉ prim := fun hp => h₁.2.1 _ hp hk₁
    obtain ⟨r, hr, hrn, hrk⟩ := h₂.2.2.2 _ hq₂ hnp hk₂
    have hc₁ := h₁.2.2.1 _ hm₁
    dsimp only at hc₁
    obtain ⟨_, _, _, _, _, _, ⟨r₁, hr₁, hn₁, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hk₁'⟩, _⟩ := hc₁
    have hrr := row_eq_of_name hnd (hsub _ hr₁) hr (hn₁.trans hrn.symm)
    subst hrr
    rw [hk₁'] at hrk; cases hrk
  · exfalso
    obtain ⟨⟨_, ci₂⟩, hm₂, rfl⟩ := List.mem_map.mp hk₂
    have hnp : _ ∉ prim := fun hp => h₂.2.1 _ hp hk₂
    obtain ⟨r, hr, hrn, hrk⟩ := h₁.2.2.2 _ hq₁ hnp hk₁
    have hc₂ := h₂.2.2.1 _ hm₂
    dsimp only at hc₂
    obtain ⟨_, _, _, _, _, _, ⟨r₂, hr₂, hn₂, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hk₂'⟩, _⟩ := hc₂
    have hrr := row_eq_of_name hnd (hsub _ hr) hr₂ (hrn.trans hn₂.symm)
    subst hrr
    rw [hk₂'] at hrk; cases hrk
  · rw [find?_fst_none hk₁, find?_fst_none hk₂]

end CatalogueAgree

/-! ### A run that allocates nothing changes nothing -/

section NoAlloc

variable {Hd Pl : Type} {c : Hd → Option (ContainerAt Hd Pl)} {primary : List Hd} {privAt : Nat → Hd}
  {litSupport : Leap.SessionTheory.LiteralKind → Hd → Prop} {np : Nat} {lsB : List RawUniv}

theorem replaceBodyAt_reg_nil {cb : Nat} {e out : DExpr Hd} {σ τ : RunState Hd Pl}
    (h : ReplaceBodyAt c primary privAt litSupport np lsB cb e σ out τ) (hτ : τ.1 = []) :
    σ.1 = [] :=
  List.eq_nil_of_length_eq_zero (by have := h.reg_le; rw [hτ, List.length_nil] at this; omega)

theorem replaceCtorsAt_reg_nil {cs outs : List (DExpr Hd)} {σ τ : RunState Hd Pl}
    (h : ReplaceCtorsAt c primary privAt litSupport np lsB cs σ outs τ) (hτ : τ.1 = []) :
    σ.1 = [] :=
  List.eq_nil_of_length_eq_zero (by have := h.reg_le; rw [hτ, List.length_nil] at this; omega)

theorem replaceBodyAt_noalloc {cb : Nat} {e out : DExpr Hd} {σ τ : RunState Hd Pl}
    (h : ReplaceBodyAt c primary privAt litSupport np lsB cb e σ out τ) (h0 : σ.1 = [])
    (hτ : τ.1 = []) : out = e ∧ τ = σ := by
  induction h with
  | existing _ _ a _ => exact absurd a.isLt (by simp [h0])
  | allocate _ _ _ _ hlt =>
    rename_i entries
    simp only [List.append_eq_nil_iff] at hτ
    rw [hτ.2] at hlt; exact absurd hlt (Nat.not_lt_zero _)
  | app _ hf ha ihf iha =>
    have hf0 := ihf h0 (replaceBodyAt_reg_nil ha hτ)
    obtain ⟨rfl, rfl⟩ := hf0
    obtain ⟨rfl, rfl⟩ := iha h0 hτ
    exact ⟨rfl, rfl⟩
  | pi hA hB ihA ihB | lam hA hB ihA ihB =>
    obtain ⟨rfl, rfl⟩ := ihA h0 (replaceBodyAt_reg_nil hB hτ)
    obtain ⟨rfl, rfl⟩ := ihB h0 hτ
    exact ⟨rfl, rfl⟩
  | letE hA hv hB ihA ihv ihB =>
    have hv0 := replaceBodyAt_reg_nil hB hτ
    have hA0 := replaceBodyAt_reg_nil hv hv0
    obtain ⟨rfl, rfl⟩ := ihA h0 hA0
    obtain ⟨rfl, rfl⟩ := ihv h0 hv0
    obtain ⟨rfl, rfl⟩ := ihB h0 hτ
    exact ⟨rfl, rfl⟩
  | proj _ ihx =>
    obtain ⟨rfl, rfl⟩ := ihx h0 hτ
    exact ⟨rfl, rfl⟩
  | leaf => exact ⟨rfl, rfl⟩

theorem replaceCtorsAt_noalloc {cs outs : List (DExpr Hd)} {σ τ : RunState Hd Pl}
    (h : ReplaceCtorsAt c primary privAt litSupport np lsB cs σ outs τ) (h0 : σ.1 = [])
    (hτ : τ.1 = []) : outs = cs ∧ τ = σ := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons hb hr ih =>
    have hm0 := replaceCtorsAt_reg_nil hr hτ
    obtain ⟨rfl, rfl⟩ := replaceBodyAt_noalloc hb h0 hm0
    obtain ⟨rfl, rfl⟩ := ih h0 hτ
    exact ⟨rfl, rfl⟩

theorem replaceQueueAt_noalloc {reg regF : List (AuxEntryAt Hd Pl)} {q outss : List (List (DExpr Hd))}
    (h : ReplaceQueueAt c primary privAt litSupport np lsB reg q outss regF) (h0 : reg = [])
    (hF : regF = []) : outss = q := by
  induction h with
  | done => rfl
  | @step item rest outs outss reg₀ reg₁ q₁ regF hc hrest ih =>
    have hm0 : reg₁ = [] := List.eq_nil_of_length_eq_zero (by
      have := hrest.reg_le; rw [hF, List.length_nil] at this; omega)
    obtain ⟨rfl, hst⟩ := replaceCtorsAt_noalloc hc h0 hm0
    obtain ⟨_, rfl⟩ := Prod.mk.inj hst
    rw [ih hm0 hF]

end NoAlloc

end Model
