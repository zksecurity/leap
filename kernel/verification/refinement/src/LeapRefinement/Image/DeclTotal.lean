module

public import LeapRefinement.Image.Catalogue

/-!
# Decoded declaration rows are kernel declarations

Every field of a declaration row that `decodeDecl` reads comes from a `u32` word, so on a 64-bit
target `declK` converts every decoded row (`declK_total`).
-/

@[expose] public section

namespace Leap.Image

open Aeneas Aeneas.Std SessionTheory

/-- Every value an optional reading returns satisfies `P`. -/
structure OSpec {α : Type} (o : Option α) (P : α → Prop) : Prop where
  holds : ∀ y, o = some y → P y

namespace OSpec

theorem bind {α β : Type} {o : Option α} {Q : α → Prop} {f : α → Option β} {P : β → Prop}
    (h : OSpec o Q) (hf : ∀ x, Q x → OSpec (f x) P) : OSpec (do let x ← o; f x) P := by
  refine ⟨fun y hy => ?_⟩
  obtain ⟨x, hx, hy⟩ := Option.bind_eq_some_iff.mp hy
  exact (hf x (h.holds x hx)).holds y hy

theorem pure {α : Type} {x : α} {P : α → Prop} (h : P x) : OSpec (some x) P :=
  ⟨fun y hy => by cases hy; exact h⟩

theorem none {α : Type} {P : α → Prop} : OSpec (none : Option α) P :=
  ⟨fun y hy => by cases hy⟩

end OSpec

/-- A list of `u32` words. -/
def B32 (l : List Nat) : Prop := ∀ x ∈ l, x < 2 ^ 32

theorem leNat4_lt {b : ByteArray} {off x : Nat} (h : leNat b off 4 = some x) : x < 2 ^ 32 := by
  unfold leNat at h
  split at h
  · cases h
    rw [show List.range 4 = [0, 1, 2, 3] from rfl]
    simp only [List.foldr_cons, List.foldr_nil]
    have h0 := (b.get! (off + 0)).toNat_lt
    have h1 := (b.get! (off + 1)).toNat_lt
    have h2 := (b.get! (off + 2)).toNat_lt
    have h3 := (b.get! (off + 3)).toNat_lt
    omega
  · cases h

theorem u32At_lt {b : ByteArray} {d : Directory} {id j x : Nat} (h : u32At b d id j = some x) :
    x < 2 ^ 32 := by
  unfold u32At wordAt at h
  split at h
  · exact leNat4_lt h
  · cases h

theorem mapM_mem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → ∀ y ∈ r, ∃ x ∈ l, f x = some y
  | [], r, h, y, hy => by simp at h; subst h; cases hy
  | a :: l, r, h, y, hy => by
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨bs, hbs, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨a, by simp, hb⟩
    · obtain ⟨x, hx, hfx⟩ := mapM_mem hbs y hy
      exact ⟨x, by simp [hx], hfx⟩

theorem mapM_length {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → r.length = l.length
  | [], r, h => by simp at h; subst h; rfl
  | a :: l, r, h => by
    rw [List.mapM_cons] at h
    obtain ⟨b, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨bs, hbs, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    simp [mapM_length hbs]

theorem u32Slice_spec (b : ByteArray) (d : Directory) (id s n : Nat) :
    OSpec (u32Slice b d id s n) (fun l => B32 l ∧ l.length = n) := by
  refine ⟨fun l h => ?_⟩
  unfold u32Slice at h
  split at h
  · refine ⟨fun y hy => ?_, by simpa using mapM_length h⟩
    obtain ⟨x, -, hx⟩ := mapM_mem h y hy
    exact u32At_lt hx
  · cases h

theorem idx_spec {l : List Nat} (hl : B32 l) (k : Nat) : OSpec (idx l k) (· < 2 ^ 32) :=
  ⟨fun x h => hl x (List.mem_of_getElem? h)⟩

theorem u32_some {x : Nat} (h : x < 2 ^ 32) : ∃ v, u32? x = some v := by
  unfold u32?; rw [dite_eq_left h]; exact ⟨_, rfl⟩

theorem usize_some (w64 : System.Platform.numBits = 64) {x : Nat} (h : x < 2 ^ 32) :
    ∃ v, usize? x = some v := by
  unfold usize?
  rw [dite_eq_left (by simp only [UScalarTy.numBits, w64]; omega)]
  exact ⟨_, rfl⟩

theorem usize_max_ge (w64 : System.Platform.numBits = 64) : 2 ^ 32 ≤ Usize.max := by
  have : UScalar.size .Usize = Usize.max + 1 := by
    simp only [UScalar.size_UScalarTyUsize, Usize.size, Usize.max]
    have hpos : 0 < 2 ^ Usize.numBits := by positivity
    omega
  have hs : UScalar.size .Usize = 2 ^ 64 := by rw [UScalar.size_def]; simp [UScalarTy.numBits, w64]
  omega

theorem vec_some (w64 : System.Platform.numBits = 64) {α : Type} {l : List α}
    (h : l.length < 2 ^ 32) : ∃ v, vec? l = some v := by
  unfold vec?
  rw [dite_eq_left (by have := usize_max_ge w64; omega)]
  exact ⟨_, rfl⟩

theorem mapM_some_of {α β : Type} {f : α → Option β} :
    ∀ {l : List α}, (∀ x ∈ l, ∃ y, f x = some y) → ∃ r, l.mapM f = some r ∧ r.length = l.length
  | [], _ => ⟨[], rfl, rfl⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a (by simp)
    obtain ⟨r, hr, hrl⟩ := mapM_some_of (l := l) (fun x hx => h x (by simp [hx]))
    exact ⟨b :: r, by rw [List.mapM_cons, hb]; simp [hr], by simp [hrl]⟩

theorem u32Vec_some (w64 : System.Platform.numBits = 64) {l : List Nat} (hl : B32 l)
    (hlen : l.length < 2 ^ 32) : ∃ v, u32Vec? l = some v := by
  obtain ⟨r, hr, hrl⟩ := mapM_some_of (f := u32?) (l := l) (fun x hx => u32_some (hl x hx))
  obtain ⟨v, hv⟩ := vec_some w64 (l := r) (by omega)
  exact ⟨v, by unfold u32Vec?; rw [hr]; exact hv⟩

theorem OSpec.triv {α : Type} (o : Option α) : OSpec o (fun _ => True) := ⟨fun _ _ => trivial⟩

theorem poolWords_spec (b : ByteArray) (d : Directory) (o n : Nat) :
    OSpec (poolWords b d o n) (fun l => B32 l ∧ l.length = n) := u32Slice_spec b d WORDS o n

theorem foldl_hash_lt : ∀ (l : List Nat) (f : Nat), f < 2 ^ 128 →
    l.foldl (fun f w => (f * 2 ^ 32 + w) % 2 ^ 128) f < 2 ^ 128
  | [], f, h => h
  | w :: l, f, _ => foldl_hash_lt l _ (Nat.mod_lt _ (by decide))

/-- A decoded kind payload is a kernel kind. -/
theorem kind_total (w64 : System.Platform.numBits = 64) (b : ByteArray) (d : Directory) (tag : Nat)
    {p : List Nat} (hp : B32 p) :
    OSpec (decodeKind b d tag p) (fun kv => ∃ k, kindK kv = some k) := by
  unfold decodeKind
  split
  · exact OSpec.pure ⟨_, rfl⟩
  · apply OSpec.bind (idx_spec hp 1); intro h1 _
    split
    · apply OSpec.bind (idx_spec hp 0); intro v hv
      obtain ⟨u, hu⟩ := u32_some hv
      exact OSpec.pure ⟨_, by simp [kindK, hintsK, hu]; rfl⟩
    · apply OSpec.bind (idx_spec hp 0); intro v hv
      obtain ⟨u, hu⟩ := u32_some hv
      exact OSpec.pure ⟨_, by simp [kindK, hintsK, hu]; rfl⟩
    · apply OSpec.bind (idx_spec hp 2); intro r hr
      apply OSpec.bind (idx_spec hp 0); intro v hv
      obtain ⟨u, hu⟩ := u32_some hv
      obtain ⟨u', hu'⟩ := u32_some hr
      exact OSpec.pure ⟨_, by simp [kindK, hintsK, hu, hu']; rfl⟩
    · exact OSpec.none
  · exact OSpec.pure ⟨_, rfl⟩
  · apply OSpec.bind (idx_spec hp 0); intro a0 h0
    apply OSpec.bind (idx_spec hp 1); intro a1 h1
    apply OSpec.bind (idx_spec hp 2); intro a2 _
    split
    · exact OSpec.none
    apply OSpec.bind (idx_spec hp 3); intro a3 _
    apply OSpec.bind (idx_spec hp 4); intro a4 h4
    apply OSpec.bind (poolWords_spec b d a3 a4); intro c ⟨hc, hcl⟩
    apply OSpec.bind (idx_spec hp 5); intro a5 _
    apply OSpec.bind (idx_spec hp 6); intro a6 h6
    apply OSpec.bind (poolWords_spec b d a5 a6); intro al ⟨hal, hall⟩
    apply OSpec.bind (idx_spec hp 7); intro a7 h7
    apply OSpec.bind (idx_spec hp 8); intro a8 h8
    apply OSpec.bind (idx_spec hp 9); intro a9 h9
    apply OSpec.bind (idx_spec hp 10); intro a10 _
    split
    · exact OSpec.none
    apply OSpec.bind (idx_spec hp 11); intro a11 _
    split
    · exact OSpec.none
    apply OSpec.bind (idx_spec hp 12); intro a12 _
    split
    · exact OSpec.none
    apply OSpec.bind (idx_spec hp 13); intro a13 _
    split
    · exact OSpec.none
    apply OSpec.bind (idx_spec hp 14); intro a14 _
    split
    · exact OSpec.none
    obtain ⟨u0, hu0⟩ := usize_some w64 h0
    obtain ⟨u1, hu1⟩ := usize_some w64 h1
    obtain ⟨u7, hu7⟩ := usize_some w64 h7
    obtain ⟨v1, hv1⟩ := u32Vec_some w64 hc (by omega)
    obtain ⟨v2, hv2⟩ := u32Vec_some w64 hal (by omega)
    obtain ⟨u8, hu8⟩ := u32_some h8
    obtain ⟨u9, hu9⟩ := u32_some h9
    exact OSpec.pure ⟨_, by simp [kindK, hu0, hu1, hu7, hv1, hv2, hu8, hu9]; rfl⟩
  · apply OSpec.bind (idx_spec hp 0); intro a0 h0
    apply OSpec.bind (idx_spec hp 1); intro a1 h1
    apply OSpec.bind (idx_spec hp 2); intro a2 h2
    obtain ⟨u0, hu0⟩ := u32_some h0
    obtain ⟨u1, hu1⟩ := usize_some w64 h1
    obtain ⟨u2, hu2⟩ := usize_some w64 h2
    exact OSpec.pure ⟨_, by simp [kindK, hu0, hu1, hu2]; rfl⟩
  · apply OSpec.bind (idx_spec hp 7); intro n hn
    apply OSpec.bind (idx_spec hp 6); intro off _
    split
    · exact OSpec.none
    apply OSpec.bind (poolWords_spec b d off (n * 3)); intro ws ⟨hws, hwsl⟩
    apply OSpec.bind (Q := fun rs => rs.length = n ∧ ∀ r ∈ rs, r.ctor < 2 ^ 32 ∧ r.nfields < 2 ^ 32 ∧
      r.rhs < 2 ^ 32)
    · refine ⟨fun rs hrs => ?_⟩
      refine ⟨by simpa using mapM_length hrs, fun r hr => ?_⟩
      obtain ⟨k, -, hk⟩ := mapM_mem hrs r hr
      refine (?_ : OSpec _ (fun r : RuleView Nat => r.ctor < 2 ^ 32 ∧ r.nfields < 2 ^ 32 ∧
        r.rhs < 2 ^ 32)).holds r hk
      apply OSpec.bind (idx_spec hws _); intro x hx
      apply OSpec.bind (idx_spec hws _); intro y hy
      apply OSpec.bind (idx_spec hws _); intro z hz
      exact OSpec.pure ⟨hx, hy, hz⟩
    intro rules ⟨hrl, hrb⟩
    apply OSpec.bind (idx_spec hp 0); intro a0 h0
    apply OSpec.bind (idx_spec hp 1); intro a1 h1
    apply OSpec.bind (idx_spec hp 2); intro a2 h2
    apply OSpec.bind (idx_spec hp 3); intro a3 h3
    apply OSpec.bind (idx_spec hp 4); intro a4 _
    apply OSpec.bind (idx_spec hp 5); intro a5 h5
    obtain ⟨u0, hu0⟩ := usize_some w64 h0
    obtain ⟨u1, hu1⟩ := usize_some w64 h1
    obtain ⟨u2, hu2⟩ := usize_some w64 h2
    obtain ⟨u3, hu3⟩ := usize_some w64 h3
    obtain ⟨u5, hu5⟩ := u32_some h5
    obtain ⟨rs, hrs, hrsl⟩ := mapM_some_of (l := rules) (f := fun r => do
      let c ← u32? r.ctor
      let nf ← usize? r.nfields
      let rhs ← u32? r.rhs
      pure ({ ctor := c, nfields := nf, rhs := rhs } : Kernel.env.Rule)) (fun r hr => by
        obtain ⟨h1, h2, h3⟩ := hrb r hr
        obtain ⟨c, hc⟩ := u32_some h1
        obtain ⟨nf, hnf⟩ := usize_some w64 h2
        obtain ⟨rh, hrh⟩ := u32_some h3
        exact ⟨_, by simp [hc, hnf, hrh]; rfl⟩)
    obtain ⟨v, hv⟩ := vec_some w64 (l := rs) (by omega)
    exact OSpec.pure ⟨_, by simp only [kindK]; rw [hrs]; simp [hu0, hu1, hu2, hu3, hu5, hv]; rfl⟩
  · apply OSpec.bind (OSpec.triv _); intro _ _
    apply OSpec.bind (OSpec.triv _); intro _ _
    apply OSpec.bind (OSpec.triv _); intro _ _
    apply OSpec.bind (OSpec.triv _); intro _ _
    apply OSpec.bind (OSpec.triv _); intro _ _
    exact OSpec.pure ⟨_, rfl⟩
  · exact OSpec.none

/-- A decoded identity suffix is a kernel identity. -/
theorem identity_total (w64 : System.Platform.numBits = 64) (b : ByteArray) (d : Directory)
    {q : List Nat} (hq : B32 q) :
    OSpec (decodeIdentity b d q) (fun io => ∀ i, io = some i → ∃ x, identityK i = some x) := by
  unfold decodeIdentity
  apply OSpec.bind (idx_spec hq 0); intro t _
  split
  · exact OSpec.pure (fun _ h => by cases h)
  · apply OSpec.bind (idx_spec hq 1); intro v hv
    obtain ⟨u, hu⟩ := u32_some hv
    exact OSpec.pure (fun _ h => by cases h; exact ⟨_, by simp [identityK, hu]; rfl⟩)
  · apply OSpec.bind (idx_spec hq 1); intro v hv
    obtain ⟨u, hu⟩ := u32_some hv
    exact OSpec.pure (fun _ h => by cases h; exact ⟨_, by simp [identityK, hu]; rfl⟩)
  · apply OSpec.bind (OSpec.triv _); intro ws _
    have hf := foldl_hash_lt ws 0 (by decide)
    exact OSpec.pure (fun _ h => by
      cases h
      simp only [identityK, u128?]
      rw [dite_eq_left hf]
      exact ⟨_, rfl⟩)
  · apply OSpec.bind (idx_spec hq 1); intro a1 h1
    apply OSpec.bind (idx_spec hq 2); intro a2 h2
    apply OSpec.bind (idx_spec hq 3); intro a3 h3
    apply OSpec.bind (idx_spec hq 4); intro a4 _
    split
    · exact OSpec.none
    apply OSpec.bind (idx_spec hq 5); intro a5 _
    apply OSpec.bind (idx_spec hq 6); intro a6 h6
    apply OSpec.bind (poolWords_spec b d a5 a6); intro c ⟨hc, hcl⟩
    apply OSpec.bind (idx_spec hq 7); intro a7 _
    apply OSpec.bind (idx_spec hq 8); intro a8 h8
    apply OSpec.bind (poolWords_spec b d a7 a8); intro al ⟨hal, hall⟩
    apply OSpec.bind (idx_spec hq 9); intro a9 _
    split
    · exact OSpec.none
    apply OSpec.bind (idx_spec hq 10); intro a10 _
    split
    · exact OSpec.none
    apply OSpec.bind (idx_spec hq 11); intro a11 _
    split
    · exact OSpec.none
    apply OSpec.bind (idx_spec hq 12); intro a12 _
    split
    · exact OSpec.none
    apply OSpec.bind (idx_spec hq 13); intro a13 _
    split
    · exact OSpec.none
    apply OSpec.bind (idx_spec hq 14); intro a14 _
    split
    · exact OSpec.none
    obtain ⟨u1, hu1⟩ := usize_some w64 h1
    obtain ⟨u2, hu2⟩ := usize_some w64 h2
    obtain ⟨u3, hu3⟩ := usize_some w64 h3
    obtain ⟨v1, hv1⟩ := u32Vec_some w64 hc (by omega)
    obtain ⟨v2, hv2⟩ := u32Vec_some w64 hal (by omega)
    exact OSpec.pure (fun _ h => by
      cases h; exact ⟨_, by simp [identityK, hu1, hu2, hu3, hv1, hv2]; rfl⟩)
  · apply OSpec.bind (idx_spec hq 1); intro a1 h1
    apply OSpec.bind (idx_spec hq 2); intro a2 h2
    apply OSpec.bind (idx_spec hq 3); intro a3 h3
    apply OSpec.bind (idx_spec hq 4); intro a4 _
    obtain ⟨u1, hu1⟩ := u32_some h1
    obtain ⟨u2, hu2⟩ := usize_some w64 h2
    obtain ⟨u3, hu3⟩ := usize_some w64 h3
    exact OSpec.pure (fun _ h => by cases h; exact ⟨_, by simp [identityK, hu1, hu2, hu3]; rfl⟩)
  · exact OSpec.none

/-- Every row `decodeDecl` reads is a kernel declaration. -/
theorem declK_total (w64 : System.Platform.numBits = 64) (b : ByteArray) (d : Directory) (i : Nat) :
    OSpec (decodeDecl b d i) (fun kr => ∃ dk, declK kr.2 = some dk) := by
  unfold decodeDecl
  apply OSpec.bind (u32Slice_spec b d DECLS (i * 8) 8); intro r ⟨hr, _⟩
  apply OSpec.bind (idx_spec hr 6); intro a6 _
  apply OSpec.bind (idx_spec hr 7); intro a7 _
  apply OSpec.bind (poolWords_spec b d a6 a7); intro p ⟨hp, _⟩
  apply OSpec.bind (idx_spec hr 4); intro tag _
  apply OSpec.bind (kind_total w64 b d tag hp); intro kv ⟨k, hk⟩
  dsimp only
  split
  · exact OSpec.none
  apply OSpec.bind (identity_total w64 b d (q := p.drop (identityPrefix tag))
    (fun x hx => hp x (List.mem_of_mem_drop hx))); intro iv hiv
  apply OSpec.bind (idx_spec hr 5); intro flags _
  split
  · exact OSpec.none
  apply OSpec.bind (idx_spec hr 0); intro nm hnm
  apply OSpec.bind (idx_spec hr 1); intro a1 _
  apply OSpec.bind (idx_spec hr 2); intro a2 h2
  apply OSpec.bind (poolWords_spec b d a1 a2); intro ps ⟨hps, hpsl⟩
  apply OSpec.bind (idx_spec hr 3); intro ty hty
  obtain ⟨un, hun⟩ := u32_some hnm
  obtain ⟨vp, hvp⟩ := u32Vec_some w64 hps (by omega)
  obtain ⟨ut, hut⟩ := u32_some hty
  apply OSpec.pure
  rcases iv with _ | iv
  · exact ⟨_, by simp [declK, hun, hvp, hut, hk]; rfl⟩
  · obtain ⟨x, hx⟩ := hiv iv rfl
    exact ⟨_, by simp [declK, hun, hvp, hut, hk, hx]; rfl⟩

end Leap.Image
