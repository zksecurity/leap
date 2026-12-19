import Layered.Check.EnvBacking
import Layered.Check.EnvInvariant
import SessionTheory.Heads

/-! # The name tables of an environment -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Terms

namespace Layered.Check

deriving instance DecidableEq for env.NameKey

/-- The interned name of a structural key. -/
noncomputable def internGet (ev : env.Environment) (k : env.NameKey) : Result (Option U32) :=
  storage.Map.get env.NameKey.Insts.CoreHashHash env.NameKey.Insts.CoreCmpEq
    env.NameKey.Insts.Leap_kernelStorageStableHash env.NameKey.Insts.CoreHashHash env.NameKey.Insts.CoreCmpEq
    env.NameKey.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket env.NameKey)
    PairNameKeyU32.Insts.Leap_kernelStoragePageRecord ev.name_intern k

/-- The display text `Environment::intern_name_in` gives a non-root structural key
(`env::format_str_display`, `env::format_num_display`, `env.rs`); the scratch buffer they reuse does
not affect the text. -/
noncomputable def keyDisplay (ev : env.Environment) : env.NameKey → Result (Option (alloc.sync.Arc Str))
  | .Root => Result.ok none
  | .Str pre part => do
    let (d, _) ← env.format_str_display ev.names pre part ""
    Result.ok (some d)
  | .Num pre i1 => do
    let (d, _) ← env.format_num_display ev.names pre i1 ""
    Result.ok (some d)

/-- The name tables of an environment, as `Environment::new` and `Environment::intern_name`
(`env.rs:308-315, 450-493`) keep them: the name and key arenas are well formed and parallel with the
root at `0`; every name the name map answers for a text has that text; the interning table and the key
arena are inverse; and each non-root name's text is its key's display text. -/
def NameTablesOK (ev : env.Environment) : Prop :=
  ArenaWF ev.names ∧ ArenaWF ev.name_keys ∧ arenaLen ev.names = arenaLen ev.name_keys ∧
    arenaCell ev.name_keys 0 = some .Root ∧ arenaCell ev.names 0 = some (toStr "") ∧
    (∀ q n, nameGet ev q = Result.ok (some n) → arenaCell ev.names n.val = some q) ∧
    (∀ k n, internGet ev k = Result.ok (some n) → arenaCell ev.name_keys n.val = some k) ∧
    (∀ (i : Nat) k, arenaCell ev.name_keys i = some k → ∃ n : U32, n.val = i ∧ internGet ev k = Result.ok (some n)) ∧
    (∀ (i : Nat) k, 0 < i → arenaCell ev.name_keys i = some k →
      ∃ d, keyDisplay ev k = Result.ok (some d) ∧ arenaCell ev.names i = some d)

/-- The name tables a flush keeps once the ingest tables are released: `NameTablesOK` without the interning
table, which a flush never reads. -/
def FlushNameTablesOK (ev : env.Environment) : Prop :=
  ArenaWF ev.names ∧ ArenaWF ev.name_keys ∧ arenaLen ev.names = arenaLen ev.name_keys ∧
    arenaCell ev.name_keys 0 = some .Root ∧ arenaCell ev.names 0 = some (toStr "") ∧
    (∀ q n, nameGet ev q = Result.ok (some n) → arenaCell ev.names n.val = some q) ∧
    (∀ (i : Nat) k, 0 < i → arenaCell ev.name_keys i = some k →
      ∃ d, keyDisplay ev k = Result.ok (some d) ∧ arenaCell ev.names i = some d)

theorem NameTablesOK.flush {ev : env.Environment} (h : NameTablesOK ev) : FlushNameTablesOK ev :=
  let ⟨h1, h2, h3, h4, h5, h6, _, _, h9⟩ := h
  ⟨h1, h2, h3, h4, h5, h6, h9⟩

/-- The name tables of an environment whose flush tables hold, with the interning table and the name keys of an
environment whose name tables hold. -/
theorem NameTablesOK.of_flush {ev ev' : env.Environment} (h' : FlushNameTablesOK ev') (h : NameTablesOK ev)
    (hi : ev'.name_intern = ev.name_intern) (hk : ∀ k, arenaCell ev'.name_keys k = arenaCell ev.name_keys k) :
    NameTablesOK ev' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h9⟩ := h'
  obtain ⟨-, -, -, -, -, -, h7, h8, -⟩ := h
  have hig : ∀ k, internGet ev' k = internGet ev k := fun k => by unfold internGet; rw [hi]
  exact ⟨h1, h2, h3, h4, h5, h6, fun k n hq => by rw [hk]; exact h7 k n (hig k ▸ hq),
    fun i k hc => by rw [hk] at hc; obtain ⟨n, hn, hq⟩ := h8 i k hc; exact ⟨n, hn, (hig k).trans hq⟩, h9⟩

theorem keyDisplay_congr {ev ev' : env.Environment} (hn : ev'.names = ev.names) (k : env.NameKey) :
    keyDisplay ev' k = keyDisplay ev k := by
  cases k <;> simp only [keyDisplay, hn]

/-- Name tables are read off the names, the name map, the name keys and the interning table. -/
theorem NameTablesOK.congr_get {ev ev' : env.Environment} (h : NameTablesOK ev) (hn : ev'.names = ev.names)
    (hm : ev'.name_map = ev.name_map) (hk : ev'.name_keys = ev.name_keys)
    (hig : ∀ k, internGet ev' k = internGet ev k) : NameTablesOK ev' := by
  have hg : ∀ q, nameGet ev' q = nameGet ev q := fun q => by unfold nameGet; rw [hm]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨by rw [hn]; exact h1, by rw [hk]; exact h2, by rw [hn, hk]; exact h3, by rw [hk]; exact h4,
    by rw [hn]; exact h5, fun q n hq => ?_, fun k n hq => ?_, fun i k hc => ?_, fun i k hi0 hc => ?_⟩
  · rw [hn]; exact h6 q n (hg q ▸ hq)
  · rw [hk]; exact h7 k n (hig k ▸ hq)
  · rw [hk] at hc; obtain ⟨n, hnv, hq⟩ := h8 i k hc; exact ⟨n, hnv, by rw [hig]; exact hq⟩
  · rw [hk] at hc; obtain ⟨d, hd, hcd⟩ := h9 i k hi0 hc
    exact ⟨d, by rw [keyDisplay_congr hn]; exact hd, by rw [hn]; exact hcd⟩

theorem NameTablesOK.congr {ev ev' : env.Environment} (h : NameTablesOK ev) (hn : ev'.names = ev.names)
    (hm : ev'.name_map = ev.name_map) (hk : ev'.name_keys = ev.name_keys)
    (hi : ev'.name_intern = ev.name_intern) : NameTablesOK ev' :=
  h.congr_get hn hm hk fun k => by unfold internGet; rw [hi]

structure NameKeysOK (ev : env.Environment) : Prop where
  tables : NameTablesOK ev
  strParent : ∀ i p s, arenaCell ev.name_keys i = some (.Str p s) → p.val < i
  numParent : ∀ i p k, arenaCell ev.name_keys i = some (.Num p k) → p.val < i
  utf8 : ∀ i p s, arenaCell ev.name_keys i = some (.Str p s) → ∃ str, strToUTF8? s = some str
  /-- The text of a slot whose key is a fixed spelling is mapped to that slot. -/
  spelling : ∀ sp ∈ fixedSpellings, ∀ (n : U32) q, NameKeyDenotes (arenaCell ev.name_keys) n sp →
    arenaCell ev.names n.val = some q → nameGet ev q = Result.ok (some n)

end Layered.Check
