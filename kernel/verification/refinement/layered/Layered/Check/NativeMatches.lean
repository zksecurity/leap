import Layered.Check.EngineWorld
import Layered.Check.NativeFrame

/-!
# Transporting native verifier receipts

A receipt moves along term and environment extensions, or back to a well-formed term store containing the declarations of the current environment.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms

namespace Layered.Check

theorem bind_of_ok {α β : Type} {x : Result α} {v : α} {f : α → Result β} (hx : x = Result.ok v) :
    (x >>= f) = f v := by
  rw [hx]
  exact bind_ok v f

/-- Generalization of `NativeMatch.mono` allowing the synthetic context to change while preserving
all spelling resolutions. -/
theorem NativeMatch.mono_ctx {ts tt : term.Terms} {evs evt : env.Environment}
    {ctxs ctxt : synthetic.Context} {n : U32}
    (hxN : TermArenasExtend ts.scope tt.scope) (hxL : ArenaExtends ts.u.levels tt.u.levels)
    (hK : IndexExtends evs.name_keys evt.name_keys) (hM : IndexExtends evs.names evt.names)
    (hres : ∀ text m, synthetic.resolve evs ctxs text = Result.ok (some m) → synthetic.resolve evt ctxt text = Result.ok (some m))
    (hdecl : ∀ n d, lookupDeclInMap evs.decls n = Result.ok (some d) → lookupDeclInMap evt.decls n = Result.ok (some d))
    (h : NativeMatch ts evs ctxs n) : NativeMatch tt evt ctxt n := by
  exact .grow hxN hxL hK hM (fun text _ => hres text)
    (fun m d hd => ⟨d, hdecl m d hd, RowKept.refl d⟩) h

/-- Transport a verifier receipt while keeping the synthetic context fixed. -/
theorem NativeMatch.mono {ts tt : term.Terms} {evs evt : env.Environment} {ctx : synthetic.Context} {n : U32}
    (hxN : TermArenasExtend ts.scope tt.scope) (hxL : ArenaExtends ts.u.levels tt.u.levels)
    (hK : IndexExtends evs.name_keys evt.name_keys) (hM : IndexExtends evs.names evt.names)
    (hres : ∀ text m, synthetic.resolve evs ctx text = Result.ok (some m) → synthetic.resolve evt ctx text = Result.ok (some m))
    (hdecl : ∀ n d, lookupDeclInMap evs.decls n = Result.ok (some d) → lookupDeclInMap evt.decls n = Result.ok (some d))
    (h : NativeMatch ts evs ctx n) : NativeMatch tt evt ctx n :=
  NativeMatch.mono_ctx hxN hxL hK hM hres hdecl h

theorem rawDenotes_children {N : Nat → Option expr_ast.Node} {e : U32} {raw : RawTerm}
    (hd : RawTermDenotes N e raw) : ∃ x, N e.val = some x ∧ ∀ c ∈ nodeChildren x, ∃ raw', RawTermDenotes N c raw' := by
  cases hd with
  | bound h | free h | sort h | const h | natLit h | strLit h | byteArrayLit h => exact ⟨_, h, by simp [nodeChildren]⟩
  | app h h1 h2 | lam h h1 h2 | pi h h1 h2 =>
    refine ⟨_, h, ?_⟩
    simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false]
    rintro c (rfl | rfl)
    exacts [⟨_, h1⟩, ⟨_, h2⟩]
  | letE h h1 h2 h3 =>
    refine ⟨_, h, ?_⟩
    simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false]
    rintro c (rfl | rfl | rfl)
    exacts [⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩]
  | proj h h1 =>
    refine ⟨_, h, ?_⟩
    simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false]
    rintro c rfl
    exact ⟨_, h1⟩

/-- Restrict a receipt to a smaller term store containing the environment's declarations. -/
theorem NativeMatch.of_extends {ts tt : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} {n : U32} (hok : StoreOK tt.u.levels tt.scope) (hlw : LevelArenaWF tt.u.levels)
    (hE : EnvOK tt ev ctx rows)
    (hxN : TermArenasExtend tt.scope ts.scope) (hxL : ArenaExtends tt.u.levels ts.u.levels)
    (h : NativeMatch ts ev ctx n) : NativeMatch tt ev ctx n := by
  exact .shrink hok hlw hE hxN hxL h

/-- A verifier receipt transfers in both directions along arena growth when the
smaller store supports the environment's declarations. -/
def NativeAuthorizedFrame : Prop :=
  ∀ (t t' : term.Terms) (ev : env.Environment) (ctx : synthetic.Context) (rows : U32 → Option env.Decl)
    (n : U32), StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → EnvOK t ev ctx rows →
    TermArenasExtend t.scope t'.scope → ArenaExtends t.u.levels t'.u.levels →
    (NativeMatch t' ev ctx n ↔ NativeMatch t ev ctx n)

theorem nativeAuthorizedFrame : NativeAuthorizedFrame := fun _ _ _ _ _ _ hok hlw hE hxN hxL =>
  ⟨NativeMatch.of_extends hok hlw hE hxN hxL,
    NativeMatch.mono hxN hxL (IndexExtends.refl _) (IndexExtends.refl _) (fun _ _ h => h) (fun _ _ h => h)⟩


end Layered.Check
