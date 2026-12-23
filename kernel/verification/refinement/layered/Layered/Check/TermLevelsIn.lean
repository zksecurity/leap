import Layered.Nbe.Judgments

/-! # Universe-parameter scope of a term DAG -/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Leap.EndStatement

namespace Layered.Check

/-- Every `Sort` level and every constant's universe argument reachable in the term `e` uses only the
parameters `ps`. -/
inductive TermLevelsIn (W : Nbe.World) (ps : List U32) : U32 → Prop where
  | bound {e i} : W.node e = some (.Bound i) → TermLevelsIn W ps e
  | free {e i} : W.node e = some (.Free i) → TermLevelsIn W ps e
  | natLit {e k} : W.node e = some (.Nat k) → TermLevelsIn W ps e
  | strLit {e s} : W.node e = some (.Str s) → TermLevelsIn W ps e
  | byteArrayLit {e bs} : W.node e = some (.ByteArray bs) → TermLevelsIn W ps e
  | sort {e l} : W.node e = some (.«Sort» l) → W.LevelUsesOnly l ps → TermLevelsIn W ps e
  | const {e c us} : W.node e = some (.Const c us) →
      (∀ j ∈ UniverseArgs.toList us, W.LevelUsesOnly j ps) → TermLevelsIn W ps e
  | app {e f a} : W.node e = some (.App f a) → TermLevelsIn W ps f → TermLevelsIn W ps a →
      TermLevelsIn W ps e
  | lam {e t b} : W.node e = some (.Lam t b) → TermLevelsIn W ps t → TermLevelsIn W ps b →
      TermLevelsIn W ps e
  | pi {e t b} : W.node e = some (.Pi t b) → TermLevelsIn W ps t → TermLevelsIn W ps b →
      TermLevelsIn W ps e
  | letE {e t v b} : W.node e = some (.Let t v b) → TermLevelsIn W ps t → TermLevelsIn W ps v →
      TermLevelsIn W ps b → TermLevelsIn W ps e
  | proj {e o i s} : W.node e = some (.Proj o i s) → TermLevelsIn W ps s → TermLevelsIn W ps e

end Layered.Check
