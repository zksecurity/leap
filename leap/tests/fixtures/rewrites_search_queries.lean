import Aeneas
import Lean.Elab.BuiltinCommand
import Lean.Meta.Tactic.Rewrites

open Lean Meta Rewrites RewritesSearchImport

namespace RewritesSearchTest

theorem local_wrap_eq (a : Nat) : wrap a = a + 1 := rfl

run_meta do
  let modRef ← createModuleTreeRef
  let a := mkConst ``Nat.zero
  let b := mkConst ``Nat.zero
  let wrapA := mkApp (mkConst ``wrap) a
  let wrapB := mkApp (mkConst ``wrap) b

  -- 1. Query on `wrap a`: checks local + imported `Eq` (`local_wrap_eq`, `imported_alias`, `wrap.eq_1`)
  --    and confirms filtered names (`_inj`, `_inj'`, `injEq`, `sizeOf_spec`, `@[deprecated]`) are absent.
  let resWrap ← rwFindDecls modRef wrapA
  let relevant := resWrap.filter fun (n, _, _) =>
    (`RewritesSearchTest).isPrefixOf n || (`RewritesSearchImport).isPrefixOf n
  logInfo m!"wrap: {relevant}"

  -- 2. Query on `wrap a + b`: full unfiltered result (exact names, directions, priorities, order).
  let addTerm ← mkAppM ``HAdd.hAdd #[wrapA, b]
  let resAdd ← rwFindDecls modRef addTerm
  logInfo m!"add: {resAdd}"

  -- 3. Query on `wrap a = wrap b`: full unfiltered result for `Eq` inside `Iff` and 2-level Eq buckets.
  let eqTerm ← mkEq wrapA wrapB
  let resEq ← rwFindDecls modRef eqTerm
  logInfo m!"eq: {resEq}"

  -- 4. Query on `b.fst` projection: full unfiltered result for `RootKey::Proj` (`imported_proj_root`).
  withLocalDeclD `box (mkConst ``Box) fun boxFv => do
    let projTerm := mkProj ``Box 0 boxFv
    let resProj ← rwFindDecls modRef projTerm
    logInfo m!"proj: {resProj}"

  -- 5. Query on a bare lambda: full unfiltered result for `HeadKind::Lam => RootKey::Other` (`imported_lam_eq`).
  let lamTerm := Expr.lam `x (mkConst ``Nat) (mkApp (mkConst ``wrap) (mkBVar 0)) .default
  let resLam ← rwFindDecls modRef lamTerm
  logInfo m!"lam: {resLam}"

  -- 6. Repeat query 1 after later batches to verify growing-tree order stability.
  let resWrap2 ← rwFindDecls modRef wrapA
  guard (resWrap == resWrap2)

-- End-to-end `rw?` tactic checks
example (a b : Nat) : wrap a + b = b + wrap a := by rw?
example (a b : Nat) : (wrap a = wrap b) ↔ (a = b) := by rw?

end RewritesSearchTest
