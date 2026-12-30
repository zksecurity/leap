import Lean

/-! The identifiers in the info of terms: each part of a dotted name with its spelling, its width in the file, its preresolved names and
whether it has macro scopes. Macros give some of them a spelling of their own at a place of the file. -/

open Lean Elab Command

elab "#inspectIds " c:command : command => do
  elabCommand c
  let mut rows : Array String := #[]
  for tree in ← getInfoTrees do
    rows := tree.foldInfo (init := rows) fun _ info rows => Id.run do
      let .ofTermInfo i := info | return rows
      let stx := if i.stx.isOfKind Parser.Term.identProjKind then i.stx[0] else i.stx
      let .ident _ raw n pre := stx | return rows
      let some r := stx.getRange? | return rows
      return rows.push s!"{i.expr.getAppFn.constName?.getD .anonymous} {n} raw={raw.toString} width={r.stop.byteIdx - r.start.byteIdx} pre={pre.length} scoped={n.hasMacroScopes}"
  for s in rows do IO.println s

def pair : Nat × Nat := (1, 2)

macro "renamed" x:ident : term => return ⟨.ident x.raw.getHeadInfo "Nat.succ".toRawSubstring `Nat.succ []⟩
macro "projected" x:ident : term => return ⟨.ident x.raw.getHeadInfo "pair.fst".toRawSubstring `pair.fst []⟩
macro "aliased" x:ident : term => return ⟨.ident x.raw.getHeadInfo "alias".toRawSubstring `pair.fst []⟩
macro "invalidRaw" x:ident : term => return ⟨.ident x.raw.getHeadInfo "a-".toRawSubstring `pair.fst []⟩
macro "mysucc" : term => `(Nat.succ)
macro "myfst" : term => `(pair.fst)

#inspectIds def normal := Nat.succ pair.fst
#inspectIds def escaped := Nat.«succ» pair.«fst»
#inspectIds def quoted := mysucc myfst
#inspectIds def fromMacro := renamed nonsense
#inspectIds def fieldFromMacro := projected nonsense
#inspectIds def shorterSpelling := aliased alias
#inspectIds def otherSpelling := invalidRaw xx
