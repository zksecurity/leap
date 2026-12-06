import Mix.Pos
import Mix.Red
import Mix.Io
import Mix.Lens
import Mix.ModB
import Mix.Hyg

/-! Built by leap from source (the gate edits it), running the converted code of `Mix.Pos`, `Mix.Red`, `Mix.Io` and
`Mix.Lens` and `Mix.Hyg`. -/

#eval (useScale 5, bumpAll [1, 2], incTwice 3, bumpFns.map (· 7), useLen [1, 2, 3], usePick 0, usePick 1, emptyCount, lenFns.map (· [1, 2]))

#eval useReport 2

#eval (useBox ⟨[10, 20]⟩).val

#eval s!"hyg {useHyg [1, 2, 3]} {hygFns.map (· [1, 2])}"
