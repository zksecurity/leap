import Layered.Check.RawReaders

/-! Transporting literal-aware declaration closure through raw declName allocation and a single checked row. -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Layered.Session Layered.Nbe Layered.Nbe.Physical
namespace Layered.Check

theorem DeclsClosed.intern {ev ev' : env.Environment} {t : term.Terms}
    (h : DeclsClosed t ev) (tables : NameTablesOK ev) (tables' : NameTablesOK ev') (rows : ev'.decls = ev.decls)
    (names : ArenaExtends ev.names ev'.names) (keys : ArenaExtends ev.name_keys ev'.name_keys)
    (grow : NamesGrow ev ev') : DeclsClosed t ev' := by
  have move {nm} (literal : nm ∈ strLitNames) (sp : Spelled ev nm) :=
    sp.intern tables tables' rows names keys grow (strLit_fixed _ literal)
  refine ⟨by simpa only [PartialShape, rows] using h.partialShape, by simpa only [rows] using h.consts,
    by simpa only [rows] using h.blockMeta, ?_, ?_, ?_⟩
  · intro m d hd root mem e k below cell nm literal
    exact move (natLit_strLit _ literal) (h.nat m d (rows ▸ hd) root mem e k below cell nm literal)
  · intro m d hd root mem e x below cell nm literal
    exact move literal (h.str m d (rows ▸ hd) root mem e x below cell nm literal)
  · intro m d hd root mem e x below cell nm literal
    exact move (byteArrayLit_strLit nm literal) (h.byteArray m d (rows ▸ hd) root mem e x below cell nm literal)

theorem DeclsClosed.install_plain {a b t d rows declName}
    (h : DeclsClosed t a) (env : EnvRows a rows) (out : EnvRows b (Function.update rows declName (some d)))
    (fresh : rows declName = none) (map : b.name_map = a.name_map) (keys : b.name_keys = a.name_keys)
    (partial_ : d.«partial» = false) (plain : plainKind d.kind)
    (consts : ∀ root ∈ declRoots d, ∀ n, ConstReach (termCell t.scope) root n → ∃ x, rows n = some x)
    (literals : ∀ root ∈ declRoots d, ∀ nm, LiteralAt (termCell t.scope) root nm → Spelled a nm) :
    DeclsClosed t b := by
  have keep {n x} (hw : rows n = some x) : lookupDeclInMap b.decls n = Result.ok (some x) := by
    have ne : n ≠ declName := by rintro rfl; rw [fresh] at hw; cases hw
    rw [out.map, Function.update_of_ne ne, hw]
  have liftRow {n x} (hit : lookupDeclInMap a.decls n = Result.ok (some x)) := keep (Result.ok_injective ((env.map n).symm.trans hit))
  have liftExists {n} : (∃ x, lookupDeclInMap a.decls n = Result.ok (some x)) → ∃ x, lookupDeclInMap b.decls n = Result.ok (some x) :=
    fun ⟨x, hit⟩ => ⟨x, liftRow hit⟩
  have spell {nm} : Spelled a nm → Spelled b nm := by
    rintro ⟨n, x, text, den, row⟩
    exact ⟨n, x, by simpa only [nameGet, map] using text, keys ▸ den, liftRow row⟩
  have source {m x} (hit : lookupDeclInMap b.decls m = Result.ok (some x)) : x = d ∨ lookupDeclInMap a.decls m = Result.ok (some x) := by
    have hx := Result.ok_injective ((out.map m).symm.trans hit)
    by_cases ne : m = declName
    · subst m; simp only [Function.update_self, Option.some.injEq] at hx; exact .inl hx.symm
    · exact .inr (by rw [env.map, ← Function.update_of_ne ne (some d) rows, hx])
  constructor
  · intro n x hit part; rcases source hit with rfl | old
    · simp [partial_] at part
    · exact h.partialShape n x old part
  · intro m x hit root mem n dep; rcases source hit with rfl | old
    · obtain ⟨x', hx⟩ := consts root mem n dep
      exact ⟨x', keep hx⟩
    · exact liftExists (h.consts m x old root mem n dep)
  · intro m x hit n mem; rcases source hit with rfl | old
    · cases kind : x.kind <;> simp [declMeta, kind, plainKind] at mem plain
    · exact liftExists (h.blockMeta m x old n mem)
  · intro m x hit root mem e k below cell nm need; apply spell
    rcases source hit with rfl | old
    · exact literals root mem nm ⟨e, below, .inl ⟨⟨k, cell⟩, need⟩⟩
    · exact h.nat m x old root mem e k below cell nm need
  · intro m x hit root mem e val below cell nm need; apply spell
    rcases source hit with rfl | old
    · exact literals root mem nm ⟨e, below, .inr (.inl ⟨⟨val, cell⟩, need⟩)⟩
    · exact h.str m x old root mem e val below cell nm need
  · intro m x hit root mem e val below cell nm need; apply spell
    rcases source hit with rfl | old
    · exact literals root mem nm ⟨e, below, .inr (.inr ⟨⟨val, cell⟩, need⟩)⟩
    · exact h.byteArray m x old root mem e val below cell nm need

end Layered.Check
