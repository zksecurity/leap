module

public import Observed.Stored
public import Observed.Marked
public import Observed.Binders
public import Observed.Compiled

/-! The values here depend on what the imports hold besides the declarations' meaning. -/

public section

namespace Observed

@[expose] def hasKey : Nat := stored_key 5

@[expose] def isMarked : Nat := is_marked tagged

@[expose] def sameBinders : Nat := same_binders first

@[expose] def boxedNames : Nat := boxed_names Observed.Compiled broad wide

@[expose] def knowsHelper : Nat := knows_private Observed.Compiled Observed.helper

#eval (hasKey, isMarked, sameBinders, boxedNames, knowsHelper)

end Observed
