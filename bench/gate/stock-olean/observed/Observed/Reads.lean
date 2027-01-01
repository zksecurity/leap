module

public import Observed.Stored
public import Observed.Marked

/-! The values here depend on what the imports hold besides the declarations' meaning. -/

public section

namespace Observed

@[expose] def hasKey : Nat := stored_key 5

@[expose] def isMarked : Nat := is_marked tagged

#eval (hasKey, isMarked)

end Observed
