module

public import Observed.Extension

/-! Macros in the attributes of definitions: each makes a name of its own, apart from those of the definitions' values. -/

namespace Observed

mutual
@[fresh] def one : Nat → Nat := fresh_binder
@[fresh] def two : Nat → Nat := fresh_binder
end

@[fresh, fresh, fresh, fresh, fresh] def five : Nat → Nat := fresh_binder

end Observed
