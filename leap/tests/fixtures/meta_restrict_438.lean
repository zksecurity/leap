-- Tested under `-Dmeta.restrict=true`.
def localVal438 : Nat := 42

/--
error: Cannot evaluate `_eval`: code generation is disabled by `meta.restrict`
-/
#guard_msgs in
#eval localVal438

def myInit438 : IO Unit := pure ()

/-- error: Cannot use `[init]` because `meta.restrict` is set -/
#guard_msgs in
attribute [init myInit438] localVal438

theorem okUnderMetaRestrict438 : localVal438 = 42 := rfl
