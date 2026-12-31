module

/-!
What a theorem proved by a claim rests on. leap-kernel knows these two declarations by name and by their exact form.
-/

public section

/--
The claim `claim` is a valid vlean proof of the theorem called `name` that states `p`.

Nothing in Lean proves this. leap's kernel establishes it for a whole theorem, by checking the claim. Lean's own kernel
does not, and refuses such a theorem.
-/
opaque VLean.Accepted (name claim : String) (p : Prop) : Prop := p

/--
A statement with a valid vlean proof is true.

This is the one axiom behind every theorem that a claim proves, `succinct theorem` or `vlean_verify`. It assumes that
statements verified by vlean hold under the axioms listed by `#print axioms`.
-/
axiom VLean.sound (name claim : String) (p : Prop) (accepted : VLean.Accepted name claim p) : p

end
