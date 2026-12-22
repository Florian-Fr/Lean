module

public import NeuralCodes.SatTest

/-!
# Certificate conditions on a list of unary blocks

The header gives the number of variables. A suffix with a positive multiple of
three entries begins with a clause whenever the body length is divisible by three.
-/

@[expose] public section

namespace NeuralCodes.Cook.Cert

def Check (m : ℕ) (z : List Bool) (l : List ℕ) : Prop :=
  (∀ k : Fin 3, l[k.val]?.getD 0 / 2 < m) ∧
    ∃ k : Fin 3, z[l[k.val]?.getD 0 / 2]? = some (decide (l[k.val]?.getD 0 % 2 = 1))

def Body (m : ℕ) (z : List Bool) (l : List ℕ) : Prop :=
  l.length % 3 = 0 ∧ ∀ r : List ℕ, r <:+ l → 0 < r.length → r.length % 3 = 0 → Check m z r

end NeuralCodes.Cook.Cert
