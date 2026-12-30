module

public import TopComb.PosetSorting.CrossProductLocal
public import Mathlib.Basic.Real.Basic

/-!
# The quadratic inequalities for the six adjacent counts

The diagonal consists of counts at (k+2,l), (k,l+2) and (k,l).
The three mixed entries count (k+1,l), (k,l+1) and (k+1,l+1).
-/

@[expose] public section
noncomputable section

namespace TopComb.PosetSorting

structure GapForm (a b c p q r : ℝ) : Prop where
  ac : a*c ≤ p^2
  bc : b*c ≤ q^2
  ab : a*b ≤ r^2
  mixed : ∀ x y : ℝ, (a*x^2 + 2*r*x*y + b*y^2) * c ≤ (p*x + q*y)^2

variable {X : Type*} [Fintype X]

def HasGapForm (r : X → X → Prop) (x y z : X) (k l : ℕ) : Prop :=
  GapForm (signedGapCount r x y z (k+2) l) (signedGapCount r x y z k (l+2))
    (signedGapCount r x y z k l) (signedGapCount r x y z (k+1) l)
    (signedGapCount r x y z k (l+1)) (signedGapCount r x y z (k+1) (l+1))

end TopComb.PosetSorting
