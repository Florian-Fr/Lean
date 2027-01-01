module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Ordered column reduction in Algorithm 1 of arXiv:2612.05934 -/

@[expose] public section

namespace TopComb.PresentationReduction
variable {ι κ K : Type*} [LinearOrder ι] [LinearOrder κ] [Field K]

/-- The bottom nonzero entry of a column. -/
def Pivot (A : Matrix ι κ K) (i : ι) (j : κ) : Prop :=
  A i j ≠ 0 ∧ ∀ i', i < i' → A i' j = 0

/-- Distinct pivots among nonzero columns. -/
def Reduced (A : Matrix ι κ K) : Prop :=
  ∀ i j j', Pivot A i j → Pivot A i j' → j = j'

/-- Unit upper triangular change of basis reducing all columns. -/
structure Reduction [Fintype κ] (A : Matrix ι κ K) where
  /-- The right change of basis. -/
  V : Matrix κ κ K
  /-- No column is rescaled. -/
  diag : ∀ j, V j j = 1
  /-- Each column uses only its own or earlier indices. -/
  upper : ∀ i j, j < i → V i j = 0
  /-- The transformed nonzero columns have distinct pivots. -/
  reduced : Reduced (A * V)

end TopComb.PresentationReduction
