module

public import TopComb.TowerWork.InputSize
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sizes of the matrices in Reduce

At grade `s`, Reduce uses only rows and columns present in the principal
ideal of `s`. The full unreduced second matrix bounds both dimensions.
Summing powers of the side lengths separates the algorithm's calls from
the choice of a dense linear algebra implementation.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open scoped Classical

universe u

namespace TopComb.TowerWork

open TopComb.TowerEvents TopComb.ForestResolution

universe v

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X : Diagram P k}

section MatrixSize

variable [Finite P] (A : Presentation X)

/-- Side length after padding the matrix of the second differential
at a grade to a square. -/
def side (s : P) := max (finrank k (A.raw.R.obj s)) (finrank k (A.raw.RR.obj s))

/-- Row and column dimensions of all principal submatrices. -/
theorem dimensions (s : P) :
    finrank k (A.raw.R.obj s) ≤ generators A.basis * Nat.card P ∧
    finrank k (A.raw.RR.obj s) ≤ generators A.basis * TowerSize.edges P :=
  ⟨(TowerSize.available A.raw.rel s).trans A.bounds.1,
    (TowerSize.available A.raw.syz s).trans A.bounds.2⟩

theorem side_le (s : P) : side A s ≤ generators A.basis * size P := by
  have h := dimensions A s
  exact max_le (h.1.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)))
    (h.2.trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)))

end MatrixSize

variable [Fintype P]

/-- Contribution of a monotone per-call cost evaluated at the dimensions
of the unpruned matrices. -/
theorem reduction_calls (A : Presentation X) (c : ℕ → ℕ) (hc : Monotone c) :
    ∑ s, c (side A s) ≤ Nat.card P * c (generators A.basis * size P) := by
  refine (Finset.sum_le_sum fun s _ => hc (side_le A s)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card]

variable (k) [CharP k 2] {α : Type v} {V : P → Type u} [∀ x, LinearOrder (V x)]
    [∀ x, Finite (V x)] (T : Tower V) (lab : ∀ x, V x ↪ α)

/-- Sum of the power charges in Theorem 25(3) for any nonnegative
exponent. This counts dense matrix reductions in the model charging
`r^ω` per reduction of side `r`. -/
theorem reduction_power (d : ℕ) (ω : ℝ) (hω : 0 ≤ ω) :
    ∑ s, (side (degree k T d) s : ℝ)^ω ≤
      ((encode T lab).size : ℝ)^ω * (size P : ℝ)^(ω+1) := by
  let n := (encode T lab).size
  have h (s : P) : (side (degree k T d) s : ℝ)^ω ≤ ((n : ℝ) * size P)^ω := by
    refine Real.rpow_le_rpow (by positivity) ?_ hω
    exact_mod_cast (side_le (degree k T d) s).trans
      (Nat.mul_le_mul_right _ (degree_le k T lab d))
  have ht : (Fintype.card P : ℝ) ≤ size P := by
    exact_mod_cast (show Fintype.card P ≤ size P by
      rw [size,Nat.card_eq_fintype_card]
      omega)
  refine (Finset.sum_le_sum fun s _ => h s).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right ht (by positivity))
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.rpow_add_of_nonneg (by positivity) hω (by norm_num),Real.rpow_one]
  exact le_of_eq (by unfold n; ring)

end TopComb.TowerWork
