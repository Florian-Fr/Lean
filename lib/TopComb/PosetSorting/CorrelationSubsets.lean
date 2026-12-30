module

public import TopComb.PosetSorting.CorrelationEvents
public import TopComb.PosetSorting.CorrelationWeighted
public import TopComb.PosetSorting.CorrelationAlgebra
import Mathlib.Tactic.Ring

/-!
# Correlation inequalities for two and three sets of minimal elements

The second-order bound for slices of the order polytope gives a reverse
Cauchy–Schwarz inequality on the labels of the first two positions. Applied
to indicator functions, it gives the two-subset inequality of Chan and Pak.
Linear combinations of the indicators give the three-subset inequalities.

## References

* S. H. Chan and I. Pak, *Correlation inequalities for linear extensions*,
  Theorems 1.9 and 1.10.
-/

@[expose] public section
noncomputable section

open Finset
open scoped Classical

namespace TopComb.PosetSorting

variable {X : Type*} [Fintype X] (r : X → X → Prop) [IsPartialOrder X r]

private theorem ext_pos : 0 < (#(linearExtensions r) : ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr (linearExtensions_nonempty r))

section Weights

variable [Nonempty X] (hn : 2 ≤ Fintype.card X)
include hn

/-- The weighted correlation inequality on the first two labels. -/
theorem pairing_bound (f : X → ℝ) :
    (#(linearExtensions r) : ℝ) * pairing r f f ≤ (firstSum r f)^2 := by
  refine pairing_bound_of_unit r hn (fun w hw hsupp => ?_) f
  rw [← sum_sq_sub_sum_max_eq_pairing r hn w (fun x => (hw x).1) hsupp]
  exact Slice.weighted_bound r w hw hn

/-- The pairing is hyperbolic on all real weights. -/
theorem pairing_hyperbolic (f g : X → ℝ) (hg : 0 < pairing r g g) :
    pairing r f f * pairing r g g ≤ pairing r f g ^ 2 :=
  hyperbolic_of_linear_bound (pairing r) (pairing_comm r hn)
    (pairing_add_left r) (pairing_smul_left r) (firstSum r)
    (firstSum_add r) (firstSum_smul r) (ext_pos r) (pairing_bound r hn) f g hg

/-- The two orientations of an off-diagonal event have the same probability. -/
theorem pairProb_comm (A B : Finset X) (hAB : Disjoint A B)
    (hA : ∀ a ∈ A, IsMin r a) (hB : ∀ b ∈ B, IsMin r b) :
    pairProb r A B = pairProb r B A := by
  apply mul_left_cancel₀ (ext_pos r).ne'
  rw [← pairing_weight_of_disjoint r hn A B hAB hB,
    ← pairing_weight_of_disjoint r hn B A hAB.symm hA, pairing_comm r hn]

/-- **Chan–Pak, Theorem 1.9**, equation (1.17). The first subset can even
contain nonminimal elements. -/
theorem correlation_two_subsets (A B : Finset X) (hAB : Disjoint A B)
    (hB : ∀ b ∈ B, IsMin r b) :
    pairProb r A (upperClosure r A) * pairProb r B (upperClosure r B) ≤
      pairProb r A B ^ 2 := by
  have h : pairing r (weight A) (weight A) * pairing r (weight B) (weight B) ≤
      pairing r (weight A) (weight B) ^ 2 := by
    rcases (pairing_nonneg r (weight_nonneg B) (weight_nonneg B)).eq_or_lt with he|hp
    · rw [← he, mul_zero]; exact sq_nonneg _
    · exact pairing_hyperbolic r hn _ _ hp
  rw [pairing_weight_self r hn, pairing_weight_self r hn,
    pairing_weight_of_disjoint r hn A B hAB hB, mul_mul_mul_comm, mul_pow, ← sq] at h
  exact le_of_mul_le_mul_left h (pow_pos (ext_pos r) _)


/-- **Chan–Pak, Theorem 1.10**, with denominators cleared. At least one
choice of distinguished subset improves the constant from two to one. -/
theorem correlation_three_subsets (A B C : Finset X)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hB : ∀ b ∈ B, IsMin r b) (hC : ∀ c ∈ C, IsMin r c) :
    pairProb r C (upperClosure r C) * pairProb r A B ≤
      2 * pairProb r A C * pairProb r B C ∧
    (pairProb r C (upperClosure r C) * pairProb r A B ≤ pairProb r A C * pairProb r B C ∨
     pairProb r B (upperClosure r B) * pairProb r A C ≤ pairProb r A B * pairProb r B C ∨
     pairProb r A (upperClosure r A) * pairProb r B C ≤ pairProb r A B * pairProb r A C) := by
  have hp (U V : Finset X) := pairing_nonneg r (weight_nonneg U) (weight_nonneg V)
  have h := correlation_three_algebra (pairing r) (pairing_comm r hn)
    (pairing_add_left r) (pairing_smul_left r) (pairing_hyperbolic r hn)
    (weight A) (weight B) (weight C) (hp A A) (hp B B) (hp C C) (hp A B) (hp A C) (hp B C)
  let D : ℝ := #(linearExtensions r)
  have hD : 0 < D := ext_pos r
  have scale_mul (x y : ℝ) : D * x * (D * y) = D^2 * (x*y) := by ring
  have scale_two (x y : ℝ) : 2 * (D * x) * (D * y) = D^2 * (2*x*y) := by ring
  dsimp only [D] at scale_two scale_mul hD
  simpa only [pairing_weight_self r hn, pairing_weight_of_disjoint r hn A B hAB hB,
    pairing_weight_of_disjoint r hn A C hAC hC, pairing_weight_of_disjoint r hn B C hBC hC,
    scale_two, scale_mul, mul_le_mul_iff_of_pos_left (pow_pos hD 2)] using h

end Weights


end TopComb.PosetSorting
