module

public import TopComb.LengthSpaces.CurvatureBounds
public import TopComb.SplittingTheorem.Splitting

/-!
# Euclidean products of CAT(0) and CBB(0) spaces

The product `X × Y` with the metric `√(d(x, x')² + d(y, y')²)`, Mathlib's `WithLp 2 (X × Y)`, of two
CAT(0) spaces is a CAT(0) space, and the product of two CBB(0) spaces is a CBB(0) space. This is the
global form of Example 4.1.13 of D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*
(2001).

The midpoints of the product are the pairs of midpoints (`dist_half_of_prod_dist_half`), so the
inequality for the median of a triangle in the product is the sum of the inequalities in the
factors. For `κ < 0` there is no such statement: the line is a CAT(κ) space for every `κ`, and the
product of two lines is the Euclidean plane.
-/

@[expose] public section

open TauCeti TopComb.SplittingTheorem

namespace TopComb.LengthSpaces

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- The components of a midpoint in the Euclidean product are midpoints. -/
theorem dist_half_of_prod_dist_half {x y m : WithLp 2 (X × Y)} (h₁ : dist x m = dist x y / 2)
    (h₂ : dist m y = dist x y / 2) :
    (dist x.fst m.fst = dist x.fst y.fst / 2 ∧ dist m.fst y.fst = dist x.fst y.fst / 2) ∧
      dist x.snd m.snd = dist x.snd y.snd / 2 ∧ dist m.snd y.snd = dist x.snd y.snd / 2 := by
  have e := prod_dist_sq x y
  have e₁ := prod_dist_sq x m
  have e₂ := prod_dist_sq m y
  rw [h₁] at e₁
  rw [h₂] at e₂
  have t₁ := dist_triangle x.fst m.fst y.fst
  have t₂ := dist_triangle x.snd m.snd y.snd
  have q₁ := pow_le_pow_left₀ dist_nonneg t₁ 2
  have q₂ := pow_le_pow_left₀ dist_nonneg t₂ 2
  have s₁ := sq_nonneg (dist x.fst m.fst - dist m.fst y.fst)
  have s₂ := sq_nonneg (dist x.snd m.snd - dist m.snd y.snd)
  have a₁ : dist x.fst m.fst = dist m.fst y.fst :=
    sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith))
  have a₂ : dist x.snd m.snd = dist m.snd y.snd :=
    sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith))
  rw [a₁] at t₁ q₁ e₁
  rw [a₂] at t₂ q₂ e₁
  have b₁ : dist x.fst y.fst = dist m.fst y.fst + dist m.fst y.fst :=
    (pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero).1 (by nlinarith)
  have b₂ : dist x.snd y.snd = dist m.snd y.snd + dist m.snd y.snd :=
    (pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero).1 (by nlinarith)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- **The Euclidean product of two CAT(0) spaces is a CAT(0) space** (D. Burago, Y. Burago, S.
Ivanov, *A Course in Metric Geometry*, 2001, Example 4.1.13). -/
instance isCATZeroSpace_prod [IsCATZeroSpace X] [IsCATZeroSpace Y] :
    IsCATZeroSpace (WithLp 2 (X × Y)) where
  toIsGeodesicSpace := isGeodesicSpace_prod
  dist_sq_le_of_dist_eq_half {x y m} h₁ h₂ z := by
    obtain ⟨⟨a₁, a₂⟩, b₁, b₂⟩ := dist_half_of_prod_dist_half h₁ h₂
    have k₁ := IsCATZeroSpace.dist_sq_le_of_dist_eq_half a₁ a₂ z.fst
    have k₂ := IsCATZeroSpace.dist_sq_le_of_dist_eq_half b₁ b₂ z.snd
    rw [prod_dist_sq, prod_dist_sq, prod_dist_sq, prod_dist_sq]
    linarith

/-- **The Euclidean product of two CBB(0) spaces is a CBB(0) space** (D. Burago, Y. Burago, S.
Ivanov, *A Course in Metric Geometry*, 2001, Example 4.1.13). -/
instance isCBBZeroSpace_prod [IsCBBZeroSpace X] [IsCBBZeroSpace Y] :
    IsCBBZeroSpace (WithLp 2 (X × Y)) where
  toIsGeodesicSpace := isGeodesicSpace_prod
  le_dist_sq_of_dist_eq_half {x y m} h₁ h₂ z := by
    obtain ⟨⟨a₁, a₂⟩, b₁, b₂⟩ := dist_half_of_prod_dist_half h₁ h₂
    have k₁ := IsCBBZeroSpace.le_dist_sq_of_dist_eq_half a₁ a₂ z.fst
    have k₂ := IsCBBZeroSpace.le_dist_sq_of_dist_eq_half b₁ b₂ z.snd
    rw [prod_dist_sq, prod_dist_sq, prod_dist_sq, prod_dist_sq]
    linarith

end TopComb.LengthSpaces
