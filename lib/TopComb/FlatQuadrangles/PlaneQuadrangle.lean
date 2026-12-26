module

public import TopComb.LengthSpaces.ComparisonAngle
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Two triangles of the plane on the two sides of a common side

Two triangles with a common side of length `L` are placed in the Euclidean plane on different sides
of this side. If the two angles at each end of the common side have a sum of at most `π`, then the
diagonals of the quadrangle formed by the triangles meet (`exists_planeQuadrangle`).
-/

@[expose] public section

open Real Set TopComb.LengthSpaces

namespace TopComb.FlatQuadrangles

/-- A point between two points of the first coordinate axis. -/
private theorem mem_segment_axis {u v t : ℝ} (h : t ∈ uIcc u v) :
    (!₂[t, 0] : EuclideanSpace ℝ (Fin 2)) ∈ segment ℝ !₂[u, 0] !₂[v, 0] := by
  rw [← segment_eq_uIcc] at h
  obtain ⟨r, s, hr, hs, hrs, rfl⟩ := h
  refine ⟨r, s, hr, hs, hrs, ?_⟩
  ext i
  fin_cases i <;> simp

/-- The diagonals of the quadrangle with the vertices `(0, 0)`, `(u₁, h₁)`, `(L, 0)`, `(u₂, - h₂)`
meet if this is a convex quadrangle. -/
private theorem exists_crossing {L u₁ u₂ h₁ h₂ : ℝ} (hL : 0 ≤ L) (h1 : 0 ≤ h₁) (h2 : 0 ≤ h₂)
    (hA : 0 ≤ h₁ * u₂ + u₁ * h₂) (hC : 0 ≤ h₁ * (L - u₂) + (L - u₁) * h₂) (hA' : 0 ≤ u₁ ∨ 0 ≤ u₂)
    (hC' : u₁ ≤ L ∨ u₂ ≤ L) : ∃ x : EuclideanSpace ℝ (Fin 2),
      x ∈ segment ℝ !₂[0, 0] !₂[L, 0] ∧ x ∈ segment ℝ !₂[u₁, h₁] !₂[u₂, -h₂] := by
  rcases (add_nonneg h1 h2).eq_or_lt with h0 | h0
  · obtain rfl : h₁ = 0 := by linarith
    obtain rfl : h₂ = 0 := by linarith
    refine ⟨!₂[max 0 (min u₁ u₂), 0], mem_segment_axis ?_, ?_⟩
    · rw [uIcc_of_le hL]
      exact ⟨le_max_left _ _, max_le hL (min_le_iff.2 hC')⟩
    · rw [neg_zero]
      exact mem_segment_axis ⟨le_max_right _ _, max_le (le_max_iff.2 hA') min_le_max⟩
  · refine ⟨!₂[(h₁ * u₂ + u₁ * h₂) / (h₁ + h₂), 0], mem_segment_axis ?_, h₂ / (h₁ + h₂),
      h₁ / (h₁ + h₂), by positivity, by positivity, ?_, ?_⟩
    · rw [uIcc_of_le hL]
      refine ⟨div_nonneg hA h0.le, (div_le_iff₀ h0).2 (by linarith)⟩
    · rw [← add_div, div_eq_one_iff_eq h0.ne', add_comm]
    · ext i
      fin_cases i
      · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
        ring
      · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        ring

/-- The coordinates of the third vertex of a triangle with the sides `p`, `L`, `r` over the side
`L`. -/
private theorem triangle_coordinates {p L r : ℝ} (hp : 0 < p) (hL : 0 < L) (hr : 0 < r)
    (h : IsModelTriangle 0 p L r) :
    L - p * cos (compAngle 0 p L r) = r * cos (compAngle 0 r L p) ∧
      p * sin (compAngle 0 p L r) = r * sin (compAngle 0 r L p) := by
  have e1 : L - p * cos (compAngle 0 p L r) = r * cos (compAngle 0 r L p) := by
    rw [h.cos_compAngle_zero hp hL, h.rotate.swap.cos_compAngle_zero hr hL]
    field_simp
    ring
  have e2 : p ^ 2 + L ^ 2 - 2 * p * L * cos (compAngle 0 p L r) = r ^ 2 := by
    rw [h.cos_compAngle_zero hp hL]
    field_simp
    ring
  have s1 := sin_nonneg_of_nonneg_of_le_pi (compAngle_nonneg 0 p L r) (compAngle_le_pi 0 p L r)
  have s2 := sin_nonneg_of_nonneg_of_le_pi (compAngle_nonneg 0 r L p) (compAngle_le_pi 0 r L p)
  refine ⟨e1, (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 ?_⟩
  have e3 := congrArg (· ^ 2) e1
  rw [mul_pow, mul_pow, sin_sq, sin_sq]
  linear_combination e2 - e3

private theorem dist_sq_plane (x₀ x₁ y₀ y₁ : ℝ) :
    dist (!₂[x₀, x₁] : EuclideanSpace ℝ (Fin 2)) !₂[y₀, y₁] ^ 2 =
      (x₀ - y₀) ^ 2 + (x₁ - y₁) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  rfl

private theorem cos_neg_absurd {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : α + β ≤ π) :
    0 ≤ cos α ∨ 0 ≤ cos β := by
  by_contra! hc
  have h1 : π / 2 < α := by
    by_contra! h1
    exact hc.1.not_ge (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) h1)
  have h2 : π / 2 < β := by
    by_contra! h2
    exact hc.2.not_ge (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) h2)
  linarith

/-- **A plane quadrangle formed by two triangles.** Let `p`, `r` and `q`, `s` be the sides of two
Euclidean triangles over a common side of length `L`. If the sum of the two angles at each end of
this side is at most `π`, then the triangles can be placed in the plane as triangles `a b c` and `a
c d` such that the diagonals `[a, c]` and `[b, d]` meet. The length of `[b, d]` is given by the law
of cosines with the sum of the angles at `a`. -/
theorem exists_planeQuadrangle {p r q s L : ℝ} (hp : 0 < p) (hr : 0 < r) (hq : 0 < q) (hs : 0 < s)
    (hL : 0 < L) (h₁ : IsModelTriangle 0 p L r) (h₂ : IsModelTriangle 0 q L s)
    (hA : compAngle 0 p L r + compAngle 0 q L s ≤ π)
    (hC : compAngle 0 r L p + compAngle 0 s L q ≤ π) :
    ∃ a b c d x : EuclideanSpace ℝ (Fin 2), x ∈ segment ℝ a c ∧ x ∈ segment ℝ b d ∧
      dist a b = p ∧ dist b c = r ∧ dist a c = L ∧ dist a d = q ∧ dist c d = s ∧
      dist b d ^ 2 = p ^ 2 + q ^ 2 - 2 * p * q * cos (compAngle 0 p L r + compAngle 0 q L s) := by
  obtain ⟨e1, e2⟩ := triangle_coordinates hp hL hr h₁
  obtain ⟨e3, e4⟩ := triangle_coordinates hq hL hs h₂
  have a1 := compAngle_nonneg 0 p L r
  have a2 := compAngle_nonneg 0 q L s
  have a3 := compAngle_nonneg 0 r L p
  have a4 := compAngle_nonneg 0 s L q
  have s1 := sin_nonneg_of_nonneg_of_le_pi (add_nonneg a1 a2) hA
  have s2 := sin_nonneg_of_nonneg_of_le_pi (add_nonneg a3 a4) hC
  have s3 := sin_nonneg_of_nonneg_of_le_pi a1 (compAngle_le_pi 0 p L r)
  have s4 := sin_nonneg_of_nonneg_of_le_pi a2 (compAngle_le_pi 0 q L s)
  have c1 := cos_neg_absurd a1 a2 hA
  have c2 := cos_neg_absurd a3 a4 hC
  have t1 := sin_sq_add_cos_sq (compAngle 0 p L r)
  have t2 := sin_sq_add_cos_sq (compAngle 0 q L s)
  have t3 := sin_sq_add_cos_sq (compAngle 0 r L p)
  have t4 := sin_sq_add_cos_sq (compAngle 0 s L q)
  rw [sin_add] at s1 s2
  rw [cos_add]
  set α₁ := compAngle 0 p L r
  set α₂ := compAngle 0 q L s
  set γ₁ := compAngle 0 r L p
  set γ₂ := compAngle 0 s L q
  obtain ⟨x, hx1, hx2⟩ := exists_crossing (L := L) (u₁ := p * cos α₁) (u₂ := q * cos α₂)
    (h₁ := p * sin α₁) (h₂ := q * sin α₂) hL.le (by positivity) (by positivity)
    ((mul_nonneg (mul_pos hp hq).le s1).trans_eq (by ring))
    ((mul_nonneg (mul_pos hr hs).le s2).trans_eq (by rw [e1, e2, e3, e4]; ring))
    (c1.imp (mul_nonneg hp.le) (mul_nonneg hq.le))
    (c2.imp (fun h => by linarith [mul_nonneg hr.le h]) fun h => by linarith [mul_nonneg hs.le h])
  refine ⟨_, _, _, _, x, hx1, hx2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (pow_left_inj₀ dist_nonneg hp.le two_ne_zero).1 ?_
    rw [dist_sq_plane]
    linear_combination p ^ 2 * t1
  · refine (pow_left_inj₀ dist_nonneg hr.le two_ne_zero).1 ?_
    rw [dist_sq_plane, sub_zero, e2, ← neg_sub, e1]
    linear_combination r ^ 2 * t3
  · refine (pow_left_inj₀ dist_nonneg hL.le two_ne_zero).1 ?_
    rw [dist_sq_plane]
    ring
  · refine (pow_left_inj₀ dist_nonneg hq.le two_ne_zero).1 ?_
    rw [dist_sq_plane]
    linear_combination q ^ 2 * t2
  · refine (pow_left_inj₀ dist_nonneg hs.le two_ne_zero).1 ?_
    rw [dist_sq_plane, e3, e4]
    linear_combination s ^ 2 * t4
  · rw [dist_sq_plane]
    linear_combination p ^ 2 * t1 + q ^ 2 * t2

end TopComb.FlatQuadrangles
