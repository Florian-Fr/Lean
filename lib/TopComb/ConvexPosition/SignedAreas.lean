module

public import TopComb.Incidences.KSets
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases
import TopComb.KSets.Planar

/-!
# Signed areas of triangles in the plane

`TopComb.Incidences.signedArea p q r` is twice the signed area of the triangle `p q r`; it is
positive if and only if `p`, `q`, `r` are in counterclockwise order.

## Main results

* `TopComb.ConvexPosition.signedArea_rotate`: invariance under cyclic permutations.
* `TopComb.ConvexPosition.signedArea_ne_zero`: three points that do not lie on a line.
* `TopComb.ConvexPosition.mem_convexHull_of_signedArea`: a point that lies to the left of the three
  directed sides of a triangle in counterclockwise order belongs to the triangle.
* `TopComb.ConvexPosition.convex_setOf_signedArea_nonneg`: half-planes are convex.
* `TopComb.ConvexPosition.signedArea_pos_of_separated`: if a line separates `x` from the triangle
  `a b c`, and `x` lies to the left of `a b` and `b c`, then `x` lies to the left of `a c`.
* `TopComb.ConvexPosition.signedArea_mul_add_eq`: the affine dependence of four points.
-/

public section

open TopComb.Incidences

namespace TopComb.ConvexPosition

/-- The plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem signedArea_rotate (p q r : ℝ²) : signedArea q r p = signedArea p q r := by
  unfold signedArea
  ring

theorem signedArea_swap_right (p q r : ℝ²) : signedArea p r q = -signedArea p q r := by
  unfold signedArea
  ring

theorem signedArea_reverse (p q r : ℝ²) : signedArea r q p = -signedArea p q r := by
  unfold signedArea
  ring

@[simp]
theorem signedArea_self_left (p q : ℝ²) : signedArea p q p = 0 := by
  unfold signedArea
  ring

@[simp]
theorem signedArea_self_right (p q : ℝ²) : signedArea p q q = 0 := by
  unfold signedArea
  ring

/-- Three points that do not lie on a line have a signed area different from `0`. -/
theorem signedArea_ne_zero {p q r : ℝ²} (hpq : p ≠ q) (h : ¬ Collinear ℝ {p, q, r}) :
    signedArea p q r ≠ 0 :=
  fun h0 => h (collinear_of_signedArea_eq_zero hpq h0)

/-- The coordinates of `x` with respect to the triangle `a b c`. -/
theorem signedArea_smul_eq (a b c x : ℝ²) : signedArea a b c • x =
    signedArea b c x • a + signedArea c a x • b + signedArea a b x • c := by
  ext i
  fin_cases i <;>
  · simp only [Fin.zero_eta, Fin.mk_one, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, signedArea]
    ring

/-- The signed area is an affine function of the third point, here in the coordinates with respect
to a triangle `a b c`. -/
theorem signedArea_mul_signedArea (u v a b c x : ℝ²) : signedArea a b c * signedArea u v x =
    signedArea b c x * signedArea u v a + signedArea c a x * signedArea u v b +
      signedArea a b x * signedArea u v c := by
  unfold signedArea
  ring

/-- **The points of a triangle.** Let `a`, `b`, `c` be in counterclockwise order. A point that does
not lie to the right of one of the directed sides belongs to the triangle. -/
theorem mem_convexHull_of_signedArea {a b c x : ℝ²} (h : 0 < signedArea a b c)
    (h1 : 0 ≤ signedArea a b x) (h2 : 0 ≤ signedArea b c x) (h3 : 0 ≤ signedArea c a x) :
    x ∈ convexHull ℝ {a, b, c} := by
  have hs : signedArea b c x + signedArea c a x + signedArea a b x = signedArea a b c := by
    unfold signedArea
    ring
  have h4 : x = (signedArea b c x / signedArea a b c) • a +
      (signedArea c a x / signedArea a b c) • b + (signedArea a b x / signedArea a b c) • c := by
    simp only [div_eq_inv_mul, mul_smul, ← smul_add]
    rw [← signedArea_smul_eq, inv_smul_smul₀ h.ne']
  have hC := convex_convexHull ℝ ({a, b, c} : Set ℝ²)
  have h5 := hC.sum_mem (t := Finset.univ) (z := ![a, b, c]) (w := ![signedArea b c x /
    signedArea a b c, signedArea c a x / signedArea a b c, signedArea a b x / signedArea a b c])
    (by simp [Fin.forall_fin_succ, div_nonneg, h1, h2, h3, h.le])
    (by simp [Fin.sum_univ_succ, ← add_div, ← add_assoc, hs, h.ne'])
    (fun i _ => subset_convexHull ℝ _ (by fin_cases i <;> simp))
  rw [h4]
  simpa [Fin.sum_univ_succ, ← add_assoc] using h5

/-- The points that do not lie to the right of a directed line are a convex set. -/
theorem convex_setOf_signedArea_nonneg (a b : ℝ²) : Convex ℝ {z | 0 ≤ signedArea a b z} := by
  have h := (convex_Ici (0 : ℝ)).affine_preimage (KSets.orientationForm ![a, b])
  simpa only [Set.preimage, KSets.orientationForm_plane, Set.mem_Ici] using h

/-- The points to the left of a directed line are a convex set. -/
theorem convex_setOf_signedArea_pos (a b : ℝ²) : Convex ℝ {z | 0 < signedArea a b z} := by
  have h := (convex_Ioi (0 : ℝ)).affine_preimage (KSets.orientationForm ![a, b])
  simpa only [Set.preimage, KSets.orientationForm_plane, Set.mem_Ioi] using h

/-- Let the points `a`, `b`, `c` be in counterclockwise order, and let the signed areas of `u v a`,
`u v b` and `u v c` be greater than the one of `u v x`, so that `x` is separated from the triangle
by a line parallel to `u v`. If `x` does not lie to the right of `a b` and `b c`, then `x` lies to
the left of `a c`. -/
theorem signedArea_pos_of_separated {a b c x : ℝ²} (u v : ℝ²) (h : 0 < signedArea a b c)
    (h1 : 0 ≤ signedArea a b x) (h2 : 0 ≤ signedArea b c x)
    (ha : signedArea u v x < signedArea u v a) (hb : signedArea u v x < signedArea u v b)
    (hc : signedArea u v x < signedArea u v c) : 0 < signedArea a c x := by
  by_contra! h3
  have h4 : 0 ≤ signedArea c a x := by
    rw [KSets.signedArea_swap]
    linarith
  have h5 := signedArea_mul_signedArea u v a b c x
  have hs : signedArea b c x + signedArea c a x + signedArea a b x = signedArea a b c := by
    unfold signedArea
    ring
  have h6 := mul_nonneg h2 (sub_nonneg.2 ha.le)
  have h7 := mul_nonneg h4 (sub_nonneg.2 hb.le)
  have h8 := mul_nonneg h1 (sub_nonneg.2 hc.le)
  have h9 : signedArea b c x * (signedArea u v a - signedArea u v x) +
      signedArea c a x * (signedArea u v b - signedArea u v x) +
      signedArea a b x * (signedArea u v c - signedArea u v x) = 0 := by
    linear_combination -h5 - signedArea u v x * hs
  have e1 : signedArea b c x = 0 :=
    (mul_eq_zero.1 (by linarith)).resolve_right (sub_pos.2 ha).ne'
  have e2 : signedArea c a x = 0 :=
    (mul_eq_zero.1 (by linarith)).resolve_right (sub_pos.2 hb).ne'
  have e3 : signedArea a b x = 0 :=
    (mul_eq_zero.1 (by linarith)).resolve_right (sub_pos.2 hc).ne'
  linarith

/-- The affine dependence of four points `a`, `b`, `c`, `d` in the plane, for the values of an
affine function. -/
theorem signedArea_mul_add_eq (u v a b c d : ℝ²) :
    signedArea b c d * signedArea u v a + signedArea a b d * signedArea u v c =
      signedArea a c d * signedArea u v b + signedArea a b c * signedArea u v d := by
  unfold signedArea
  ring

end TopComb.ConvexPosition
