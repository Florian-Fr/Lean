module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Basic.Sign.Basic
public import TopComb.Planar.TriangleIndex

/-!
# Points of a triangle

For a triangle in `ℝ × ℝ` with the vertices `q 0`, `q 1`, `q 2` that is not degenerate, a point `z`
outside of the boundary is in the triangle if and only if the numbers `edgeSide q i z` have the sign
of `doubleArea q`. So the crossing index of the triangle is the sign of `doubleArea q` at the points
of the triangle, and zero at the other points.

## Main results

* `TopComb.Planar.mem_convexHull_iff_of_notMem_polygon`: the points of the triangle.
* `TopComb.Planar.mem_interior_convexHull_of_notMem_polygon`: points of a triangle that are not on
  its boundary are interior points.
* `TopComb.Planar.crossingIndex_triangle_of_mem`, `TopComb.Planar.crossingIndex_triangle_of_notMem`:
  the crossing index.
-/

@[expose] public section

open Set

namespace TopComb.Planar

variable {q : Fin 3 → ℝ × ℝ} {z : ℝ × ℝ}

theorem edgeSide_combination (q : Fin 3 → ℝ × ℝ) (i : Fin 3) (x y : ℝ × ℝ) {a b : ℝ}
    (h : a + b = 1) : edgeSide q i (a • x + b • y) = a * edgeSide q i x + b * edgeSide q i y := by
  obtain rfl : b = 1 - a := by linarith
  simp only [edgeSide, lineAdditivePlaneDet, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The points of a triangle satisfy the three inequalities of its edges. -/
theorem edgeSide_mul_nonneg (hz : z ∈ convexHull ℝ (range q)) (i : Fin 3) :
    0 ≤ edgeSide q i z * doubleArea q := by
  have hconv : Convex ℝ {z | 0 ≤ edgeSide q i z * doubleArea q} := by
    intro x hx y hy a b ha hb hab
    rw [mem_ofPred_eq] at hx hy ⊢
    rw [edgeSide_combination q i x y hab, add_mul, mul_assoc, mul_assoc]
    positivity
  refine convexHull_min ?_ hconv hz
  rintro _ ⟨j, rfl⟩
  have h : edgeSide q i (q j) = 0 ∨ edgeSide q i (q j) = doubleArea q := by
    fin_cases i <;> fin_cases j <;>
      simp only [edgeSide, doubleArea, lineAdditivePlaneDet, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, zero_add, Fin.reduceAdd, Prod.fst_sub, Prod.snd_sub] <;>
      first | exact Or.inl (by ring1) | exact Or.inr (by ring1)
  rw [mem_ofPred_eq]
  rcases h with h | h <;> rw [h]
  · rw [zero_mul]
  · exact mul_self_nonneg _

/-- A point that is strictly on the inner side of the three edges is in the triangle. -/
theorem mem_convexHull_of_edgeSide_mul_pos (h : ∀ i, 0 < edgeSide q i z * doubleArea q) :
    z ∈ convexHull ℝ (range q) := by
  have hD : doubleArea q ≠ 0 := right_ne_zero_of_mul (h 0).ne'
  have hw (i : Fin 3) : 0 ≤ edgeSide q i z / doubleArea q := by
    rw [← mul_div_mul_right _ _ hD]
    exact div_nonneg (h i).le (mul_self_nonneg _)
  have h1 : z = ∑ i, (edgeSide q i z / doubleArea q) • q (i + 2) := by
    have h2 := sum_edgeSide_smul q z
    have h3 := sum_edgeSide q z
    have h4 : doubleArea q • z = edgeSide q 0 z • q 2 + edgeSide q 1 z • q 0 +
        edgeSide q 2 z • q 1 := by
      rw [← sub_eq_zero, ← neg_eq_zero, ← h2, ← h3]
      simp only [smul_sub, add_smul]
      abel
    rw [Fin.sum_univ_three]
    simp only [div_eq_inv_mul, mul_smul, ← smul_add, Fin.isValue, zero_add, Fin.reduceAdd]
    rw [← h4, smul_smul, inv_mul_cancel₀ hD, one_smul]
  rw [h1]
  refine (convex_convexHull ℝ _).sum_mem (fun i _ => hw i) ?_
    fun i _ => subset_convexHull ℝ _ (mem_range_self _)
  rw [← Finset.sum_div, Fin.sum_univ_three, sum_edgeSide, div_self hD]

/-- A point that is not on the boundary of a triangle is in the triangle if and only if it is
strictly on the inner side of the three edges. -/
theorem mem_convexHull_iff_of_notMem_polygon (hD : doubleArea q ≠ 0) (hz : z ∉ polygon q) :
    z ∈ convexHull ℝ (range q) ↔ ∀ i, 0 < edgeSide q i z * doubleArea q := by
  refine ⟨fun h i => ?_, mem_convexHull_of_edgeSide_mul_pos⟩
  have h0 := edgeSide_mul_nonneg h
  refine (h0 i).lt_of_ne' (mul_ne_zero (fun hi => ?_) hD)
  have h1 : 0 ≤ edgeSide q (i + 1) z * edgeSide q (i + 2) z := by
    have h2 := mul_nonneg (h0 (i + 1)) (h0 (i + 2))
    rw [mul_mul_mul_comm] at h2
    exact nonneg_of_mul_nonneg_left h2 (mul_self_pos.2 hD)
  rcases h1.lt_or_eq with h1 | h1
  · exact edgeSide_ne_zero_of_mul_pos hz i h1 hi
  · have hvert (j : Fin 3) : z ≠ q j := fun h => hz (h ▸ mem_polygon.2 ⟨j, left_mem_segment ℝ _ _⟩)
    have h2 := sum_edgeSide_smul q z
    have h3 := sum_edgeSide q z
    have h4 (j : Fin 3) {r : ℝ} (hr : r • (q j - z) = 0) : r = 0 :=
      (smul_eq_zero.1 hr).resolve_right (sub_ne_zero.2 (hvert j).symm)
    refine hD ?_
    rw [← h3]
    rcases mul_eq_zero.1 h1.symm with h5 | h5 <;>
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, zero_add,
        Fin.reduceAdd] at hi h5 <;> rw [hi, h5] at h2 ⊢ <;>
        simp only [zero_smul, zero_add, add_zero] at h2 ⊢ <;> exact h4 _ h2

/-- A point of a triangle that is not on the boundary is an interior point. -/
theorem mem_interior_convexHull_of_notMem_polygon (hD : doubleArea q ≠ 0) (hz : z ∉ polygon q)
    (h : z ∈ convexHull ℝ (range q)) : z ∈ interior (convexHull ℝ (range q)) := by
  refine mem_interior.2 ⟨{w | ∀ i, 0 < edgeSide q i w * doubleArea q},
    fun w hw => mem_convexHull_of_edgeSide_mul_pos hw, ?_,
    (mem_convexHull_iff_of_notMem_polygon hD hz).1 h⟩
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const ((continuous_edgeSide q i).mul continuous_const)

/-- The crossing index of a triangle at a point of the triangle that is not on the boundary is the
sign of the signed area. -/
theorem crossingIndex_triangle_of_mem (hD : doubleArea q ≠ 0) (hz : z ∉ polygon q)
    (h : z ∈ convexHull ℝ (range q)) : crossingIndex q z = SignType.sign (doubleArea q) := by
  have h1 := (mem_convexHull_iff_of_notMem_polygon hD hz).1 h
  rw [crossingIndex_triangle hz]
  rcases lt_or_gt_of_ne hD with h2 | h2
  · have h3 (i : Fin 3) : edgeSide q i z < 0 := by
      by_contra! hcon
      exact (h1 i).not_ge (mul_nonpos_of_nonneg_of_nonpos hcon h2.le)
    rw [ite_eq_right fun h => (h 0).not_gt (h3 0), ite_eq_left h3, sign_neg h2]
    rfl
  · rw [ite_eq_left fun i => pos_of_mul_pos_left (h1 i) h2.le, sign_pos h2]
    rfl

/-- The crossing index of a triangle is zero outside of the triangle. -/
theorem crossingIndex_triangle_of_notMem (hz : z ∉ polygon q) (h : z ∉ convexHull ℝ (range q)) :
    crossingIndex q z = 0 := by
  have h3 := sum_edgeSide q z
  rw [crossingIndex_triangle hz, ite_eq_right, ite_eq_right]
  · intro h1
    have h2 : doubleArea q < 0 := by linarith [h1 0, h1 1, h1 2]
    exact h (mem_convexHull_of_edgeSide_mul_pos fun i => mul_pos_of_neg_of_neg (h1 i) h2)
  · intro h1
    have h2 : 0 < doubleArea q := by linarith [h1 0, h1 1, h1 2]
    exact h (mem_convexHull_of_edgeSide_mul_pos fun i => mul_pos (h1 i) h2)

end TopComb.Planar
