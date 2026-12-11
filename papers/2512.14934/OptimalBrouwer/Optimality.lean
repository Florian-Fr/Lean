module

public import OptimalBrouwer.Simplex

@[expose] public section

/-!
# Sharpness of the discontinuous Brouwer bound

For a centered unit regular simplex, at least one vertex has nonnegative
inner product with any given point. Sending the point to a negative scaled
copy of such a vertex moves it by at least the scale. The image has diameter
at most the simplex edge length times that scale.

The scale `ε / R n` lies in the unit ball precisely in the intended range
`ε ≤ R n`. Above that range the same construction with scale `1` gives the
sharp displacement threshold `1`.
-/

noncomputable section

open Set Metric
open scoped BigOperators RealInnerProductSpace

namespace OptimalBrouwer

/-- A centered simplex always has a vertex making a nonobtuse angle with a
prescribed vector. Choosing any such vertex suffices; no continuity of the
choice is required. -/
theorem exists_nonneg_inner_unitSimplexVertex (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃ i : Fin (n + 1), 0 ≤ ⟪x, unitSimplexVertex n i⟫ := by
  by_contra! h
  have hs : (∑ i : Fin (n + 1), ⟪x, unitSimplexVertex n i⟫) < 0 :=
    Finset.sum_neg (fun i _ => h i) Finset.univ_nonempty
  rw [← inner_sum, sum_unitSimplexVertex, inner_zero_right] at hs
  exact lt_irrefl 0 hs

/-- The scaled negative-simplex construction has a global image-diameter
bound and moves every point by at least its scale. -/
theorem exists_simplex_map {n : ℕ} (hn : 1 ≤ n) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∃ f : Ball n → Ball n,
      (∀ x y, dist (f x) (f y) ≤ c * R n) ∧ ∀ x, c ≤ dist x (f x) := by
  choose i hi using fun x : Ball n => exists_nonneg_inner_unitSimplexVertex n x.val
  let f : Ball n → Ball n := fun x =>
    ⟨-(c • unitSimplexVertex n (i x)), by
      rw [mem_closedBall_zero_iff, norm_neg, norm_smul, norm_unitSimplexVertex hn,
        mul_one, Real.norm_eq_abs, abs_of_nonneg hc0]
      exact hc1⟩
  refine ⟨f, ?_, ?_⟩
  · intro x y
    change dist (-(c • unitSimplexVertex n (i x))) (-(c • unitSimplexVertex n (i y))) ≤ _
    rw [dist_neg_neg, dist_smul₀, Real.norm_eq_abs, abs_of_nonneg hc0]
    exact mul_le_mul_of_nonneg_left (dist_unitSimplexVertex_le hn (i x) (i y)) hc0
  · intro x
    change c ≤ dist x.val (-(c • unitSimplexVertex n (i x)))
    rw [dist_eq_norm, sub_neg_eq_add]
    apply (sq_le_sq₀ hc0 (norm_nonneg _)).mp
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0,
      norm_unitSimplexVertex hn, mul_one, real_inner_smul_right]
    nlinarith [sq_nonneg ‖x.val‖, mul_nonneg hc0 (hi x)]

/-- The Optimality Result in the intended range `0 < ε ≤ R n`. -/
theorem optimality {n : ℕ} (hn : 1 ≤ n) {ε ε' : ℝ}
    (hε : 0 < ε) (hεR : ε ≤ R n) (hε' : ε' < ε / R n) :
    ∃ f : Ball n → Ball n, IsEpsContinuous ε f ∧ ∀ x, ε' < dist x (f x) := by
  have hR := R_pos hn
  obtain ⟨f, hdiam, hmove⟩ := exists_simplex_map hn
    (div_nonneg hε.le hR.le) ((div_le_one hR).2 hεR)
  refine ⟨f, isEpsContinuous_of_dist_le ?_, fun x => hε'.trans_le (hmove x)⟩
  intro x y
  simpa only [div_mul_cancel₀ ε hR.ne'] using hdiam x y

/-- Above the simplex threshold, displacement `1` is attained uniformly. -/
theorem optimality_of_R_le {n : ℕ} (hn : 1 ≤ n) {ε ε' : ℝ}
    (hεR : R n ≤ ε) (hε' : ε' < 1) :
    ∃ f : Ball n → Ball n, IsEpsContinuous ε f ∧ ∀ x, ε' < dist x (f x) := by
  obtain ⟨f, hdiam, hmove⟩ := exists_simplex_map hn zero_le_one le_rfl
  refine ⟨f, isEpsContinuous_of_dist_le ?_, fun x => hε'.trans_le (hmove x)⟩
  intro x y
  exact (by simpa only [one_mul] using hdiam x y : dist (f x) (f y) ≤ R n).trans hεR

end OptimalBrouwer
