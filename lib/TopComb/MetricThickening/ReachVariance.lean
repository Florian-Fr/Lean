module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Distances from a simplex to the projection of its barycenter

For the projection step in Lemma 3.3 of arXiv:1709.02492 we use a weighted second moment
about the projected point. Averaging the normal inequality gives a lower bound for this
moment. Expanding squared distances to a fixed vertex then bounds the distance from the
vertex to the projection. These estimates apply to strict and closed Rips simplices.
-/

@[expose] public section

namespace TopComb.MetricThickening

open Finset

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : Finset ι} {w : ι → ℝ} {x : ι → E} {z p : E} {r τ : ℝ}

private theorem weighted_inner (hw1 : ∑ i ∈ s, w i = 1) (hz : ∑ i ∈ s, w i • x i = z)
    (p y : E) : ∑ i ∈ s, w i * inner ℝ (x i - p) y = inner ℝ (z - p) y := by
  simp only [← real_inner_smul_left, ← sum_inner, smul_sub, sum_sub_distrib, ← sum_smul,
    hw1, hz, one_smul]

private theorem secondMoment_le (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hz : ∑ i ∈ s, w i • x i = z) (p y : E) (hd : ∀ i ∈ s, dist (x i) y ≤ r) :
    (∑ i ∈ s, w i * dist (x i) p ^ 2) - 2 * inner ℝ (z - p) (y - p) + dist y p ^ 2 ≤
      r ^ 2 := by
  calc
    _ = ∑ i ∈ s, (w i * dist (x i) p ^ 2 - 2 * (w i * inner ℝ (x i - p) (y - p)) +
        w i * dist y p ^ 2) := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, weighted_inner hw1 hz,
        hw1, one_mul]
    _ = ∑ i ∈ s, w i * dist (x i) y ^ 2 := by
      refine sum_congr rfl fun i _ ↦ ?_
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, ← sub_sub_sub_cancel_right (x i) y p,
        norm_sub_sq_real (x i - p) (y - p)]
      ring
    _ ≤ ∑ i ∈ s, w i * r ^ 2 := sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (hd i hi) 2) (hw i hi)
    _ = _ := by rw [← sum_mul, hw1, one_mul]

omit [InnerProductSpace ℝ E] in
private theorem exists_smaller_radius (hs : s.Nonempty)
    (hd : ∀ i ∈ s, ∀ j ∈ s, dist (x i) (x j) < r) :
    ∃ a, 0 < a ∧ a < r ∧ ∀ i ∈ s, ∀ j ∈ s, dist (x i) (x j) ≤ a := by
  obtain ⟨⟨i, j⟩, hij, hmax⟩ := exists_max_image (s ×ˢ s)
    (fun q ↦ dist (x q.1) (x q.2)) (hs.product hs)
  obtain ⟨hi, hj⟩ := mem_product.mp hij
  obtain ⟨a, ha, har⟩ := exists_between (hd i hi j hj)
  exact ⟨a, dist_nonneg.trans_lt ha, har, fun k hk l hl ↦
    (hmax (k, l) (mem_product.mpr ⟨hk, hl⟩)).trans ha.le⟩

/-- The barycenter of a closed Rips simplex is within the scale of every vertex
(Lemma 3.2 of arXiv:1709.02492). -/
theorem dist_weightedMean_le (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hz : ∑ i ∈ s, w i • x i = z) (hd : ∀ i ∈ s, ∀ j ∈ s, dist (x i) (x j) ≤ r) :
    ∀ i ∈ s, dist (x i) z ≤ r := by
  intro i hi
  have h := secondMoment_le hw hw1 hz z (x i) fun j hj ↦ hd j hj i hi
  rw [sub_self, inner_zero_left, mul_zero, sub_zero] at h
  apply (sq_le_sq₀ dist_nonneg (dist_nonneg.trans (hd i hi i hi))).mp
  exact (le_add_of_nonneg_left (sum_nonneg fun j hj ↦
    mul_nonneg (hw j hj) (sq_nonneg _))).trans h

/-- The barycenter of a strict Rips simplex is strictly within the scale of every vertex
(Lemma 3.2 of arXiv:1709.02492). -/
theorem dist_weightedMean_lt (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hz : ∑ i ∈ s, w i • x i = z) (hd : ∀ i ∈ s, ∀ j ∈ s, dist (x i) (x j) < r) :
    ∀ i ∈ s, dist (x i) z < r := by
  intro i hi
  obtain ⟨_, _, har, h⟩ := exists_smaller_radius ⟨i, hi⟩ hd
  exact (dist_weightedMean_le hw hw1 hz h i hi).trans_lt har

private theorem secondMoment_lower (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hz : ∑ i ∈ s, w i • x i = z)
    (hball : ∀ i ∈ s, 2 * τ * inner ℝ (z - p) (x i - p) ≤ dist z p * dist (x i) p ^ 2) :
    2 * τ * dist z p ≤ ∑ i ∈ s, w i * dist (x i) p ^ 2 := by
  rcases (dist_nonneg (x := z) (y := p)).eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (sq_nonneg _)
  apply (mul_le_mul_iff_right₀ h).mp
  calc
    _ = 2 * τ * inner ℝ (z - p) (z - p) := by
      rw [real_inner_self_eq_norm_sq, dist_eq_norm]
      ring
    _ = ∑ i ∈ s, 2 * τ * (w i * inner ℝ (x i - p) (z - p)) := by
      rw [← mul_sum, weighted_inner hw1 hz]
    _ ≤ ∑ i ∈ s, dist z p * (w i * dist (x i) p ^ 2) := by
      refine sum_le_sum fun i hi ↦ ?_
      rw [real_inner_comm, mul_left_comm, mul_left_comm (dist z p)]
      exact mul_le_mul_of_nonneg_left (hball i hi) (hw i hi)
    _ = _ := (mul_sum _ _ _).symm

/-- The projection estimate of Lemma 3.3 of arXiv:1709.02492, for a closed simplex.
The exterior-ball inequality is expressed using the vector from the projection to the
barycenter, so it also applies when the two points coincide. -/
theorem dist_reach_le (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hz : ∑ i ∈ s, w i • x i = z) (hd : ∀ i ∈ s, ∀ j ∈ s, dist (x i) (x j) ≤ r)
    (hr : 0 < r) (hrt : r < τ) (ha : dist z p < τ)
    (hball : ∀ i ∈ s, 2 * τ * inner ℝ (z - p) (x i - p) ≤ dist z p * dist (x i) p ^ 2) :
    ∀ i ∈ s, dist (x i) p ≤ r := by
  intro i hi
  have hU := secondMoment_le hw hw1 hz p (x i) fun j hj ↦ hd j hj i hi
  have hL := secondMoment_lower hw hw1 hz hball
  have hτ := (hr.trans hrt).le
  have hsq : r ^ 2 ≤ 2 * τ ^ 2 := by
    linarith only [pow_le_pow_left₀ hr.le hrt.le 2, sq_nonneg τ]
  apply (sq_le_sq₀ dist_nonneg hr.le).mp
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr ha)).mp
  linarith only [mul_le_mul_of_nonneg_left hU hτ, mul_le_mul_of_nonneg_left hL hτ,
    hball i hi, mul_le_mul_of_nonneg_left hsq (dist_nonneg (x := z) (y := p))]

/-- The projection estimate of Lemma 3.3 of arXiv:1709.02492, for a strict simplex. -/
theorem dist_reach_lt (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hz : ∑ i ∈ s, w i • x i = z) (hd : ∀ i ∈ s, ∀ j ∈ s, dist (x i) (x j) < r)
    (_hr : 0 < r) (hrt : r < τ) (ha : dist z p < τ)
    (hball : ∀ i ∈ s, 2 * τ * inner ℝ (z - p) (x i - p) ≤ dist z p * dist (x i) p ^ 2) :
    ∀ i ∈ s, dist (x i) p < r := by
  intro i hi
  obtain ⟨_, ha0, har, h⟩ := exists_smaller_radius ⟨i, hi⟩ hd
  exact (dist_reach_le hw hw1 hz h ha0 (har.trans hrt) ha hball i hi).trans_lt har

end TopComb.MetricThickening
