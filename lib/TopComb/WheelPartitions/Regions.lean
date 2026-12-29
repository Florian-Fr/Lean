module

public import TopComb.WheelPartitions.Axes

/-!
# Geometric descriptions of the triangles and exterior cells
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

namespace TopComb.WheelPartitions.Cobweb

variable {μ : Measure Plane} {u : Idx → Plane} {b : Idx → ℝ}

variable {r : Four} {i : Idx} {w : Plane} {e : Idx → Plane}

theorem side_combo (i : Idx) (p q : Plane) {s t : ℝ} (h : s + t = 1) :
    side u b i (s • p + t • q) = s * side u b i p + t * side u b i q := by
  simp only [side, inner_add_right, real_inner_smul_right]
  linear_combination (b i) * h

theorem gauge_combo (i : Idx) (p q : Plane) {s t : ℝ} (h : s + t = 1) :
    gauge u b r i (s • p + t • q) = s * gauge u b r i p + t * gauge u b r i q := by
  simp only [gauge, side_combo _ _ _ h, div_eq_mul_inv]
  ring

theorem convex_sector : Convex ℝ (sector u b i) := by
  intro p hp q hq s t hs ht h
  constructor
  · rw [side_combo _ _ _ h]
    exact add_nonneg (mul_nonneg hs hp.1) (mul_nonneg ht hq.1)
  · rw [side_combo _ _ _ h]
    exact add_nonneg (mul_nonneg hs hp.2) (mul_nonneg ht hq.2)

theorem convex_triangle : Convex ℝ (triangle u b r i) := by
  intro p hp q hq s t hs ht h
  refine ⟨convex_sector hp.1 hq.1 hs ht h, hp.2.1, hp.2.2.1, ?_⟩
  rw [gauge_combo _ _ _ h]
  linarith [mul_le_mul_of_nonneg_left hp.2.2.2 hs, mul_le_mul_of_nonneg_left hq.2.2.2 ht]

theorem convex_exterior : Convex ℝ (exterior u b r i) := by
  intro p hp q hq s t hs ht h
  refine ⟨convex_sector hp.1 hq.1 hs ht h, ?_⟩
  rw [gauge_combo _ _ _ h]
  linarith [mul_le_mul_of_nonneg_left hp.2 hs, mul_le_mul_of_nonneg_left hq.2 ht]

theorem barycentric {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h : s+t ≤ 1)
    (w p q : Plane) :
    (1-s-t) • w + s • p + t • q ∈ convexHull ℝ {w, p, q} := by
  let v : Fin 3 → Plane := ![w, p, q]
  let a : Fin 3 → ℝ := ![1-s-t, s, t]
  have ha : ∀ i ∈ Finset.univ, 0 ≤ a i := by
    intro i _
    fin_cases i
    · exact show 0 ≤ 1-s-t by linarith
    · exact hs
    · exact ht
  have hb : ∑ i, a i = 1 := by rw [Fin.sum_univ_three]; exact show 1-s-t+s+t=1 by ring
  have hv (i) (_ : i ∈ Finset.univ) : v i ∈ convexHull ℝ {w, p, q} := by
    apply subset_convexHull
    fin_cases i <;> simp [v]
  simpa [a, v, Fin.sum_univ_three] using (convex_convexHull ℝ {w, p, q}).sum_mem ha hb hv

theorem Axes.triangle_eq (h : Axes u b w e) (hr : ∀ i, 0 < r i) (i : Idx) :
    triangle u b r i =
      convexHull ℝ {w, w + r i • e i, w + r (i+1) • e (i+1)} := by
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ convex_triangle)
  · rintro p ⟨⟨ha, hb⟩, _, _, hg⟩
    have hm := barycentric (div_nonneg ha (hr i).le) (div_nonneg hb (hr (i+1)).le) hg
      w (w + r i • e i) (w + r (i+1) • e (i+1))
    rw [smul_add, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ (hr _).ne',
      div_mul_cancel₀ _ (hr _).ne'] at hm
    convert hm using 1
    conv_lhs => rw [← h.reconstruct i p]
    module
  · have hm (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hm : s/r i + t/r (i+1) ≤ 1) :
        w + s • e i + t • e (i+1) ∈ triangle u b r i := by
      simp only [triangle, sector, mem_ofPred_eq, gauge, (h.eval i s t).1, (h.eval i s t).2]
      exact ⟨⟨hs, ht⟩, hr _, hr _, hm⟩
    rintro p (rfl | rfl | rfl)
    · simpa using hm 0 0 le_rfl le_rfl (by simp)
    · simpa using hm _ 0 (hr i).le le_rfl (by simp [(hr i).ne'])
    · simpa using hm 0 _ le_rfl (hr (i+1)).le (by simp [(hr (i+1)).ne'])

/-- Exterior in the ray coordinates of Section 4 of arXiv:2612.18899. -/
def outer (w : Plane) (e : Idx → Plane) (r : Four) (i : Idx) : Set Plane :=
  {p | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ 1 ≤ s/r i + t/r (i+1) ∧
    w + s • e i + t • e (i+1) = p}

theorem Axes.exterior_eq (h : Axes u b w e) (r : Four) (i : Idx) :
    exterior u b r i = outer w e r i := by
  ext p
  constructor
  · rintro ⟨⟨hs, ht⟩, hg⟩
    exact ⟨_, _, hs, ht, hg, h.reconstruct i p⟩
  · rintro ⟨s, t, hs, ht, hg, rfl⟩
    simp only [exterior, sector, mem_ofPred_eq, gauge, (h.eval i s t).1, (h.eval i s t).2]
    exact ⟨⟨hs, ht⟩, hg⟩

end TopComb.WheelPartitions.Cobweb
