module

public import ReayThrackles.Thrackle.PlanarAlgebra
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# Half-plane regions for obstructed endpoint selection

The open left half-plane of an oriented segment, together with the backward ray at its first
endpoint, is convex. The corresponding regions at opposite endpoints are disjoint. These are
the separating regions in the edge argument of Theorem 4.3 of arXiv:1608.04279.
-/

noncomputable section

namespace ReayThrackles

/-- The open left half-plane of `u → v`, together with the backward ray starting at `u`. -/
def LeftRegion (u v : PlanarPoint) : Set PlanarPoint :=
  {x | 0 < planeCross (v - u) (x - u) ∨
    ∃ t : ℝ, t ≤ 0 ∧ x - u = t • (v - u)}

@[simp]
lemma mem_leftRegion_self (u v : PlanarPoint) : u ∈ LeftRegion u v := by
  exact Or.inr ⟨0, le_rfl, by simp⟩

/-- Every point of the blocker region lies in the weak left half-plane. -/
lemma planeCross_nonneg_of_mem_leftRegion {u v x : PlanarPoint}
    (hx : x ∈ LeftRegion u v) : 0 ≤ planeCross (v - u) (x - u) := by
  rcases hx with hx | ⟨t, _, ht⟩
  · exact hx.le
  · simp [ht]

/-- The separating region at one endpoint is convex, including its boundary ray, as used in
the proof of Theorem 4.3 of arXiv:1608.04279. -/
theorem convex_leftRegion (u v : PlanarPoint) : Convex ℝ (LeftRegion u v) := by
  intro x hx y hy a b ha hb hab
  have hcomb : a • x + b • y - u = a • (x - u) + b • (y - u) := by
    calc
      _ = a • x + b • y - (a + b) • u := by rw [hab, one_smul]
      _ = _ := by module
  rcases hx with hx | ⟨s, hs, hxs⟩ <;> rcases hy with hy | ⟨t, ht, hyt⟩
  · apply Or.inl
    rw [hcomb, planeCross_add_right, planeCross_smul_right, planeCross_smul_right]
    rcases eq_or_lt_of_le ha with rfl | ha
    · have hb1 : b = 1 := by linarith
      simpa [hb1] using hy
    · exact add_pos_of_pos_of_nonneg (mul_pos ha hx) (mul_nonneg hb hy.le)
  · by_cases ha0 : a = 0
    · apply Or.inr
      refine ⟨b * t, mul_nonpos_of_nonneg_of_nonpos hb ht, ?_⟩
      rw [hcomb, ha0, zero_smul, zero_add, hyt, smul_smul]
    · apply Or.inl
      rw [hcomb, hyt, planeCross_add_right, planeCross_smul_right,
        planeCross_smul_right, planeCross_smul_right, planeCross_self]
      simpa using mul_pos (lt_of_le_of_ne ha (Ne.symm ha0)) hx
  · by_cases hb0 : b = 0
    · apply Or.inr
      refine ⟨a * s, mul_nonpos_of_nonneg_of_nonpos ha hs, ?_⟩
      rw [hcomb, hb0, zero_smul, add_zero, hxs, smul_smul]
    · apply Or.inl
      rw [hcomb, hxs, planeCross_add_right, planeCross_smul_right,
        planeCross_smul_right, planeCross_smul_right, planeCross_self]
      simpa using mul_pos (lt_of_le_of_ne hb (Ne.symm hb0)) hy
  · apply Or.inr
    refine ⟨a * s + b * t, add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hs)
      (mul_nonpos_of_nonneg_of_nonpos hb ht), ?_⟩
    rw [hcomb, hxs, hyt, smul_smul, smul_smul, add_smul]

/-- Reversing the oriented base segment negates its half-plane determinant. -/
lemma planeCross_reverse_base (u v x : PlanarPoint) :
    planeCross (u - v) (x - v) = -planeCross (v - u) (x - u) := by
  rw [show u - v = -(v - u) by abel, show x - v = (x - u) - (v - u) by abel,
    planeCross_neg_left, planeCross_sub_right, planeCross_self, sub_zero]

/-- The separating regions at opposite endpoints are disjoint.
This is the separation argument for edges in Theorem 4.3 of arXiv:1608.04279. -/
theorem disjoint_leftRegion_swap {u v : PlanarPoint} (huv : u ≠ v) :
    Disjoint (LeftRegion u v) (LeftRegion v u) := by
  rw [Set.disjoint_left]
  intro x hx hy
  have hxnonneg := planeCross_nonneg_of_mem_leftRegion hx
  have hynonneg := planeCross_nonneg_of_mem_leftRegion hy
  rw [planeCross_reverse_base] at hynonneg
  have hxzero : planeCross (v - u) (x - u) = 0 := by linarith
  have hyzero : planeCross (u - v) (x - v) = 0 := by
    rw [planeCross_reverse_base, hxzero, neg_zero]
  obtain ⟨s, hs, hxs⟩ := hx.resolve_left (by simp [hxzero])
  obtain ⟨t, ht, hyt⟩ := hy.resolve_left (by simp [hyzero])
  have hst : (s + t) • (v - u) = (1 : ℝ) • (v - u) := by
    calc
      _ = s • (v - u) - t • (u - v) := by module
      _ = (x - u) - (x - v) := by rw [← hxs, ← hyt]
      _ = _ := by module
  have heq := smul_left_injective ℝ (sub_ne_zero.mpr huv.symm) hst
  linarith

/-- Weak left orientation and exclusion of the forward base ray imply region membership. -/
lemma mem_leftRegion_of_nonneg_of_not_pos_smul {u v x : PlanarPoint} (hvu : v ≠ u)
    (hcross : 0 ≤ planeCross (v - u) (x - u))
    (hforward : ∀ t : ℝ, 0 < t → x - u ≠ t • (v - u)) : x ∈ LeftRegion u v := by
  rcases eq_or_lt_of_le hcross with hzero | hpos
  · obtain ⟨t, ht⟩ := exists_smul_eq_of_planeCross_eq_zero
      (sub_ne_zero.mpr hvu) hzero.symm
    refine Or.inr ⟨t, ?_, ht⟩
    exact le_of_not_gt (fun h => hforward t h ht)
  · exact Or.inl hpos

/-- A finite hull lies in the separating region if its vertices lie weakly to the left and
none lies on the positive base ray. This is the containment used in the edge argument of
Theorem 4.3 of arXiv:1608.04279. -/
theorem convexHull_subset_leftRegion {P : Finset PlanarPoint} {u v : PlanarPoint}
    (hvu : v ≠ u) (hcross : ∀ x ∈ P, 0 ≤ planeCross (v - u) (x - u))
    (hforward : ∀ x ∈ P, ∀ t : ℝ, 0 < t → x - u ≠ t • (v - u)) :
    convexHull ℝ (P : Set PlanarPoint) ⊆ LeftRegion u v := by
  apply convexHull_min _ (convex_leftRegion u v)
  intro x hx
  exact mem_leftRegion_of_nonneg_of_not_pos_smul hvu (hcross x hx) (hforward x hx)

/-- The unique-intersection hypotheses at the endpoints exclude all forward-ray vertices.
This gives the blocker containment used for Theorem 4.3 of arXiv:1608.04279. -/
theorem convexHull_subset_leftRegion_of_nonincidence {P : Finset PlanarPoint}
    {u v : PlanarPoint} (hu : u ∈ P) (hvu : v ≠ u)
    (hv : v ∉ convexHull ℝ (P : Set PlanarPoint))
    (hcross : ∀ x ∈ P, 0 ≤ planeCross (v - u) (x - u))
    (havoid : ∀ x ∈ P, x ≠ u → x ∉ segment ℝ u v) :
    convexHull ℝ (P : Set PlanarPoint) ⊆ LeftRegion u v := by
  apply convexHull_subset_leftRegion hvu hcross
  intro x hx t ht heq
  have hxu : x ≠ u := by
    intro he
    apply smul_ne_zero ht.ne' (sub_ne_zero.mpr hvu)
    rw [← heq, he, sub_self]
  by_cases ht1 : t ≤ 1
  · apply havoid x hx hxu
    rw [segment_eq_image']
    refine ⟨t, ⟨ht.le, ht1⟩, ?_⟩
    change u + t • (v - u) = x
    rw [← heq]
    abel
  · apply hv
    apply segment_subset_convexHull hu hx
    rw [segment_eq_image']
    refine ⟨t⁻¹, ⟨inv_nonneg.mpr ht.le, (inv_le_one₀ ht).mpr (le_of_not_ge ht1)⟩, ?_⟩
    change u + t⁻¹ • (x - u) = v
    rw [heq, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    abel

end ReayThrackles
