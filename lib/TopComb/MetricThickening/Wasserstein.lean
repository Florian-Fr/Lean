module

public import TopComb.MetricThickening.GluingCost
public import Mathlib.Topology.MetricSpace.Isometry

@[expose] public section

/-!
# The Wasserstein metric on finite probability laws

Finite gluing gives the triangle inequality. One-Lipschitz functions supported near
a single atom distinguish different finite laws, giving separation.
-/

noncomputable section

open Finsupp Finset

namespace TopComb.FiniteProbability

variable {X : Type*} [MetricSpace X]

theorem wasserstein1_triangle (μ ν ξ : FiniteProbability X) :
    wasserstein1 μ ξ ≤ wasserstein1 μ ν + wasserstein1 ν ξ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨π, hπ⟩ := exists_cost_lt (μ := μ) (ν := ν)
    (by linarith : wasserstein1 μ ν < wasserstein1 μ ν + ε / 2)
  obtain ⟨σ, hσ⟩ := exists_cost_lt (μ := ν) (ν := ξ)
    (by linarith : wasserstein1 ν ξ < wasserstein1 ν ξ + ε / 2)
  have h := (wasserstein1_le_cost (π.glue σ)).trans (π.cost_glue_le σ)
  linarith

theorem exists_pos_le_dist (s : Finset X) (x : X) :
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ s, y ≠ x → r ≤ dist x y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert y s _ ih =>
    obtain ⟨r, hr, hs⟩ := ih
    by_cases hy : y = x
    · refine ⟨r, hr, ?_⟩
      intro z hz hzx
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact (hzx hy).elim
      · exact hs z hz hzx
    · refine ⟨min r (dist x y), lt_min hr (dist_pos.mpr (Ne.symm hy)), ?_⟩
      intro z hz hzx
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hs z hz hzx)

/-- A one-Lipschitz cone over a point. -/
theorem lipschitzWith_bump (x : X) (r : ℝ) :
    LipschitzWith 1 (fun y => max 0 (r - dist x y)) := by
  apply LipschitzWith.const_max
  apply LipschitzWith.of_le_add
  intro a b
  have h := dist_triangle x a b
  linarith

theorem linearExt_bump (μ : FiniteProbability X) (x : X) {r : ℝ} (hr : 0 ≤ r)
    (hs : ∀ y ∈ μ.weights.support, y ≠ x → r ≤ dist x y) :
    linearExt (fun y => max 0 (r - dist x y)) μ = μ.weights x * r := by
  unfold linearExt
  rw [Finsupp.sum_eq_single x]
  · simp [max_eq_right hr]
  · intro y hy hyx
    dsimp only
    rw [max_eq_left (sub_nonpos.mpr (hs y (Finsupp.mem_support_iff.mpr hy) hyx)), mul_zero]
  · simp

theorem eq_of_wasserstein1_eq_zero {μ ν : FiniteProbability X}
    (h : wasserstein1 μ ν = 0) : μ = ν := by
  classical
  apply ext
  ext x
  obtain ⟨r, hr, hs⟩ := exists_pos_le_dist (μ.weights.support ∪ ν.weights.support) x
  have hμ := linearExt_bump μ x hr.le fun y hy => hs y (Finset.mem_union_left _ hy)
  have hν := linearExt_bump ν x hr.le fun y hy => hs y (Finset.mem_union_right _ hy)
  have h₁ := linearExt_sub_le_wasserstein1 (lipschitzWith_bump x r) μ ν
  have h₂ := linearExt_sub_le_wasserstein1 (lipschitzWith_bump x r) ν μ
  rw [hμ, hν, h] at h₁
  rw [hμ, hν, wasserstein1_comm ν μ, h] at h₂
  nlinarith

/-- The primal first Wasserstein metric, for an arbitrary metric base space. -/
instance : MetricSpace (FiniteProbability X) where
  dist := wasserstein1
  dist_self := wasserstein1_self
  dist_comm := wasserstein1_comm
  dist_triangle := wasserstein1_triangle
  eq_of_dist_eq_zero := eq_of_wasserstein1_eq_zero

theorem dist_eq_wasserstein1 (μ ν : FiniteProbability X) : dist μ ν = wasserstein1 μ ν := rfl

theorem dist_le_cost {μ ν : FiniteProbability X} (π : Coupling μ ν) : dist μ ν ≤ π.cost :=
  wasserstein1_le_cost π

theorem linearExt_sub_le_dist {f : X → ℝ} (hf : LipschitzWith 1 f)
    (μ ν : FiniteProbability X) : linearExt f μ - linearExt f ν ≤ dist μ ν :=
  linearExt_sub_le_wasserstein1 hf μ ν

theorem dist_dirac (x y : X) : dist (dirac x) (dirac y) = dist x y := by
  apply le_antisymm
  · refine (dist_le_cost (Coupling.prod (dirac x) (dirac y))).trans_eq ?_
    rw [Coupling.cost, Coupling.sum_eq]
    simp
  · simpa [dist_comm] using linearExt_sub_le_dist (LipschitzWith.dist_right y) (dirac x) (dirac y)

/-- Dirac masses preserve the distance of the base space. -/
theorem isometry_dirac : Isometry (dirac (X := X)) := Isometry.of_dist_eq dist_dirac

theorem lipschitzWith_map {Y : Type*} [MetricSpace Y] (f : X → Y)
    (hf : ∀ x y, dist (f x) (f y) ≤ dist x y) : LipschitzWith 1 (map f) :=
  LipschitzWith.mk_one (wasserstein1_map_le f hf)

end TopComb.FiniteProbability
