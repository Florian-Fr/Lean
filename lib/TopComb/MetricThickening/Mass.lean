module

public import TopComb.MetricThickening.Wasserstein

@[expose] public section

/-!
# Support separation in the Wasserstein metric

A positive mass cannot disappear without nearby mass in a nearby law. Consequently
the condition that a support avoids a fixed open ball is closed.
-/

noncomputable section

open Finsupp Finset Set

namespace TopComb.FiniteProbability

variable {X : Type*} [MetricSpace X]

/-- A transport distance smaller than the cost of moving one atom out of a ball
forces the second law to have an atom in that ball. -/
theorem exists_mem_support_dist_lt {μ ν : FiniteProbability X} {y : X} {ε : ℝ}
    (h : dist μ ν < μ.weights y * ε) : ∃ z ∈ ν.weights.support, dist y z < ε := by
  classical
  have hp : 0 < μ.weights y * ε := dist_nonneg.trans_lt h
  have hε : 0 < ε := pos_of_mul_pos_right hp (μ.nonneg y)
  have hy : y ∈ μ.weights.support := Finsupp.mem_support_iff.mpr (by
    intro hz
    simp [hz] at hp)
  by_contra hn
  have hfar : ∀ z ∈ ν.weights.support, ε ≤ dist y z := by
    simpa only [not_exists, not_and, not_lt] using hn
  have hν : linearExt (fun z => max 0 (ε - dist y z)) ν = 0 := by
    apply Finset.sum_eq_zero
    intro z hz
    simp only [max_eq_left (sub_nonpos.mpr (hfar z hz)), mul_zero]
  have hμ : μ.weights y * ε ≤ linearExt (fun z => max 0 (ε - dist y z)) μ := by
    simpa only [dist_self, sub_zero, max_eq_right hε.le, linearExt, Finsupp.sum] using
      (Finset.single_le_sum (f := fun z => μ.weights z * max 0 (ε - dist y z))
        (fun z _ => mul_nonneg (μ.nonneg z) (le_max_left _ _)) hy)
  have hd := linearExt_sub_le_dist (lipschitzWith_bump y ε) μ ν
  rw [hν, sub_zero] at hd
  exact (not_lt_of_ge (hμ.trans hd)) h

/-- Avoiding an open ball is a closed condition on a finite law's support. -/
theorem isClosed_support_avoid_ball (x : X) (ε : ℝ) :
    IsClosed {μ : FiniteProbability X | ∀ y ∈ μ.weights.support, ε ≤ dist y x} := by
  classical
  apply isOpen_compl_iff.mp
  rw [Metric.isOpen_iff]
  intro μ hμ
  obtain ⟨y, hy, hyx⟩ : ∃ y ∈ μ.weights.support, dist y x < ε := by
    simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le, exists_prop] using hμ
  have hmass : 0 < μ.weights y := lt_of_le_of_ne (μ.nonneg y)
    (Ne.symm (Finsupp.mem_support_iff.mp hy))
  refine ⟨μ.weights y * (ε - dist y x), mul_pos hmass (sub_pos.mpr hyx), ?_⟩
  intro ν hν
  obtain ⟨z, hz, hzy⟩ := exists_mem_support_dist_lt
    (μ := μ) (ν := ν) (y := y) (ε := ε - dist y x)
    (by simpa only [Metric.mem_ball, dist_comm ν μ] using hν)
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall]
  refine ⟨z, hz, ?_⟩
  have htri := dist_triangle z y x
  rw [dist_comm z y] at htri
  exact not_le_of_gt (by linarith)

end TopComb.FiniteProbability
