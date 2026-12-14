module

public import TopComb.MetricThickening.Wasserstein

@[expose] public section

/-!
# Support separation in the Wasserstein metric

A positive mass cannot disappear without nearby mass in a nearby law. Consequently
the condition that a support avoids a fixed open ball is closed, and a law keeps at least as many
support points under small perturbations (`isOpen_lt_card_support`).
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

/-- Under a small perturbation, a law keeps at least as many support points. -/
theorem isOpen_lt_card_support (k : ℕ) :
    IsOpen {μ : FiniteProbability X | k < μ.weights.support.card} := by
  classical
  refine Metric.isOpen_iff.mpr fun μ hμ => ?_
  set s := μ.weights.support
  have hs : s.Nonempty := μ.support_nonempty
  -- a separation `η` of the support and the least mass `w`
  obtain ⟨η, hη, hsep⟩ : ∃ η > 0, ∀ x ∈ s, ∀ y ∈ s, x ≠ y → η ≤ dist x y := by
    by_cases h : s.offDiag.Nonempty
    · refine ⟨s.offDiag.inf' h fun p => dist p.1 p.2, ?_, fun x hx y hy hxy => ?_⟩
      · obtain ⟨p, hp, hpe⟩ := s.offDiag.exists_mem_eq_inf' h fun p => dist p.1 p.2
        rw [hpe]
        exact dist_pos.mpr (Finset.mem_offDiag.mp hp).2.2
      · exact Finset.inf'_le (fun p : X × X => dist p.1 p.2) (b := (x, y))
          (Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩)
    · exact ⟨1, one_pos, fun x hx y hy hxy =>
        (h ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩⟩).elim⟩
  have hw : 0 < s.inf' hs μ.weights := by
    obtain ⟨x, hx, hxe⟩ := s.exists_mem_eq_inf' hs μ.weights
    rw [hxe]
    exact lt_of_le_of_ne (μ.nonneg x) (Ne.symm (Finsupp.mem_support_iff.mp hx))
  refine ⟨s.inf' hs μ.weights * (η / 2), mul_pos hw (half_pos hη), fun ν hν => ?_⟩
  have hnear (x : X) (hx : x ∈ s) : ∃ z ∈ ν.weights.support, dist x z < η / 2 := by
    refine FiniteProbability.exists_mem_support_dist_lt (μ := μ) ?_
    rw [dist_comm]
    exact (Metric.mem_ball.mp hν).trans_le
      (mul_le_mul_of_nonneg_right (Finset.inf'_le _ hx) (half_pos hη).le)
  choose! g hg hgd using hnear
  refine hμ.trans_le (Finset.card_le_card_of_injOn g (fun x hx => hg x hx) ?_)
  intro x hx y hy hxy
  by_contra hne
  have h1 := hgd x hx
  have h2 := hgd y hy
  have h3 := hsep x hx y hy hne
  have h4 := dist_triangle x (g x) y
  rw [hxy, dist_comm (g y) y] at h4
  rw [show g x = g y from hxy] at h1
  linarith

end TopComb.FiniteProbability
