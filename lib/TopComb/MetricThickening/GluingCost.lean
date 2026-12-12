module

public import TopComb.MetricThickening.Gluing
public import TopComb.MetricThickening.Cost
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The triangle inequality for finite transport cost

The joint law of three coordinates has the original two couplings as adjacent
marginals. The triangle inequality in the base space bounds its outer cost.
-/

noncomputable section

open Finsupp Finset

namespace TopComb.FiniteProbability.Coupling

variable {X Y Z : Type*} {μ : FiniteProbability X} {ν : FiniteProbability Y}
  {ξ : FiniteProbability Z}

theorem triple_sum_fst (π : Coupling μ ν) (σ : Coupling ν ξ) (f : X × Y → ℝ) :
    (∑ x ∈ μ.weights.support, ∑ y ∈ ν.weights.support, ∑ z ∈ ξ.weights.support,
      (π.weights (x, y) * σ.weights (y, z) / ν.weights y) * f (x, y)) =
      π.weights.sum (fun p t => t * f p) := by
  rw [π.sum_eq]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y hy
  calc
    _ = (π.weights (x, y) / ν.weights y * f (x, y)) *
        ∑ z ∈ ξ.weights.support, σ.weights (y, z) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ = π.weights (x, y) * f (x, y) := by
      rw [σ.row_sum]
      have hν := Finsupp.mem_support_iff.mp hy
      field_simp

theorem triple_sum_snd (π : Coupling μ ν) (σ : Coupling ν ξ) (f : Y × Z → ℝ) :
    (∑ x ∈ μ.weights.support, ∑ y ∈ ν.weights.support, ∑ z ∈ ξ.weights.support,
      (π.weights (x, y) * σ.weights (y, z) / ν.weights y) * f (y, z)) =
      σ.weights.sum (fun p t => t * f p) := by
  rw [σ.sum_eq, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  calc
    _ = (∑ x ∈ μ.weights.support, π.weights (x, y)) *
        (σ.weights (y, z) / ν.weights y * f (y, z)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = σ.weights (y, z) * f (y, z) := by
      rw [π.col_sum]
      have hν := Finsupp.mem_support_iff.mp hy
      field_simp

theorem sum_glue (π : Coupling μ ν) (σ : Coupling ν ξ) (f : X × Z → ℝ) :
    (π.glue σ).weights.sum (fun p t => t * f p) =
      ∑ x ∈ μ.weights.support, ∑ y ∈ ν.weights.support, ∑ z ∈ ξ.weights.support,
        (π.weights (x, y) * σ.weights (y, z) / ν.weights y) * f (x, z) := by
  rw [(π.glue σ).sum_eq]
  simp_rw [weights_glue, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  exact Finset.sum_comm

/-- Gluing does not increase the sum of the two adjacent transport costs. -/
theorem cost_glue_le {X : Type*} [MetricSpace X] {μ ν ξ : FiniteProbability X}
    (π : Coupling μ ν) (σ : Coupling ν ξ) : (π.glue σ).cost ≤ π.cost + σ.cost := by
  rw [cost, sum_glue]
  calc
    _ ≤ ∑ x ∈ μ.weights.support, ∑ y ∈ ν.weights.support, ∑ z ∈ ξ.weights.support,
        (π.weights (x, y) * σ.weights (y, z) / ν.weights y) *
          (dist x y + dist y z) := by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro y _
      apply Finset.sum_le_sum
      intro z _
      exact mul_le_mul_of_nonneg_left (dist_triangle x y z)
        (div_nonneg (mul_nonneg (π.nonneg _) (σ.nonneg _)) (ν.nonneg y))
    _ = π.cost + σ.cost := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [triple_sum_fst π σ (fun p => dist p.1 p.2),
        triple_sum_snd π σ (fun p => dist p.1 p.2)]
      rfl

end TopComb.FiniteProbability.Coupling
