module

public import TopComb.MetricThickening.FiniteProbability
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity.Core

@[expose] public section

/-!
# Existence and localization of Karcher means

For a finite law supported in an open ball of radius `r`, every global minimizer of the
Karcher function lies in the concentric open ball of radius `2 * r`. The center has strictly
smaller energy than any point at distance at least `2 * r`, by the triangle inequality and
positivity of the support weights. On a proper metric space, minimizing on the compact closed
ball of radius `2 * r` therefore gives a global minimizer.
-/

noncomputable section

open Metric TopComb

namespace MetricReconstruction

variable {X : Type*} [MetricSpace X]

/-- The Karcher function `F_μ(y) = Σ λᵢ d(y, xᵢ)²` of a finite law `μ = Σ λᵢ δ_{xᵢ}`. -/
def karcherFun (μ : FiniteProbability X) (y : X) : ℝ :=
  μ.linearExt fun x => dist y x ^ 2

theorem karcherFun_nonneg (μ : FiniteProbability X) (y : X) : 0 ≤ karcherFun μ y := by
  rw [karcherFun, ← FiniteProbability.linearExt_const 0 μ]
  exact FiniteProbability.linearExt_mono _ fun x _ => sq_nonneg _

/-- The Karcher function of a fixed finite law is continuous on any metric space. -/
theorem continuous_karcherFun_right (μ : FiniteProbability X) : Continuous (karcherFun μ) := by
  unfold karcherFun FiniteProbability.linearExt Finsupp.sum
  exact continuous_finsetSum _ fun x _ =>
    continuous_const.mul ((continuous_id.dist continuous_const).pow 2)

/-- If a point is strictly closer to every atom of a finite law, its Karcher energy is smaller. -/
theorem karcherFun_lt_of_forall_support_dist_lt {μ : FiniteProbability X} {y z : X}
    (h : ∀ x ∈ μ.weights.support, dist y x < dist z x) :
    karcherFun μ y < karcherFun μ z := by
  unfold karcherFun FiniteProbability.linearExt Finsupp.sum
  refine Finset.sum_lt_sum_of_nonempty μ.support_nonempty fun x hx => ?_
  have hpos : 0 < μ.weights x :=
    lt_of_le_of_ne (μ.nonneg x) (Finsupp.mem_support_iff.mp hx).symm
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (h x hx) dist_nonneg (by decide)) hpos

/-- The center of an open ball containing the support has strictly smaller Karcher energy
than any point at distance at least twice the radius. -/
theorem karcherFun_center_lt_of_two_mul_le_dist {μ : FiniteProbability X} {c y : X} {r : ℝ}
    (hs : ∀ x ∈ μ.weights.support, x ∈ ball c r) (hy : 2 * r ≤ dist y c) :
    karcherFun μ c < karcherFun μ y := by
  refine karcherFun_lt_of_forall_support_dist_lt fun x hx => ?_
  have hx' : dist x c < r := hs x hx
  rw [dist_comm c x]
  linarith [dist_triangle y x c]

/-- A global minimizer lies in the concentric open ball of twice the support radius. -/
theorem mem_ball_two_mul_of_karcherMinimizer {μ : FiniteProbability X} {c y : X} {r : ℝ}
    (hs : ∀ x ∈ μ.weights.support, x ∈ ball c r)
    (hy : ∀ z, karcherFun μ y ≤ karcherFun μ z) : y ∈ ball c (2 * r) := by
  apply mem_ball.mpr
  exact lt_of_not_ge fun h => (not_lt_of_ge (hy c)) (karcherFun_center_lt_of_two_mul_le_dist hs h)

/-- The Karcher function of a finite law attains its minimum on a proper metric space. -/
theorem exists_karcherMinimizer [ProperSpace X] (μ : FiniteProbability X) :
    ∃ y, ∀ z, karcherFun μ y ≤ karcherFun μ z := by
  obtain ⟨c, _⟩ := μ.support_nonempty
  obtain ⟨r, hr, hs⟩ := (μ.weights.support.finite_toSet.isBounded).subset_ball_lt 0 c
  have hc : c ∈ closedBall c (2 * r) := mem_closedBall_self (by positivity)
  obtain ⟨y, _, hy⟩ := (isCompact_closedBall c (2 * r)).exists_isMinOn ⟨c, hc⟩
    (continuous_karcherFun_right μ).continuousOn
  refine ⟨y, fun z => ?_⟩
  by_cases hz : z ∈ closedBall c (2 * r)
  · exact hy hz
  · have hfar : 2 * r ≤ dist z c := (lt_of_not_ge hz).le
    exact (hy hc).trans (karcherFun_center_lt_of_two_mul_le_dist hs hfar).le

/-- Strict midpoint inequalities for the squared distances to the atoms give a strict
midpoint inequality for their weighted energy. -/
theorem karcherFun_lt_average_of_forall_support_sq_lt {μ : FiniteProbability X} {y z m : X}
    (h : ∀ x ∈ μ.weights.support, dist m x ^ 2 < (dist y x ^ 2 + dist z x ^ 2) / 2) :
    karcherFun μ m < (karcherFun μ y + karcherFun μ z) / 2 := by
  unfold karcherFun FiniteProbability.linearExt Finsupp.sum
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_lt_sum_of_nonempty μ.support_nonempty fun x hx => ?_
  rw [← mul_add, mul_div_assoc]
  have hpos : 0 < μ.weights x :=
    lt_of_le_of_ne (μ.nonneg x) (Finsupp.mem_support_iff.mp hx).symm
  exact mul_lt_mul_of_pos_left (h x hx) hpos

/-- The global Karcher minimizer is unique if every two distinct candidates have a common
strict squared-distance midpoint for the atoms. -/
theorem eq_of_karcherMinimizer_of_forall_support_sq_lt {μ : FiniteProbability X} {A : Set X}
    (hm : ∀ y ∈ A, ∀ z ∈ A, y ≠ z → ∃ m,
      ∀ x ∈ μ.weights.support, dist m x ^ 2 < (dist y x ^ 2 + dist z x ^ 2) / 2)
    {y z : X} (hyA : y ∈ A) (hzA : z ∈ A)
    (hy : ∀ w, karcherFun μ y ≤ karcherFun μ w)
    (hz : ∀ w, karcherFun μ z ≤ karcherFun μ w) : y = z := by
  by_contra hne
  obtain ⟨m, h⟩ := hm y hyA z hzA hne
  linarith [karcherFun_lt_average_of_forall_support_sq_lt h, hy m, hz m]

end MetricReconstruction
