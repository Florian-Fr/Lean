module

public import TopComb.BallDistance.Alpha
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # The asymptotic value of the first lower bound

The lower bound of Theorem 2 of arXiv:2609.09652 decreases strictly
toward one half as the target dimension grows.
-/

@[expose] public section
noncomputable section
namespace TopComb.BallDistance

open Filter Topology TopComb.Convex

theorem alpha_strictMono : StrictMono alpha := by
  simp_rw [show alpha = meetingRatio from funext alpha_eq]
  exact meetingRatio_strictMono

theorem alpha_tendsto : Tendsto alpha atTop (𝓝 1) := by
  have h (i : ℕ) : Tendsto (fun n : ℕ => (n+i)/2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop (2*k)] with n hn
    omega
  have h' (i : ℕ) := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (h i)
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub (((h' 0).add (h' 1)).div_const 2)
  rw [show alpha = meetingRatio from funext alpha_eq]
  unfold meetingRatio
  simpa [Function.comp_def] using ht.sqrt

theorem bound_strictAnti : StrictAnti (fun n => 1 / (1 + alpha n)) := by
  intro a b h
  exact one_div_lt_one_div_of_lt (by linarith [alpha_nonneg a])
    (by linarith [alpha_strictMono h])

theorem bound_tendsto : Tendsto (fun n => 1 / (1 + alpha n)) atTop (𝓝 (1 / 2 : ℝ)) := by
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).add alpha_tendsto
  convert (tendsto_const_nhds (x := (1 : ℝ))).div ht (by norm_num) using 2
  norm_num

end TopComb.BallDistance
