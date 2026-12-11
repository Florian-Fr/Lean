module

public import TopologicalFLM.FaceExpansion
public import Mathlib.Data.Nat.Log

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms
open TopComb

open Postnikov Finset
variable {V : Type} [DecidableEq V]

/-- An integer cutoff, so that the reduction does not require a real logarithm oracle. -/
def depth (C L : ℕ) := C*(Nat.log 2 L + 1)^2
def coeff (r : ℕ) := (2*(r+2))^(2*(r+2)+4)+r
theorem coeff_bound (r : ℕ) : constant r ≤ (coeff r:ℝ) := by
  refine (constant_bound r).trans ?_
  simp [coeff]

theorem log_bounds (L : ℕ) (hL : 2 ≤ L) :
    Real.log (L:ℝ) ≤ (Nat.log 2 L:ℝ)+1 ∧ (Nat.log 2 L:ℝ)+1 ≤ 4*Real.log (L:ℝ) := by
  have hl : (2:ℝ) ≤ L := by exact_mod_cast hL
  have lo : (2:ℝ)^(Nat.log 2 L) ≤ (L:ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (show L ≠ 0 by omega)
  have hi : (L:ℝ) ≤ 2^(Nat.log 2 L+1) := by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<2) L).le
  have a := Real.log_le_log (by positivity) lo
  have b := Real.log_le_log (by positivity) hi
  rw [Real.log_pow] at a b
  push_cast at b
  have h := Real.log_le_log (by norm_num) hl
  have nn : (0:ℝ) ≤ Nat.log 2 L := Nat.cast_nonneg _
  constructor <;> nlinarith [Real.log_two_gt_d9,Real.log_two_lt_d9]

theorem depth_bounds (C L : ℕ) (hL : 2 ≤ L) :
    (C:ℝ)*Real.log (L:ℝ)^2 ≤ depth C L ∧ (depth C L:ℝ) ≤ 16*C*Real.log (L:ℝ)^2 := by
  obtain ⟨h,k⟩ := log_bounds L hL
  simp only [depth,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  have ht : 0 ≤ Real.log (L:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ L by omega))
  constructor
  · gcongr
  rw [show 16*(C:ℝ)*Real.log (L:ℝ)^2 = C*(4*Real.log (L:ℝ))^2 by ring]
  gcongr

theorem enough (r N L : ℕ) (hn : 2 ≤ N) (hl : N ≤ L) :
    dimension r N ≤ depth (coeff r) L ∧ r ≤ depth (coeff r) L := by
  have h : (1:ℝ) < N := by exact_mod_cast hn
  have hc := constant_pos r
  constructor
  · apply (Nat.cast_le (α := ℝ)).mp
    refine (Nat.floor_le (by positivity)).trans (le_trans ?_ (depth_bounds _ _ (hn.trans hl)).1)
    gcongr
    exact coeff_bound r
  apply le_trans (Nat.le_add_left r ((2*(r+2))^(2*(r+2)+4)))
  exact Nat.le_mul_of_pos_right _ (by positivity)

end TopologicalFLM.Algorithms
