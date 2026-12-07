module

public import TopologicalFLM.FaceExpansion
public import Mathlib.Data.Nat.Log

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms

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

def volume (fs : Facets V) (L D : ℕ) := L+D+2+nodesVisited fs D+leaves fs D
theorem volume_bound (fs : Facets V) (L D : ℕ) (hL : 2 ≤ L) (hf : Fits fs L) :
    volume fs L D ≤ (L+1)^(D+5) := by
  let t := (L+1)^(D+2)
  have ht : D+2 ≤ t := (Nat.lt_two_pow_self (n := D+2)).le.trans (by dsimp [t];gcongr;omega)
  have hb : leaves fs D ≤ L*t := (leaves_bound fs L D hf.2).trans (Nat.mul_le_mul_right _ hf.1)
  calc
    _ ≤ L+D+2+3*(L*t) := by have := nodes_bound fs D; unfold volume; omega
    _ ≤ (4*L+1)*t := by nlinarith
    _ ≤ (L+1)^3*t := by gcongr;nlinarith [Nat.zero_le (L^3)]
    _ = _ := by dsimp [t];rw [←pow_add];congr 1;omega

/-- Includes any fixed polynomial overhead in the traversal, sorting, and
polynomial-time subroutines on the expanded complex. -/
theorem polynomial_work (fs : Facets V) (C L k : ℕ) (hL : 2 ≤ L) (hf : Fits fs L) :
    (volume fs L (depth C L):ℝ)^k ≤ Real.exp (((32*C+40)*k)*Real.log (L:ℝ)^3) := by
  let t := Real.log (L:ℝ)
  let d := depth C L
  have h : (2:ℝ) ≤ L := by exact_mod_cast hL
  have ht : 1/2 ≤ t := by have := Real.log_le_log (by norm_num) h; linarith [Real.log_two_gt_d9]
  have hd : (d:ℝ)+5 ≤ (16*C+20)*t^2 := by have := (depth_bounds C L hL).2; nlinarith
  have hb : (volume fs L d:ℝ) ≤ Real.exp ((32*C+40)*t^3) := calc
    _ ≤ ((L:ℝ)+1)^(d+5) := by exact_mod_cast volume_bound fs L d hL hf
    _ ≤ ((L:ℝ)^2)^(d+5) := by gcongr;nlinarith
    _ = Real.exp (((d:ℝ)+5)*(2*t)) := by
      rw [show (d:ℝ)+5=(↑(d+5):ℝ) by push_cast;rfl,Real.exp_nat_mul,show (2:ℝ)*t=t+t by ring,
        Real.exp_add,show Real.exp t = (L:ℝ) from Real.exp_log (by linarith),pow_two]
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hd (show 0 ≤ t by linarith)])
  rw [show (32*(C:ℝ)+40)*k*Real.log (L:ℝ)^3 = k*((32*C+40)*t^3) by ring,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) hb k
end TopologicalFLM.Algorithms
