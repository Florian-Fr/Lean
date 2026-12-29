module

public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Quantitative conversion of the homological rank count

The coarse rank summands in the spectral transfer are at most
B * choose(t,r) * n^(d+1-r). Their sum is at most B*d*t*n^d.
A positive fraction of (d+1)-faces then forces a linear maximum depth.
-/

@[expose] public section

namespace TopComb.AlgebraicHelly

theorem shatter_rank_sum_le (n t d B : ℕ) (ht : t ≤ n) :
    (∑ j ∈ Finset.range d, t.choose (j+1) * (B * n^(d-j))) ≤ B * d * t * n^d := by
  calc
    _ ≤ ∑ _j ∈ Finset.range d, B*t*n^d := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hjd : j ≤ d := (Finset.mem_range.mp hj).le
      have hch : t.choose (j+1) ≤ t * n^j := by
        calc
          _ ≤ t^(j+1) := Nat.choose_le_pow _ _
          _ = t * t^j := pow_succ' t j
          _ ≤ t * n^j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)
      calc
        _ ≤ (t*n^j)*(B*n^(d-j)) := Nat.mul_le_mul_right _ hch
        _ = B*t*(n^j*n^(d-j)) := by ac_rfl
        _ = B*t*n^d := by rw [← pow_add, Nat.add_sub_of_le hjd]
    _ = B*d*t*n^d := by simp [mul_assoc, mul_left_comm]

/-- A linear-depth bound from the summed rank inequality; the denominator is
explicit and independent of the size of the family. -/
theorem shatter_fractional_depth (n t d B f : ℕ) (α : ℝ)
    (_hd : 0 < d) (hn : 2*(d+1) ≤ n) (ht : t ≤ n) (_hB : 0 < B)
    (hα : 0 ≤ α)
    (hfaces : α * (n.choose (d+1) : ℝ) ≤ f)
    (hrank : f ≤ ∑ j ∈ Finset.range d, t.choose (j+1) * (B * n^(d-j))) :
    α * n ≤ (B : ℝ) * d * 2^(d+1) * (d+1).factorial * t := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnd : (n:ℝ)/2 ≤ ((n+1-(d+1) : ℕ) : ℝ) := by
    have hnn : d ≤ n := by omega
    rw [show n+1-(d+1) = n-d by omega, Nat.cast_sub hnn]
    have hr : (2:ℝ)*(d+1) ≤ n := by exact_mod_cast hn
    linarith
  have hp : (n:ℝ)^(d+1)/2^(d+1) ≤ ((n+1-(d+1) : ℕ) : ℝ)^(d+1) := by
    rw [← div_pow]
    exact pow_le_pow_left₀ (by positivity) hnd _
  have hchoose := Nat.pow_le_choose (α := ℝ) (d+1) n
  have hfac : (0:ℝ) < (d+1).factorial := by positivity
  have htwo : (0:ℝ) < 2^(d+1) := by positivity
  have hlo : (n:ℝ)^(d+1) / (2^(d+1)*(d+1).factorial) ≤ (n.choose (d+1) : ℝ) := by
    rw [← div_div]
    exact (div_le_div_of_nonneg_right hp hfac.le).trans hchoose
  have hu : (f:ℝ) ≤ B*d*t*(n:ℝ)^d := by
    exact_mod_cast hrank.trans (shatter_rank_sum_le n t d B ht)
  have hL := (mul_le_mul_of_nonneg_left hlo hα).trans (hfaces.trans hu)
  rw [← mul_div_assoc] at hL
  have hL' := (div_le_iff₀ (mul_pos htwo hfac)).mp hL
  rw [pow_succ] at hL'
  have hpow : 0 < (n:ℝ)^d := by positivity
  apply le_of_mul_le_mul_right _ hpow
  calc
    (α * n) * (n:ℝ)^d = α * ((n:ℝ)^d*n) := by ring
    _ ≤ _ := hL'
    _ = ((B:ℝ)*d*2^(d+1)*(d+1).factorial*t)*(n:ℝ)^d := by ring

end TopComb.AlgebraicHelly
