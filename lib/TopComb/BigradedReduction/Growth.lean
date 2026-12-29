module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic.Linarith

/-!
# Transfer of the time bound for minimal presentation

The cost bound has one solver call, a square table of coefficient loads,
two lists of input grades, two lists of target grades, two searches per
target index and eight field instructions per output entry.
-/

@[expose] public section

open Filter Asymptotics

namespace TopComb.BigradedReduction

/-- The size-dependent overhead includes worst-case grade searches. -/
def overhead (n : ℕ) : ℕ :=
  (2*n+1)^2 + 2*(2*n+1) + 2*(n+1) + 2*(n+1)^2 + 8*n^2

theorem overhead_le {n : ℕ} (hn : 0 < n) : overhead n ≤ 35*n^2 := by
  unfold overhead
  nlinarith [Nat.one_le_iff_ne_zero.mpr hn.ne']

/-- Upper bound for multiplication with presentation time `T`. -/
def productTime (T : ℕ → ℕ) (n : ℕ) : ℕ := T (2*n+1) + overhead n

theorem overhead_quadratic :
    (fun n : ℕ => (overhead n : ℝ)) =O[atTop] fun n => (n : ℝ)^2 := by
  refine IsBigO.of_bound 35 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact_mod_cast overhead_le hn

/-- The exponent transfer in Theorem 17 holds for arbitrary real exponents `c ≥ 2`. -/
theorem productTime_isBigO {T : ℕ → ℕ} {c : ℝ} (hc : 2 ≤ c)
    (ht : (fun n => (T n : ℝ)) =O[atTop] fun n => (n : ℝ)^c) :
    (fun n => (productTime T n : ℝ)) =O[atTop] fun n => (n : ℝ)^c := by
  obtain ⟨C,hC,h⟩ := ht.exists_pos
  obtain ⟨m,hm⟩ := eventually_atTop.mp h.bound
  refine IsBigO.of_bound (C * 3^c + 35) ?_
  filter_upwards [eventually_ge_atTop m, eventually_ge_atTop 1] with n hn hn'
  have hp : 1 ≤ (n : ℝ) := by exact_mod_cast hn'
  have h1 : ((2*n+1 : ℕ) : ℝ) ≤ 3 * n := by push_cast; linarith
  have h2 := Real.rpow_le_rpow (by positivity) h1 (by linarith : 0 ≤ c)
  rw [Real.mul_rpow (by norm_num) (by positivity)] at h2
  have h3 := hm (2*n+1) (by omega)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h3
  have h4 := Real.rpow_le_rpow_of_exponent_le hp hc
  rw [Real.rpow_two] at h4
  have h5 : (overhead n : ℝ) ≤ 35 * (n : ℝ)^2 := by exact_mod_cast overhead_le hn'
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), productTime,
    Nat.cast_add]
  linarith only [h3, mul_le_mul_of_nonneg_left h2 hC.le, h4, h5]

end TopComb.BigradedReduction
