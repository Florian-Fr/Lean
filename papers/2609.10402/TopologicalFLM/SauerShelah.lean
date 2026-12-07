/-
Excerpt adapted from PaperLib's SauerShelahShattering.lean (Apache 2.0).
This version changes the imports and namespace; see NOTICE for provenance.
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

noncomputable section
open Set Topology
namespace TopologicalFLM

-- Excerpt from PaperLib, see NOTICE.
theorem sum_choose_le_exp_mul_div_pow {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    ((∑ k ∈ Finset.range (d + 1), n.choose k : ℕ) : ℝ) ≤
      (Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le hd hdn
  let x : ℝ := (d : ℝ) / (n : ℝ)
  have hx_pos : 0 < x := div_pos hd_pos hn_pos
  have hx_le_one : x ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hdn)
  have h1 : x ^ d * ((∑ k ∈ Finset.range (d + 1), n.choose k : ℕ) : ℝ) ≤
      ∑ k ∈ Finset.range (d + 1), (n.choose k : ℝ) * x ^ k := by
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [mul_comm (x ^ d)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx_pos.le hx_le_one hkd)
      (Nat.cast_nonneg _)
  have h2 : ∑ k ∈ Finset.range (d + 1), (n.choose k : ℝ) * x ^ k ≤
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * x ^ k :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.add_le_add_right hdn 1))
      fun _ _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx_pos.le _)
  have h3 : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * x ^ k = (1 + x) ^ n := by
    rw [add_comm (1 : ℝ) x, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [mul_comm]
  have h4 : (1 + x) ^ n ≤ Real.exp (d : ℝ) := by
    have hstep : 1 + x ≤ Real.exp x := by
      simpa [add_comm] using Real.add_one_le_exp x
    calc
      (1 + x) ^ n ≤ (Real.exp x) ^ n := pow_le_pow_left₀ (by positivity) hstep n
      _ = Real.exp ((n : ℝ) * x) := (Real.exp_nat_mul x n).symm
      _ = Real.exp (d : ℝ) := by
        congr 1
        dsimp [x]
        field_simp [hn_pos.ne']
  have hprod : x ^ d * ((∑ k ∈ Finset.range (d + 1), n.choose k : ℕ) : ℝ) ≤ Real.exp (d : ℝ) :=
    h1.trans (h2.trans (h3.le.trans h4))
  have hxd_pos : 0 < x ^ d := pow_pos hx_pos d
  have hdiv : ((∑ k ∈ Finset.range (d + 1), n.choose k : ℕ) : ℝ) ≤ Real.exp (d : ℝ) / x ^ d :=
    (le_div_iff₀' hxd_pos).mpr hprod
  refine hdiv.trans_eq ?_
  rw [show Real.exp (d : ℝ) = (Real.exp 1) ^ d by rw [← Real.exp_nat_mul, mul_one], ← div_pow]
  congr 1
  dsimp [x]
  field_simp [hd_pos.ne', hn_pos.ne']


end TopologicalFLM
