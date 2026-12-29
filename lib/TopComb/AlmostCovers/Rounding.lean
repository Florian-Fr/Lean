module

public import TopComb.AlmostCovers.Fractional
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

/-!
# Integral rounding and the harmonic limit

Rounding up the fractional masses costs at most one per subset. The denominator
in Lemma 3.1 gives a family of multiplicities for which the optimum is integral.
-/

noncomputable section

namespace TopComb.AlmostCovers

open Finset Filter
open scoped Topology

/-- Integral multiplicity assigned to the binary normal of a support. -/
def rounded (n k : ℕ) (T : Finset (Fin n)) := ⌈weight n T.card * k⌉₊

lemma rounded_bound (n k : ℕ) : minimum n k ≤ ∑ T, rounded n k T := by
  let L := copies univ normal (rounded n k)
  have cover : Cover k L := by
    constructor
    · intro w hw
      obtain ⟨T, _, he⟩ := List.mem_flatMap.mp hw
      obtain ⟨nz, rfl⟩ := List.mem_replicate.mp he
      apply normal_ne
      by_contra! e
      simp [e, rounded, weight] at nz
    · intro S hs
      unfold L
      rw [copies_count]
      apply (Nat.cast_le (α := ℝ)).mp
      rw [Nat.cast_sum]
      calc
        _ = (∑ T : Finset (Fin n), if hits S (normal T) then weight n T.card else 0) * k :=
          by rw [support_mass hs, one_mul]
        _ ≤ _ := by
          rw [sum_mul]
          apply sum_le_sum
          intro T _
          split
          · exact Nat.le_ceil _
          · simp
  simpa only [L, copies_length] using cover.minimum_le

/-- Additive error in replacing the integral optimum by the fractional one. -/
theorem integral_upper (n k : ℕ) :
    (minimum n k : ℝ) ≤ H n * k + 2 ^ n := by
  apply (Nat.cast_le.mpr (rounded_bound n k)).trans
  rw [Nat.cast_sum, ← weight_total, sum_mul]
  have h (T : Finset (Fin n)) : (rounded n k T : ℝ) ≤ weight n T.card * k + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg (weight_nonneg _ _) (Nat.cast_nonneg _))).le
  apply (sum_le_sum fun T _ => h T).trans
  simp [sum_add_distrib, Fintype.card_finset]

/-- The asymptotic conclusion of Theorem 1.2. -/
theorem harmonic_limit (n : ℕ) :
    Tendsto (fun k : ℕ => (minimum n k : ℝ) / k) atTop (𝓝 (H n)) := by
  have lim : Tendsto (fun k : ℕ => H n + (2 : ℝ) ^ n / k) atTop (𝓝 (H n)) := by
    simpa using (tendsto_const_nhds (x := H n)).add
      (tendsto_const_div_atTop_nhds_zero_nat ((2 : ℝ) ^ n))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with k hk
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < k)).mpr (integral_lower n k)
  · filter_upwards [eventually_gt_atTop 0] with k hk
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < k)).mpr
    rw [add_mul, div_mul_cancel₀ _ (by positivity : (k : ℝ) ≠ 0)]
    exact integral_upper n k

/-- The common denominator from Lemma 3.1. -/
def period (n : ℕ) : ℕ := n * (range n).lcm ((n - 1).choose)

lemma denominator_dvd {n t : ℕ} (ht : 0 < t) (hn : t ≤ n) :
    t * n.choose t ∣ period n := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ht.trans_le hn).ne'
  rw [mul_comm, ← Nat.add_one_mul_choose_eq, period, Nat.succ_sub_one]
  exact Nat.mul_dvd_mul_left _ (dvd_lcm (mem_range.mpr hn))

/-- Equality for the multiplicities of Lemma 3.1(ii). -/
theorem integral_exact {n k : ℕ} (h : period n ∣ k) :
    (minimum n k : ℝ) = H n * k := by
  apply le_antisymm _ (integral_lower n k)
  apply (Nat.cast_le.mpr (rounded_bound n k)).trans
  rw [Nat.cast_sum, ← weight_total, sum_mul]
  apply sum_le_sum
  intro T _
  by_cases he : T.card = 0
  · simp [rounded, he, weight]
  have ht := Nat.pos_of_ne_zero he
  have hn : T.card ≤ n := by simpa using T.card_le_univ
  obtain ⟨m, hm⟩ := (denominator_dvd ht hn).trans h
  have eq : weight n T.card * k = (m : ℝ) := by
    have hp := Nat.choose_pos hn
    rw [weight_choose hn, hm, Nat.cast_mul, Nat.cast_mul]
    field_simp
  rw [rounded, eq, Nat.ceil_natCast]

end TopComb.AlmostCovers
