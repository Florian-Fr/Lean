module

public import TopComb.Redistricting.LowerBound
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The proportion of compact plans

For Theorem 4 of arXiv:2311.13550, give a cut set of size `j` weight `(1/24)^j`. The sum over
all edge subsets factors as a product. For a compact plan the reciprocal weight is at most
`24^⌊2n²/25⌋`. The resulting exponential bound has base at most `7/5`, below the limiting
base in Theorem 2.
-/

@[expose] public section

namespace TopComb.Redistricting

open Finset Filter Topology

/-- The set `Cₙ(ε)` of plans with cut score at most `ε n²`, as in §3 of arXiv:2311.13550. -/
noncomputable def compactPlans (n : ℕ) (ε : ℝ) : Finset (Finset (Finset Cell)) :=
  (plans n).filter fun P => (cutScore n P : ℝ) ≤ ε * n ^ 2

/-- A generating function bound for cut scores. At most two grid edges start at each cell. -/
theorem sum_pow_cutScore_le {n : ℕ} {A : Finset (Finset (Finset Cell))} (hA : A ⊆ plans n)
    {z : ℝ} (hz : 0 ≤ z) :
    ∑ P ∈ A, z ^ cutScore n P ≤ ((1 + z) ^ 2) ^ (n ^ 2) := by
  let S := board n ×ˢ (univ : Finset Bool)
  have hsub : A.image (cuts n) ⊆ S.powerset := by
    intro t ht
    obtain ⟨P, _, rfl⟩ := mem_image.mp ht
    exact mem_powerset.mpr (filter_subset _ _)
  have hinj : Set.InjOn (cuts n) A := (cuts_injOn n).mono hA
  calc
    _ = ∑ t ∈ A.image (cuts n), z ^ #t := (sum_image hinj).symm
    _ ≤ ∑ t ∈ S.powerset, z ^ #t :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg hz _)
    _ = (1 + z) ^ #S := by
      simpa using (prod_one_add (f := fun _ => z) S).symm
    _ = _ := by simp [S, board, sq n, pow_mul, pow_right_comm]

private theorem weight_loss_le (m : ℕ) :
    (24 : ℝ) ^ (2 * m / 25) * ((1 + 1 / 24) ^ 2) ^ m ≤ (7 / 5) ^ m := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show 25 ≠ 0 by decide)).mp
  rw [mul_pow, ← pow_mul, pow_right_comm (_ ^ 2) m 25, pow_right_comm (7 / 5) m 25]
  calc
    _ ≤ (24 : ℝ) ^ (2 * m) * (((1 + 1 / 24) ^ 2) ^ 25) ^ m :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.div_mul_le_self _ _))
        (by positivity)
    _ ≤ _ := by
      rw [pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) _

/-- Finite upper bound for the compact plans of Theorem 4 of arXiv:2311.13550. -/
theorem card_compactPlans_le (n : ℕ) {ε : ℝ} (hε : ε ≤ 0.08) :
    (#(compactPlans n ε) : ℝ) ≤ (7 / 5) ^ (n ^ 2) := by
  have hsub : compactPlans n ε ⊆ plans n := filter_subset _ _
  have hcut (P) (hP : P ∈ compactPlans n ε) : cutScore n P ≤ 2 * n ^ 2 / 25 := by
    have hs := (mem_filter.mp hP).2
    have ht := mul_le_mul_of_nonneg_right hε (sq_nonneg (n : ℝ))
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 25)).mpr
    exact_mod_cast (show (cutScore n P : ℝ) * 25 ≤ 2 * n ^ 2 by linarith)
  calc
    _ = ∑ _ ∈ compactPlans n ε, (1 : ℝ) := by simp
    _ ≤ 24 ^ (2 * n ^ 2 / 25) * ∑ P ∈ compactPlans n ε, (1 / 24 : ℝ) ^ cutScore n P := by
      rw [mul_sum]
      refine sum_le_sum fun P hP => ?_
      rw [div_pow, one_pow, ← mul_div_assoc, mul_one, one_le_div (by positivity)]
      exact pow_le_pow_right₀ (by norm_num) (hcut P hP)
    _ ≤ _ := (mul_le_mul_of_nonneg_left (sum_pow_cutScore_le hsub
      (by norm_num : (0 : ℝ) ≤ 1 / 24)) (by positivity)).trans (weight_loss_le _)

/-- Theorem 4 of arXiv:2311.13550. For every `0 < ε < 0.08`, the proportion of plans with
cut score at most `ε n²` tends to zero. -/
theorem tendsto_card_compactPlans_div_card_plans {ε : ℝ} (hε : 0 < ε ∧ ε < 0.08) :
    Tendsto (fun n => (#(compactPlans n ε) : ℝ) / #(plans n)) atTop (𝓝 0) := by
  have hbase : (1.41 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hlim : Tendsto (fun n : ℕ => ((7 / 5 : ℝ) / 1.41) ^ (n ^ 2)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 7 / 5 / 1.41)
      (by norm_num)).comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hlim
  filter_upwards [eventually_ge_atTop 34, tendsto_lowerBase.eventually_const_lt hbase]
    with n hn hb
  rw [div_pow]
  exact div_le_div₀ (by positivity) (card_compactPlans_le n hε.2.le) (by positivity)
    ((pow_le_pow_left₀ (by norm_num) hb.le _).trans (lowerBase_pow_le_card_plans hn))

end TopComb.Redistricting
