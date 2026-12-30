module

public import TopComb.Redistricting.Tiling
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A lower bound for the number of redistricting plans

The construction in two bands gives Theorem 2 of arXiv:2311.13550. An elementary bound for
the central binomial coefficient controls the loss from choosing equally many cells on the
two sides of each exchange. The estimates are uniform in the side length.
-/

@[expose] public section

namespace TopComb.Redistricting

open Finset Filter Topology Real Asymptotics

/-- Counting the independent exchanges, with side length `2*h + s` and `4*k < h`. -/
theorem centralBinom_pow_le_card_plans {h k s : ℕ} (hk : 4 * k < h) (hs : s ≤ 1) :
    k.centralBinom ^ (4 * (h - 1)) ≤ #(plans (2 * h + s)) := by
  rw [← Bands.card_choices h k, ← card_univ]
  exact card_le_card_of_injOn (fun c => Bands.tiling c s)
    (fun c _ => mem_plans.mpr (Bands.tiling_isPlan c hk hs))
    (Bands.tiling_injective hk hs).injOn

/-- A finite estimate with a polynomial loss per row after squaring the count. -/
theorem two_pow_le_mul_card_plans_sq {n : ℕ} (hn : 34 ≤ n) :
    2 ^ (n ^ 2) ≤ (2 ^ 12 * n ^ 4) ^ n * #(plans n) ^ 2 := by
  let h := n / 2
  let k := (h - 1) / 4
  have hcount : k.centralBinom ^ (4 * (h - 1)) ≤ #(plans n) := by
    have hc := centralBinom_pow_le_card_plans (h := h) (k := k) (s := n % 2)
      (by omega) (by omega)
    rwa [show 2 * h + n % 2 = n by omega] at hc
  have hc : 4 ^ k ≤ n * k.centralBinom :=
    (Nat.four_pow_lt_mul_centralBinom k (by omega)).le.trans (Nat.mul_le_mul_right _ (by omega))
  have he : n ^ 2 ≤ 12 * n + 2 * k * (8 * (h - 1)) := by
    have a := Nat.mul_le_mul_left n (show n ≤ 8 * k + 9 by omega)
    have b := Nat.mul_le_mul_left (8 * k) (show n ≤ 2 * (h - 1) + 3 by omega)
    have c : 8 * k ≤ n := by omega
    nlinarith only [a, b, c]
  calc
    _ ≤ 2 ^ (12 * n + 2 * k * (8 * (h - 1))) := Nat.pow_le_pow_right (by decide) he
    _ = (2 ^ 12) ^ n * (4 ^ k) ^ (8 * (h - 1)) := by
      rw [pow_add, pow_mul, pow_mul _ (2 * k), pow_mul _ 2 k]
      rfl
    _ ≤ (2 ^ 12) ^ n * (n * k.centralBinom) ^ (8 * (h - 1)) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc _)
    _ ≤ (2 ^ 12) ^ n * ((n ^ 4) ^ n * #(plans n) ^ 2) := by
      rw [mul_pow, ← pow_mul n 4 n]
      refine Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) ?_)
      rw [show 8 * (h - 1) = 4 * (h - 1) * 2 by omega, pow_mul]
      exact Nat.pow_le_pow_left hcount _
    _ = _ := by rw [mul_pow, mul_assoc]

/-- Explicit base for the lower bound in Theorem 2 of arXiv:2311.13550. -/
noncomputable def lowerBase (n : ℕ) : ℝ :=
  √2 / exp ((log (2 ^ 6) + log ((n : ℝ) ^ 2)) / n)

theorem lowerBase_pos (n : ℕ) : 0 < lowerBase n := by
  unfold lowerBase
  positivity

/-- The base approaches the square root of two. -/
theorem tendsto_lowerBase : Tendsto lowerBase atTop (𝓝 (√2)) := by
  have ht : Tendsto (fun n : ℕ => log (n : ℝ) / n) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n : ℕ => log (2 ^ 6) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  have hv : Tendsto (fun n : ℕ => (log (2 ^ 6) + log ((n : ℝ) ^ 2)) / n) atTop (𝓝 0) := by
    simp_rw [add_div, log_pow (↑_ : ℝ) 2, mul_div_assoc]
    simpa using hu.add (ht.const_mul (2 : ℝ))
  simpa only [exp_zero, div_one] using!
    (tendsto_const_nhds (x := √2)).div hv.rexp (exp_pos _).ne'

/-- The explicit base gives a lower bound for every side length at least 34. -/
theorem lowerBase_pow_le_card_plans {n : ℕ} (hn : 34 ≤ n) :
    lowerBase n ^ (n ^ 2) ≤ (#(plans n) : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp : exp ((log (2 ^ 6) + log ((n : ℝ) ^ 2)) / n) ^ n = 2 ^ 6 * (n : ℝ) ^ 2 := by
    rw [← exp_nat_mul, mul_div_cancel₀ _ hn'.ne', exp_add, exp_log (by positivity),
      exp_log (by positivity)]
  apply (pow_le_pow_iff_left₀ (pow_nonneg (lowerBase_pos n).le _)
    (Nat.cast_nonneg _) (show 2 ≠ 0 by decide)).mp
  rw [lowerBase, div_pow, div_pow, div_le_iff₀ (by positivity),
    pow_right_comm (√2), sq_sqrt (by norm_num), sq n, pow_mul _ n n,
    pow_mul _ n n, hp, pow_right_comm (_ * _), mul_pow, ← pow_mul (2 : ℝ) 6 2,
    ← pow_mul (n : ℝ) 2 2, mul_comm (_ ^ 2) (_ ^ n), ← pow_mul (2 : ℝ), ← sq n]
  exact_mod_cast two_pow_le_mul_card_plans_sq hn

/-- Theorem 2 of arXiv:2311.13550. The exponential lower bound holds with multiplicative
constant one and a perturbation of the base tending to zero. -/
theorem exists_tendsto_zero_pow_le_card_plans :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, (√2 + e n) ^ (n ^ 2) ≤ (#(plans n) : ℝ) := by
  refine ⟨fun n => lowerBase n - √2, by simpa using tendsto_lowerBase.sub_const (√2), ?_⟩
  filter_upwards [eventually_ge_atTop 34] with n hn
  rw [add_sub_cancel]
  exact lowerBase_pow_le_card_plans hn

/-- Theorem 2 of arXiv:2311.13550 in the asymptotic notation of Table 2. -/
theorem exists_tendsto_zero_pow_isBigO_card_plans :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      (fun n => (√2 + e n) ^ (n ^ 2)) =O[atTop] fun n => (#(plans n) : ℝ) := by
  refine ⟨fun n => lowerBase n - √2, by simpa using tendsto_lowerBase.sub_const (√2),
    isBigO_iff.mpr ⟨1, ?_⟩⟩
  filter_upwards [eventually_ge_atTop 34] with n hn
  rw [add_sub_cancel, one_mul, Real.norm_of_nonneg (pow_nonneg (lowerBase_pos n).le _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact lowerBase_pow_le_card_plans hn

end TopComb.Redistricting
