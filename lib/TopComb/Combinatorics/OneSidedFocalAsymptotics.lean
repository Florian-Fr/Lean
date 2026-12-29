module

public import TopComb.Combinatorics.OneSidedFocalFamilies
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Sum

/-!
# The growth rate of the bound for one-sided focal families

Let `t_k = ⌈(r - 2) k / (r - 1)⌉` and `β = (r - 2) / (r - 1) ^ {(r - 1) / (r - 2)}`. The bound
`(r - 1) ∑_{k ≤ n} C(n, t_k) / C(k, t_k)` for families of binary vectors without `b`-focal families
of size `r ≥ 3` equals `(1 + β + o(1)) ^ n`.

* `TopComb.oneSidedRate r`: the number `β`;
* `TopComb.sum_choose_div_choose_le`, `TopComb.one_add_rate_pow_le`: the estimates
  `(1 + β) ^ n / (n + 1) ≤ ∑_{k ≤ n} C(n, t_k) / C(k, t_k) ≤ (r - 1)² (n + 1)² (1 + β) ^ n`;
* `TopComb.tendsto_mul_sum_choose_div_choose_rpow`: the `n`-th root of the bound tends to `1 + β`;
* `TopComb.eventually_maxOneSidedFocalFree_le`: the extremal function is at most
  `(1 + β + ε) ^ n` for large `n`.

The binomial coefficient `C(k, t_k)` is the largest term, up to the powers of `r - 2`, in the
expansion of `(1 + (r - 2)) ^ k`. This replaces the use of Stirling's formula.

## References

* N. Alon, R. Holzman, *Near-sunflowers and focal families*, arXiv:2010.05992.
-/

@[expose] public section

open Finset Filter Topology

namespace TopComb

/-- The number `β = (r - 2) / (r - 1) ^ {(r - 1) / (r - 2)}` in the bound for one-sided focal
families. -/
noncomputable def oneSidedRate (r : ℕ) : ℝ :=
  ((r : ℝ) - 2) / ((r : ℝ) - 1) ^ (((r : ℝ) - 1) / (r - 2))

/-! ### The largest term of a binomial expansion -/

/-- For `m ≥ 1` the term with index `⌊k / (m + 1)⌋` is the largest one in the expansion of
`(1 + m) ^ k`. -/
private theorem choose_mul_pow_le {m : ℕ} (hm : 0 < m) (k : ℕ) {j : ℕ} (hj : j ≤ k) :
    k.choose j * m ^ (k - j) ≤ k.choose (k / (m + 1)) * m ^ (k - k / (m + 1)) := by
  set s := k / (m + 1) with hs
  have hs1 : s * (m + 1) ≤ k := Nat.div_mul_le_self _ _
  have hs2 : k < (s + 1) * (m + 1) := by
    rw [mul_comm]
    exact Nat.lt_mul_div_succ k (Nat.succ_pos m)
  have hsk : s ≤ k := Nat.div_le_self _ _
  let T : ℕ → ℕ := fun i => k.choose i * m ^ (k - i)
  -- the quotient of two consecutive terms
  have h1 : ∀ i < k, T (i + 1) * ((i + 1) * m) = T i * (k - i) := fun i hi => by
    have h2 : m ^ (k - i) = m ^ (k - (i + 1)) * m := by
      rw [← pow_succ]
      congr 1
      omega
    calc _ = k.choose (i + 1) * (i + 1) * (m ^ (k - (i + 1)) * m) := by simp only [T]; ring
      _ = _ := by simp only [T, Nat.choose_succ_right_eq, h2]; ring
  have hup : ∀ i < s, T i ≤ T (i + 1) := fun i hi => by
    have h2 : (i + 1) * (m + 1) ≤ s * (m + 1) := Nat.mul_le_mul_right _ hi
    rw [mul_add, mul_one] at h2
    refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < (i + 1) * m)
    rw [h1 i (by omega)]
    exact Nat.mul_le_mul_left _ (by omega)
  have hdown : ∀ i, s ≤ i → i < k → T (i + 1) ≤ T i := fun i hi hik => by
    have h2 : (s + 1) * (m + 1) ≤ (i + 1) * (m + 1) := Nat.mul_le_mul_right _ (by omega)
    rw [mul_add (i + 1), mul_one] at h2
    refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < (i + 1) * m)
    rw [h1 i hik]
    exact Nat.mul_le_mul_left _ (by omega)
  change T j ≤ T s
  rcases le_total j s with hjs | hjs
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hjs
    induction d generalizing j with
    | zero => rw [hd, add_zero]
    | succ d ih => exact (hup j (by omega)).trans (ih (by omega) (by omega) (by omega))
  · induction j, hjs using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih => exact (hdown i hi hj).trans (ih (by omega))

/-- The binomial coefficient `C(k, ⌊k / (m + 1)⌋)` up to a factor `k + 1`. -/
private theorem pow_le_mul_choose {m : ℕ} (hm : 0 < m) (k : ℕ) :
    (m + 1) ^ k ≤ (k + 1) * (k.choose (k / (m + 1)) * m ^ (k - k / (m + 1))) := by
  rw [add_comm m 1, add_pow]
  simp only [one_pow, one_mul]
  refine (sum_le_card_nsmul _ _ (k.choose (k / (1 + m)) * m ^ (k - k / (1 + m)))
    fun j hj => ?_).trans (by simp)
  rw [mul_comm, add_comm 1 m]
  exact choose_mul_pow_le hm k (Nat.lt_succ_iff.1 (mem_range.1 hj))

private theorem choose_mul_pow_le_pow (m k : ℕ) :
    k.choose (k / (m + 1)) * m ^ (k - k / (m + 1)) ≤ (m + 1) ^ k := by
  rw [add_comm m 1, add_pow]
  simp only [one_pow, one_mul]
  rw [mul_comm]
  exact single_le_sum (f := fun j => m ^ (k - j) * k.choose j) (fun _ _ => Nat.zero_le _)
    (mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_self _ _)))

/-! ### Comparison with the powers of the rate -/

private theorem oneSidedRate_add_two (m : ℕ) :
    oneSidedRate (m + 2) = m / ((m : ℝ) + 1) ^ (((m : ℝ) + 1) / m) := by
  rw [oneSidedRate]
  push_cast
  rw [show (m : ℝ) + 2 - 2 = m by ring, show (m : ℝ) + 2 - 1 = m + 1 by ring]

theorem oneSidedRate_pos {r : ℕ} (hr : 3 ≤ r) : 0 < oneSidedRate r := by
  have : (3 : ℝ) ≤ r := by exact_mod_cast hr
  exact div_pos (by linarith) (Real.rpow_pos_of_pos (by linarith) _)

theorem oneSidedRate_le_one {r : ℕ} (hr : 3 ≤ r) : oneSidedRate r ≤ 1 := by
  have h1 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  refine (div_le_one (Real.rpow_pos_of_pos (by linarith) _)).2 ?_
  have h2 : ((r : ℝ) - 1) ^ (1 : ℝ) ≤ ((r : ℝ) - 1) ^ (((r : ℝ) - 1) / (r - 2)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) ((one_le_div (by linarith)).2 (by linarith))
  rw [Real.rpow_one] at h2
  linarith

private theorem rate_pow_mul (m t : ℕ) :
    oneSidedRate (m + 2) ^ t * ((m : ℝ) + 1) ^ (((m : ℝ) + 1) / m * t) = (m : ℝ) ^ t := by
  have h1 : (0 : ℝ) < m + 1 := by positivity
  rw [oneSidedRate_add_two, Real.rpow_mul_natCast h1.le, ← mul_pow,
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos h1 _).ne']

/-- `β ^ t ≤ 1 / C(k, t)` for `t = k - ⌊k / (m + 1)⌋`. -/
private theorem rate_pow_le {m : ℕ} (hm : 0 < m) (k : ℕ) :
    oneSidedRate (m + 2) ^ (k - k / (m + 1)) ≤ 1 / (k.choose (k - k / (m + 1)) : ℝ) := by
  have hsk : k / (m + 1) ≤ k := Nat.div_le_self _ _
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hc : (0 : ℝ) < k.choose (k - k / (m + 1)) := by
    exact_mod_cast Nat.choose_pos (Nat.sub_le _ _)
  have h1 : (k.choose (k - k / (m + 1)) : ℝ) * m ^ (k - k / (m + 1)) ≤ ((m : ℝ) + 1) ^ k := by
    rw [Nat.choose_symm hsk]
    exact_mod_cast choose_mul_pow_le_pow m k
  have h2 : ((m : ℝ) + 1) ^ k ≤ ((m : ℝ) + 1) ^ (((m : ℝ) + 1) / m * (k - k / (m + 1) : ℕ)) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    have h3 : ((k / (m + 1) : ℕ) : ℝ) * (m + 1) ≤ k := by
      exact_mod_cast Nat.div_mul_le_self k (m + 1)
    rw [Nat.cast_sub hsk, div_mul_eq_mul_div, le_div_iff₀ hm0]
    linarith
  rw [le_div_iff₀ hc]
  have h3 := rate_pow_mul m (k - k / (m + 1))
  set x := ((m : ℝ) + 1) ^ (((m : ℝ) + 1) / m * (k - k / (m + 1) : ℕ))
  have hx : 0 < x := Real.rpow_pos_of_pos (by linarith) _
  refine le_of_mul_le_mul_right ?_ hx
  rw [mul_right_comm, h3, one_mul, mul_comm]
  exact h1.trans h2

/-- `1 / C(k, t) ≤ (k + 1) (m + 1)² β ^ t` for `t = k - ⌊k / (m + 1)⌋`. -/
private theorem one_div_choose_le {m : ℕ} (hm : 0 < m) (k : ℕ) :
    1 / (k.choose (k - k / (m + 1)) : ℝ) ≤
      (k + 1) * ((m : ℝ) + 1) ^ 2 * oneSidedRate (m + 2) ^ (k - k / (m + 1)) := by
  have hsk : k / (m + 1) ≤ k := Nat.div_le_self _ _
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hc : (0 : ℝ) < k.choose (k - k / (m + 1)) := by
    exact_mod_cast Nat.choose_pos (Nat.sub_le _ _)
  have h1 : ((m : ℝ) + 1) ^ k ≤
      (k + 1) * (k.choose (k - k / (m + 1)) * (m : ℝ) ^ (k - k / (m + 1))) := by
    rw [Nat.choose_symm hsk]
    exact_mod_cast pow_le_mul_choose hm k
  have h2 : ((m : ℝ) + 1) ^ (((m : ℝ) + 1) / m * (k - k / (m + 1) : ℕ)) ≤
      ((m : ℝ) + 1) ^ k * ((m : ℝ) + 1) ^ 2 := by
    rw [← pow_add, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    have h3 : (k : ℝ) + 1 ≤ ((k / (m + 1) : ℕ) + 1) * (m + 1) := by
      have := Nat.lt_mul_div_succ k (Nat.succ_pos m)
      rw [mul_comm] at this
      exact_mod_cast this
    rw [Nat.cast_sub hsk, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    push_cast
    nlinarith
  rw [div_le_iff₀ hc]
  have h3 := rate_pow_mul m (k - k / (m + 1))
  set x := ((m : ℝ) + 1) ^ (((m : ℝ) + 1) / m * (k - k / (m + 1) : ℕ))
  have hx : 0 < x := Real.rpow_pos_of_pos (by linarith) _
  have hb : 0 < oneSidedRate (m + 2) ^ (k - k / (m + 1)) := pow_pos (oneSidedRate_pos (by omega)) _
  have hp : (0 : ℝ) < ((m : ℝ) + 1) ^ k := by positivity
  rw [← h3] at h1
  refine le_of_mul_le_mul_right ?_ hp
  calc 1 * ((m : ℝ) + 1) ^ k ≤ (k + 1) * (k.choose (k - k / (m + 1)) *
        (oneSidedRate (m + 2) ^ (k - k / (m + 1)) * x)) := by rw [one_mul]; exact h1
    _ ≤ (k + 1) * (k.choose (k - k / (m + 1)) * (oneSidedRate (m + 2) ^ (k - k / (m + 1)) *
        (((m : ℝ) + 1) ^ k * ((m : ℝ) + 1) ^ 2))) := by gcongr
    _ = _ := by ring

/-! ### The sum -/

/-- The upper estimate `∑_{k ≤ n} C(n, t_k) / C(k, t_k) ≤ (r - 1)² (n + 1)² (1 + β) ^ n`. -/
theorem sum_choose_div_choose_le {r : ℕ} (hr : 3 ≤ r) (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose ⌈((r : ℝ) - 2) * k / (r - 1)⌉₊ : ℝ) /
        k.choose ⌈((r : ℝ) - 2) * k / (r - 1)⌉₊ ≤
      ((r - 1) * ((n : ℝ) + 1)) ^ 2 * (1 + oneSidedRate r) ^ n := by
  have hβ := oneSidedRate_pos hr
  simp only [ceil_mul_div_eq_sub (by omega : 2 ≤ r)]
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 by omega, show ((m + 2 : ℕ) : ℝ) - 1 = m + 1 by push_cast; ring]
  set β := oneSidedRate (m + 2)
  have h1 : ∀ k ∈ range (n + 1), (n.choose (k - k / (m + 1)) : ℝ) / k.choose (k - k / (m + 1)) ≤
      (n + 1) * ((m : ℝ) + 1) ^ 2 * (1 + β) ^ n := fun k hk => by
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
    have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
    have h2 : (n.choose (k - k / (m + 1)) : ℝ) * β ^ (k - k / (m + 1)) ≤ (1 + β) ^ n := by
      rw [add_comm 1 β, add_pow]
      refine le_trans (le_of_eq ?_) (single_le_sum
        (f := fun j => β ^ j * 1 ^ (n - j) * (n.choose j : ℝ))
        (a := k - k / (m + 1)) (fun _ _ => by positivity)
        (mem_range.2 (Nat.lt_succ_of_le ((Nat.sub_le _ _).trans hkn))))
      rw [one_pow, mul_one, mul_comm]
    rw [div_eq_mul_one_div]
    calc _ ≤ (n.choose (k - k / (m + 1)) : ℝ) *
          ((k + 1) * ((m : ℝ) + 1) ^ 2 * β ^ (k - k / (m + 1))) :=
          mul_le_mul_of_nonneg_left (one_div_choose_le (by omega) k) (Nat.cast_nonneg _)
      _ = (k + 1) * ((m : ℝ) + 1) ^ 2 *
          ((n.choose (k - k / (m + 1)) : ℝ) * β ^ (k - k / (m + 1))) := by ring
      _ ≤ _ := by gcongr
  refine (sum_le_card_nsmul _ _ _ h1).trans (le_of_eq ?_)
  rw [card_range, nsmul_eq_mul]
  push_cast
  ring

/-- The lower estimate `(1 + β) ^ n ≤ (n + 1) ∑_{k ≤ n} C(n, t_k) / C(k, t_k)`. -/
theorem one_add_rate_pow_le {r : ℕ} (hr : 3 ≤ r) (n : ℕ) :
    (1 + oneSidedRate r) ^ n ≤
      (n + 1) * ∑ k ∈ range (n + 1), (n.choose ⌈((r : ℝ) - 2) * k / (r - 1)⌉₊ : ℝ) /
        k.choose ⌈((r : ℝ) - 2) * k / (r - 1)⌉₊ := by
  have hβ := oneSidedRate_pos hr
  have hβ1 := oneSidedRate_le_one hr
  simp only [ceil_mul_div_eq_sub (by omega : 2 ≤ r)]
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
  have hm : 0 < m := by omega
  rw [show m + 2 - 1 = m + 1 by omega]
  set β := oneSidedRate (m + 2)
  -- the terms with index at most `n / 2`
  have h1 : ∀ j, 2 * j ≤ n → (n.choose j : ℝ) * β ^ j ≤
      ∑ k ∈ range (n + 1), (n.choose (k - k / (m + 1)) : ℝ) / k.choose (k - k / (m + 1)) := by
    intro j hj
    have hd : j / m ≤ j := Nat.div_le_self _ _
    have h2 : (j + j / m) / (m + 1) = j / m := by
      refine Nat.div_eq_of_lt_le ?_ ?_
      · have := Nat.div_mul_le_self j m
        rw [mul_add, mul_one]
        omega
      · have := Nat.lt_mul_div_succ j hm
        rw [mul_comm] at this
        rw [mul_add, mul_one]
        omega
    refine le_trans ?_ (single_le_sum (f := fun k => (n.choose (k - k / (m + 1)) : ℝ) /
      k.choose (k - k / (m + 1))) (fun _ _ => by positivity)
      (mem_range.2 (by omega : j + j / m < n + 1)))
    have h3 := rate_pow_le hm (j + j / m)
    simp only [h2, Nat.add_sub_cancel] at h3 ⊢
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
  rw [add_comm 1 β, add_pow]
  refine (sum_le_card_nsmul _ _ _ fun j hj => ?_).trans (le_of_eq (by
    rw [card_range, nsmul_eq_mul]; push_cast; rfl))
  have hjn : j ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hj)
  rw [one_pow, mul_one, mul_comm]
  rcases le_total (2 * j) n with h2 | h2
  · exact h1 j h2
  · refine le_trans ?_ (h1 (n - j) (by omega))
    rw [Nat.choose_symm hjn]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hβ.le hβ1 (by omega)) (Nat.cast_nonneg _)

/-! ### The limits -/

/-- The `n`-th roots of a power of a linear function tend to `1`. -/
private theorem tendsto_linear_rpow {a : ℝ} (ha : 0 < a) (e : ℝ) :
    Tendsto (fun n : ℕ => (a * ((n : ℝ) + 1)) ^ (e / n)) atTop (𝓝 1) := by
  have h1 := tendsto_rpow_div_mul_add e (1 / a) (-1) (by positivity)
  have h2 : Tendsto (fun n : ℕ => a * ((n : ℝ) + 1)) atTop atTop :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).const_mul_atTop ha
  refine (h1.comp h2).congr fun n => ?_
  simp only [Function.comp]
  congr 2
  field_simp
  ring

private theorem mul_sum_choose_div_choose_le {r : ℕ} (hr : 3 ≤ r) (n : ℕ) :
    ((r : ℝ) - 1) * ∑ k ∈ range (n + 1), (n.choose ⌈((r : ℝ) - 2) * k / (r - 1)⌉₊ : ℝ) /
        k.choose ⌈((r : ℝ) - 2) * k / (r - 1)⌉₊ ≤
      ((r - 1) * ((n : ℝ) + 1)) ^ 3 * (1 + oneSidedRate r) ^ n := by
  have hβ := oneSidedRate_pos hr
  have hr1 : (1 : ℝ) ≤ r - 1 := by
    have : (3 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  refine (mul_le_mul_of_nonneg_left (sum_choose_div_choose_le hr n) (by linarith)).trans ?_
  rw [← mul_assoc, pow_succ' _ 2]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (by positivity)
  exact le_mul_of_one_le_right (by linarith) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])

/-- **The growth rate of the bound for one-sided focal families.** For `r ≥ 3` and
`t_k = ⌈(r - 2) k / (r - 1)⌉` the `n`-th root of `(r - 1) ∑_{k ≤ n} C(n, t_k) / C(k, t_k)` tends to
`1 + (r - 2) / (r - 1) ^ {(r - 1) / (r - 2)}`. The asymptotic form of the bound in Corollary 5.3 of
arXiv:2010.05992. -/
theorem tendsto_mul_sum_choose_div_choose_rpow {r : ℕ} (hr : 3 ≤ r) :
    Tendsto (fun n : ℕ => (((r : ℝ) - 1) *
      ∑ k ∈ range (n + 1), (n.choose ⌈((r : ℝ) - 2) * k / (r - 1)⌉₊ : ℝ) /
        k.choose ⌈((r : ℝ) - 2) * k / (r - 1)⌉₊) ^ (1 / (n : ℝ))) atTop
      (𝓝 (1 + ((r : ℝ) - 2) / ((r : ℝ) - 1) ^ (((r : ℝ) - 1) / (r - 2)))) := by
  change Tendsto _ _ (𝓝 (1 + oneSidedRate r))
  have hβ := oneSidedRate_pos hr
  have hr1 : (1 : ℝ) ≤ r - 1 := by
    have : (3 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hr0 : (0 : ℝ) < r - 1 := by linarith
  have h1 := (tendsto_linear_rpow one_pos 1).inv₀ one_ne_zero |>.mul_const (1 + oneSidedRate r)
  have h2 := (tendsto_linear_rpow hr0 3).mul_const (1 + oneSidedRate r)
  rw [inv_one, one_mul] at h1
  rw [one_mul] at h2
  have hroot : ∀ n : ℕ, 0 < n → ((1 + oneSidedRate r) ^ n) ^ (1 / (n : ℝ)) = 1 + oneSidedRate r :=
    fun n hn => by
      rw [one_div, Real.pow_rpow_inv_natCast (by positivity) hn.ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have h3 := one_add_rate_pow_le hr n
    rw [← div_le_iff₀' (by positivity)] at h3
    have h4 := h3.trans (le_mul_of_one_le_left (sum_nonneg fun _ _ => by positivity) hr1)
    have h5 := Real.rpow_le_rpow (by positivity) h4 (by positivity : (0 : ℝ) ≤ 1 / n)
    rw [Real.div_rpow (by positivity) (by positivity), hroot n hn] at h5
    rwa [inv_mul_eq_div, one_mul]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have h5 := Real.rpow_le_rpow (mul_nonneg hr0.le (sum_nonneg fun _ _ => by positivity))
      (mul_sum_choose_div_choose_le hr n) (by positivity : (0 : ℝ) ≤ 1 / n)
    rw [Real.mul_rpow (x := ((r - 1) * ((n : ℝ) + 1)) ^ 3) (by positivity) (by positivity),
      hroot n hn, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)] at h5
    refine h5.trans (le_of_eq ?_)
    congr 2
    push_cast
    ring

/-- **The growth rate of families without one-sided focal families.** Let `r ≥ 3`, `b = 0, 1` and
`ε > 0`. If `n` is large, then a family of binary vectors of length `n` without `b`-focal families
of size `r` has at most `(1 + (r - 2) / (r - 1) ^ {(r - 1) / (r - 2)} + ε) ^ n` members.
Corollary 5.3 of arXiv:2010.05992. -/
theorem eventually_maxOneSidedFocalFree_le {r : ℕ} (hr : 3 ≤ r) (b : Fin 2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (maxOneSidedFocalFree b r n : ℝ) ≤
      (1 + ((r : ℝ) - 2) / ((r : ℝ) - 1) ^ (((r : ℝ) - 1) / (r - 2)) + ε) ^ n := by
  have h1 := tendsto_mul_sum_choose_div_choose_rpow hr
  have hr1 : (0 : ℝ) < r - 1 := by
    have : (3 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  filter_upwards [h1.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε)),
    eventually_gt_atTop 0] with n h2 hn
  have h0 := mul_nonneg hr1.le (sum_nonneg fun k (_ : k ∈ range (n + 1)) => by positivity :
    (0 : ℝ) ≤ ∑ k ∈ range (n + 1), (n.choose ⌈((r : ℝ) - 2) * k / (r - 1)⌉₊ : ℝ) /
      k.choose ⌈((r : ℝ) - 2) * k / (r - 1)⌉₊)
  have h3 := pow_le_pow_left₀ (Real.rpow_nonneg h0 _) h2.le n
  rw [one_div, Real.rpow_inv_natCast_pow h0 hn.ne'] at h3
  exact (maxOneSidedFocalFree_le_sum (by omega) b n).trans h3

end TopComb
