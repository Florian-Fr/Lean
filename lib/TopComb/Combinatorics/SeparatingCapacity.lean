module

public import Mathlib.RingTheory.Polynomial.Bernstein
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Order.Filter.AtTopBot.Floor
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# The separating capacity of a hyperplane

`separableCount N d` is the number of ways to divide `N ≥ 1` vectors in general position in a real
vector space of dimension `d` into two classes by a hyperplane through the origin,
`2 ∑_{k < d} C(N - 1, k)` (the function-counting theorem). This file contains the asymptotic
statements about this number of T. M. Cover, *Geometrical and statistical properties of systems of
linear inequalities with applications in pattern recognition* (1965).

* `two_mul_separableCount_two_mul`: exactly half of all `2 ^ (2 d)` dichotomies of `2 d` vectors are
  separable.
* `tendsto_separableCount_div_of_lt_two`, `tendsto_separableCount_div_of_two_lt`: if the number
  `N d` of vectors satisfies `N d / d → β`, the fraction of separable dichotomies tends to `1` if
  `β < 2` and to `0` if `β > 2`. So the separating capacity of a hyperplane is two vectors for each
  dimension.
* `tendsto_separableCount_pred_div_of_le_two`, `tendsto_separableCount_pred_div_of_two_lt`: the
  quotient `separableCount N (d - 1) / separableCount N d`, which is the probability that one more
  vector is ambiguous with respect to a random separable dichotomy, tends to `1` if `β ≤ 2` and to
  `1 / (β - 1)` if `β > 2`.

The first limits follow from the variance of the binomial distribution, the last two from the
quotients of consecutive binomial coefficients.
-/

noncomputable section

open Finset Filter Topology

namespace TopComb

/-- The number of dichotomies of `N` vectors in general position in dimension `d` that are
separated by a hyperplane through the origin. -/
def separableCount : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, d => 2 * ∑ k ∈ range d, n.choose k

theorem separableCount_of_pos {N : ℕ} (hN : 0 < N) (d : ℕ) :
    separableCount N d = 2 * ∑ k ∈ range d, (N - 1).choose k := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rfl

/-- Pascal's rule for the number of separable dichotomies. -/
theorem separableCount_succ (N d : ℕ) :
    separableCount (N + 1) (d + 1) = separableCount N (d + 1) + separableCount N d := by
  cases N with
  | zero => simp [separableCount, sum_range_succ']
  | succ n =>
    change 2 * ∑ k ∈ range (d + 1), (n + 1).choose k =
      2 * ∑ k ∈ range (d + 1), n.choose k + 2 * ∑ k ∈ range d, n.choose k
    rw [sum_range_succ' (fun k => (n + 1).choose k), sum_range_succ' (fun k => n.choose k)]
    simp only [Nat.choose_succ_succ, Nat.choose_zero_right, sum_add_distrib, Nat.succ_eq_add_one]
    omega

/-- Half of all dichotomies of `2 d` vectors in general position in dimension `d` are separable. -/
theorem two_mul_separableCount_two_mul {d : ℕ} (hd : 0 < d) :
    2 * separableCount (2 * d) d = 2 ^ (2 * d) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  change 2 * (2 * ∑ k ∈ range (m + 1), (2 * m + 1).choose k) = _
  rw [Nat.sum_range_choose_halfway, show 2 * (m + 1) = 2 * m + 2 by ring, pow_add, pow_mul]
  norm_num
  ring

namespace SeparatingCapacity

/-- Chebyshev's inequality for the row `n` of Pascal's triangle. -/
theorem sq_mul_sum_choose_le {n : ℕ} {T : Finset ℕ} (hT : T ⊆ range (n + 1)) {a : ℝ}
    (ha : 0 ≤ a) (h : ∀ k ∈ T, a ≤ |(n : ℝ) - 2 * k|) :
    a ^ 2 * ∑ k ∈ T, (n.choose k : ℝ) ≤ n * 2 ^ n := by
  have hvar : ∑ k ∈ range (n + 1), ((n : ℝ) - 2 * k) ^ 2 * n.choose k = (n : ℝ) * 2 ^ n := by
    have h1 := congrArg (Polynomial.eval (1 / 2 : ℝ)) (bernsteinPolynomial.variance ℝ n)
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_natCast, Polynomial.eval_X, Polynomial.eval_one,
      nsmul_eq_mul, bernsteinPolynomial] at h1
    have h2 : ∀ k ∈ range (n + 1), ((n : ℝ) - 2 * k) ^ 2 * n.choose k =
        (4 * 2 ^ n) * (((n : ℝ) * (1 / 2) - k) ^ 2 *
          (n.choose k * (1 / 2) ^ k * (1 - 1 / 2) ^ (n - k))) := by
      intro k hk
      have h3 : (2 : ℝ) ^ n * ((1 / 2) ^ k * (1 - 1 / 2) ^ (n - k)) = 1 := by
        rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← pow_add,
          Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (mem_range.1 hk)), ← mul_pow]
        norm_num
      linear_combination (-((n : ℝ) - 2 * k) ^ 2 * n.choose k) * h3
    rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, h1]
    ring
  rw [← hvar, Finset.mul_sum]
  refine (Finset.sum_le_sum fun k hk => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hT fun k _ _ => by positivity)
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← sq_abs ((n : ℝ) - 2 * k)]
  exact pow_le_pow_left₀ ha (h k hk) 2

theorem sum_choose_cast (n : ℕ) : ∑ k ∈ range (n + 1), (n.choose k : ℝ) = 2 ^ n := by
  exact_mod_cast Nat.sum_range_choose n

/-- The quotients `C(n, m) / ∑_{k ≤ m} C(n, k)` increase with `n`. -/
theorem choose_mul_sum_le (n m : ℕ) :
    n.choose m * ∑ k ∈ range (m + 1), (n + 1).choose k ≤
      (n + 1).choose m * ∑ k ∈ range (m + 1), n.choose k := by
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hk)
  rcases lt_or_ge n m with hnm | hnm
  · rw [Nat.choose_eq_zero_of_lt hnm, zero_mul]
    exact Nat.zero_le _
  have h1 : (n + 1).choose k * (n + 1 - k) = (n + 1) * n.choose k := by
    have h2 := Nat.choose_mul_succ_eq n k
    rw [mul_comm, mul_comm (n + 1), h2, mul_comm]
  have h2 : (n + 1).choose m * (n + 1 - m) = (n + 1) * n.choose m := by
    have h2 := Nat.choose_mul_succ_eq n m
    rw [mul_comm, mul_comm (n + 1), h2, mul_comm]
  have h3 : n + 1 - m ≤ n + 1 - k := by omega
  have hpos : 0 < (n + 1 - k) * (n + 1 - m) := Nat.mul_pos (by omega) (by omega)
  refine Nat.le_of_mul_le_mul_right (c := (n + 1 - k) * (n + 1 - m)) ?_ hpos
  calc n.choose m * (n + 1).choose k * ((n + 1 - k) * (n + 1 - m))
      = n.choose m * ((n + 1).choose k * (n + 1 - k)) * (n + 1 - m) := by ring
    _ = (n + 1) * n.choose m * n.choose k * (n + 1 - m) := by rw [h1]; ring
    _ ≤ (n + 1) * n.choose m * n.choose k * (n + 1 - k) := Nat.mul_le_mul_left _ h3
    _ = (n + 1).choose m * n.choose k * ((n + 1 - k) * (n + 1 - m)) := by rw [← h2]; ring

/-- The last term of the binomial sum as a fraction of the sum. -/
def lastFraction (n m : ℕ) : ℝ := (n.choose m : ℝ) / ∑ k ∈ range (m + 1), (n.choose k : ℝ)

theorem sum_choose_pos (n m : ℕ) : (0 : ℝ) < ∑ k ∈ range (m + 1), (n.choose k : ℝ) := by
  rw [sum_range_succ']
  have : (0 : ℝ) ≤ ∑ k ∈ range m, (n.choose (k + 1) : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  simp only [Nat.choose_zero_right, Nat.cast_one]
  linarith

theorem lastFraction_nonneg (n m : ℕ) : 0 ≤ lastFraction n m :=
  div_nonneg (Nat.cast_nonneg _) (sum_choose_pos n m).le

theorem lastFraction_mono (m : ℕ) : Monotone fun n => lastFraction n m := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [lastFraction, lastFraction, div_le_div_iff₀ (sum_choose_pos n m) (sum_choose_pos _ m)]
  exact_mod_cast choose_mul_sum_le n m

/-- If `n / m → γ > 2`, the last term of the sum of the first `m + 1` binomial coefficients of row
`n` makes up the fraction `(γ - 2) / (γ - 1)` of the sum, in the limit. -/
theorem tendsto_lastFraction {n : ℕ → ℕ} {γ : ℝ} (hγ : 2 < γ)
    (hn : Tendsto (fun m => (n m : ℝ) / m) atTop (𝓝 γ)) :
    Tendsto (fun m => lastFraction (n m) m) atTop (𝓝 ((γ - 2) / (γ - 1))) := by
  have hinv : ∀ c : ℝ, Tendsto (fun m : ℕ => c / (m : ℝ)) atTop (𝓝 0) := fun c =>
    tendsto_const_div_atTop_nhds_zero_nat c
  have hm0 : ∀ᶠ m : ℕ in atTop, (0 : ℝ) < m := by
    filter_upwards [eventually_gt_atTop 0] with m hm
    exact_mod_cast hm
  have hbig : ∀ᶠ m : ℕ in atTop, 2 * (m : ℝ) < n m := by
    filter_upwards [hn.eventually (lt_mem_nhds hγ), hm0] with m h1 h2
    exact (lt_div_iff₀ h2).1 h1
  -- quotients of binomial coefficients
  have hρ : ∀ j : ℕ, Tendsto (fun m : ℕ => ((n m).choose (m - j) : ℝ) / (n m).choose m) atTop
      (𝓝 ((1 / (γ - 1)) ^ j)) := by
    intro j
    induction j with
    | zero =>
      rw [pow_zero]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hbig] with m hm
      have : 0 < (n m).choose m := Nat.choose_pos (by
        have : (m : ℝ) ≤ n m := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
        exact_mod_cast this)
      rw [Nat.sub_zero, div_self (by exact_mod_cast this.ne')]
    | succ j ih =>
      have h1 : Tendsto (fun m : ℕ => (1 - (j : ℝ) / m) / ((n m : ℝ) / m - 1 + ((j : ℝ) + 1) / m))
          atTop (𝓝 (1 / (γ - 1))) := by
        have := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hinv j)).div
          ((hn.sub_const 1).add (hinv ((j : ℝ) + 1))) (by rw [add_zero]; linarith)
        rwa [sub_zero, add_zero] at this
      rw [pow_succ]
      refine (ih.mul h1).congr' ?_
      filter_upwards [hbig, hm0, eventually_gt_atTop j] with m hm hm' hj
      obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 + j := ⟨m - j - 1, by omega⟩
      have hnm : i + 1 + j ≤ n (i + 1 + j) := by
        have : ((i + 1 + j : ℕ) : ℝ) ≤ n (i + 1 + j) := by linarith
        exact_mod_cast this
      rw [show i + 1 + j - j = i + 1 by omega, show i + 1 + j - (j + 1) = i by omega]
      set M := n (i + 1 + j)
      have h2 : (M.choose (i + 1) : ℝ) * (i + 1) = M.choose i * ((M : ℝ) - i) := by
        have := Nat.choose_succ_right_eq M i
        rw [← Nat.cast_sub (show i ≤ M by omega)]
        exact_mod_cast this
      have h3 : (0 : ℝ) < (M : ℝ) - i := by
        have : ((i + 1 + j : ℕ) : ℝ) ≤ M := by exact_mod_cast hnm
        push_cast at this
        linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      have h4 : (1 - (j : ℝ) / (i + 1 + j : ℕ)) /
          ((M : ℝ) / (i + 1 + j : ℕ) - 1 + ((j : ℝ) + 1) / (i + 1 + j : ℕ)) =
          ((i : ℝ) + 1) / (M - i) := by
        have h5 : ((i + 1 + j : ℕ) : ℝ) ≠ 0 := hm'.ne'
        have h6 : (M : ℝ) / (i + 1 + j : ℕ) - 1 + ((j : ℝ) + 1) / (i + 1 + j : ℕ) =
            ((M : ℝ) - i) / (i + 1 + j : ℕ) := by
          field_simp
          push_cast
          ring
        have h7 : 1 - (j : ℝ) / (i + 1 + j : ℕ) = ((i : ℝ) + 1) / (i + 1 + j : ℕ) := by
          field_simp
          push_cast
          ring
        rw [h6, h7, div_div_div_cancel_right₀ h5]
      rw [h4, div_mul_div_comm, h2, mul_div_mul_right _ _ h3.ne']
  have hγ1 : (0 : ℝ) < γ - 1 := by linarith
  set ρ := 1 / (γ - 1) with hρdef
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := by rw [hρdef, div_lt_one hγ1]; linarith
  have hlim : (γ - 2) / (γ - 1) = 1 - ρ := by rw [hρdef]; field_simp; ring
  rw [hlim]
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · -- lower bound
    have h1 : Tendsto (fun m : ℕ => ((n m : ℝ) / m - 2) / ((n m : ℝ) / m - 1)) atTop
        (𝓝 (1 - ρ)) := by
      rw [← hlim]
      exact (hn.sub_const 2).div (hn.sub_const 1) hγ1.ne'
    filter_upwards [h1.eventually (lt_mem_nhds ha), hbig, hm0] with m h2 h3 h4
    refine h2.trans_le ?_
    have h5 : ((n m : ℝ) / m - 2) / ((n m : ℝ) / m - 1) = ((n m : ℝ) - 2 * m) / ((n m : ℝ) - m) := by
      rw [div_sub' h4.ne', div_sub' h4.ne', div_div_div_cancel_right₀ h4.ne']
      ring
    rw [h5, lastFraction, div_le_div_iff₀ (by linarith) (sum_choose_pos _ _)]
    -- the telescoping identity
    have htel : ∀ (N M : ℕ), M ≤ N → ∑ k ∈ range (M + 1), ((N : ℝ) - 2 * k) * N.choose k =
        N.choose M * ((N : ℝ) - M) := by
      intro N M hM
      induction M with
      | zero => simp
      | succ M ih =>
        rw [sum_range_succ, ih (by omega)]
        have := Nat.choose_succ_right_eq N M
        have h : (N.choose (M + 1) : ℝ) * (M + 1) = N.choose M * ((N : ℝ) - M) := by
          rw [← Nat.cast_sub (show M ≤ N by omega)]
          exact_mod_cast this
        rw [← h]
        push_cast
        ring
    rw [← htel (n m) m (by exact_mod_cast (show (m : ℝ) ≤ n m by linarith)), Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have : (k : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hk)
    linarith
  · -- upper bound
    have h1 : Tendsto (fun J : ℕ => (∑ j ∈ range J, ρ ^ j)⁻¹) atTop (𝓝 (1 - ρ)) := by
      have h2 := (hasSum_geometric_of_lt_one hρ0.le hρ1).tendsto_sum_nat
      have h3 := h2.inv₀ (inv_ne_zero (sub_pos.2 hρ1).ne')
      rwa [inv_inv] at h3
    obtain ⟨J, hJ, hJ0⟩ := ((h1.eventually (gt_mem_nhds ha)).and (eventually_gt_atTop 0)).exists
    have h2 : Tendsto (fun m : ℕ => (∑ j ∈ range J, ((n m).choose (m - j) : ℝ) /
        (n m).choose m)⁻¹) atTop (𝓝 (∑ j ∈ range J, ρ ^ j)⁻¹) :=
      (tendsto_finsetSum _ fun j _ => hρ j).inv₀ (Finset.sum_pos (fun j _ => pow_pos hρ0 j)
        (nonempty_range_iff.2 hJ0.ne')).ne'
    filter_upwards [h2.eventually (gt_mem_nhds hJ), hbig, eventually_ge_atTop J] with m h3 h4 h5
    refine lt_of_le_of_lt ?_ h3
    have h6 : 0 < ((n m).choose m : ℝ) := by
      have : (m : ℝ) ≤ n m := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      exact_mod_cast Nat.choose_pos (by exact_mod_cast this)
    rw [← Finset.sum_div, inv_div, lastFraction]
    have hsub : ∑ j ∈ range J, ((n m).choose (m - j) : ℝ) ≤
        ∑ k ∈ range (m + 1), ((n m).choose k : ℝ) := by
      rw [← Finset.sum_range_reflect (fun k => ((n m).choose k : ℝ)) (m + 1)]
      simp only [Nat.add_sub_cancel_right]
      exact Finset.sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
        fun _ _ _ => Nat.cast_nonneg _
    refine div_le_div_of_nonneg_left h6.le ?_ hsub
    refine Finset.sum_pos' (fun _ _ => Nat.cast_nonneg _) ⟨0, mem_range.2 hJ0, ?_⟩
    simpa using h6

/-- If `n / m → γ ≤ 2`, the last term of the sum of the first `m + 1` binomial coefficients of row
`n` is a vanishing fraction of the sum. -/
theorem tendsto_lastFraction_zero {n : ℕ → ℕ} {γ : ℝ} (hγ : γ ≤ 2)
    (hn : Tendsto (fun m => (n m : ℝ) / m) atTop (𝓝 γ)) :
    Tendsto (fun m => lastFraction (n m) m) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun m =>
    ha.trans_le (lastFraction_nonneg _ _), fun a ha => ?_⟩
  set δ := min a 1 / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδa : δ < a := by
    have := min_le_left a 1
    rw [hδ]
    linarith
  have h1 : Tendsto (fun m : ℕ => ((⌈(2 + δ) * m⌉₊ : ℕ) : ℝ) / m) atTop (𝓝 (2 + δ)) :=
    (tendsto_nat_ceil_mul_div_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  have h2 := tendsto_lastFraction (by linarith) h1
  have h3 : (2 + δ - 2) / (2 + δ - 1) < a := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  filter_upwards [h2.eventually (gt_mem_nhds h3), eventually_gt_atTop 0,
    hn.eventually (gt_mem_nhds (show γ < 2 + δ by linarith))] with m h4 h5 h6
  refine lt_of_le_of_lt (lastFraction_mono m ?_) h4
  have h7 : (0 : ℝ) < m := by exact_mod_cast h5
  have : (n m : ℝ) ≤ ⌈(2 + δ) * m⌉₊ := ((div_lt_iff₀ h7).1 h6).le.trans (Nat.le_ceil _)
  exact_mod_cast this

theorem separableCount_pred_div {N d : ℕ} (hN : 0 < N) (hd : 0 < d) :
    (separableCount N (d - 1) : ℝ) / separableCount N d = 1 - lastFraction (N - 1) (d - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have h := sum_choose_pos n m
  simp only [separableCount, Nat.add_sub_cancel, lastFraction, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_sum]
  rw [mul_div_mul_left _ _ two_ne_zero, eq_sub_iff_add_eq, ← add_div, ← sum_range_succ,
    div_self h.ne']

/-- If `N d / d → β`, then `(N (m + 1) - 1) / m → β`. -/
theorem tendsto_pred_div {N : ℕ → ℕ} {β : ℝ} (hN : Tendsto (fun d => (N d : ℝ) / d) atTop (𝓝 β)) :
    Tendsto (fun m => ((N (m + 1) - 1 : ℕ) : ℝ) / m) atTop (𝓝 β) := by
  have h1 : Tendsto (fun m : ℕ => (N (m + 1) : ℝ) / (m + 1 : ℕ)) atTop (𝓝 β) :=
    hN.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun m : ℕ => 1 + 1 / (m : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_div_atTop_nhds_zero_nat 1)
  have h3 : Tendsto (fun m : ℕ => (N (m + 1) : ℝ) / m) atTop (𝓝 β) := by
    have := h1.mul h2
    rw [mul_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have : (0 : ℝ) < m := by exact_mod_cast hm
    push_cast
    field_simp
  have h4 : Tendsto (fun m : ℕ => (N (m + 1) : ℝ) / m - 1 / m) atTop (𝓝 β) := by
    simpa using h3.sub (tendsto_const_div_atTop_nhds_zero_nat 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h4 h3 (fun m => ?_) fun m => ?_
  · rw [← sub_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m)
    have : N (m + 1) ≤ N (m + 1) - 1 + 1 := by omega
    have : (N (m + 1) : ℝ) ≤ (N (m + 1) - 1 : ℕ) + 1 := by exact_mod_cast this
    linarith
  · exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _) (Nat.cast_nonneg m)

end SeparatingCapacity

open SeparatingCapacity

/-- **Separating capacity, below two vectors for each dimension** (T. M. Cover, *Geometrical and
statistical properties of systems of linear inequalities with applications in pattern recognition*,
1965): if `N d / d → β < 2`, the fraction of the dichotomies of `N d` vectors in general position
in dimension `d` that are separable by a hyperplane through the origin tends to `1`. -/
theorem tendsto_separableCount_div_of_lt_two {N : ℕ → ℕ} {β : ℝ} (hβ : β < 2)
    (hN : Tendsto (fun d => (N d : ℝ) / d) atTop (𝓝 β)) :
    Tendsto (fun d => (separableCount (N d) d : ℝ) / 2 ^ N d) atTop (𝓝 1) := by
  have h0 : Tendsto (fun d : ℕ => 1 - ((N d : ℝ) / d) * (1 / (d : ℝ)) / (2 - (N d : ℝ) / d) ^ 2)
      atTop (𝓝 1) := by
    have := (hN.mul (tendsto_const_div_atTop_nhds_zero_nat 1)).div ((hN.const_sub 2).pow 2)
      (pow_ne_zero 2 (by linarith))
    rw [mul_zero, zero_div] at this
    have h := this.const_sub 1
    rwa [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 tendsto_const_nhds ?_ ?_
  · filter_upwards [hN.eventually (gt_mem_nhds hβ), eventually_gt_atTop 0] with d h1 h2
    have hd : (0 : ℝ) < d := by exact_mod_cast h2
    have h3 : (N d : ℝ) < 2 * d := (div_lt_iff₀ hd).1 h1
    have h4 : ((N d : ℝ) / d) * (1 / (d : ℝ)) / (2 - (N d : ℝ) / d) ^ 2 =
        N d / (2 * d - N d) ^ 2 := by
      have : (2 * (d : ℝ) - N d) ≠ 0 := by linarith
      rw [show 2 - (N d : ℝ) / d = (2 * d - N d) / d by field_simp]
      field_simp
    rw [h4]
    rcases Nat.eq_zero_or_pos (N d) with h5 | h5
    · simp [h5, separableCount]
    obtain ⟨n, hn⟩ : ∃ n, N d = n + 1 := ⟨N d - 1, by omega⟩
    rw [hn] at h3 ⊢
    have h6 : (0 : ℝ) < 2 * d - (n + 1 : ℕ) := by linarith
    have hT : ∑ k ∈ range (n + 1), (n.choose k : ℝ) ≤
        ∑ k ∈ range d, (n.choose k : ℝ) + ∑ k ∈ Ico d (n + 1), (n.choose k : ℝ) := by
      rcases le_or_gt d (n + 1) with h | h
      · rw [Finset.sum_range_add_sum_Ico _ h]
      · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, add_zero]
        exact Finset.sum_le_sum_of_subset_of_nonneg (range_subset_range.2 h.le)
          fun _ _ _ => Nat.cast_nonneg _
    rw [sum_choose_cast] at hT
    have hC := sq_mul_sum_choose_le (n := n) (T := Ico d (n + 1)) (a := 2 * d - (n + 1 : ℕ))
      (fun k hk => mem_range.2 (mem_Ico.1 hk).2) h6.le (fun k hk => by
        have : (d : ℝ) ≤ k := by exact_mod_cast (mem_Ico.1 hk).1
        rw [abs_sub_comm]
        refine le_trans ?_ (le_abs_self _)
        push_cast
        linarith)
    have h7 : (0 : ℝ) < 2 ^ n := by positivity
    have hsc : (separableCount (n + 1) d : ℝ) / 2 ^ (n + 1) =
        (∑ k ∈ range d, (n.choose k : ℝ)) / 2 ^ n := by
      simp only [separableCount]
      push_cast
      rw [pow_succ, mul_comm (2 ^ n : ℝ) 2, mul_div_mul_left _ _ two_ne_zero]
    rw [hsc, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    have h8 : 1 - (∑ k ∈ range d, (n.choose k : ℝ)) / 2 ^ n ≤
        (∑ k ∈ Ico d (n + 1), (n.choose k : ℝ)) / 2 ^ n := by
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ h7]
      linarith
    refine (mul_le_mul_of_nonneg_right h8 (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ h7, mul_comm (∑ k ∈ Ico d (n + 1), (n.choose k : ℝ))]
    refine hC.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ h7.le
    push_cast
    linarith
  · filter_upwards with d
    rw [div_le_one (by positivity)]
    rcases Nat.eq_zero_or_pos (N d) with h5 | h5
    · simp [h5, separableCount]
    obtain ⟨n, hn⟩ : ∃ n, N d = n + 1 := ⟨N d - 1, by omega⟩
    rw [hn]
    have h6 : ∑ k ∈ range d, n.choose k ≤ 2 ^ n := by
      rw [← Nat.sum_range_choose]
      rcases le_or_gt d (n + 1) with h | h
      · exact Finset.sum_le_sum_of_subset (range_subset_range.2 h)
      · rw [← Finset.sum_range_add_sum_Ico _ h.le]
        refine (Nat.add_le_add_left (Finset.sum_nonpos fun k hk => ?_) _).trans (Nat.add_zero _).le
        exact (Nat.choose_eq_zero_of_lt (mem_Ico.1 hk).1).le
    have h7 : separableCount (n + 1) d ≤ 2 ^ (n + 1) := by
      rw [pow_succ, mul_comm]
      exact Nat.mul_le_mul_left 2 h6
    exact_mod_cast h7

/-- **Separating capacity, above two vectors for each dimension** (T. M. Cover, *Geometrical and
statistical properties of systems of linear inequalities with applications in pattern recognition*,
1965): if `N d / d → β > 2`, the fraction of the dichotomies of `N d` vectors in general position
in dimension `d` that are separable by a hyperplane through the origin tends to `0`. -/
theorem tendsto_separableCount_div_of_two_lt {N : ℕ → ℕ} {β : ℝ} (hβ : 2 < β)
    (hN : Tendsto (fun d => (N d : ℝ) / d) atTop (𝓝 β)) :
    Tendsto (fun d => (separableCount (N d) d : ℝ) / 2 ^ N d) atTop (𝓝 0) := by
  have h0 : Tendsto (fun d : ℕ => ((N d : ℝ) / d) * (1 / (d : ℝ)) /
      ((N d : ℝ) / d - 2 - 1 / (d : ℝ)) ^ 2) atTop (𝓝 0) := by
    have hi := tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
    have := (hN.mul hi).div (((hN.sub_const 2).sub hi).pow 2)
      (pow_ne_zero 2 (by rw [sub_zero]; linarith))
    rwa [mul_zero, zero_div] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Eventually.of_forall fun d => by positivity) ?_
  have hi := tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
  have hpos := ((hN.sub_const 2).sub hi).eventually
    (lt_mem_nhds (show (0 : ℝ) < β - 2 - 0 by linarith))
  filter_upwards [hpos, eventually_gt_atTop 0] with d h1 h2
  have hd : (0 : ℝ) < d := by exact_mod_cast h2
  have e : (N d : ℝ) / d - 2 - 1 / (d : ℝ) = (N d - 2 * d - 1) / d := by field_simp
  rw [e] at h1 ⊢
  have h3 : (0 : ℝ) < N d - 2 * d - 1 := by
    by_contra h
    exact absurd h1 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hd.le))
  have h4 : ((N d : ℝ) / d) * (1 / (d : ℝ)) / ((N d - 2 * d - 1) / d) ^ 2 =
      N d / (N d - 2 * d - 1) ^ 2 := by
    have := h3.ne'
    field_simp
  rw [h4]
  have h5 : 0 < N d := by
    have : (0 : ℝ) < N d := by linarith
    exact_mod_cast this
  obtain ⟨n, hn⟩ : ∃ n, N d = n + 1 := ⟨N d - 1, by omega⟩
  rw [hn] at h3 ⊢
  have hdn : d ≤ n + 1 := by
    have : (d : ℝ) ≤ (n + 1 : ℕ) := by linarith
    exact_mod_cast this
  have hC := sq_mul_sum_choose_le (n := n) (T := range d) (a := (n + 1 : ℕ) - 2 * d - 1)
    (range_subset_range.2 hdn) h3.le (fun k hk => by
      have : (k : ℝ) ≤ d := by exact_mod_cast (mem_range.1 hk).le
      refine le_trans ?_ (le_abs_self _)
      push_cast
      linarith)
  have h7 : (0 : ℝ) < 2 ^ n := by positivity
  have hsc : (separableCount (n + 1) d : ℝ) / 2 ^ (n + 1) =
      (∑ k ∈ range d, (n.choose k : ℝ)) / 2 ^ n := by
    simp only [separableCount]
    push_cast
    rw [pow_succ, mul_comm (2 ^ n : ℝ) 2, mul_div_mul_left _ _ two_ne_zero]
  rw [hsc, div_le_div_iff₀ h7 (pow_pos h3 2), mul_comm]
  refine hC.trans (mul_le_mul_of_nonneg_right ?_ h7.le)
  push_cast
  linarith

/-- **The probability of ambiguous generalization, below capacity** (T. M. Cover, *Geometrical and
statistical properties of systems of linear inequalities with applications in pattern recognition*,
1965): if `N d / d → β ≤ 2`, then `separableCount (N d) (d - 1) / separableCount (N d) d` tends to
`1`. -/
theorem tendsto_separableCount_pred_div_of_le_two {N : ℕ → ℕ} {β : ℝ} (hβ : β ≤ 2)
    (hN : Tendsto (fun d => (N d : ℝ) / d) atTop (𝓝 β)) :
    Tendsto (fun d => (separableCount (N d) (d - 1) : ℝ) / separableCount (N d) d) atTop
      (𝓝 1) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have h1 := tendsto_lastFraction_zero hβ (tendsto_pred_div hN)
  have h2 : Tendsto (fun m => 1 - lastFraction (N (m + 1) - 1) m) atTop (𝓝 1) := by
    simpa using h1.const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h2 tendsto_const_nhds (fun m => ?_) fun m => ?_
  · rcases Nat.eq_zero_or_pos (N (m + 1)) with h | h
    · simp only [h, separableCount, Nat.cast_one, div_one]
      linarith [lastFraction_nonneg (0 - 1) m]
    · exact (separableCount_pred_div h (Nat.succ_pos m)).ge
  · rcases Nat.eq_zero_or_pos (N (m + 1)) with h | h
    · simp only [h, separableCount, Nat.cast_one, div_one, le_refl]
    · refine (separableCount_pred_div h (Nat.succ_pos m)).le.trans ?_
      linarith [lastFraction_nonneg (N (m + 1) - 1) (m + 1 - 1)]

/-- **The probability of ambiguous generalization, above capacity** (T. M. Cover, *Geometrical and
statistical properties of systems of linear inequalities with applications in pattern recognition*,
1965): if `N d / d → β > 2`, then `separableCount (N d) (d - 1) / separableCount (N d) d` tends to
`1 / (β - 1)`. -/
theorem tendsto_separableCount_pred_div_of_two_lt {N : ℕ → ℕ} {β : ℝ} (hβ : 2 < β)
    (hN : Tendsto (fun d => (N d : ℝ) / d) atTop (𝓝 β)) :
    Tendsto (fun d => (separableCount (N d) (d - 1) : ℝ) / separableCount (N d) d) atTop
      (𝓝 (1 / (β - 1))) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have h1 := tendsto_lastFraction hβ (tendsto_pred_div hN)
  have h2 : Tendsto (fun m => 1 - lastFraction (N (m + 1) - 1) m) atTop (𝓝 (1 / (β - 1))) := by
    have e : 1 / (β - 1) = 1 - (β - 2) / (β - 1) := by
      have : β - 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [e]
    exact h1.const_sub 1
  refine h2.congr' ?_
  have h3 := (hN.comp (tendsto_add_atTop_nat 1)).eventually (lt_mem_nhds hβ)
  filter_upwards [h3] with m h
  refine (separableCount_pred_div ?_ (Nat.succ_pos m)).symm
  by_contra h0
  have h0 : N (m + 1) = 0 := by omega
  simp only [Function.comp_apply, h0, Nat.cast_zero, zero_div] at h
  linarith

end TopComb
