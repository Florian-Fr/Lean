module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Partial colorings from costs of rows

For real rows `v i` on a set `S` of `m` points, a partial coloring is a function
`x : S → {-1, 0, 1}` with at least `m / 8` nonzero values.
`TopComb.Discrepancy.exists_partialColoring_of_rowCost`: there is a partial coloring with
`|⟨x, v i⟩| ≤ 2 l i ‖v i‖` for all rows if the costs `rowCost (l i)` have the sum at most `m / 100`.
`TopComb.Discrepancy.exists_partialColoring` is the form with one unspecified constant.

This replaces the partial coloring theorem of S. Mendelson that is cited in Appendix C. The proof
is a count without entropy. For uniform signs `ε`, the normalized sum `⟨ε, v i⟩ / ‖v i‖` is
rounded to a multiple of `4 l i`. The rounded values have a code, that is, weights with the sum at
most `1`, such that the mean of the negative logarithm of the weight is `O(rowCost (l i))`. So
half of the signs have few tuples of rounded values, and two signs with the same tuple differ in
at least `m / 8` places. Half of their difference is the partial coloring.

Source: M. Kim, A. Lopez, J. Seo, P. Soberón, *Topological Tverberg theorems with tolerance*,
arXiv:2612.30206, Appendix C.
-/

@[expose] public section

open Finset Real

namespace TopComb.Discrepancy

/-- The cost of a row `v` whose signed sum is to be at most a constant times `l * ‖v‖`:
`exp (-l ^ 2)` for `l ≥ 1` and `1 + log (1 / l)` for `l < 1`. -/
noncomputable def rowCost (l : ℝ) : ℝ :=
  if 1 ≤ l then exp (-l ^ 2) else 1 + log (1 / l)

/-- Costs are positive. -/
theorem rowCost_pos {l : ℝ} (hl : 0 < l) : 0 < rowCost l := by
  unfold rowCost
  split_ifs with h
  · exact exp_pos _
  · have := log_nonneg (one_le_one_div hl (not_le.1 h).le)
    linarith

variable {S L : Type*}

/-! ### Random signs -/

/-- The sign of a Boolean value. -/
private def sg (b : Bool) : ℝ := if b then 1 else -1

private theorem sg_mul_self (b : Bool) : sg b * sg b = 1 := by cases b <;> simp [sg]

private theorem sum_exp_sg [Fintype S] [DecidableEq S] (v : S → ℝ) :
    ∑ ε : S → Bool, exp (∑ s, sg (ε s) * v s) ≤
      2 ^ Fintype.card S * exp ((∑ s, v s ^ 2) / 2) := by
  have h1 : ∀ ε : S → Bool, exp (∑ s, sg (ε s) * v s) = ∏ s, exp (sg (ε s) * v s) :=
    fun ε => exp_sum _ _
  simp_rw [h1]
  have h2 := Finset.prod_univ_sum (fun _ : S => (univ : Finset Bool))
    (fun s b => exp (sg b * v s))
  rw [Fintype.piFinset_univ] at h2
  rw [← h2, sum_div, exp_sum, ← card_univ, ← prod_const, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun s _ => sum_nonneg fun b _ => (exp_pos _).le) fun s _ => ?_
  have := cosh_le_exp_half_sq (v s)
  rw [cosh_eq] at this
  simp only [Fintype.sum_bool, sg]
  norm_num
  linarith

/-- The normalized signed sum of a row. -/
private noncomputable def nsum [Fintype S] (v : S → ℝ) (ε : S → Bool) : ℝ :=
  (∑ s, sg (ε s) * v s) / √(∑ s, v s ^ 2)

private theorem sum_exp_nsum [Fintype S] [DecidableEq S] (v : S → ℝ) (a : ℝ) :
    ∑ ε : S → Bool, exp (a * nsum v ε) ≤ 2 ^ Fintype.card S * exp (a ^ 2 / 2) := by
  have h := sum_exp_sg fun s => a * v s / √(∑ s, v s ^ 2)
  have h1 : ∀ ε : S → Bool, a * nsum v ε = ∑ s, sg (ε s) * (a * v s / √(∑ s, v s ^ 2)) := by
    intro ε
    rw [nsum, sum_div, mul_sum]
    exact sum_congr rfl fun s _ => by ring
  simp_rw [h1]
  refine h.trans ?_
  gcongr
  have h0 : 0 ≤ ∑ s, v s ^ 2 := sum_nonneg fun s _ => sq_nonneg _
  simp_rw [div_pow, mul_pow]
  rw [← sum_div, ← mul_sum, sq_sqrt h0]
  exact div_le_of_le_mul₀ h0 (sq_nonneg a) le_rfl

private theorem sum_cosh_nsum [Fintype S] [DecidableEq S] (v : S → ℝ) (a : ℝ) :
    ∑ ε : S → Bool, cosh (a * nsum v ε) ≤ 2 ^ Fintype.card S * exp (a ^ 2 / 2) := by
  have h1 := sum_exp_nsum v a
  have h2 := sum_exp_nsum v (-a)
  simp_rw [cosh_eq]
  rw [← sum_div, sum_add_distrib]
  simp only [neg_mul, even_two, Even.neg_pow] at h2
  linarith

/-- A Hamming ball of radius `m / 8`. -/
private theorem card_ball_le [Fintype S] [DecidableEq S] (ε₀ : S → Bool) :
    (#{ε : S → Bool | 8 * #{s | ε s ≠ ε₀ s} < Fintype.card S} : ℝ) ≤
      2 ^ Fintype.card S * exp (-(9 / 32) * Fintype.card S) := by
  set m := Fintype.card S with hm
  have h := sum_exp_sg fun s => 3 / 4 * sg (ε₀ s)
  have h1 : ∑ s, (3 / 4 * sg (ε₀ s)) ^ 2 = 9 / 16 * (m : ℝ) := by
    have : ∀ s, (3 / 4 * sg (ε₀ s)) ^ 2 = 9 / 16 := fun s => by
      have := sg_mul_self (ε₀ s)
      linear_combination (9 / 16) * this
    simp [this, hm, mul_comm]
  rw [h1] at h
  have h2 : ∀ ε ∈ ({ε : S → Bool | 8 * #{s | ε s ≠ ε₀ s} < m} : Finset _),
      exp (9 / 16 * m) ≤ exp (∑ s, sg (ε s) * (3 / 4 * sg (ε₀ s))) := by
    intro ε hε
    rw [mem_filter] at hε
    have hd : (8 * #{s | ε s ≠ ε₀ s} : ℝ) < m := by exact_mod_cast hε.2
    have h3 : ∀ s, sg (ε s) * (3 / 4 * sg (ε₀ s)) =
        3 / 4 - 3 / 2 * (if ε s ≠ ε₀ s then 1 else 0) := by
      intro s
      cases ε s <;> cases ε₀ s <;> norm_num [sg]
    simp_rw [h3]
    rw [sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ, ← hm, nsmul_eq_mul]
    exact exp_le_exp.2 (by linarith)
  have h4 := (sum_le_sum h2).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => (exp_pos _).le)
  rw [sum_const, nsmul_eq_mul] at h4
  have h5 := h4.trans h
  rw [← le_div_iff₀ (exp_pos _), mul_div_assoc, ← exp_sub] at h5
  convert h5 using 3
  ring

/-! ### A code for the rounded values of a row -/

private theorem sum_pow_natAbs_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (B : Finset ℤ) :
    ∑ b ∈ B, r ^ b.natAbs ≤ 2 / (1 - r) := by
  have h2 : ∀ D : Finset ℤ, Set.InjOn Int.natAbs (D : Set ℤ) →
      ∑ b ∈ D, r ^ b.natAbs ≤ 1 / (1 - r) := by
    intro D hD
    rw [← sum_image (f := fun n => r ^ n) hD, one_div, ← tsum_geometric_of_lt_one h0 h1]
    exact (summable_geometric_of_lt_one h0 h1).sum_le_tsum _ fun n _ => pow_nonneg h0 n
  rw [← sum_filter_add_sum_filter_not B (fun b => 0 ≤ b)]
  have h3 := h2 (B.filter fun b => 0 ≤ b) (by
    intro a ha b hb hab
    simp only [coe_filter, Set.mem_ofPred_eq] at ha hb
    omega)
  have h4 := h2 (B.filter fun b => ¬ 0 ≤ b) (by
    intro a ha b hb hab
    simp only [coe_filter, Set.mem_ofPred_eq] at ha hb
    omega)
  calc _ ≤ 1 / (1 - r) + 1 / (1 - r) := add_le_add h3 h4
    _ = _ := by ring

/-- The upper bound for the cost of the rounded value of `y`. -/
private noncomputable def costBound (l y : ℝ) : ℝ :=
  if 1 ≤ l then exp (-l ^ 2) + 8 * exp (-3 * l ^ 2) * cosh (2 * l * y)
  else 2 + log (1 / l) + cosh y / 4

private theorem natAbs_round_le (y : ℝ) : ((round y).natAbs : ℝ) ≤ |y| + 1 / 2 := by
  have h := abs_sub_round y
  rw [Nat.cast_natAbs, Int.cast_abs]
  have := abs_sub_abs_le_abs_sub (round y : ℝ) y
  rw [abs_sub_comm] at this
  linarith

private theorem abs_le_cosh (y : ℝ) : |y| ≤ cosh y := by
  have h1 := add_one_le_exp |y|
  have h2 := add_one_le_exp (-|y|)
  rw [← cosh_abs, cosh_eq]
  have := abs_nonneg y
  have h3 := quadratic_le_exp_of_nonneg this
  have h4 := exp_pos (-|y|)
  nlinarith [sq_nonneg (|y| - 1)]

private theorem exists_code {l : ℝ} (hl : 0 < l) : ∃ p : ℤ → ℝ, (∀ b, 0 < p b) ∧
    (∀ B : Finset ℤ, ∑ b ∈ B, p b ≤ 1) ∧
    ∀ y : ℝ, -log (p (round (y / (4 * l)))) ≤ costBound l y := by
  by_cases h : 1 ≤ l
  · set q : ℝ := exp (-l ^ 2) / 2 with hq
    have hq0 : 0 < q := by positivity
    have hq1 : q ≤ 1 / 2 := by
      have : exp (-l ^ 2) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
      linarith
    refine ⟨fun b => if b = 0 then 1 - q else q / 4 * (1 / 2) ^ b.natAbs, fun b => ?_,
      fun B => ?_, fun y => ?_⟩
    · dsimp only
      split_ifs
      · linarith
      · positivity
    · have h1 : ∀ b : ℤ, (if b = 0 then 1 - q else q / 4 * (1 / 2) ^ b.natAbs) ≤
          (if b = 0 then 1 - q else 0) + q / 4 * (1 / 2) ^ b.natAbs := by
        intro b
        split_ifs
        · have : 0 < q / 4 * (1 / 2) ^ b.natAbs := by positivity
          linarith
        · linarith
      refine (sum_le_sum fun b _ => h1 b).trans ?_
      rw [sum_add_distrib, ← mul_sum, sum_ite_eq']
      have h2 := sum_pow_natAbs_le (r := 1 / 2) (by norm_num) (by norm_num) B
      norm_num at h2 ⊢
      split_ifs <;> nlinarith
    · rw [costBound, ite_eq_left h]
      set b := round (y / (4 * l)) with hb
      have hc : 0 < cosh (2 * l * y) := cosh_pos _
      dsimp only
      split_ifs with hb0
      · have h1 := one_sub_inv_le_log_of_pos (x := 1 - q) (by linarith)
        have h2 : (1 - q)⁻¹ ≤ 1 + 2 * q := by
          rw [inv_le_iff_one_le_mul₀ (by linarith)]
          nlinarith
        have h3 : 0 < 8 * exp (-3 * l ^ 2) * cosh (2 * l * y) := by positivity
        have h4 : 2 * q = exp (-l ^ 2) := by rw [hq]; ring
        linarith
      · have hn : (1 : ℝ) ≤ b.natAbs := by
          exact_mod_cast Nat.one_le_iff_ne_zero.2 (Int.natAbs_ne_zero.2 hb0)
        set n : ℝ := (b.natAbs : ℝ) with hndef
        have h1 : n ≤ |y| / (4 * l) + 1 / 2 := by
          have := natAbs_round_le (y / (4 * l))
          rwa [abs_div, abs_of_pos (by positivity : 0 < 4 * l)] at this
        have h2 : 2 * l * n ≤ |y| := by
          have h3 : n / 2 ≤ |y| / (4 * l) := by linarith
          rw [le_div_iff₀ (by positivity)] at h3
          linarith
        have h4 : -log (q / 4 * (1 / 2) ^ b.natAbs) = l ^ 2 + (3 + n) * log 2 := by
          rw [log_mul (by positivity) (by positivity), log_pow, hq, div_div,
            log_div (by positivity) (by norm_num), log_exp, one_div, log_inv,
            show (2 * 4 : ℝ) = 2 ^ 3 by norm_num, log_pow]
          push_cast
          ring
        rw [h4]
        have h5 : l ^ 2 + (3 + n) * log 2 ≤ 4 * (l ^ 2 * n) := by
          have := log_two_lt_d9
          have h6 : 1 ≤ l ^ 2 := by nlinarith
          have h7 : (3 + n) * log 2 ≤ (3 + n) * 0.7 := by
            apply mul_le_mul_of_nonneg_left <;> linarith
          nlinarith [mul_nonneg (sub_nonneg.2 h6) (sub_nonneg.2 hn)]
        have h8 : exp (4 * (l ^ 2 * n)) / 2 ≤ cosh (2 * l * y) := by
          rw [← cosh_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * l), cosh_eq]
          have h9 : exp (4 * (l ^ 2 * n)) ≤ exp (2 * l * |y|) := exp_le_exp.2 (by nlinarith)
          have := exp_pos (-(2 * l * |y|))
          linarith
        have h10 : l ^ 2 * n ≤ exp (-3 * l ^ 2) * exp (4 * (l ^ 2 * n)) := by
          rw [← exp_add]
          have h11 := add_one_le_exp (-3 * l ^ 2 + 4 * (l ^ 2 * n))
          nlinarith [mul_nonneg (sq_nonneg l) (sub_nonneg.2 hn)]
        have h12 := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ 8 * exp (-3 * l ^ 2))
        have h13 := exp_pos (-l ^ 2)
        linarith
  · have hl1 : l < 1 := not_le.1 h
    refine ⟨fun b => l / 4 * exp (-l) ^ b.natAbs, fun b => by positivity, fun B => ?_,
      fun y => ?_⟩
    · rw [← mul_sum]
      have h1 : exp (-l) ≤ 1 - l / 2 := by
        rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
        have := add_one_le_exp l
        nlinarith
      have h2 := sum_pow_natAbs_le (exp_pos (-l)).le (by linarith) B
      have h3 : 2 / (1 - exp (-l)) ≤ 4 / l := by
        rw [div_le_div_iff₀ (by linarith) hl]
        linarith
      calc _ ≤ l / 4 * (4 / l) := by gcongr; exact h2.trans h3
        _ = 1 := by field_simp
    · rw [costBound, ite_eq_right h]
      set b := round (y / (4 * l)) with hb
      dsimp only
      have h1 : (b.natAbs : ℝ) ≤ |y| / (4 * l) + 1 / 2 := by
        have := natAbs_round_le (y / (4 * l))
        rwa [abs_div, abs_of_pos (by positivity : 0 < 4 * l)] at this
      have h2 : l * b.natAbs ≤ |y| / 4 + 1 / 2 := by
        calc l * b.natAbs ≤ l * (|y| / (4 * l) + 1 / 2) := by gcongr
          _ = |y| / 4 + l / 2 := by field_simp
          _ ≤ _ := by linarith
      rw [log_mul (by positivity) (by positivity), log_pow, log_exp, log_div hl.ne' (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow, one_div, log_inv]
      have := log_two_lt_d9
      have := abs_le_cosh y
      rw [Nat.cast_natAbs, Int.cast_abs] at h2 ⊢
      push_cast
      linarith

private theorem sum_costBound_le [Fintype S] [DecidableEq S] (v : S → ℝ) {l : ℝ} (hl : 0 < l) :
    ∑ ε : S → Bool, costBound l (nsum v ε) ≤ 2 ^ Fintype.card S * (9 * rowCost l) := by
  have hc : #(univ : Finset (S → Bool)) = 2 ^ Fintype.card S := by simp
  unfold costBound rowCost
  split_ifs with h
  · have h1 := sum_cosh_nsum v (2 * l)
    rw [sum_add_distrib, ← mul_sum, sum_const, hc, nsmul_eq_mul]
    push_cast
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 8 * exp (-3 * l ^ 2))
    have h3 : exp (-3 * l ^ 2) * exp ((2 * l) ^ 2 / 2) = exp (-l ^ 2) := by
      rw [← exp_add]; ring_nf
    calc _ ≤ _ := add_le_add_right h2 _
      _ = 2 ^ Fintype.card S * exp (-l ^ 2) + 8 * 2 ^ Fintype.card S *
          (exp (-3 * l ^ 2) * exp ((2 * l) ^ 2 / 2)) := by ring
      _ = _ := by rw [h3]; ring
  · have h1 := sum_cosh_nsum v 1
    simp only [one_mul, one_pow] at h1
    rw [sum_add_distrib, ← sum_div, sum_const, hc, nsmul_eq_mul]
    push_cast
    have h2 : exp (1 / 2 : ℝ) ≤ 2 := by
      have h3 := exp_one_lt_d9
      have h4 : exp (1 / 2 : ℝ) ^ 2 = exp 1 := by rw [← exp_nat_mul]; norm_num
      nlinarith [exp_pos (1 / 2 : ℝ)]
    have h5 : (0 : ℝ) < 2 ^ Fintype.card S := by positivity
    have h6 := log_nonneg (one_le_one_div hl (not_le.1 h).le)
    nlinarith [mul_nonneg h5.le h6, mul_le_mul_of_nonneg_left h2 h5.le]

/-! ### The partial coloring -/

/-- **Partial coloring.** If the total cost of the rows is at most `m / 100`, `m = |S| ≥ 32`, then
there is `x : S → {-1, 0, 1}` with at least `m / 8` nonzero values and `|⟨x, v i⟩| ≤ 2 l i ‖v i‖`
for all rows. -/
theorem exists_partialColoring_of_rowCost [Fintype S] [Fintype L] (hS : 32 ≤ Fintype.card S)
    (v : L → S → ℝ) (l : L → ℝ) (hl : ∀ i, 0 < l i)
    (hcost : ∑ i, rowCost (l i) ≤ Fintype.card S / 100) :
    ∃ x : S → ℤ, (∀ s, x s = -1 ∨ x s = 0 ∨ x s = 1) ∧
      Fintype.card S ≤ 8 * #{s | x s ≠ 0} ∧
      ∀ i, |∑ s, x s * v i s| ≤ 2 * l i * √(∑ s, v i s ^ 2) := by
  classical
  set m := Fintype.card S with hm
  have hm' : (32 : ℝ) ≤ m := by exact_mod_cast hS
  choose p hp0 hp1 hp2 using fun i => exists_code (hl i)
  let b : (S → Bool) → L → ℤ := fun ε i => round (nsum (v i) ε / (4 * l i))
  let c : (S → Bool) → ℝ := fun ε => ∑ i, -log (p i (b ε i))
  have hple : ∀ i z, p i z ≤ 1 := fun i z => by simpa using hp1 i {z}
  have hc0 : ∀ ε, 0 ≤ c ε := fun ε => sum_nonneg fun i _ =>
    neg_nonneg.2 (log_nonpos (hp0 _ _).le (hple _ _))
  have hcsum : ∑ ε, c ε ≤ 2 ^ m * (9 / 100 * m) := by
    calc ∑ ε, c ε ≤ ∑ ε, ∑ i, costBound (l i) (nsum (v i) ε) :=
          sum_le_sum fun ε _ => sum_le_sum fun i _ => hp2 i _
      _ = ∑ i, ∑ ε, costBound (l i) (nsum (v i) ε) := sum_comm
      _ ≤ ∑ i, 2 ^ m * (9 * rowCost (l i)) := sum_le_sum fun i _ => sum_costBound_le (v i) (hl i)
      _ = 2 ^ m * (9 * ∑ i, rowCost (l i)) := by rw [mul_sum, mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  set Λ : ℝ := 18 / 100 * m with hΛ
  have hΛ0 : 0 < Λ := by positivity
  -- at least half of the signs have total cost at most `Λ`
  set Good : Finset (S → Bool) := {ε | c ε ≤ Λ} with hGood
  have hgood : (2 : ℝ) ^ m / 2 ≤ #Good := by
    have h1 : (#(univ.filter fun ε => ¬ c ε ≤ Λ) : ℝ) * Λ ≤ ∑ ε, c ε := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine (sum_le_sum fun ε hε => ?_).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ε _ _ => hc0 ε)
      exact (not_le.1 (mem_filter.1 hε).2).le
    have h2 : (#Good : ℝ) + #(univ.filter fun ε => ¬ c ε ≤ Λ) = 2 ^ m := by
      have := card_filter_add_card_filter_not (s := (univ : Finset (S → Bool))) (fun ε => c ε ≤ Λ)
      rw [card_univ, Fintype.card_fun, Fintype.card_bool, ← hm] at this
      exact_mod_cast this
    have h3 : (#(univ.filter fun ε => ¬ c ε ≤ Λ) : ℝ) * Λ ≤ 2 ^ m / 2 * Λ :=
      (h1.trans hcsum).trans (le_of_eq (by rw [hΛ]; ring))
    have := le_of_mul_le_mul_right h3 hΛ0
    linarith
  -- few tuples of rounded values
  have himg : (#(Good.image b) : ℝ) ≤ exp Λ := by
    have h1 : ∀ β ∈ Good.image b, exp (-Λ) ≤ ∏ i, p i (β i) := by
      intro β hβ
      obtain ⟨ε, hε, rfl⟩ := mem_image.1 hβ
      have h2 : ∏ i, p i (b ε i) = exp (-c ε) := by
        rw [← sum_neg_distrib, exp_sum]
        exact prod_congr rfl fun i _ => by rw [neg_neg, exp_log (hp0 _ _)]
      rw [h2]
      exact exp_le_exp.2 (neg_le_neg (mem_filter.1 hε).2)
    have h3 : ∑ β ∈ Good.image b, ∏ i, p i (β i) ≤ 1 := by
      let t : L → Finset ℤ := fun i => (Good.image b).image fun β => β i
      calc _ ≤ ∑ β ∈ Fintype.piFinset t, ∏ i, p i (β i) :=
            sum_le_sum_of_subset_of_nonneg
              (fun β hβ => Fintype.mem_piFinset.2 fun i => mem_image_of_mem (fun β => β i) hβ)
              fun β _ _ => prod_nonneg fun i _ => (hp0 _ _).le
        _ = ∏ i, ∑ z ∈ t i, p i z := (prod_univ_sum t fun i z => p i z).symm
        _ ≤ 1 := prod_le_one₀ (fun i _ => sum_nonneg fun z _ => (hp0 _ _).le) fun i _ => hp1 i _
    have h4 := (sum_le_sum h1).trans h3
    rw [sum_const, nsmul_eq_mul, exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)] at h4
    exact h4
  -- two signs with the same rounded values that are far apart
  obtain ⟨ε₁, ε₂, hb, hd⟩ : ∃ ε₁ ε₂ : S → Bool, b ε₁ = b ε₂ ∧ m ≤ 8 * #{s | ε₁ s ≠ ε₂ s} := by
    by_contra! hcon
    have h1 : ∀ β ∈ Good.image b, (#{ε ∈ Good | b ε = β} : ℝ) ≤
        2 ^ m * exp (-(9 / 32) * m) := by
      intro β hβ
      obtain ⟨ε₀, -, rfl⟩ := mem_image.1 hβ
      refine le_trans ?_ (card_ball_le ε₀)
      exact_mod_cast card_le_card fun ε hε => by
        simpa using hcon ε ε₀ (mem_filter.1 hε).2
    have h2 : (#Good : ℝ) = ∑ β ∈ Good.image b, (#{ε ∈ Good | b ε = β} : ℝ) := by
      exact_mod_cast card_eq_sum_card_image b Good
    have h3 : (#Good : ℝ) ≤ exp Λ * (2 ^ m * exp (-(9 / 32) * m)) := by
      rw [h2]
      refine (sum_le_sum h1).trans ?_
      rw [sum_const, nsmul_eq_mul]
      gcongr
    have h4 : exp Λ * (2 ^ m * exp (-(9 / 32) * m)) = 2 ^ m * exp (-(81 / 800) * m) := by
      rw [mul_left_comm, ← exp_add, hΛ]
      ring_nf
    have h5 : exp (-(81 / 800) * m : ℝ) ≤ exp (-1) := exp_le_exp.2 (by linarith)
    have h6 : exp (-1 : ℝ) < 1 / 2 := by
      have := exp_neg_one_lt_d9
      linarith
    have h7 : (0 : ℝ) < 2 ^ m := by positivity
    nlinarith
  let z : Bool → Bool → ℤ := fun a a' => if a = a' then 0 else if a then 1 else -1
  have hz : ∀ a a', (z a a' : ℝ) = (sg a - sg a') / 2 := by
    intro a a'; cases a <;> cases a' <;> norm_num [z, sg]
  refine ⟨fun s => z (ε₁ s) (ε₂ s), fun s => ?_, ?_, fun i => ?_⟩
  · dsimp only
    cases ε₁ s <;> cases ε₂ s <;> simp [z]
  · convert hd using 4 with s
    dsimp only
    cases ε₁ s <;> cases ε₂ s <;> simp [z]
  · set N := √(∑ s, v i s ^ 2) with hN
    have h0 : 0 ≤ N := sqrt_nonneg _
    have h1 : ∀ ε, ∑ s, sg (ε s) * v i s = nsum (v i) ε * N := by
      intro ε
      rcases h0.eq_or_lt with h | h
      · rw [← h, mul_zero]
        have h2 : ∑ s, v i s ^ 2 = 0 := by
          rw [hN, eq_comm, sqrt_eq_zero (sum_nonneg fun s _ => sq_nonneg _)] at h
          exact h
        refine sum_eq_zero fun s _ => ?_
        have := (sum_eq_zero_iff_of_nonneg fun s _ => sq_nonneg _).1 h2 s (mem_univ s)
        rw [pow_eq_zero_iff two_ne_zero] at this
        rw [this, mul_zero]
      · rw [nsum, ← hN, div_mul_cancel₀ _ h.ne']
    have h2 : ∑ s, (z (ε₁ s) (ε₂ s) : ℝ) * v i s =
        (nsum (v i) ε₁ - nsum (v i) ε₂) / 2 * N := by
      have h3 : ∀ s, (z (ε₁ s) (ε₂ s) : ℝ) * v i s =
          (sg (ε₁ s) * v i s - sg (ε₂ s) * v i s) / 2 := fun s => by rw [hz]; ring
      simp_rw [h3]
      rw [← sum_div, sum_sub_distrib, h1, h1]
      ring
    have h4 : |nsum (v i) ε₁ - nsum (v i) ε₂| ≤ 4 * l i := by
      have h5 := abs_sub_round (nsum (v i) ε₁ / (4 * l i))
      have h6 := abs_sub_round (nsum (v i) ε₂ / (4 * l i))
      have h7 : round (nsum (v i) ε₁ / (4 * l i)) = round (nsum (v i) ε₂ / (4 * l i)) :=
        congrFun hb i
      rw [h7] at h5
      have h8 : |nsum (v i) ε₁ / (4 * l i) - nsum (v i) ε₂ / (4 * l i)| ≤ 1 := by
        rw [abs_le] at h5 h6 ⊢
        constructor <;> linarith
      have h9 : 0 < 4 * l i := by linarith [hl i]
      rwa [← sub_div, abs_div, abs_of_pos h9, div_le_one h9] at h8
    rw [h2, abs_mul, abs_of_nonneg h0, abs_div, abs_two]
    gcongr
    linarith

/-- **Partial coloring** with one unspecified constant. -/
theorem exists_partialColoring : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (m₀ : ℕ), 32 ≤ m₀ →
    ∀ (S L : Type*) [Fintype S] [Fintype L], m₀ ≤ Fintype.card S →
    ∀ (v : L → S → ℝ) (l : L → ℝ), (∀ i, 0 < l i) →
      ∑ i, (if 1 ≤ l i then exp (-c₀ * l i ^ 2) else 1 + log (1 / l i))
        ≤ c₀ * Fintype.card S →
      ∃ x : S → ℤ, (∀ s, x s = -1 ∨ x s = 0 ∨ x s = 1) ∧
        Fintype.card S ≤ 8 * #{s | x s ≠ 0} ∧
        ∀ i, |∑ s, x s * v i s| ≤ (1 / c₀) * l i * √(∑ s, v i s ^ 2) := by
  refine ⟨1 / 100, by norm_num, fun m₀ hm₀ S L _ _ hS v l hl hcost => ?_⟩
  obtain ⟨x, h1, h2, h3⟩ := exists_partialColoring_of_rowCost (hm₀.trans hS) v l hl (by
    refine le_trans (sum_le_sum fun i _ => ?_) (hcost.trans (le_of_eq (by ring)))
    unfold rowCost
    split_ifs
    · exact exp_le_exp.2 (by nlinarith [sq_nonneg (l i)])
    · exact le_rfl)
  refine ⟨x, h1, h2, fun i => (h3 i).trans ?_⟩
  have := hl i
  gcongr
  norm_num

end TopComb.Discrepancy
