module

public import TopComb.MeasureConcentration.Permutations
public import TopComb.Tverberg.EpsilonPartitions

/-!
# Independent choices that agree often with every test

For every element of a finite set `κ` of `N` elements an element of a finite set `S` is chosen. A
test `g` gives numbers `X g u s`, and the choice `χ : κ → S` has the value `∑ u, X g u (χ u)`.
If there are few tests, then some choice has a value for every test that is not much smaller than
the mean. The proofs count the choices with exponential weights; no probability space is needed.

* `TopComb.TolerantTverberg.exists_forall_le_sum`: the general statement.
* `TopComb.TolerantTverberg.exists_forall_le_card_agreements`: the number of agreements of a
  labeling with `r` labels with every labeling in a given set is at least `N / r - a`;
  `exists_forall_sub_sqrt_le_card_agreements` (Lemma 3.1) is the same with the value of `a`.
* `TopComb.TolerantTverberg.exists_forall_mean_sub_le_sum`: the same for bounded numbers, with the
  constant of Hoeffding's inequality.
* `TopComb.TolerantTverberg.fixProb`: the probability `p_r = ∑_{1 ≤ j ≤ r} (-1)^{j+1} / j!` that a
  random permutation of `r` elements has a fixed point; `fixProb_eq` proves this description.
* `TopComb.TolerantTverberg.exists_perm_forall_le_card`, `exists_perm_forall_le_sum_card`: the two
  counts for permutations in the proof of Proposition D.1, (D.2) and (D.3).

The numbering is that of arXiv:2612.30206.
-/

@[expose] public section

open Finset

open scoped Nat

namespace TopComb.TolerantTverberg

variable {κ S T : Type*} [Fintype κ]

/-! ### The first moment argument -/

/-- **Markov's inequality and the union bound.** Let `F` be a set of tests and `l` a number such
that the mean of `exp (- l X)` is at most `M` for every test and every element of `κ`. If
`#F M^N exp (l b) < 1`, then some choice has a value of at least `b` for all tests. -/
theorem exists_forall_le_sum [Fintype S] [Nonempty S] (F : Finset T) (X : T → κ → S → ℝ)
    {l M b : ℝ} (hl : 0 ≤ l)
    (hM : ∀ g ∈ F, ∀ u, ∑ s, Real.exp (-l * X g u s) ≤ Fintype.card S * M)
    (hF : #F * M ^ Fintype.card κ * Real.exp (l * b) < 1) :
    ∃ χ : κ → S, ∀ g ∈ F, b ≤ ∑ u, X g u (χ u) := by
  classical
  by_contra! hcon
  have hS : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  have h1 : ∀ χ : κ → S, 1 ≤ ∑ g ∈ F, Real.exp (l * b) * ∏ u, Real.exp (-l * X g u (χ u)) := by
    intro χ
    obtain ⟨g, hg, hlt⟩ := hcon χ
    refine le_trans ?_ (single_le_sum (f := fun g => Real.exp (l * b) *
      ∏ u, Real.exp (-l * X g u (χ u))) (fun g _ => by positivity) hg)
    rw [← Real.exp_sum, ← Real.exp_add, Real.one_le_exp_iff, ← mul_sum]
    nlinarith [mul_nonneg hl (sub_nonneg.2 hlt.le)]
  have h2 : (Fintype.card S : ℝ) ^ Fintype.card κ ≤
      ∑ g ∈ F, Real.exp (l * b) * (Fintype.card S * M) ^ Fintype.card κ := by
    calc (Fintype.card S : ℝ) ^ Fintype.card κ = ∑ _χ : κ → S, (1 : ℝ) := by simp
      _ ≤ ∑ χ : κ → S, ∑ g ∈ F, Real.exp (l * b) * ∏ u, Real.exp (-l * X g u (χ u)) :=
          sum_le_sum fun χ _ => h1 χ
      _ = ∑ g ∈ F, Real.exp (l * b) * ∏ u, ∑ s, Real.exp (-l * X g u s) := by
          rw [sum_comm]
          refine sum_congr rfl fun g _ => ?_
          rw [← mul_sum, Fintype.prod_sum]
      _ ≤ _ := by
          refine sum_le_sum fun g hg => mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
          calc ∏ u, ∑ s, Real.exp (-l * X g u s) ≤ ∏ _u : κ, (Fintype.card S * M) :=
                prod_le_prod₀ (fun u _ => sum_nonneg fun s _ => Real.exp_nonneg _)
                  fun u _ => hM g hg u
            _ = _ := by simp
  have h3 : (0 : ℝ) < (Fintype.card S : ℝ) ^ Fintype.card κ := by positivity
  rw [sum_const, nsmul_eq_mul, mul_pow] at h2
  nlinarith [mul_pos h3 (sub_pos.2 hF)]

/-! ### Agreements of labelings -/

/-- `e^{-x} ≤ 1 - x + x² / 2` for `x ≥ 0`. -/
theorem exp_neg_le {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg hx
  have h2 : 0 < 1 + x + x ^ 2 / 2 := by positivity
  rw [Real.exp_neg]
  refine (inv_anti₀ h2 h1).trans ?_
  rw [inv_le_iff_one_le_mul₀ h2]
  nlinarith [sq_nonneg (x ^ 2)]

/-- From `log (2 m) ≤ y` it follows that `m e^{-y} < 1`. -/
theorem mul_exp_neg_lt_one {m : ℕ} {y : ℝ} (h : Real.log (2 * m) ≤ y) :
    m * Real.exp (-y) < 1 := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [Real.log_le_iff_le_exp (by positivity)] at h
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos y)]
  linarith

/-- **Agreements with a set of labelings.** Let `F` be a set of labelings of `N ≥ 1` elements with
`r` labels, and let `log (2 #F) ≤ r a² / (2 N)`. Then some labeling agrees with every member of `F`
on at least `N / r - a` elements. This is the count in the proof of Proposition 4.3. -/
theorem exists_forall_le_card_agreements [Nonempty κ] {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] (F : Finset (κ → α)) {a : ℝ} (ha : 0 ≤ a)
    (hF : Real.log (2 * #F) ≤ Fintype.card α * a ^ 2 / (2 * Fintype.card κ)) :
    ∃ χ : κ → α, ∀ g ∈ F,
      (Fintype.card κ : ℝ) / Fintype.card α - a ≤ #{u | χ u = g u} := by
  set r : ℝ := (Fintype.card α : ℝ) with hr
  set N : ℝ := (Fintype.card κ : ℝ) with hN
  have hr0 : 0 < r := by rw [hr]; exact_mod_cast Fintype.card_pos
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  set l : ℝ := a * r / N with hl
  have hl0 : 0 ≤ l := by positivity
  refine Exists.imp (fun χ hχ => ?_) (exists_forall_le_sum F
    (fun g u s => if s = g u then (1 : ℝ) else 0) (l := l)
    (M := Real.exp ((-l + l ^ 2 / 2) / r)) (b := N / r - a) hl0 (fun g _ u => ?_) ?_)
  · refine fun g hg => (hχ g hg).trans (le_of_eq ?_)
    rw [sum_boole]
  · have h1 : ∀ s, Real.exp (-l * if s = g u then (1 : ℝ) else 0) =
        1 + if s = g u then Real.exp (-l) - 1 else 0 := fun s => by
      split_ifs <;> simp
    rw [sum_congr rfl fun s _ => h1 s, sum_add_distrib, sum_ite_eq' univ (g u),
      ite_eq_left (mem_univ _), sum_const, card_univ, nsmul_eq_mul, mul_one, ← hr]
    have h2 := Real.add_one_le_exp ((-l + l ^ 2 / 2) / r)
    have h3 := exp_neg_le hl0
    calc r + (Real.exp (-l) - 1) ≤ r * ((-l + l ^ 2 / 2) / r + 1) := by
          rw [mul_add, mul_div_cancel₀ _ hr0.ne']
          linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hr0.le
  · rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    have h1 : Fintype.card κ * ((-l + l ^ 2 / 2) / r) + l * (N / r - a) =
        -(r * a ^ 2 / (2 * N)) := by
      rw [← hN, hl]
      field_simp
      ring
    rw [h1]
    exact mul_exp_neg_lt_one hF

/-! ### Bounded numbers -/

/-- **Lemma 3.1 of arXiv:2612.30206.** Let `F` be a nonempty set of labelings of `N ≥ 1` elements
with `r` labels. Some labeling agrees with every member of `F` on at least
`N / r - √(2 (N / r) log (2 #F))` elements. -/
theorem exists_forall_sub_sqrt_le_card_agreements [Nonempty κ] {α : Type*} [Fintype α]
    [DecidableEq α] [Nonempty α] (F : Finset (κ → α)) (hF : F.Nonempty) :
    ∃ χ : κ → α, ∀ g ∈ F, (Fintype.card κ : ℝ) / Fintype.card α -
        √(2 * (Fintype.card κ / Fintype.card α) * Real.log (2 * #F)) ≤ #{u | χ u = g u} := by
  refine exists_forall_le_card_agreements F (Real.sqrt_nonneg _) (le_of_eq ?_)
  have hr0 : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hN0 : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have hF1 : (1 : ℝ) ≤ #F := by exact_mod_cast hF.card_pos
  have hl : 0 ≤ Real.log (2 * #F) := Real.log_nonneg (by linarith)
  rw [Real.sq_sqrt (by positivity)]
  field_simp

/-- **Hoeffding's inequality and the union bound.** Let the values `X g u s`, for fixed `g` and `u`,
differ by at most `C > 0`, and let their mean be at least `m`. If `log (2 #F) ≤ 2 a² / N`, then some
choice has a value of at least `m N - C a` for every test in `F`. -/
theorem exists_forall_mean_sub_le_sum [Nonempty κ] [Fintype S] [Nonempty S] (F : Finset T)
    (X : T → κ → S → ℝ) {C m a : ℝ} (hC : 0 < C) (ha : 0 ≤ a)
    (hX : ∀ g u s s', |X g u s - X g u s'| ≤ C)
    (hm : ∀ g u, m ≤ (∑ s, X g u s) / Fintype.card S)
    (hF : Real.log (2 * #F) ≤ 2 * a ^ 2 / Fintype.card κ) :
    ∃ χ : κ → S, ∀ g ∈ F, m * Fintype.card κ - C * a ≤ ∑ u, X g u (χ u) := by
  set N : ℝ := (Fintype.card κ : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  set l : ℝ := 4 * a / (N * C) with hl
  have hl0 : 0 ≤ l := by positivity
  refine exists_forall_le_sum F X (l := l) (M := Real.exp (-l * m + C ^ 2 * l ^ 2 / 8)) hl0
    (fun g _ u => ?_) ?_
  · refine (TopComb.sum_exp_mul_le_of_abs_sub_le (hX g u) (-l)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Nat.cast_nonneg _))
    nlinarith [mul_nonneg hl0 (sub_nonneg.2 (hm g u))]
  · rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    have h1 : Fintype.card κ * (-l * m + C ^ 2 * l ^ 2 / 8) + l * (m * N - C * a) =
        -(2 * a ^ 2 / N) := by
      rw [← hN, hl]
      field_simp
      ring
    rw [h1]
    exact mul_exp_neg_lt_one hF

/-! ### Permutations -/

/-- The number `p_r = ∑_{1 ≤ j ≤ r} (-1)^{j+1} / j!`, see `fixProb_eq`. -/
noncomputable def fixProb (r : ℕ) : ℝ := ∑ j ∈ Icc 1 r, (-1) ^ (j + 1) / (j ! : ℝ)

/-- `1 - p_r` is the share of the derangements. -/
theorem one_sub_fixProb (r : ℕ) : 1 - fixProb r = numDerangements r / r ! := by
  have h1 : (numDerangements r : ℝ) = ∑ k ∈ range (r + 1), (-1) ^ k * (r ! / k ! : ℝ) := by
    have h2 : ((numDerangements r : ℤ) : ℝ) = _ := congrArg _ (numDerangements_sum r)
    push_cast at h2
    rw [h2]
    refine sum_congr rfl fun k hk => ?_
    have h3 : k ! * (k + 1).ascFactorial (r - k) = r ! := by
      rw [Nat.factorial_mul_ascFactorial, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (mem_range.1 hk))]
    rw [← h3, Nat.cast_mul, mul_div_cancel_left₀ _ (by positivity)]
  have h3 : fixProb r = ∑ j ∈ range r, (-1 : ℝ) ^ (j + 2) / ((j + 1)! : ℝ) := by
    rw [range_eq_Ico]
    exact (sum_Ico_add' (fun j => (-1 : ℝ) ^ (j + 1) / (j ! : ℝ)) 0 r 1).symm
  rw [h1, sum_range_succ', eq_div_iff (by positivity), h3, sub_mul, sum_mul, sub_eq_add_neg,
    ← sum_neg_distrib, add_comm]
  congr 1
  · exact sum_congr rfl fun j _ => by ring
  · simp

/-- **`p_r` is the probability that a random permutation of `r` elements has a fixed point.** -/
theorem fixProb_eq (r : ℕ) :
    fixProb r = #{σ : Equiv.Perm (Fin r) | ∃ i, σ i = i} / r ! := by
  have h1 := TopComb.one_sub_fixedPointProbability r
  have h2 := one_sub_fixProb r
  rw [TopComb.fixedPointProbability] at h1
  linarith

/-- `p_r > 0` for `r ≥ 1`. -/
theorem fixProb_pos {r : ℕ} (hr : 1 ≤ r) : 0 < fixProb r := by
  have h1 := one_sub_fixProb r
  have h2 : (numDerangements r : ℝ) / r ! < 1 := by
    rw [div_lt_one (by positivity)]
    exact_mod_cast TopComb.numDerangements_lt_factorial hr
  linarith

/-- **Permutations that meet every test in many places.** Let `F` be a set of labelings of
`κ × Fin r` and let `log (2 #F) ≤ 2 a² / N`, where `N ≥ 1` is the number of elements of `κ`. Then
some family of permutations agrees with every `g ∈ F` somewhere on the color class of `u`, for at
least `p_r N - a` elements `u`. This is the count in the proof of Proposition D.1, (D.2). -/
theorem exists_perm_forall_le_card [Nonempty κ] {r : ℕ} (F : Finset (κ × Fin r → Fin r)) {a : ℝ}
    (ha : 0 ≤ a) (hF : Real.log (2 * #F) ≤ 2 * a ^ 2 / Fintype.card κ) :
    ∃ σ : κ → Equiv.Perm (Fin r), ∀ g ∈ F,
      fixProb r * Fintype.card κ - a ≤ #{u | ∃ x, σ u x = g (u, x)} := by
  refine Exists.imp (fun σ hσ g hg => ?_) (exists_forall_mean_sub_le_sum F
    (fun g u (σ : Equiv.Perm (Fin r)) => if ∃ x, σ x = g (u, x) then (1 : ℝ) else 0) (C := 1)
    (m := fixProb r) one_pos ha (fun g u s s' => ?_) (fun g u => ?_) hF)
  · have := hσ g hg
    rwa [sum_boole, one_mul] at this
  · split_ifs <;> simp
  · rw [sum_boole, Fintype.card_perm, Fintype.card_fin, le_div_iff₀ (by positivity)]
    have h1 : #{σ : Equiv.Perm (Fin r) | ¬ ∃ x, σ x = g (u, x)} ≤ numDerangements r := by
      have h0 := TopComb.card_forall_ne_le_numDerangements fun x => g (u, x)
      rw [Fintype.card_fin] at h0
      exact (card_le_card fun σ hσ => by simpa using hσ).trans h0
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Equiv.Perm (Fin r))))
      fun σ => ∃ x, σ x = g (u, x)
    rw [card_univ, Fintype.card_perm, Fintype.card_fin] at h2
    have h3 := one_sub_fixProb r
    rw [eq_div_iff (by positivity), sub_mul, one_mul] at h3
    have h4 : (r ! : ℝ) ≤ #{σ : Equiv.Perm (Fin r) | ∃ x, σ x = g (u, x)} + numDerangements r := by
      exact_mod_cast (by omega)
    linarith

/-- A permutation of `r ≥ 1` elements agrees with a given map at one place on average. -/
theorem sum_card_agreements {r : ℕ} (hr : 1 ≤ r) (f : Fin r → Fin r) :
    ∑ σ : Equiv.Perm (Fin r), #{x | σ x = f x} = r ! := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have h1 : ∀ x, ∑ σ : Equiv.Perm (Fin (m + 1)), (if σ x = f x then 1 else 0) = m ! := by
    intro x
    have h2 : ∀ y y', ∑ σ : Equiv.Perm (Fin (m + 1)), (if σ x = y then 1 else 0) =
        ∑ σ : Equiv.Perm (Fin (m + 1)), if σ x = y' then 1 else 0 := fun y y' => by
      refine Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap y y')) _ _ fun σ => ?_
      simp only [Equiv.coe_mulLeft, Equiv.Perm.mul_apply, Equiv.swap_apply_eq_iff,
        Equiv.swap_apply_right]
    have h3 : ∑ y, ∑ σ : Equiv.Perm (Fin (m + 1)), (if σ x = y then 1 else 0) = (m + 1)! := by
      rw [sum_comm]
      simp [Fintype.card_perm]
    rw [sum_congr rfl fun y _ => h2 y (f x), sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      Nat.factorial_succ] at h3
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) h3
  simp only [card_filter]
  rw [sum_comm, sum_congr rfl fun x _ => h1 x]
  simp [Nat.factorial_succ]

/-- **Permutations that agree often with every test.** Let `F` be a set of labelings of
`κ × Fin r` and let `log (2 #F) ≤ 2 a² / N`, where `N ≥ 1` is the number of elements of `κ`. Then
some family of permutations agrees with every `g ∈ F` in at least `N - r a` elements of
`κ × Fin r`. This is the count in the proof of Proposition D.1, (D.3). -/
theorem exists_perm_forall_le_sum_card [Nonempty κ] {r : ℕ} (hr : 1 ≤ r)
    (F : Finset (κ × Fin r → Fin r)) {a : ℝ}
    (ha : 0 ≤ a) (hF : Real.log (2 * #F) ≤ 2 * a ^ 2 / Fintype.card κ) :
    ∃ σ : κ → Equiv.Perm (Fin r), ∀ g ∈ F,
      Fintype.card κ - r * a ≤ (#{x : κ × Fin r | σ x.1 x.2 = g x} : ℝ) := by
  refine Exists.imp (fun σ hσ g hg => ?_) (exists_forall_mean_sub_le_sum F
    (fun g u (σ : Equiv.Perm (Fin r)) => (#{x | σ x = g (u, x)} : ℝ)) (C := r)
    (m := 1) (by exact_mod_cast hr) ha (fun g u s s' => ?_) (fun g u => ?_) hF)
  · have h1 := hσ g hg
    rw [one_mul] at h1
    refine h1.trans (le_of_eq ?_)
    simp only [card_filter]
    rw [Fintype.sum_prod_type]
    push_cast
    rfl
  · have h1 : ∀ s : Equiv.Perm (Fin r), (#{x | s x = g (u, x)} : ℝ) ≤ r := fun s => by
      exact_mod_cast (card_le_univ _).trans (Fintype.card_fin r).le
    exact abs_sub_le_of_nonneg_of_le (Nat.cast_nonneg _) (h1 s) (Nat.cast_nonneg _) (h1 s')
  · have h1 := sum_card_agreements hr fun x => g (u, x)
    rw [Fintype.card_perm, Fintype.card_fin, ← Nat.cast_sum, h1, div_self (by positivity)]

end TopComb.TolerantTverberg
