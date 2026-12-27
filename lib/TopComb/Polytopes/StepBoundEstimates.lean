module

public import TopComb.Polytopes.KalaiKleitman
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log

/-!
# Estimates for the numbers of Kalai and Kleitman

The numbers `stepBound d n` satisfy
`stepBound (d + 1) n ≤ stepBound d (n - 1) + 2 stepBound (d + 1) ⌊n / 2⌋` for `d ≥ 1`. This leads to
the following bounds, where `L = ⌊log₂ n⌋`.

* `TopComb.Polytopes.stepBound_le_choose_sub_two`:
  `stepBound d n ≤ 2 n * (d + L - 2).choose (d - 2)`.
* `TopComb.Polytopes.stepBound_le_choose`: `stepBound d n ≤ 2 n * (d + L - 1).choose (d - 1)`.
* `TopComb.Polytopes.two_mul_choose_le_rpow`: the last number is at most `2 n ^ (log₂ d + 1)`.
* `TopComb.Polytopes.stepBound_le_rpow`: `stepBound d n ≤ (2 d) ^ log₂ n`.

## References

* G. Kalai, D. J. Kleitman, *A quasi-polynomial bound for the diameter of graphs of polyhedra*,
  Bull. Amer. Math. Soc. 26 (1992), 315–316.
* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Theorem 3.10.
-/

@[expose] public section

namespace TopComb.Polytopes

theorem stepBound_succ (d n : ℕ) : stepBound (d + 2) (n + 1) =
    stepBound (d + 2) ((n + 1) / 2) + stepBound (d + 1) n + stepBound (d + 2) (n / 2) := by
  rw [stepBound]

@[simp] theorem stepBound_zero_left (n : ℕ) : stepBound 0 n = 0 := by rw [stepBound]

@[simp] theorem stepBound_one_left (n : ℕ) : stepBound 1 n = 1 := by rw [stepBound]

@[simp] theorem stepBound_zero_right (d : ℕ) : stepBound (d + 2) 0 = 0 := by rw [stepBound]

/-- The numbers are monotone in the number of inequalities. -/
theorem stepBound_mono (d : ℕ) : Monotone (stepBound d) := by
  induction d with
  | zero => intro m n _; simp
  | succ d ih =>
    cases d with
    | zero => intro m n _; simp
    | succ d =>
      have key : ∀ n m, m ≤ n → stepBound (d + 2) m ≤ stepBound (d + 2) n := by
        intro n
        induction n using Nat.strong_induction_on with
        | _ n ihn =>
          intro m hm
          cases m with
          | zero => simp
          | succ m =>
            obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hm)
            rw [stepBound_succ, stepBound_succ]
            exact Nat.add_le_add (Nat.add_le_add (ihn _ (by omega) _ (by omega)) (ih (by omega)))
              (ihn _ (by omega) _ (by omega))
      exact fun m n h => key n m h

/-- In dimension two the bound is the number of the inequalities. -/
theorem stepBound_two (n : ℕ) : stepBound 2 n = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [stepBound_succ 0 n, stepBound_one_left, ih _ (by omega), ih _ (by omega)]
      omega

/-- In dimension `d ≥ 2` no step is necessary if there are at most `d - 2` active inequalities. -/
theorem stepBound_eq_zero (d n : ℕ) (h : n ≤ d) : stepBound (d + 2) n = 0 := by
  induction d generalizing n with
  | zero =>
    obtain rfl := Nat.le_zero.1 h
    simp
  | succ d ih =>
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      cases n with
      | zero => simp
      | succ n =>
        rw [stepBound_succ, ih n (by omega), ihn _ (by omega) (by omega),
          ihn _ (by omega) (by omega)]

/-- The recursion with `⌊n / 2⌋`. -/
theorem stepBound_le_add (d n : ℕ) :
    stepBound (d + 2) n ≤ stepBound (d + 1) (n - 1) + 2 * stepBound (d + 2) (n / 2) := by
  cases n with
  | zero => simp
  | succ n =>
    have h := stepBound_mono (d + 2) (show n / 2 ≤ (n + 1) / 2 by omega)
    rw [stepBound_succ, Nat.add_sub_cancel]
    omega

/-- The bound for powers of two. -/
theorem stepBound_two_pow_le (d s : ℕ) :
    stepBound (d + 2) (2 ^ (s + 1)) ≤ 2 ^ (s + 1) * (d + s).choose d := by
  induction d generalizing s with
  | zero => simp [stepBound_two]
  | succ d ih =>
    induction s with
    | zero =>
      have h := stepBound_le_add (d + 1) 2
      have h1 : stepBound (d + 1 + 2) 1 = 0 := stepBound_eq_zero (d + 1) 1 (by omega)
      have h2 : stepBound (d + 1 + 1) 1 ≤ 2 := by
        have h4 := stepBound_mono (d + 2) (show 1 ≤ 2 ^ (0 + 1) by norm_num)
        exact h4.trans (by simpa using ih 0)
      norm_num at h ⊢
      omega
    | succ s ihs =>
      have h := stepBound_le_add (d + 1) (2 ^ (s + 1 + 1))
      have h1 : 2 ^ (s + 1 + 1) / 2 = 2 ^ (s + 1) := by
        rw [pow_succ, Nat.mul_div_cancel _ two_pos]
      have h2 := stepBound_mono (d + 2) (Nat.sub_le (2 ^ (s + 1 + 1)) 1)
      have h3 := ih (s + 1)
      have h4 : (d + 1 + (s + 1)).choose (d + 1) =
          (d + (s + 1)).choose d + (d + 1 + s).choose (d + 1) := by
        rw [show d + 1 + (s + 1) = (d + (s + 1)) + 1 by omega, Nat.choose_succ_succ,
          show d + 1 + s = d + (s + 1) by omega]
      rw [h1] at h
      rw [h4, mul_add]
      calc _ ≤ _ := h
        _ ≤ 2 ^ (s + 1 + 1) * (d + (s + 1)).choose d +
            2 * (2 ^ (s + 1) * (d + 1 + s).choose (d + 1)) :=
          Nat.add_le_add (h2.trans h3) (Nat.mul_le_mul_left 2 ihs)
        _ = _ := by rw [← mul_assoc, ← pow_succ']

/-- **The bound with binomial coefficients** (G. Kalai): `2 n * (d + ⌊log₂ n⌋ - 2).choose (d - 2)`
steps suffice for `d ≥ 2`. -/
theorem stepBound_le_choose_sub_two {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    stepBound d n ≤ 2 * n * (d + Nat.log 2 n - 2).choose (d - 2) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h1 := stepBound_mono (d + 2) (Nat.lt_pow_succ_log_self one_lt_two n).le
  have h2 : 2 ^ (Nat.log 2 n + 1) ≤ 2 * n := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hn.ne')
  rw [show d + 2 + Nat.log 2 n - 2 = d + Nat.log 2 n by omega, Nat.add_sub_cancel]
  exact (h1.trans (stepBound_two_pow_le d _)).trans (Nat.mul_le_mul_right _ h2)

/-- **The bound with binomial coefficients** (G. Kalai): `2 n * (d + ⌊log₂ n⌋ - 1).choose (d - 1)`
steps suffice for `d ≥ 1` and `n ≥ 1`. -/
theorem stepBound_le_choose {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    stepBound d n ≤ 2 * n * (d + Nat.log 2 n - 1).choose (d - 1) := by
  rcases hd.eq_or_lt with rfl | hd
  · simp
    omega
  · refine (stepBound_le_choose_sub_two hd n).trans (Nat.mul_le_mul_left _ ?_)
    rw [show d + Nat.log 2 n - 1 = (d + Nat.log 2 n - 2) + 1 by omega,
      show d - 1 = (d - 2) + 1 by omega, Nat.choose_succ_succ]
    exact Nat.le_add_right _ _

/-- The binomial coefficient `(a + b).choose a` is at most `(a + 1) ^ b`. -/
theorem choose_add_le_pow (a b : ℕ) : (a + b).choose a ≤ (a + 1) ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h := Nat.add_one_mul_choose_eq (a + b) b
    have h1 : (a + b + 1).choose (b + 1) = (a + (b + 1)).choose a := by
      rw [Nat.add_assoc]
      exact (Nat.choose_symm_of_eq_add rfl).symm
    have h2 : (a + b).choose b = (a + b).choose a := (Nat.choose_symm_of_eq_add rfl).symm
    rw [h1, h2] at h
    have h3 : a + b + 1 ≤ (a + 1) * (b + 1) := by nlinarith
    refine Nat.le_of_mul_le_mul_right (c := b + 1) ?_ (Nat.succ_pos b)
    rw [← h, pow_succ]
    calc _ ≤ (a + 1) * (b + 1) * (a + 1) ^ b := Nat.mul_le_mul h3 ih
      _ = _ := by ring

/-- The two forms of the bound of Kalai and Kleitman: `(2 d) ^ log₂ n = n ^ (log₂ d + 1)`. -/
theorem two_mul_rpow_logb {d n : ℝ} (hd : 0 < d) (hn : 0 < n) :
    (2 * d) ^ Real.logb 2 n = n ^ (Real.logb 2 d + 1) := by
  have h1 : Real.logb 2 (2 * d) = Real.logb 2 d + 1 := by
    rw [Real.logb_mul two_ne_zero hd.ne', Real.logb_self_eq_one one_lt_two, add_comm]
  rw [← h1]
  have h2 : (2 : ℝ) ^ Real.logb 2 (2 * d) = 2 * d :=
    Real.rpow_logb two_pos (by norm_num) (by positivity)
  have h3 : (2 : ℝ) ^ Real.logb 2 n = n := Real.rpow_logb two_pos (by norm_num) hn
  conv_lhs => rw [← h2]
  conv_rhs => rw [← h3]
  rw [← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two, mul_comm]

/-- `2 n * (a + ⌊log₂ n⌋).choose a ≤ 2 n ^ (1 + log₂ (a + 1))`. -/
theorem two_mul_choose_add_le_rpow (a : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ((2 * n * (a + Nat.log 2 n).choose a : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (Real.logb 2 (a + 1) + 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : (1 : ℝ) ≤ a + 1 := by
    have : (0 : ℝ) ≤ a := a.cast_nonneg
    linarith
  have h1 : (((a + Nat.log 2 n).choose a : ℕ) : ℝ) ≤ (n : ℝ) ^ Real.logb 2 (a + 1) := by
    calc (((a + Nat.log 2 n).choose a : ℕ) : ℝ) ≤ ((a : ℝ) + 1) ^ Nat.log 2 n := by
          exact_mod_cast choose_add_le_pow a (Nat.log 2 n)
      _ = ((a : ℝ) + 1) ^ ((Nat.log 2 n : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ ((a : ℝ) + 1) ^ Real.logb 2 n :=
          Real.rpow_le_rpow_of_exponent_le ha (by exact_mod_cast Real.natLog_le_logb n 2)
      _ = (n : ℝ) ^ Real.logb 2 (a + 1) := by
          have h2 : (2 : ℝ) ^ Real.logb 2 ((a : ℝ) + 1) = a + 1 :=
            Real.rpow_logb two_pos (by norm_num) (by linarith)
          have h3 : (2 : ℝ) ^ Real.logb 2 (n : ℝ) = n := Real.rpow_logb two_pos (by norm_num) hn'
          conv_lhs => rw [← h2]
          conv_rhs => rw [← h3]
          rw [← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two, mul_comm]
  rw [Real.rpow_add_one hn'.ne']
  push_cast
  nlinarith

/-- **The second bound of Theorem 3.10**: `2 n * (d + ⌊log₂ n⌋ - 1).choose (d - 1)` is at most
`2 n ^ (log₂ d + 1)`. -/
theorem two_mul_choose_le_rpow {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    ((2 * n * (d + Nat.log 2 n - 1).choose (d - 1) : ℕ) : ℝ) ≤
      2 * (n : ℝ) ^ (Real.logb 2 d + 1) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have h := two_mul_choose_add_le_rpow a hn
  rw [show a + 1 + Nat.log 2 n - 1 = a + Nat.log 2 n by omega, Nat.add_sub_cancel]
  push_cast at h ⊢
  exact h

/-- **The bound of Kalai and Kleitman**: `(2 d) ^ log₂ n` steps suffice for `d ≥ 1` and `n ≥ 1`. -/
theorem stepBound_le_rpow {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    (stepBound d n : ℝ) ≤ (2 * d : ℝ) ^ Real.logb 2 n := by
  induction d, hd using Nat.le_induction generalizing n with
  | base =>
    have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [stepBound_one_left, Nat.cast_one, mul_one,
      Real.rpow_logb two_pos (by norm_num) (by linarith)]
    exact h
  | succ d hd ih =>
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hd
      rcases hn.eq_or_lt with rfl | hn2
      · rw [Nat.cast_one, Real.logb_one, Real.rpow_zero]
        rcases Nat.eq_zero_or_pos e with rfl | he
        · rw [stepBound_two, Nat.cast_one]
        · rw [stepBound_eq_zero e 1 he, Nat.cast_zero]
          exact zero_le_one
      have h1 : 1 ≤ n / 2 := by omega
      have h2 : (stepBound (e + 2) n : ℝ) ≤
          stepBound (e + 1) n + 2 * stepBound (e + 2) (n / 2) := by
        exact_mod_cast (stepBound_le_add e n).trans
          (Nat.add_le_add_right (stepBound_mono (e + 1) (Nat.sub_le n 1)) _)
      have h3 := ih hn
      have h4 := ihn (n / 2) (by omega) h1
      set D : ℝ := ((e + 1 : ℕ) : ℝ) with hD
      have hD1 : (1 : ℝ) ≤ D := by rw [hD]; exact_mod_cast hd
      have hcast : ((e + 1 + 1 : ℕ) : ℝ) = D + 1 := by push_cast [hD]; ring
      rw [hcast] at h4 ⊢
      have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      have hl1 : 1 ≤ Real.logb 2 n := by
        rw [Real.le_logb_iff_rpow_le one_lt_two (by linarith), Real.rpow_one]
        exact hn'
      -- the second term
      have h5 : ((2 * (D + 1)) : ℝ) ^ Real.logb 2 ((n / 2 : ℕ) : ℝ) ≤
          (2 * (D + 1)) ^ Real.logb 2 n / (2 * (D + 1)) := by
        rw [← Real.rpow_sub_one (by positivity)]
        refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
        have h6 : Real.logb 2 (n : ℝ) - 1 = Real.logb 2 ((n : ℝ) / 2) := by
          rw [Real.logb_div (by linarith) two_ne_zero, Real.logb_self_eq_one one_lt_two]
        rw [h6]
        exact Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast h1) Nat.cast_div_le
      -- the first term
      have h7 : ((2 * D) : ℝ) ^ Real.logb 2 n ≤
          (2 * (D + 1)) ^ Real.logb 2 n * (D / (D + 1)) := by
        have h8 : (2 * D : ℝ) = (2 * (D + 1)) * (D / (D + 1)) := by field_simp
        have h9 : D / (D + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
        have h10 : 0 < D / (D + 1) := by positivity
        rw [h8, Real.mul_rpow (by positivity) h10.le]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc _ ≤ (D / (D + 1)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge h10 h9 hl1
          _ = _ := Real.rpow_one _
      calc (stepBound (e + 1 + 1) n : ℝ) ≤ _ := h2
        _ ≤ (2 * (D + 1)) ^ Real.logb 2 n * (D / (D + 1)) +
            2 * ((2 * (D + 1)) ^ Real.logb 2 n / (2 * (D + 1))) := by
          linarith [h3.trans h7, h4.trans h5]
        _ = _ := by field_simp

end TopComb.Polytopes
