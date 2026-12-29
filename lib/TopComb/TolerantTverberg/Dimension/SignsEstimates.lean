module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.NormNum.NatFactorial

/-!
# Numerical estimates for Proposition B.5

* `four_pow_le_choose`: the hitting probability for `r = 3`, `k = 2`.
* `nine_mul_factorial_le`, `exp_add_two_le`: `9 r r! ≤ ℓ` and `r + 2 ≤ log ℓ` for
  `ℓ = s (s + 1)^{r - 1}`, `r ≥ 3`, `s ≥ 6`.
* `target_bounds`, `mul_le_exp_mul`: the exponent of the hitting probability for `b > 1`, and the
  comparison of this probability with `log n`.

The numbering is that of arXiv:2612.30206.
-/

@[expose] public section

open scoped Nat

namespace TopComb.TolerantTverberg.Dimension

/-- `x ≤ a exp (x / a - 1)`. -/
theorem le_mul_exp {a : ℝ} (ha : 0 < a) (x : ℝ) : x ≤ a * Real.exp (x / a - 1) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x / a - 1)) ha.le
  calc x = a * (x / a - 1 + 1) := by field_simp; ring
    _ ≤ _ := h

/-- A lower bound for `log` from powers of `2.7182818286`. -/
theorem div_le_log {x : ℝ} (hx : 0 < x) (i j : ℕ) (hj : 0 < j)
    (h : (2.7182818286 : ℝ) ^ i ≤ x ^ j) : (i : ℝ) / j ≤ Real.log x := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  rw [div_le_iff₀ hj', mul_comm, ← Real.log_pow, Real.le_log_iff_exp_le (by positivity)]
  calc Real.exp i = Real.exp 1 ^ i := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ 2.7182818286 ^ i := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le _
    _ ≤ _ := h

/-- `C(200, 100 + a) ≥ 4 ^ 100 / 10 ^ 13` for `a ≤ 50`. -/
theorem four_pow_le_choose (a : ℕ) (ha : a ≤ 50) :
    4 ^ 100 ≤ 10 ^ 13 * (2 * 100).choose (100 + a) := by
  have h1 : ∀ k ≤ 50, (2 * 100).choose (100 + 50) ≤ (2 * 100).choose (100 + (50 - k)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      refine (ih (by omega)).trans ?_
      have h2 := Nat.choose_succ_right_eq (2 * 100) (100 + (50 - (k + 1)))
      rw [show 100 + (50 - (k + 1)) + 1 = 100 + (50 - k) by omega] at h2
      have h3 : 2 * 100 - (100 + (50 - (k + 1))) ≤ 100 + (50 - k) := by omega
      exact Nat.le_of_mul_le_mul_right (h2.le.trans (Nat.mul_le_mul_left _ h3)) (by omega)
  have h1 := h1 (50 - a) (by omega)
  rw [show 50 - (50 - a) = a by omega] at h1
  refine le_trans ?_ (Nat.mul_le_mul_left _ h1)
  have h4 : (2 * 100).choose (100 + 50) = (2 * 100).choose 50 :=
    Nat.choose_symm_of_eq_add (by norm_num)
  rw [h4, Nat.choose_eq_descFactorial_div_factorial]
  norm_num

/-- The growth estimate for the last step. -/
theorem poly_le_exp {κ a L : ℝ} (ha : 0 < a) (haL : a ≤ L) (hκ : 3 ≤ κ * a)
    (h : Real.exp 1 / 12 * (a ^ 2 * (a / 7 + 35 / 4)) ≤ Real.exp (κ * a)) :
    Real.exp 1 / 12 * (L ^ 2 * (L / 7 + 35 / 4)) ≤ Real.exp (κ * L) := by
  set u := L / a with hu
  have hu1 : 1 ≤ u := by rwa [hu, le_div_iff₀ ha, one_mul]
  have hLu : L = a * u := by rw [hu]; field_simp
  have h1 : u ^ 3 ≤ Real.exp (3 * (u - 1)) := by
    have h2 := Real.add_one_le_exp (u - 1)
    calc u ^ 3 ≤ Real.exp (u - 1) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have h3 : L ^ 2 * (L / 7 + 35 / 4) ≤ u ^ 3 * (a ^ 2 * (a / 7 + 35 / 4)) := by
    rw [hLu]
    have h4 : (0 : ℝ) ≤ a ^ 2 * u ^ 2 * (u - 1) := by
      have := sub_nonneg.2 hu1
      positivity
    nlinarith
  calc Real.exp 1 / 12 * (L ^ 2 * (L / 7 + 35 / 4))
      ≤ Real.exp 1 / 12 * (u ^ 3 * (a ^ 2 * (a / 7 + 35 / 4))) := by gcongr
    _ = u ^ 3 * (Real.exp 1 / 12 * (a ^ 2 * (a / 7 + 35 / 4))) := by ring
    _ ≤ Real.exp (3 * (u - 1)) * Real.exp (κ * a) := by gcongr
    _ = Real.exp (3 * (u - 1) + κ * a) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (κ * L) := by
        refine Real.exp_le_exp.2 ?_
        rw [hLu]
        nlinarith [mul_le_mul_of_nonneg_right hκ (sub_nonneg.2 hu1)]

/-- `9 r r! ≤ s (s + 1)^{r - 1}` for `3 ≤ r ≤ s / 2 + 1` and `s ≥ 6`. -/
theorem nine_mul_factorial_le {s : ℕ} (hs : 6 ≤ s) (r : ℕ) (hr : 3 ≤ r) :
    2 * (r - 1) ≤ s → 9 * (r * r !) ≤ s * (s + 1) ^ (r - 1) := by
  induction r, hr using Nat.le_induction with
  | base =>
    intro _
    calc 9 * (3 * 3 !) = 162 := by decide
      _ ≤ 6 * (6 + 1) ^ (3 - 1) := by norm_num
      _ ≤ _ := Nat.mul_le_mul hs (Nat.pow_le_pow_left (by omega) _)
  | succ r hr ih =>
    intro h
    have ih := ih (by omega)
    obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at ih h ⊢
    have h1 : (t + 1 + 1) * (t + 1 + 1) ≤ (t + 1) * (s + 1) := by nlinarith
    calc 9 * ((t + 1 + 1) * (t + 1 + 1)!) = 9 * ((t + 1 + 1) * (t + 1 + 1) * (t + 1)!) := by
          rw [Nat.factorial_succ (t + 1)]; ring
      _ ≤ 9 * ((t + 1) * (s + 1) * (t + 1)!) := by gcongr
      _ = 9 * ((t + 1) * (t + 1)!) * (s + 1) := by ring
      _ ≤ s * (s + 1) ^ t * (s + 1) := Nat.mul_le_mul_right _ ih
      _ = _ := by ring

/-- `exp (r + 2) ≤ s (s + 1)^{r - 1}` for `r ≥ 3` and `s ≥ 6`. -/
theorem exp_add_two_le {s : ℕ} (hs : 6 ≤ s) (r : ℕ) (hr : 3 ≤ r) :
    Real.exp (r + 2) ≤ s * (s + 1) ^ (r - 1) := by
  have hs' : (6 : ℝ) ≤ s := by exact_mod_cast hs
  have he := Real.exp_one_lt_d9
  induction r, hr using Nat.le_induction with
  | base =>
    calc Real.exp ((3 : ℕ) + 2) = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 2.7182818286 ^ 5 := pow_le_pow_left₀ (Real.exp_pos _).le he.le _
      _ ≤ 6 * (6 + 1) ^ (3 - 1) := by norm_num
      _ ≤ _ := by gcongr
  | succ r hr ih =>
    obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at ih ⊢
    calc Real.exp (((t + 1 + 1 : ℕ) : ℝ) + 2) = Real.exp (((t + 1 : ℕ) : ℝ) + 2) * Real.exp 1 := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
      _ ≤ s * (s + 1) ^ t * (s + 1) := by
          refine mul_le_mul ih (by linarith) (Real.exp_pos _).le (by positivity)
      _ = _ := by ring

/-- The estimates for the exponent of the hitting probability. Here `m = b ℓ`, `t` is the bound for
the shared part, and `A ≤ t + h` is the bound for the target. -/
theorem target_bounds {h m t A L δ α H : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ t + h)
    (hH : 49 ≤ H) (hHh : H ≤ h) (hL : 45 ≤ L) (hm : 4 * h ^ 2 * L ≤ m) (ht : t ^ 2 ≤ δ * m * L)
    (hδ1 : δ ≤ 17 / 24) (hα0 : 0 ≤ α) (hα : δ ≤ α * (1 - 1 / (2 * H))) :
    A ≤ m ∧ A ^ 2 ≤ (α * L + 1) * (m - A + 1) := by
  have h49 : 49 ≤ h := hH.trans hHh
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hthm : 2 * h * t ≤ 17 / 20 * m := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc (2 * h * t) ^ 2 = 4 * h ^ 2 * t ^ 2 := by ring
      _ ≤ 4 * h ^ 2 * (17 / 24 * m * L) := by
          refine mul_le_mul_of_nonneg_left (ht.trans ?_) (by positivity)
          gcongr
      _ = 17 / 24 * m * (4 * h ^ 2 * L) := by ring
      _ ≤ 17 / 24 * m * m := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg m]
  have hhm : 180 * h ^ 2 ≤ m := by
    refine le_trans ?_ hm
    nlinarith [sq_nonneg h]
  have hAm : 2 * h * A ≤ m := by
    have : 2 * h * A ≤ 2 * h * (t + h) := by gcongr
    nlinarith
  have hH' : 1 / (2 * H) ≤ 1 / 98 := by
    apply one_div_le_one_div_of_le <;> linarith
  have hαL : 0 ≤ α * L := mul_nonneg hα0 (by linarith)
  refine ⟨by nlinarith, ?_⟩
  have h1 : A ^ 2 ≤ m * (δ * L + 9 / 10) := by
    calc A ^ 2 ≤ (t + h) ^ 2 := by gcongr
      _ = t ^ 2 + 2 * h * t + h ^ 2 := by ring
      _ ≤ _ := by linarith
  have h2 : A ≤ m * (1 / (2 * H)) := by
    have h3 : A ≤ m / (2 * h) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    refine h3.trans ?_
    rw [mul_one_div]
    gcongr
  have h4 : δ * L + 9 / 10 ≤ (α * L + 1) * (1 - 1 / (2 * H)) := by
    nlinarith [mul_le_mul_of_nonneg_right hα (by linarith : (0 : ℝ) ≤ L)]
  calc A ^ 2 ≤ m * ((α * L + 1) * (1 - 1 / (2 * H))) :=
        h1.trans (mul_le_mul_of_nonneg_left h4 hm0.le)
    _ = (α * L + 1) * (m - m * (1 / (2 * H))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)

/-- The hitting probability `exp (- (α L + 1)) / (2 √m)` is large enough: with `n = exp L`,
`R = r + 2 ≤ L / 8`, `6 h ≤ exp (L / 8)` and `m ≤ 5 h² L`. -/
theorem mul_le_exp_mul {h m L R α a : ℝ} (h0 : 0 ≤ h) (hR : R ≤ L / 8)
    (hhL : 6 * h ≤ Real.exp (L / 8)) (hm0 : 0 < m) (hm : m ≤ 5 * h ^ 2 * L) (ha : 0 < a)
    (haL : a ≤ L) (hκ : 3 ≤ (7 / 8 - α) * a)
    (hnum : Real.exp 1 / 12 * (a ^ 2 * (a / 7 + 35 / 4)) ≤ Real.exp ((7 / 8 - α) * a)) :
    R * L ≤ Real.exp L * (Real.exp (-(α * L + 1)) / (2 * √m)) / 2 := by
  have hL0 : 0 < L := ha.trans_le haL
  have h1 : Real.exp L * (Real.exp (-(α * L + 1)) / (2 * √m)) / 2 =
      Real.exp L / (4 * √m * Real.exp (α * L + 1)) := by
    rw [Real.exp_neg]; field_simp; ring
  rw [h1, le_div_iff₀ (by positivity)]
  have h2 : √m ≤ Real.exp (L / 8) / 6 * (L / 7 + 35 / 4) := by
    refine (Real.sqrt_le_left (by positivity)).2 ?_
    have h3 : h ≤ Real.exp (L / 8) / 6 := by linarith
    have h4 : 5 * L ≤ (L / 7 + 35 / 4) ^ 2 := by nlinarith [sq_nonneg (L / 7 - 35 / 4)]
    calc m ≤ h ^ 2 * (5 * L) := by linarith
      _ ≤ (Real.exp (L / 8) / 6) ^ 2 * (L / 7 + 35 / 4) ^ 2 := by gcongr
      _ = _ := by ring
  have hkey := poly_le_exp ha haL hκ hnum
  calc R * L * (4 * √m * Real.exp (α * L + 1))
      ≤ (L / 8) * L * (4 * (Real.exp (L / 8) / 6 * (L / 7 + 35 / 4)) *
          Real.exp (α * L + 1)) := by gcongr
    _ = Real.exp 1 / 12 * (L ^ 2 * (L / 7 + 35 / 4)) *
          (Real.exp (L / 8) * Real.exp (α * L)) := by rw [Real.exp_add]; ring
    _ ≤ Real.exp ((7 / 8 - α) * L) * (Real.exp (L / 8) * Real.exp (α * L)) := by gcongr
    _ = Real.exp L := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring

end TopComb.TolerantTverberg.Dimension
