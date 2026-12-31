module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic

/-!
# The choice of the parameters

The construction of finite free complexes `X`, `Y` with `ind X = ind Y = M` and `ind (X × Y) = n`
depends on numbers `k, b, r, a`. With `J = n + 1 - k` and `K = M - J` it needs the inequality
`M ≤ k - 1 + r b` and an even number `L` with `K + a ≤ L ≤ J` (`AdmissibleParameters`).

* `exists_admissible_add_one`, `exists_admissible_add`: `k = b = 4` for `M = n + 1`, `n ≥ 11`, and
  for `M = n + g`, `n ≥ 3 g + 14`, with `a = 2 r`, or `a = 4` and `r = 3`.
* `exists_admissible_two_mul`: `a = 2 r` for `M = n + 1` and `n ≥ 13`.
* `admissible_halfIndex`: for all `M ≥ 64` the numbers `b = ⌊log₂ M / 2⌋`, `k = 2 ^ (b - 1)`,
  `r = ⌈M / b⌉`, `a = 2 r` and `n = halfIndex M = ⌈M / 2⌉ + k + r` are admissible, and
  `halfIndex_sub_half_le`: `n ≤ M / 2 + 16 M / (3 log₄ M)`.
* `exists_admissible_two_mul_add_two`, `exists_admissible_add_two_mul_add_two`,
  `admissible_halfIndex_add_two`: the corresponding statements with `a = 2 r + 2`, for `n ≥ 17`,
  for `n ≥ 3 g + 18` and for `n = halfIndex M + 2`.
-/

@[expose] public section

open Filter Asymptotics

namespace TopComb.Hedetniemi

/-- The conditions on the numbers `k, b, r, a` for complexes with `ind X = ind Y = M` and
`ind (X × Y) = n`: with `J = n + 1 - k` and `K = M - J`, that `M ≤ k - 1 + r b` and that there is an
even number `L` with `K + a ≤ L ≤ J`. These are the inequalities (4.1) and (5.1) of
*Counterexamples to the topological Hedetniemi conjecture*. -/
structure AdmissibleParameters (M n k b r a : ℕ) : Prop where
  pos : 1 ≤ n
  lt : n < M
  le_add_one : k ≤ n + 1
  le_height : M ≤ k - 1 + r * b
  exists_even : ∃ L, Even L ∧ M - (n + 1 - k) + a ≤ L ∧ L ≤ n + 1 - k

/-- Parameters for the indices `n + 1`, `n + 1` and `n`, for `n ≥ 11`, with `k = b = 4`. -/
theorem exists_admissible_add_one {n : ℕ} (hn : 11 ≤ n) :
    ∃ r a, 1 ≤ r ∧ (a = 2 * r ∨ r = 3 ∧ a = 4) ∧ AdmissibleParameters (n + 1) n 4 4 r a := by
  by_cases h : n ≤ 14
  · exact ⟨3, 4, by omega, by omega, by omega, by omega, by omega, by omega, 8, by decide,
      by omega, by omega⟩
  · refine ⟨(n + 1) / 4, 2 * ((n + 1) / 4), by omega, .inl rfl, by omega, by omega, by omega,
      by omega, 4 + 2 * ((n + 1) / 4), by simp [Nat.even_add, show Even 4 by decide], ?_, ?_⟩ <;>
      omega

/-- Parameters with `a = 2 r` for the indices `n + 1`, `n + 1` and `n`, for `n ≥ 13`. -/
theorem exists_admissible_two_mul {n : ℕ} (hn : 13 ≤ n) :
    ∃ r, 1 ≤ r ∧ AdmissibleParameters (n + 1) n 4 4 r (2 * r) := by
  refine ⟨(n + 1) / 4, by omega, by omega, by omega, by omega, by omega, ?_⟩
  refine ⟨2 * ((n + 1) / 4 + 2), even_two_mul _, ?_, ?_⟩ <;> omega

/-- The parameters `k = b = 4`, `r = 3`, `a = 4` for the indices `n + 1`, `n + 1` and `n`, for
`11 ≤ n ≤ 14`. -/
theorem admissible_three_four {n : ℕ} (hn : 11 ≤ n) (hn' : n ≤ 14) :
    AdmissibleParameters (n + 1) n 4 4 3 4 :=
  ⟨by omega, by omega, by omega, by omega, 8, by decide, by omega, by omega⟩

/-- Parameters for the indices `n + g`, `n + g` and `n`, for `n ≥ 3 g + 14`, with `k = b = 4`. -/
theorem exists_admissible_add {n g : ℕ} (hg : 1 ≤ g) (hn : 3 * g + 14 ≤ n) :
    ∃ r, 1 ≤ r ∧ AdmissibleParameters (n + g) n 4 4 r (2 * r) := by
  refine ⟨(n + g) / 4, by omega, by omega, by omega, by omega, by omega, ?_⟩
  refine ⟨2 * ((g + 4) / 2 + (n + g) / 4), even_two_mul _, ?_, ?_⟩ <;> omega

/-- Parameters with `a = 2 r + 2` for the indices `n + 1`, `n + 1` and `n`, for `n ≥ 17`. -/
theorem exists_admissible_two_mul_add_two {n : ℕ} (hn : 17 ≤ n) :
    ∃ r, 1 ≤ r ∧ AdmissibleParameters (n + 1) n 4 4 r (2 * r + 2) := by
  refine ⟨(n + 1) / 4, by omega, by omega, by omega, by omega, by omega, ?_⟩
  refine ⟨2 * ((n + 1) / 4 + 3), even_two_mul _, ?_, ?_⟩ <;> omega

/-- Parameters with `a = 2 r + 2` for the indices `n + g`, `n + g` and `n`, for `n ≥ 3 g + 18`. -/
theorem exists_admissible_add_two_mul_add_two {n g : ℕ} (hg : 1 ≤ g) (hn : 3 * g + 18 ≤ n) :
    ∃ r, 1 ≤ r ∧ AdmissibleParameters (n + g) n 4 4 r (2 * r + 2) := by
  refine ⟨(n + g) / 4, by omega, by omega, by omega, by omega, by omega, ?_⟩
  refine ⟨2 * ((g + 4) / 2 + (n + g) / 4 + 1), even_two_mul _, ?_, ?_⟩ <;> omega

/-! ### Products of about half the index of the factors -/

/-- The number `b = ⌊log₂ M / 2⌋`. -/
def halfLog (M : ℕ) : ℕ := Nat.log 4 M

/-- The number `r = ⌈M / b⌉` for `b = ⌊log₂ M / 2⌋`. -/
def halfExponent (M : ℕ) : ℕ := (M + halfLog M - 1) / halfLog M

/-- The number `n = ⌈M / 2⌉ + 2 ^ (b - 1) + ⌈M / b⌉` for `b = ⌊log₂ M / 2⌋`. -/
def halfIndex (M : ℕ) : ℕ := (M + 1) / 2 + 2 ^ (halfLog M - 1) + halfExponent M

theorem three_le_halfLog {M : ℕ} (hM : 64 ≤ M) : 3 ≤ halfLog M :=
  Nat.le_log_of_pow_le (by norm_num) (by omega)

theorem le_halfExponent_mul {M : ℕ} (hM : 64 ≤ M) : M ≤ halfExponent M * halfLog M := by
  have h := three_le_halfLog hM
  have h1 := Nat.div_add_mod (M + halfLog M - 1) (halfLog M)
  have h2 := Nat.mod_lt (M + halfLog M - 1) (show 0 < halfLog M by omega)
  unfold halfExponent
  rw [mul_comm]
  omega

theorem halfExponent_mul_le {M : ℕ} : halfExponent M * halfLog M ≤ M + halfLog M - 1 :=
  Nat.div_mul_le_self _ _

theorem four_mul_two_pow_sq_le {M : ℕ} (hM : 64 ≤ M) : 4 * (2 ^ (halfLog M - 1)) ^ 2 ≤ M := by
  have h := three_le_halfLog hM
  calc 4 * (2 ^ (halfLog M - 1)) ^ 2 = 4 ^ halfLog M := by
        rw [← pow_mul, mul_comm (halfLog M - 1), pow_mul, show (2 : ℕ) ^ 2 = 4 from rfl,
          mul_comm, ← pow_succ]
        congr 1
        omega
    _ ≤ M := Nat.pow_log_le_self 4 (by omega)

theorem four_le_two_pow {M : ℕ} (hM : 64 ≤ M) : 4 ≤ 2 ^ (halfLog M - 1) :=
  Nat.pow_le_pow_right (n := 2) (by norm_num)
    (show 2 ≤ halfLog M - 1 by have := three_le_halfLog hM; omega)

theorem halfIndex_add_two_lt {M : ℕ} (hM : 64 ≤ M) : halfIndex M + 2 < M := by
  have h := three_le_halfLog hM
  have h1 := halfExponent_mul_le (M := M)
  have h2 := four_mul_two_pow_sq_le hM
  have h3 := four_le_two_pow hM
  have h4 : 3 * halfExponent M ≤ M + 2 := by
    by_contra! hc
    have h5 : 1 ≤ halfExponent M := by omega
    obtain ⟨c, hcb⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h5
    rw [hcb, he] at h1
    rw [he] at hc
    have : (1 + e) * (3 + c) = 3 * (1 + e) + c + e * c := by ring
    omega
  have h5 : 16 * 2 ^ (halfLog M - 1) ≤ M := by nlinarith
  unfold halfIndex
  omega

/-- The numbers `b = ⌊log₂ M / 2⌋`, `k = 2 ^ (b - 1)`, `r = ⌈M / b⌉`, `a = 2 r` are admissible for
`M ≥ 64` and `n = ⌈M / 2⌉ + k + r`. -/
theorem admissible_halfIndex {M : ℕ} (hM : 64 ≤ M) :
    AdmissibleParameters M (halfIndex M) (2 ^ (halfLog M - 1)) (halfLog M) (halfExponent M)
      (2 * halfExponent M) := by
  have h1 := halfIndex_add_two_lt hM
  have h2 := le_halfExponent_mul hM
  have h3 := four_le_two_pow hM
  unfold halfIndex at h1 ⊢
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  refine ⟨2 * ((M / 2 + halfExponent M) / 2), even_two_mul _, ?_, ?_⟩ <;> omega

/-- The numbers `b = ⌊log₂ M / 2⌋`, `k = 2 ^ (b - 1)`, `r = ⌈M / b⌉`, `a = 2 r + 2` are admissible
for `M ≥ 64` and `n = ⌈M / 2⌉ + k + r + 2`. -/
theorem admissible_halfIndex_add_two {M : ℕ} (hM : 64 ≤ M) :
    AdmissibleParameters M (halfIndex M + 2) (2 ^ (halfLog M - 1)) (halfLog M) (halfExponent M)
      (2 * halfExponent M + 2) := by
  have h1 := halfIndex_add_two_lt hM
  have h2 := le_halfExponent_mul hM
  have h3 := four_le_two_pow hM
  unfold halfIndex at h1 ⊢
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  refine ⟨2 * ((M / 2 + halfExponent M) / 2 + 1), even_two_mul _, ?_, ?_⟩ <;> omega

theorem half_le_halfIndex (M : ℕ) : (M : ℝ) / 2 ≤ halfIndex M := by
  have h : M ≤ 2 * halfIndex M := by
    have := Nat.zero_le (2 ^ (halfLog M - 1))
    unfold halfIndex; omega
  have h' : (M : ℝ) ≤ 2 * halfIndex M := by exact_mod_cast h
  linarith

/-- The estimate `n ≤ M / 2 + 16 M / (3 log₄ M)` for the number `n = halfIndex M` and `M ≥ 64`. -/
theorem halfIndex_sub_half_le {M : ℕ} (hM : 64 ≤ M) :
    (halfIndex M : ℝ) - M / 2 ≤ 16 / 3 * (M / Real.logb 4 M) := by
  have hb := three_le_halfLog hM
  have h1 := halfExponent_mul_le (M := M)
  have h2 := four_mul_two_pow_sq_le hM
  have h3 := four_le_two_pow hM
  have h6 : halfLog M ≤ 2 ^ (halfLog M - 1) := by
    have := Nat.lt_two_pow_self (n := halfLog M - 1)
    omega
  set k := 2 ^ (halfLog M - 1) with hk
  set b := halfLog M with hbdef
  -- the sum of the three correction terms is at most `4 M / b`
  have h4 : (2 * halfIndex M - M) * b ≤ 8 * M := by
    have h7 : 2 * halfIndex M - M ≤ 1 + 2 * k + 2 * halfExponent M := by
      unfold halfIndex; omega
    have h8 : k * b ≤ k * k := Nat.mul_le_mul_left _ h6
    calc (2 * halfIndex M - M) * b ≤ (1 + 2 * k + 2 * halfExponent M) * b :=
          Nat.mul_le_mul_right _ h7
      _ = b + 2 * (k * b) + 2 * (halfExponent M * b) := by ring
      _ ≤ 8 * M := by
          have h9 : 4 * (k * k) ≤ M := by rw [← sq]; exact h2
          have h10 : k ≤ k * k := Nat.le_mul_self k
          omega
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hlog : Real.logb 4 M < b + 1 := by
    have h : M < 4 ^ (b + 1) := Nat.lt_pow_succ_log_self (by norm_num) M
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) hM0]
    exact_mod_cast h
  have hlog0 : 0 < Real.logb 4 M :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < M by omega))
  have h5 : (2 * (halfIndex M : ℝ) - M) * b ≤ 8 * M := by
    have h : M ≤ 2 * halfIndex M := by
      have := half_le_halfIndex M
      exact_mod_cast (by linarith : (M : ℝ) ≤ 2 * halfIndex M)
    have := h4
    rw [← Nat.cast_le (α := ℝ)] at this
    push_cast [Nat.cast_sub h] at this
    exact this
  have h7 : Real.logb 4 M ≤ 4 / 3 * b := by
    have : (3 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  rw [← mul_div_assoc, le_div_iff₀ hlog0]
  have h8 : (0 : ℝ) ≤ halfIndex M - M / 2 := sub_nonneg.mpr (half_le_halfIndex M)
  calc ((halfIndex M : ℝ) - M / 2) * Real.logb 4 M ≤ (halfIndex M - M / 2) * (4 / 3 * b) :=
        mul_le_mul_of_nonneg_left h7 h8
    _ ≤ 16 / 3 * M := by linarith

/-- The number `halfIndex M` is `M / 2 + O(M / log M)`. -/
theorem halfIndex_isBigO :
    (fun M : ℕ => (halfIndex M : ℝ) - M / 2) =O[atTop] fun M : ℕ => (M : ℝ) / Real.log M := by
  refine IsBigO.of_bound (16 / 3 * Real.log 4) (eventually_atTop.mpr ⟨64, fun M hM => ?_⟩)
  have h1 : (0 : ℝ) < Real.log M := Real.log_pos (by exact_mod_cast (show 1 < M by omega))
  have h2 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (half_le_halfIndex M)),
    Real.norm_of_nonneg (div_nonneg h2 h1.le)]
  refine (halfIndex_sub_half_le hM).trans (le_of_eq ?_)
  have h4 : Real.log 4 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [Real.logb]
  field_simp

end TopComb.Hedetniemi
