module

public import ConfigurationSpacesModTwo.Section6
public import TopComb.RegularMaps.BoundComparison
public import TopComb.RegularMaps.Complex
public import TopComb.RegularMaps.Corollaries
public import TopComb.WreathSquare.TowerDoubles

/-!
# Bounds for highly regular embeddings (Sections 6.3 and 6.4)

* Theorem 6.16: there is no `k`-regular, no `l`-skew and no `k`-regular-`l`-skew embedding
  `ℝ^d → ℝ^N` in the printed ranges for `N`;
* Corollaries 6.17, 6.18 and 6.19: these bounds are at least those of Theorems 5.14, 5.18 and 5.22;
* Lemma 6.20 and Corollaries 6.21 and 6.22: Stiefel–Whitney classes of the complex bundles
  `λ^ℂ_{d,m} = ℂ ⊗ λ_{d,m}` for `d = 2 d^ℂ - 1`, which are real bundles isomorphic to
  `λ_{d,m}^{⊕2}`;
* Theorem 6.23: there is no complex `k`-regular embedding `ℝ^d → ℂ^N` and no complex `l`-skew
  embedding `ℂ^{d^ℂ} → ℂ^N` in the printed ranges for `N`.

The bounds are computed with integers. In the text `t ≥ 1`; the results here hold for `t = 0`, that
is `d = 1`, as well.
-/

@[expose] public section

noncomputable section

open TopComb TopComb.Height TopComb.ProjectionBundle TopComb.WreathTower
open TopComb.Configuration TopComb.RegularMaps

namespace ConfigurationSpacesModTwo

variable {d t e m k l N : ℕ}

/-- The number `(d - e - 1) (k - α(k)) + e (α(k) - ε(k)) + k - 1` of Theorem 6.16 (1). -/
def regularNumber (d e k : ℕ) : ℤ := (d - e - 1) * (k - α k) + e * (α k - ε k) + k - 1

/-- The number `(d - 2e - 1) (l - α(l)) + (d + 1) l - 2` of Theorem 6.16 (2). -/
def skewNumber (d e l : ℕ) : ℤ := (d - 2 * e - 1) * (l - α l) + (d + 1) * l - 2

/-- The number `(d - e - 1) (k - α(k)) + e (α(k) - ε(k)) + (d - 2e - 1) (l - α(l)) + (d + 1) l + k -
2` of Theorem 6.16 (3). -/
def regularSkewNumber (d e k l : ℕ) : ℤ :=
  (d - e - 1) * (k - α k) + e * (α k - ε k) + (d - 2 * e - 1) * (l - α l) + (d + 1) * l + k - 2

section Parameters

variable (hd : d = 2 ^ t + e) (he : e < 2 ^ t)
include hd he

theorem cast_regularBound (k : ℕ) : (regularBound d k : ℤ) = regularNumber d e k + 1 := by
  rw [regularBound_eq hd he, regularNumber]
  have h1 : ((d - e - 1 : ℕ) : ℤ) = d - e - 1 := by omega
  have h2 : ((α k - ε k : ℕ) : ℤ) = α k - ε k := Nat.cast_sub (ε_le_α k)
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, h1, h2, cast_sub_α]
  ring

theorem cast_skewBound (l : ℕ) : (skewBound d l : ℤ) = skewNumber d e l + 2 := by
  rw [skewBound_eq hd he, skewNumber]
  have h1 : ((d - 2 * e - 1 : ℕ) : ℤ) = d - 2 * e - 1 := by omega
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, h1, cast_sub_α]
  push_cast
  ring

/-! ### Theorem 6.16 -/

/-- **Theorem 6.16 (1).** Let `d = 2^t + e` with `0 ≤ e < 2^t`. There is no `k`-regular embedding
`ℝ^d → ℝ^N` for `N ≤ (d - e - 1) (k - α(k)) + e (α(k) - ε(k)) + k - 1`. -/
theorem theorem_6_16_1 (hN : (N : ℤ) ≤ (d - e - 1) * (k - α k) + e * (α k - ε k) + k - 1) :
    ¬∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N), IsRegular k f :=
  not_isRegular_of_lt (by omega) (by
    have h := cast_regularBound hd he k
    rw [regularNumber] at h
    omega)

/-- **Theorem 6.16 (2).** Let `d = 2^t + e` with `0 ≤ e < 2^t`, and `l ≥ 1`. There is no `l`-skew
embedding `ℝ^d → ℝ^N` for `N ≤ (d - 2e - 1) (l - α(l)) + (d + 1) l - 2`. -/
theorem theorem_6_16_2 (hl : 1 ≤ l)
    (hN : (N : ℤ) ≤ (d - 2 * e - 1) * (l - α l) + (d + 1) * l - 2) :
    ¬∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N), IsSkewEmbedding l f :=
  fun ⟨f, hf⟩ ↦ not_isSkew_of_lt (by omega) (by
    have h := cast_skewBound hd he l
    rw [skewNumber] at h
    omega) ⟨f, hf.isSkew hl⟩

/-- **Theorem 6.16 (3).** Let `d = 2^t + e` with `0 ≤ e < 2^t`, and `k ≥ 1`. There is no
`k`-regular-`l`-skew embedding `ℝ^d → ℝ^N` for `N ≤ (d - e - 1) (k - α(k)) + e (α(k) - ε(k)) + (d -
2e - 1) (l - α(l)) + (d + 1) l + k - 2`. -/
theorem theorem_6_16_3 (hk : 1 ≤ k)
    (hN : (N : ℤ) ≤ (d - e - 1) * (k - α k) + e * (α k - ε k) +
      (d - 2 * e - 1) * (l - α l) + (d + 1) * l + k - 2) :
    ¬∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N), IsRegularSkewEmbedding k l f :=
  fun ⟨f, hf⟩ ↦ not_isRegularSkew_of_lt (by omega) (by
    have h := cast_skewBound hd he l
    have h' := cast_regularBound hd he k
    rw [skewNumber] at h
    rw [regularNumber] at h'
    omega) ⟨f, hf.isRegularSkew (by omega)⟩

theorem two_pow_γ_eq : (2 : ℤ) ^ γ d = 2 * (d - e) := by
  subst hd
  rw [γ, log_two_pow_add he, pow_succ]
  push_cast
  ring

end Parameters

theorem regularSkewNumber_eq (d e k l : ℕ) :
    regularSkewNumber d e k l = regularNumber d e k + skewNumber d e l + 1 := by
  rw [regularSkewNumber, regularNumber, skewNumber]
  ring

/-! ### Comparison with Section 5 -/

/-- **Corollary 6.17**, for Theorem 5.14 (1): if `d` is a power of two, then the two numbers agree.
-/
theorem corollary_6_17_1 (d k : ℕ) : (d * (k - α k) + α k - 1 : ℤ) = regularNumber d 0 k := by
  rw [regularNumber, Nat.cast_zero]
  ring

/-- **Corollary 6.17**, for Theorem 5.14 (2). -/
theorem corollary_6_17_2 (hd : d = 2 ^ t + e) (he : e < 2 ^ t) (k : ℕ) :
    ((d - 1) * (k - ε k) / 2 + k - 1 : ℤ) ≤ regularNumber d e k := by
  have h := half_le_regularBound (d := d) (by omega) k
  rw [← Nat.cast_le (α := ℤ), cast_regularBound hd he] at h
  rw [mul_sub_ε_div_two_int]
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pred (by omega)] at h
  linarith

/-- **Corollary 6.17**, for Theorem 5.14 (3). -/
theorem corollary_6_17_3 (hd : d = 2 ^ t + e) (he : e < 2 ^ t) (h2 : Even d) (hd' : ∀ a, d ≠ 2 ^ a)
    (k : ℕ) : (d * (k - ε k) / 2 + k - α k + ε k - 1 : ℤ) ≤ regularNumber d e k := by
  have h := even_le_regularBound h2 hd' k
  rw [← Nat.cast_le (α := ℤ), Nat.cast_add _ (List.sum _), cast_regularBound hd he] at h
  rw [mul_sub_ε_div_two_int]
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul] at h
  linarith

/-- **Corollary 6.18**, for Theorem 5.18 (3) and, with `d = 2`, for Theorem 5.18 (1): if `d` is a
power of two, then the two numbers agree. -/
theorem corollary_6_18_3 (d l : ℕ) : (2 * d * l - (d - 1) * α l - 2 : ℤ) = skewNumber d 0 l := by
  rw [skewNumber, Nat.cast_zero]
  ring

/-- **Corollary 6.18**, for Theorem 5.18 (2): the two numbers agree. -/
theorem corollary_6_18_2 (hd : d = 2 ^ t + e) (he : e < 2 ^ t) :
    (2 ^ γ d + d - 1 : ℤ) = skewNumber d e 2 := by
  rw [skewNumber, two_pow_γ_eq hd he, show α 2 = 1 by rw [α]; norm_num]
  push_cast
  ring

/-- **Corollary 6.18**, for Theorem 5.18 (5). -/
theorem corollary_6_18_5 (hd : d = 2 ^ t + e) (he : e < 2 ^ t) (l : ℕ) :
    ((2 ^ γ d - d - 1) * (l - ε l) / 2 + (d + 1) * l - 2 : ℤ) ≤ skewNumber d e l := by
  have h := half_le_skewBound d l
  rw [← Nat.cast_le (α := ℤ), cast_skewBound hd he] at h
  rw [mul_sub_ε_div_two_int, ← cast_two_pow_γ_sub]
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_succ] at h
  linarith

/-- **Corollary 6.18**, for Theorem 5.18 (6). -/
theorem corollary_6_18_6 (hd : d = 2 ^ t + e) (he : e < 2 ^ t) {a z : ℕ} (hz : Odd z)
    (h : 2 ^ γ d - d - 1 = 2 ^ a * z) (l : ℕ) :
    ((2 ^ γ d - d - 1 + 2 ^ a) * (l - ε l) / 2 - 2 ^ a * α l + (d + 1) * l - 2 : ℤ) ≤
      skewNumber d e l := by
  have h := half_add_le_skewBound hz.pos h l
  rw [← Nat.cast_le (α := ℤ), Nat.cast_add (skewBound d l), cast_skewBound hd he] at h
  rw [mul_sub_ε_div_two_int, ← cast_two_pow_γ_sub]
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_succ, Nat.cast_add,
    Nat.cast_pow, Nat.cast_ofNat] at h
  linarith

/-- **Corollary 6.19**, for Theorem 5.22 (4) and, with `d = 2` or `l = 2`, for Theorem 5.22 (1) and
(2): if `d` is a power of two, then the two numbers agree. -/
theorem corollary_6_19_4 (d k l : ℕ) :
    ((d + 1) * l + k - 2 + (d - 1) * (k - α k + l - α l) : ℤ) = regularSkewNumber d 0 k l := by
  rw [regularSkewNumber, Nat.cast_zero]
  ring

/-- **Corollary 6.19**, for Theorem 5.22 (6) with `l - ε(l)`. Since `2^{γ(d)} - d - 1 ≥ 0` and
`ε(l) ≤ α(l)`, this number is at least the one of Theorem 5.22 (5) and the printed one of Theorem
5.22 (6). -/
theorem corollary_6_19_6 (hd : d = 2 ^ t + e) (he : e < 2 ^ t) (k l : ℕ) :
    ((d + 1) * l + k - 2 + (d - 1) * (k - ε k) / 2 + (2 ^ γ d - d - 1) * (l - ε l) / 2 : ℤ) ≤
      regularSkewNumber d e k l := by
  have h1 := corollary_6_17_2 hd he k
  have h2 := corollary_6_18_5 hd he l
  rw [regularSkewNumber_eq]
  linarith

/-- **Corollary 6.19**, for Theorem 5.22 (3). -/
theorem corollary_6_19_3 (hd : d = 2 ^ t + e) (he : e < 2 ^ t) (k : ℕ) :
    ((d + 1) * 2 + k - 2 + (d - 1) * (k - ε k) / 2 + 2 ^ γ d - d - 1 : ℤ) ≤
      regularSkewNumber d e k 2 := by
  have h1 := corollary_6_17_2 hd he k
  have h2 := corollary_6_18_2 hd he
  rw [regularSkewNumber_eq]
  linarith

/-- **Corollary 6.19**, for Theorem 5.22 (7). -/
theorem corollary_6_19_7 (hd : d = 2 ^ t + e) (he : e < 2 ^ t) (h2 : Even d) (hd' : ∀ a, d ≠ 2 ^ a)
    {a z : ℕ} (hz : Odd z) (h : 2 ^ γ d - d - 1 = 2 ^ a * z) (k l : ℕ) :
    ((d + 1) * l + k - 2 + d * (k - ε k) / 2 - α k + ε k +
      (2 ^ γ d - d - 1 + 2 ^ a) * (l - ε l) / 2 - 2 ^ a * α l : ℤ) ≤ regularSkewNumber d e k l := by
  have h1 := corollary_6_17_3 hd he h2 hd' k
  have h2 := corollary_6_18_6 hd he hz h l
  rw [regularSkewNumber_eq]
  linarith

/-! ### The complex case -/

/-- For an integer `z` the binomial coefficient `C(2z, 2k)` is odd if and only if `C(z, k)` is odd.
-/
theorem odd_choose_two_mul_iff (z : ℤ) (k : ℕ) :
    Odd (Ring.choose (2 * z) (2 * k)) ↔ Odd (Ring.choose z k) := by
  obtain ⟨s, hs⟩ : ∃ s, 2 * k < 2 ^ s := ⟨2 * k, Nat.lt_two_pow_self⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, z + 2 ^ s * (|z| : ℤ) = n := by
    refine Int.eq_ofNat_of_zero_le ?_
    have h1 : |z| ≤ 2 ^ s * |z| := le_mul_of_one_le_left (abs_nonneg z) (by
      exact_mod_cast Nat.one_le_two_pow)
    linarith [neg_abs_le z]
  rw [← odd_intChoose_add_two_pow_mul_iff z |z| (show k < 2 ^ s by omega),
    ← odd_intChoose_add_two_pow_mul_iff (2 * z) (2 * |z|) hs,
    show 2 * z + 2 ^ s * (2 * |z|) = ((2 * n : ℕ) : ℤ) by push_cast; rw [← hn]; ring, hn,
    Ring.choose_natCast, Ring.choose_natCast, Int.odd_natCast, Int.odd_natCast]
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2 * n) (k := 2 * k) (p := 2)
  rw [Nat.mul_mod_right, Nat.mul_mod_right, Nat.mul_div_cancel_left _ two_pos,
    Nat.mul_div_cancel_left _ two_pos, Nat.choose_self, one_mul] at h
  rw [Nat.odd_iff, Nat.odd_iff, h]

/-- The total Stiefel–Whitney class of the virtual bundle `(λ^ℂ_{d,m})^{⊕N}`, whose underlying real
bundle is `λ_{d,m}^{⊕2N}`. -/
abbrev complexLambdaClass (d m : ℕ) (N : ℤ) : HRing (WreathTower (d - 1) m) :=
  lambdaClass d m (2 * N)

/-- The total Stiefel–Whitney class of the bundle `ψ^ℂ_{d,m}[r₁,…,r_m]`, whose underlying real
bundle is `ψ_{d,m}[2r₁,…,2r_m]`. -/
abbrev complexPsiClass (d m : ℕ) (r : ℕ → ℕ) : HRing (WreathTower (d - 1) m) :=
  psiClass d m fun j ↦ 2 * r j

/-- **Lemma 6.20.** Let `c = d^ℂ ≥ 1` and `d = 2c - 1`, let `ℓ` be an integer and `r₁, …, r_m ≥ 0`.
If the binomial coefficient `C((r₁ 2^{i-2} + ⋯ + r_{i-1} 2^0) + r_i - (c - 1 + ℓ) (2^{i-1} - 1) - ℓ,
c - 1)` is odd for all `i = 1, …, m`, then
`w_{2(c-1)(2^m-1)}((λ^ℂ_{d,m})^{-ℓ} ⊕ ψ^ℂ_{d,m}[r₁,…,r_m]) ≠ 0`. The text has this condition for
`i = m`; compare `lemma_6_6`. -/
theorem lemma_6_20 {c : ℕ} (hc : 1 ≤ c) (m : ℕ) (ℓ : ℤ) (r : ℕ → ℕ)
    (h : ∀ i, 1 ≤ i → i ≤ m → Odd (Ring.choose (keyNumber c ℓ r i) (c - 1))) :
    (complexLambdaClass (2 * c - 1) m (-ℓ) * complexPsiClass (2 * c - 1) m r)
      (2 * (c - 1) * (2 ^ m - 1)) ≠ 0 := by
  have h1 := lemma_6_6 (d := 2 * c - 1) (by omega) m (2 * ℓ) (fun j ↦ 2 * r j) fun i hi hm ↦ by
    have h2 := (odd_choose_two_mul_iff _ _).2 (h i hi hm)
    rw [show 2 * c - 1 - 1 = 2 * (c - 1) by omega]
    convert h2 using 2
    have h3 : ∑ j ∈ Finset.Icc 1 (i - 1), ((2 * r j : ℕ) : ℤ) * 2 ^ (i - 1 - j) =
        2 * ∑ j ∈ Finset.Icc 1 (i - 1), (r j : ℤ) * 2 ^ (i - 1 - j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
    rw [keyNumber, keyNumber, h3, Nat.cast_pred (by omega)]
    push_cast
    ring
  rw [complexLambdaClass, show 2 * -ℓ = -(2 * ℓ) by ring,
    show 2 * (c - 1) * (2 ^ m - 1) = (2 * c - 1 - 1) * (2 ^ m - 1) by congr 1; omega]
  exact h1

section ComplexParameters

variable {c : ℕ} (hc : c = 2 ^ t + e) (he : e < 2 ^ t)
include hc he

/-- **Corollary 6.21 (1).** Let `c = d^ℂ = 2^t + e` with `0 ≤ e < 2^t`, and `d = 2c - 1`. Then
`w_{2(c-1)(2^m-1)}((λ^ℂ_{d,m})^{-1} ⊕ (μ^ℂ_{d,m}[2] ⊕ ⋯ ⊕ μ^ℂ_{d,m}[m])^{⊕2e}) ≠ 0`. -/
theorem corollary_6_21_1 (m : ℕ) :
    (complexLambdaClass (2 * c - 1) m (-1) *
      complexPsiClass (2 * c - 1) m fun j ↦ if j = 1 then 0 else 2 * e)
        (2 * (c - 1) * (2 ^ m - 1)) ≠ 0 :=
  lemma_6_20 (by omega) m 1 _ fun _ hi _ ↦ lemma_6_9_1 hc he hi

/-- **Corollary 6.21 (2).** Let `c = d^ℂ = 2^t + e` with `0 ≤ e < 2^t`, and `d = 2c - 1`. Then
`w_{2(c-1)(2^m-1)}((λ^ℂ_{d,m})^{-(c+1)} ⊕ (μ^ℂ_{d,m}[1] ⊕ ⋯ ⊕ μ^ℂ_{d,m}[m])^{⊕2e}) ≠ 0`. -/
theorem corollary_6_21_2 (m : ℕ) :
    (complexLambdaClass (2 * c - 1) m (-(c + 1)) * complexPsiClass (2 * c - 1) m fun _ ↦ 2 * e)
      (2 * (c - 1) * (2 ^ m - 1)) ≠ 0 :=
  lemma_6_20 (by omega) m (c + 1) _ fun _ hi _ ↦ lemma_6_9_2 hc he hi

end ComplexParameters

/-- The components of odd degree of a square are zero. -/
theorem sq_apply_of_odd {X : Type} [TopologicalSpace X] (x : HRing X) {n : ℕ} (hn : Odd n) :
    (x ^ 2) n = 0 := by
  induction x using DirectSum.induction_on with
  | zero => rw [zero_pow two_ne_zero]; rfl
  | of p a =>
    change ((cls p a : HRing X) ^ 2) n = 0
    rw [pow_two, cls_mul rfl]
    exact cls_apply_ne (by rintro rfl; exact Nat.not_odd_iff_even.2 ⟨p, rfl⟩ hn) _
  | add x y hx hy =>
    have h : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
      rw [add_sq, show 2 * x * y = x * y + x * y by ring, hRing_add_self, add_zero]
    rw [h]
    exact (congrArg₂ (· + ·) hx hy).trans (add_zero 0)

theorem complexLambdaClass_apply_of_odd (d m : ℕ) (N : ℤ) {n : ℕ} (hn : Odd n) :
    complexLambdaClass d m N n = 0 := by
  have h : complexLambdaClass d m N = lambdaClass d m N ^ 2 := by
    rw [complexLambdaClass, lambdaClass, lambdaClass, bundlePow, bundlePow, mul_comm, zpow_mul,
      ← Units.val_pow_eq_pow_val]
    rfl
  rw [h]
  exact sq_apply_of_odd _ hn

/-- **Corollary 6.22.** Let `c = d^ℂ = 2^t + e` with `0 ≤ e < 2^t`, and `d = 2c - 1`. There are
integers `a` and `b` with `(c - 1) (2^m - 1) - 2 (2^{m-1} - 1) e ≤ a ≤ (c - 1) (2^m - 1)` and
`(c - 1) (2^m - 1) - 2 (2^m - 1) e ≤ b ≤ (c - 1) (2^m - 1)` such that `w̄_{2a}(λ^ℂ_{d,m}) ≠ 0` and
`w̄_{2b}((λ^ℂ_{d,m})^{⊕(c+1)}) ≠ 0`. -/
theorem corollary_6_22 {c : ℕ} (hc : c = 2 ^ t + e) (he : e < 2 ^ t) (m : ℕ) :
    (∃ a, (c - 1) * (2 ^ m - 1) - 2 * (2 ^ (m - 1) - 1) * e ≤ a ∧ a ≤ (c - 1) * (2 ^ m - 1) ∧
      complexLambdaClass (2 * c - 1) m (-1) (2 * a) ≠ 0) ∧
    ∃ b, (c - 1) * (2 ^ m - 1) - 2 * (2 ^ m - 1) * e ≤ b ∧ b ≤ (c - 1) * (2 ^ m - 1) ∧
      complexLambdaClass (2 * c - 1) m (-(c + 1)) (2 * b) ≠ 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, c = n + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have key : ∀ (N : ℤ) (L i : ℕ), topDegree (2 * n) m - 4 * L * e ≤ i → i ≤ topDegree (2 * n) m →
      bundlePow (2 * n) m (2 * N) i ≠ 0 → ∃ a, n * (2 ^ m - 1) - 2 * L * e ≤ a ∧
        a ≤ n * (2 ^ m - 1) ∧ bundlePow (2 * n) m (2 * N) (2 * a) ≠ 0 := by
    intro N L i h1 h2 h3
    rcases Nat.even_or_odd' i with ⟨a, rfl | rfl⟩
    · rw [topDegree, mul_assoc] at h1 h2
      rw [mul_assoc] at h1 ⊢
      exact ⟨a, by omega, by omega, h3⟩
    · exact absurd (complexLambdaClass_apply_of_odd (2 * n + 1) m N ⟨a, rfl⟩) h3
  obtain ⟨a, h1, h2, h3⟩ := exists_dualSW_two_copies_bundle_ne_zero hc he m
  obtain ⟨b, h4, h5, h6⟩ := exists_dualSW_two_mul_copies_bundle_ne_zero hc he m
  rw [dualSW_copies_bundle] at h3 h6
  constructor
  · exact key (-1) _ a h1 h2 h3
  · refine key (-((n + 1 : ℕ) + 1)) _ b h4 h5 ?_
    rwa [show 2 * -(((n + 1 : ℕ) : ℤ) + 1) = -((2 * (n + 2) : ℕ) : ℤ) by push_cast; ring]

section Bounds

variable {c : ℕ} (hc : c = 2 ^ t + e) (he : e < 2 ^ t)
include hc he

/-- **Theorem 6.23 (i).** Let `c = d^ℂ = 2^t + e` with `0 ≤ e < 2^t` and `t ≥ 1`, and `k ≥ 1`. There
is no complex `k`-regular embedding `ℝ^{2c-1} → ℂ^N` for
`N ≤ (c - 1 - e) (k - α(k)) + e (α(k) - ε(k)) + k - 1`. -/
theorem theorem_6_23_1 (ht : 1 ≤ t) (hk : 1 ≤ k)
    (hN : (N : ℤ) ≤ (c - 1 - e) * (k - α k) + e * (α k - ε k) + k - 1) :
    ¬∃ f : EuclideanSpace ℝ (Fin (2 * c - 1)) → EuclideanSpace ℂ (Fin N), IsComplexRegular k f :=
  not_isComplexRegular ht he hc hk (by
    have h := cast_regularBound hc he k
    rw [regularBound_eq hc he, regularNumber] at h
    rw [Nat.sub_right_comm c 1 e]
    have h1 : (c - 1 - e : ℤ) * (k - α k) = (c - e - 1) * (k - α k) := by ring
    omega)

/-- **Theorem 6.23 (ii).** Let `c = d^ℂ = 2^t + e` with `0 ≤ e < 2^t` and `t ≥ 1`, and `l ≥ 1`.
There is no complex `l`-skew embedding `ℂ^c → ℂ^N` for
`N ≤ (c - 1 - 2e) (l - α(l)) + (c + 1) l - 2`. -/
theorem theorem_6_23_2 (ht : 1 ≤ t) (hl : 1 ≤ l)
    (hN : (N : ℤ) ≤ (c - 1 - 2 * e) * (l - α l) + (c + 1) * l - 2) :
    ¬∃ f : EuclideanSpace ℂ (Fin c) → EuclideanSpace ℂ (Fin N), IsComplexSkewEmbedding l f :=
  not_isComplexSkewEmbedding ht he hc hl (by
    have h := cast_skewBound hc he l
    rw [skewBound_eq hc he, skewNumber] at h
    rw [Nat.sub_right_comm c 1 (2 * e)]
    have h1 : (c - 1 - 2 * e : ℤ) * (l - α l) = (c - 2 * e - 1) * (l - α l) := by ring
    omega)

end Bounds

end ConfigurationSpacesModTwo
