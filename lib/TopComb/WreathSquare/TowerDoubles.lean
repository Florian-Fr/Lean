module

public import TopComb.WreathSquare.TowerClasses

/-!
# Dual Stiefel–Whitney classes of even multiples of the bundles over `(X × X × S^{2n})/±`

Let `ξ = bundle (2n) m`, of rank `2^m`, be the bundle over the iterated space `WreathTower (2n) m`,
whose cohomology ends in the degree `D = 2n (2^m - 1)`, and let `c = n + 1 = 2^t + e` with
`0 ≤ e < 2^t`. The real bundle underlying the complexification of `ξ` is `2ξ`. The Key Lemma for the
multiples `-2` and `-2 (c + 1)` of `ξ` gives:

* `WreathTower.exists_dualSW_two_copies_bundle_ne_zero`: there is a dual class `w̄_a(2ξ) ≠ 0` with
  `D - 4 (2^{m-1} - 1) e ≤ a ≤ D`;
* `WreathTower.exists_dualSW_two_mul_copies_bundle_ne_zero`: there is a dual class
  `w̄_b(2 (c + 1) ξ) ≠ 0` with `D - 4 (2^m - 1) e ≤ b ≤ D`.

These are Lemma 6.20, for the exponents in Corollary 6.21, and Corollaries 6.21 and 6.22 of
P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler, *Equivariant cohomology of
configuration spaces mod 2* (2021), arXiv:2004.12350.
-/

@[expose] public section

noncomputable section

open TopComb.Height TopComb.ProjectionBundle

namespace TopComb.WreathTower

/-- `C(-2, 2n) = 2n + 1` is odd. -/
theorem odd_intChoose_neg_two (n : ℕ) : Odd (Ring.choose (-2 : ℤ) (2 * n)) := by
  rw [Ring.choose_neg', Ring.multichoose_two]
  have h : Odd (((2 * n : ℕ) : ℤ) + 1) := ⟨n, by push_cast; rfl⟩
  rcases Int.units_eq_one_or (Int.negOnePow (2 * n : ℕ)) with h1 | h1 <;> rw [h1]
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul]
    exact h.neg

variable {n t e : ℕ}

/-- The binomial coefficients of the Key Lemma on `WreathTower (2n) m` for `N = -2`, `r₁ = 0`,
`r₂ = ⋯ = r_m = 4e` are odd, if `n + 1 = 2^t + e` with `e < 2^t`; `i` stands for `i - 1`. -/
theorem odd_choose_neg_two (hd : n + 1 = 2 ^ t + e) (he : e < 2 ^ t) (i : ℕ) :
    Odd (Ring.choose ((-2) * 2 ^ i + ∑ j ∈ Finset.Icc 1 i,
      ((if j = 1 then 0 else 4 * e : ℕ) : ℤ) * 2 ^ (i - j) +
        (if i + 1 = 1 then 0 else 4 * e : ℕ) - topDegree (2 * n) i) (2 * n)) := by
  have hk : 2 * n < 2 ^ (t + 2) := by rw [pow_add]; omega
  have hd' : (n : ℤ) + 1 = 2 ^ t + e := by exact_mod_cast hd
  cases i with
  | zero => simpa [topDegree_zero] using odd_intChoose_neg_two n
  | succ i =>
    rw [sum_ite_mul_two_pow, cast_topDegree]
    convert odd_intChoose_natCast_add_two_pow_mul (-2 ^ i) hk using 2
    simp only [Nat.add_eq_right, Nat.succ_ne_zero, ite_false]
    push_cast
    have h2 : (e : ℤ) = n + 1 - 2 ^ t := by omega
    rw [h2]
    ring

/-- The binomial coefficients of the Key Lemma on `WreathTower (2n) m` for `N = -2 (c + 1)`,
`r₁ = ⋯ = r_m = 4e` are odd, if `c = n + 1 = 2^t + e` with `e < 2^t`; `i` stands for `i - 1`. -/
theorem odd_choose_neg_two_mul (hd : n + 1 = 2 ^ t + e) (he : e < 2 ^ t) (i : ℕ) :
    Odd (Ring.choose (-((2 * (n + 2) : ℕ) : ℤ) * 2 ^ i + ∑ j ∈ Finset.Icc 1 i,
      ((4 * e : ℕ) : ℤ) * 2 ^ (i - j) + (4 * e : ℕ) - topDegree (2 * n) i) (2 * n)) := by
  have hk : 2 * n < 2 ^ (t + 2) := by rw [pow_add]; omega
  have hd' : (n : ℤ) + 1 = 2 ^ t + e := by exact_mod_cast hd
  rw [sum_const_mul_two_pow, cast_topDegree]
  convert odd_intChoose_natCast_add_two_pow_mul (-2 ^ i) hk using 2
  push_cast
  have h2 : (e : ℤ) = n + 1 - 2 ^ t := by omega
  rw [h2]
  ring

/-- **The case `N = -2`**, `r₁ = 0`, `r₂ = ⋯ = r_m = 4e`: for `n + 1 = 2^t + e` with `e < 2^t` the
component of top degree of `w(ξ)^{-2} (w(μ[2]) ⋯ w(μ[m]))^{4e}` over `WreathTower (2n) m` is not
zero. Corollary 6.21 (1) of Blagojević, Cohen, Crabb, Lück and Ziegler (arXiv:2004.12350), for the
real bundles that underlie the complexifications. -/
theorem bundlePow_neg_two_mul_apply_ne_zero (hd : n + 1 = 2 ^ t + e) (he : e < 2 ^ t) (m : ℕ) :
    (bundlePow (2 * n) m (-2) * lineProduct (2 * n) m fun i => if i = 1 then 0 else 4 * e)
      (topDegree (2 * n) m) ≠ 0 :=
  bundlePow_mul_lineProduct_apply_ne_zero (2 * n) (-2) _ m fun i _ => odd_choose_neg_two hd he i

/-- **The case `N = -2 (c + 1)`**, `r₁ = ⋯ = r_m = 4e`: for `c = n + 1 = 2^t + e` with `e < 2^t` the
component of top degree of `w(ξ)^{-2(c+1)} (w(μ[1]) ⋯ w(μ[m]))^{4e}` over `WreathTower (2n) m`
is not zero. Corollary 6.21 (2) of Blagojević, Cohen, Crabb, Lück and Ziegler (arXiv:2004.12350),
for the real bundles that underlie the complexifications. -/
theorem bundlePow_neg_two_mul_mul_apply_ne_zero (hd : n + 1 = 2 ^ t + e) (he : e < 2 ^ t)
    (m : ℕ) :
    (bundlePow (2 * n) m (-((2 * (n + 2) : ℕ) : ℤ)) * lineProduct (2 * n) m fun _ => 4 * e)
      (topDegree (2 * n) m) ≠ 0 :=
  bundlePow_mul_lineProduct_apply_ne_zero (2 * n) _ _ m fun i _ => odd_choose_neg_two_mul hd he i

/-- **A dual class of `2ξ` of large degree.** Let `ξ = bundle (2n) m`, of rank `2^m`, let
`D = topDegree (2n) m = 2n (2^m - 1)`, and let `n + 1 = 2^t + e` with `e < 2^t`. Then there is a
number `a` with `D - 4 (2^{m-1} - 1) e ≤ a ≤ D` and `w̄_a(2ξ) ≠ 0`.

Corollary 6.22, first part, of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and
G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350, for
`d^ℂ = n + 1`. -/
theorem exists_dualSW_two_copies_bundle_ne_zero (hd : n + 1 = 2 ^ t + e) (he : e < 2 ^ t)
    (m : ℕ) :
    ∃ a, topDegree (2 * n) m - 4 * (2 ^ (m - 1) - 1) * e ≤ a ∧ a ≤ topDegree (2 * n) m ∧
      ((hasRank_bundle (2 * n) m).copies 2).dualSW a ≠ 0 := by
  obtain ⟨a, h1, h2, h3⟩ := exists_apply_ne_zero_of_mul
    (bundlePow_neg_two_mul_apply_ne_zero hd he m) fun i => lineProduct_apply_eq_zero _ m
  refine ⟨a, ?_, h2, ?_⟩
  · refine le_trans (Nat.sub_le_sub_left ?_ _) h1
    cases m with
    | zero => exact Nat.zero_le _
    | succ m =>
      refine le_of_eq ?_
      have h := sum_ite_mul_two_pow_nat (4 * e) m
      rw [Nat.add_sub_cancel, h]
      ring
  · rwa [dualSW_copies_bundle]

/-- **A dual class of `2 (c + 1) ξ` of large degree.** Let `ξ = bundle (2n) m`, of rank `2^m`, let
`D = topDegree (2n) m = 2n (2^m - 1)`, and let `c = n + 1 = 2^t + e` with `e < 2^t`. Then there is a
number `b` with `D - 4 (2^m - 1) e ≤ b ≤ D` and `w̄_b(2 (c + 1) ξ) ≠ 0`.

Corollary 6.22, second part, of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and
G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350, for
`d^ℂ = c`. -/
theorem exists_dualSW_two_mul_copies_bundle_ne_zero (hd : n + 1 = 2 ^ t + e) (he : e < 2 ^ t)
    (m : ℕ) :
    ∃ b, topDegree (2 * n) m - 4 * (2 ^ m - 1) * e ≤ b ∧ b ≤ topDegree (2 * n) m ∧
      ((hasRank_bundle (2 * n) m).copies (2 * (n + 2))).dualSW b ≠ 0 := by
  obtain ⟨b, h1, h2, h3⟩ := exists_apply_ne_zero_of_mul
    (bundlePow_neg_two_mul_mul_apply_ne_zero hd he m) fun i => lineProduct_apply_eq_zero _ m
  refine ⟨b, ?_, h2, ?_⟩
  · refine le_trans (Nat.sub_le_sub_left ?_ _) h1
    rw [sum_const_mul_two_pow_nat]
    exact le_of_eq (by ring)
  · rwa [dualSW_copies_bundle]

end TopComb.WreathTower
