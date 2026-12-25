module

public import TopComb.WreathSquare.TowerSums

/-!
# Dual Stiefel–Whitney classes of `ξ_n ⊞ (d + 1) ξ_l`

Let `d = k + 1`, and let `ξ_n = digitBundle k n` be the bundle of rank `n` over the product
`DigitTower k n` of iterated spaces. The bundle `ξ_n ⊞ (d + 1) ξ_l` over
`DigitTower k n × DigitTower k l` gives the bounds for `n`-regular-`l`-skew maps of `ℝ^d`. By the
Künneth theorem nonzero dual classes of `ξ_n` in degree `a` and of `(d + 1) ξ_l` in degree `b` give
a nonzero dual class in degree `a + b` (`dualSW_regularSkewBundle_ne_zero`). With the degrees of
`WreathSquare/TowerSums` this gives Theorem 5.21 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb,
W. Lück and G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021),
arXiv:2004.12350, for these bundles in place of the bundles over the configuration spaces:

* `dualSW_regularSkewBundle_of_eq_two`, `dualSW_regularSkewBundle_of_two_pow_two`,
  `dualSW_regularSkewBundle_two`: parts (1), (2) and (3);
* `dualSW_regularSkewBundle_of_two_pow`, `dualSW_regularSkewBundle_mul_div_two`: parts (4)
  and (5);
* `dualSW_regularSkewBundle`: part (6);
* `dualSW_regularSkewBundle_of_even`, `dualSW_regularSkewBundle_of_even_printed`: part (7).

As before `α(n)` is the sum of the binary digits of `n`, `ε(n) = n mod 2`, and `(n - ε(n))/2` is the
quotient `n / 2` in natural numbers.
-/

@[expose] public section

noncomputable section

open TopComb.Height TopComb.ProjectionBundle

namespace TopComb.WreathTower

variable {k : ℕ}

/-- The bundle `ξ_n ⊞ (d + 1) ξ_l`, `d = k + 1`, over `DigitTower k n × DigitTower k l`. -/
abbrev regularSkewBundle (k n l : ℕ) :=
  (digitBundle k n).prodSum ((digitBundle k l).copies (k + 2))

theorem hasRank_regularSkewBundle (k n l : ℕ) :
    (regularSkewBundle k n l).HasRank (n + (k + 2) * l) :=
  (hasRank_digitBundle k n).prodSum ((hasRank_digitBundle k l).copies (k + 2))

/-- If `w̄_a(ξ_n) ≠ 0` and `w̄_b((d + 1) ξ_l) ≠ 0`, then `w̄_{a+b}(ξ_n ⊞ (d + 1) ξ_l) ≠ 0`. -/
theorem dualSW_regularSkewBundle_ne_zero {n l a b : ℕ}
    (ha : (hasRank_digitBundle k n).dualSW a ≠ 0)
    (hb : ((hasRank_digitBundle k l).copies (k + 2)).dualSW b ≠ 0) :
    (hasRank_regularSkewBundle k n l).dualSW (a + b) ≠ 0 :=
  (hasRank_digitBundle k n).dualSW_prodSum_ne_zero (finite_cohomology_sumTower k l.bitIndices)
    ((hasRank_digitBundle k l).copies (k + 2)) ha hb

/-- **Theorem 5.21 (4)** of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M.
Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350, over
`DigitTower k n × DigitTower k l`: if `d = k + 1` is a power of two, then the dual class of
`ξ_n ⊞ (d + 1) ξ_l` in the degree `(d - 1)(n - α(n) + l - α(l))` is not zero. -/
theorem dualSW_regularSkewBundle_of_two_pow {t : ℕ} (hd : k + 1 = 2 ^ t) (n l : ℕ) :
    (hasRank_regularSkewBundle k n l).dualSW
      (k * (n - (Nat.digits 2 n).sum + (l - (Nat.digits 2 l).sum))) ≠ 0 := by
  rw [mul_add]
  exact dualSW_regularSkewBundle_ne_zero (dualSW_digitBundle_of_two_pow_ne_zero hd n)
    (dualSW_copies_digitBundle_of_two_pow_ne_zero hd l)

/-- **Theorem 5.21 (1)** of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M.
Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350: for `d =
2` the dual class of `ξ_n ⊞ 3 ξ_l` in the degree `n - α(n) + l - α(l)` is not zero. -/
theorem dualSW_regularSkewBundle_of_eq_two (n l : ℕ) :
    (hasRank_regularSkewBundle 1 n l).dualSW
      (n - (Nat.digits 2 n).sum + (l - (Nat.digits 2 l).sum)) ≠ 0 := by
  have h := dualSW_regularSkewBundle_of_two_pow (k := 1) (t := 1) rfl n l
  rwa [one_mul] at h

/-- **Theorem 5.21 (2)** of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M.
Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350: if `d = k
+ 1` is a power of two, then the dual class of `ξ_n ⊞ (d + 1) ξ_2` in the degree `(d - 1)(n - α(n) +
1)` is not zero. -/
theorem dualSW_regularSkewBundle_of_two_pow_two {t : ℕ} (hd : k + 1 = 2 ^ t) (n : ℕ) :
    (hasRank_regularSkewBundle k n 2).dualSW (k * (n - (Nat.digits 2 n).sum + 1)) ≠ 0 := by
  have h := dualSW_regularSkewBundle_of_two_pow hd n 2
  rwa [show 2 - (Nat.digits 2 2).sum = 1 by norm_num] at h

/-- **Theorem 5.21 (6)** of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M.
Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350, over
`DigitTower k n × DigitTower k l`: let `d = k + 1` and `2^{γ-1} ≤ d < 2^γ`. Then the dual class of
`ξ_n ⊞ (d + 1) ξ_l` in the degree `(d - 1)(n - ε(n))/2 + (2^γ - d - 1)(l - ε(l))/2` is not zero. -/
theorem dualSW_regularSkewBundle {γ : ℕ} (hd : k + 1 < 2 ^ γ) (hd' : 2 ^ γ ≤ 2 * (k + 1))
    (n l : ℕ) :
    (hasRank_regularSkewBundle k n l).dualSW
      (k * (n / 2) + (2 ^ γ - (k + 2)) * (l / 2)) ≠ 0 :=
  dualSW_regularSkewBundle_ne_zero (dualSW_digitBundle_ne_zero k n)
    (dualSW_copies_digitBundle_ne_zero hd hd' l)

/-- **Theorem 5.21 (3)** of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M.
Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350: let `d = k
+ 1` and `2^{γ-1} ≤ d < 2^γ`. Then the dual class of `ξ_n ⊞ (d + 1) ξ_2` in the degree
`(d - 1)(n - ε(n))/2 + 2^γ - d - 1` is not zero. -/
theorem dualSW_regularSkewBundle_two {γ : ℕ} (hd : k + 1 < 2 ^ γ) (hd' : 2 ^ γ ≤ 2 * (k + 1))
    (n : ℕ) :
    (hasRank_regularSkewBundle k n 2).dualSW (k * (n / 2) + (2 ^ γ - (k + 2))) ≠ 0 := by
  have h := dualSW_regularSkewBundle hd hd' n 2
  rwa [Nat.div_self two_pos, mul_one] at h

/-- **Theorem 5.21 (5)** of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M.
Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350: the dual
class of `ξ_n ⊞ (d + 1) ξ_l` in the degree `(d - 1)(n - ε(n))/2` is not zero. In the source `d + 1`
is a power of two; then `w((d + 1) ξ_l) = 1` (`totalSW_copies_digitBundle_eq_one`). The statement
holds for all `d = k + 1`. -/
theorem dualSW_regularSkewBundle_mul_div_two (k n l : ℕ) :
    (hasRank_regularSkewBundle k n l).dualSW (k * (n / 2)) ≠ 0 :=
  dualSW_regularSkewBundle_ne_zero (b := 0) (dualSW_digitBundle_ne_zero k n) (by
    rw [HasRank.dualSW_zero]
    exact one_ne_zero)

/-- **Theorem 5.21 (7)** of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M.
Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350, over
`DigitTower k n × DigitTower k l`: let `d = k + 1` be even, `2^{γ-1} ≤ d < 2^γ` and
`2^γ - d - 1 = 2^a z` with an odd number `z`. Then the dual class of `ξ_n ⊞ (d + 1) ξ_l` in the
degree `d (n - ε(n))/2 - α(n) + ε(n) + (2^γ - d - 1 + 2^a)(l - ε(l))/2 - 2^a (α(l) - ε(l))` is not
zero.

For even `l` this is the printed degree; for odd `l` see
`dualSW_regularSkewBundle_of_even_printed`. -/
theorem dualSW_regularSkewBundle_of_even {γ a z : ℕ} (he : Even (k + 1)) (hd : k + 1 < 2 ^ γ)
    (hd' : 2 ^ γ ≤ 2 * (k + 1)) (hz : Odd z) (haz : 2 ^ γ - (k + 2) = 2 ^ a * z) (n l : ℕ) :
    (hasRank_regularSkewBundle k n l).dualSW
      ((k + 1) * (n / 2) - ((Nat.digits 2 n).sum - n % 2) +
        ((2 ^ γ - (k + 2) + 2 ^ a) * (l / 2) - 2 ^ a * ((Nat.digits 2 l).sum - l % 2))) ≠ 0 :=
  dualSW_regularSkewBundle_ne_zero (dualSW_digitBundle_of_even_ne_zero he n)
    (dualSW_copies_digitBundle_of_two_pow_mul_ne_zero hd hd' hz haz l)

/-- **Theorem 5.21 (7)** of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M.
Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350, in the
printed degree, over `DigitTower k n × DigitTower k l` with `l ≥ 2`: let `d = k + 1` be even,
`2^{γ-1} ≤ d < 2^γ` and `2^γ - d - 1 = 2^a z` with an odd number `z`. Then the dual class of
`ξ_n ⊞ (d + 1) ξ_l` in the degree
`d (n - ε(n))/2 - α(n) + ε(n) + (2^γ - d - 1 + 2^a)(l - ε(l))/2 - 2^a α(l)` is not zero. -/
theorem dualSW_regularSkewBundle_of_even_printed {γ a z : ℕ} (he : Even (k + 1))
    (hd : k + 1 < 2 ^ γ) (hd' : 2 ^ γ ≤ 2 * (k + 1)) (hz : Odd z)
    (haz : 2 ^ γ - (k + 2) = 2 ^ a * z) (n : ℕ) {l : ℕ} (hl : 2 ≤ l) :
    (hasRank_regularSkewBundle k n l).dualSW
      ((k + 1) * (n / 2) - ((Nat.digits 2 n).sum - n % 2) +
        ((2 ^ γ - (k + 2) + 2 ^ a) * (l / 2) - 2 ^ a * (Nat.digits 2 l).sum)) ≠ 0 :=
  dualSW_regularSkewBundle_ne_zero (dualSW_digitBundle_of_even_ne_zero he n)
    (dualSW_copies_digitBundle_printed_ne_zero hd hd' hz haz hl)

end TopComb.WreathTower
