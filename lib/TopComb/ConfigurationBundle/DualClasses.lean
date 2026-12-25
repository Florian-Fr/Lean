module

public import TopComb.ConfigurationBundle.TowerMap
public import TopComb.WreathSquare.TowerSumPairs

/-!
# Dual Stiefel–Whitney classes of the bundle over the unordered configurations

Let `ξ_n = configurationBundle d n` be the vector bundle `F(ℝ^d, n) ×_{𝔖_n} ℝ^n` over
`F(ℝ^d, n)/𝔖_n`. By naturality a dual Stiefel–Whitney class of `ξ_n`, of its multiples or of the
external sums `ξ_n ⊞ (d + 1) ξ_l` is not zero, if this holds for the pullback to the products of
iterated spaces of `ConfigurationBundle/TowerMap`. This gives the results of Section 5 of
P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler, *Equivariant cohomology of
configuration spaces mod 2* (2021), arXiv:2004.12350:

* `dualSW_configurationBundle_two_pow`, `dualSW_configurationBundle_two_pow_half`,
  `dualSW_configurationBundle_two_pow_of_even`: Lemmas 5.5, 5.7 and 5.11, for `n = 2^m`;
* `dualSW_configurationBundle_of_two_pow` (with Lemma 5.6), `dualSW_configurationBundle_half` and
  `dualSW_configurationBundle_of_even` (with Lemma 5.12): **Theorem 5.13**;
* `dualSW_copies_configurationBundle_of_eq_two`, `dualSW_copies_configurationBundle_two`,
  `dualSW_copies_configurationBundle_of_two_pow`, `dualSW_copies_configurationBundle_half`,
  `dualSW_copies_configurationBundle_of_two_pow_mul`: **Theorem 5.17**, parts (1), (2), (3), (5)
  and (6);
* `dualSW_regularSkewConfigurationBundle_of_eq_two` and the theorems after it: **Theorem 5.21**.

The degrees are written as in the source: `α(n)` is the sum of the binary digits of `n`,
`ε(n) = n mod 2`, and `(n - ε(n))/2` is the quotient `n / 2` in natural numbers. The number
`γ = γ(d)` is given by `d < 2^γ ≤ 2 d`.
-/

@[expose] public section

noncomputable section

open TopComb.Height TopComb.ProjectionBundle TopComb.WreathTower

namespace TopComb

namespace ProjectionBundle

/-! ### Naturality -/

variable {X Y V W : Type} [TopologicalSpace X] [TopologicalSpace Y] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W]
  {E : ProjectionBundle X V} {F : ProjectionBundle Y W} {g : C(X, Y)} {r : ℕ}

/-- **Naturality of the dual Stiefel–Whitney classes** for a map of bundles that is an isomorphism
on the fibres. -/
theorem HasRank.dualSeries_fiberMap (hr : E.HasRank r) (hr' : F.HasRank r) (φ : FiberMap g E F) :
    hr'.dualSeries.map (pullRing g) = hr.dualSeries := by
  refine hr.eq_dualSeries ?_
  have h : hr.swSeries = hr'.swSeries.map (pullRing g) := PowerSeries.ext fun n ↦ by
    rw [PowerSeries.coeff_map, coeff_swSeries, coeff_swSeries, pullRing_cls, ← totalSW_apply,
      ← totalSW_apply, ← pullRing_apply, hr.pullRing_totalSW hr' φ]
  rw [h, ← map_mul, swSeries_mul_dualSeries, map_one]

/-- If a dual class of `E` is not zero, then the dual class of `F` in this degree is not zero, for a
map `E → F` that is an isomorphism on the fibres. -/
theorem HasRank.dualSW_ne_zero_of_fiberMap (hr : E.HasRank r) (hr' : F.HasRank r)
    (φ : FiberMap g E F) {i : ℕ} (h : hr.dualSW i ≠ 0) : hr'.dualSW i ≠ 0 :=
    fun h0 ↦ h (cls_injective i (by
  rw [← coeff_dualSeries, ← hr.dualSeries_fiberMap hr' φ, PowerSeries.coeff_map,
    coeff_dualSeries, h0, map_zero, map_zero, map_zero]))

end ProjectionBundle

namespace Configuration

variable {d : ℕ}

theorem dualSW_configurationBundle_ne_zero {k n i : ℕ}
    (h : (hasRank_digitBundle k n).dualSW i ≠ 0) :
    (hasRank_configurationBundle (k + 1) n).dualSW i ≠ 0 := by
  obtain ⟨g, ⟨φ⟩⟩ := exists_fiberMap_digitBundle k n
  exact (hasRank_digitBundle k n).dualSW_ne_zero_of_fiberMap
    (hasRank_configurationBundle (k + 1) n) φ h

theorem dualSW_copies_configurationBundle_ne_zero {k n c i : ℕ}
    (h : ((hasRank_digitBundle k n).copies c).dualSW i ≠ 0) :
    ((hasRank_configurationBundle (k + 1) n).copies c).dualSW i ≠ 0 := by
  obtain ⟨g, ⟨φ⟩⟩ := exists_fiberMap_digitBundle k n
  exact ((hasRank_digitBundle k n).copies c).dualSW_ne_zero_of_fiberMap
    ((hasRank_configurationBundle (k + 1) n).copies c) (φ.copies c) h

theorem sum_digits_two_pow (m : ℕ) : (Nat.digits 2 (2 ^ m)).sum = 1 := by
  rw [RegularMaps.sum_digits_two, Nat.bitIndices_two_pow]
  rfl

theorem two_pow_div_two {m : ℕ} (hm : 1 ≤ m) : 2 ^ m / 2 = 2 ^ (m - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [pow_succ, Nat.mul_div_cancel _ two_pos, Nat.add_sub_cancel]

theorem two_pow_mod_two {m : ℕ} (hm : 1 ≤ m) : 2 ^ m % 2 = 0 :=
  Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (Nat.one_le_iff_ne_zero.1 hm))

/-! ### The bundle `ξ_{ℝ^d,n}` -/

/-- **Theorem 5.13 (1) and Lemma 5.6** of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and
G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350: if
`d` is a power of two, then `w̄_{(d-1)(n-α(n))}(ξ_{ℝ^d,n}) ≠ 0`, where `α(n)` is the sum of the
binary digits of `n`. -/
theorem dualSW_configurationBundle_of_two_pow {t : ℕ} (hd : d = 2 ^ t) (n : ℕ) :
    (hasRank_configurationBundle d n).dualSW
      ((d - 1) * (n - (Nat.digits 2 n).sum)) ≠ 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (hd ▸ Nat.one_le_two_pow : 1 ≤ d)
  exact dualSW_configurationBundle_ne_zero (dualSW_digitBundle_of_two_pow_ne_zero hd n)

/-- **Theorem 5.13 (2) and Lemma 5.12 (1)** of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb,
W. Lück and G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021),
arXiv:2004.12350: `w̄_{(d-1)(n-ε(n))/2}(ξ_{ℝ^d,n}) ≠ 0`, where `ε(n) = n mod 2`. In the source `d`
is not a power of two; the statement holds for all `d ≥ 1`. -/
theorem dualSW_configurationBundle_half (hd : 1 ≤ d) (n : ℕ) :
    (hasRank_configurationBundle d n).dualSW ((d - 1) * (n / 2)) ≠ 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  exact dualSW_configurationBundle_ne_zero (dualSW_digitBundle_ne_zero k n)

/-- **Theorem 5.13 (3) and Lemma 5.12 (2)** of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb,
W. Lück and G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021),
arXiv:2004.12350: if `d ≥ 2` is even, then `w̄_{d(n-ε(n))/2-α(n)+ε(n)}(ξ_{ℝ^d,n}) ≠ 0`. In the
source `d` is not a power of two; the statement holds for all even numbers `d ≥ 2`. -/
theorem dualSW_configurationBundle_of_even (hd : 1 ≤ d) (he : Even d) (n : ℕ) :
    (hasRank_configurationBundle d n).dualSW
      (d * (n / 2) - ((Nat.digits 2 n).sum - n % 2)) ≠ 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  exact dualSW_configurationBundle_ne_zero (dualSW_digitBundle_of_even_ne_zero he n)

/-- **Lemma 5.5** of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler,
*Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350: if `d` is a power
of two, then `w̄_{(d-1)(2^m-1)}(ξ_{ℝ^d,2^m}) ≠ 0`. -/
theorem dualSW_configurationBundle_two_pow {t : ℕ} (hd : d = 2 ^ t) (m : ℕ) :
    (hasRank_configurationBundle d (2 ^ m)).dualSW ((d - 1) * (2 ^ m - 1)) ≠ 0 := by
  have h := dualSW_configurationBundle_of_two_pow hd (2 ^ m)
  rwa [sum_digits_two_pow] at h

/-- **Lemma 5.7** of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler,
*Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350:
`w̄_{(d-1)2^{m-1}}(ξ_{ℝ^d,2^m}) ≠ 0` for `m ≥ 1`. In the source `d ≥ 3` is not a power of two; the
statement holds for all `d ≥ 1`. -/
theorem dualSW_configurationBundle_two_pow_half (hd : 1 ≤ d) {m : ℕ} (hm : 1 ≤ m) :
    (hasRank_configurationBundle d (2 ^ m)).dualSW ((d - 1) * 2 ^ (m - 1)) ≠ 0 := by
  have h := dualSW_configurationBundle_half hd (2 ^ m)
  rwa [two_pow_div_two hm] at h

/-- **Lemma 5.11** of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler,
*Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350: if `d ≥ 2` is even,
then `w̄_{d2^{m-1}-1}(ξ_{ℝ^d,2^m}) ≠ 0` for `m ≥ 1`. In the source `d ≥ 6` is not a power of two;
the statement holds for all even numbers `d ≥ 2`. -/
theorem dualSW_configurationBundle_two_pow_of_even (hd : 1 ≤ d) (he : Even d) {m : ℕ} (hm : 1 ≤ m) :
    (hasRank_configurationBundle d (2 ^ m)).dualSW (d * 2 ^ (m - 1) - 1) ≠ 0 := by
  have h := dualSW_configurationBundle_of_even hd he (2 ^ m)
  rwa [two_pow_div_two hm, sum_digits_two_pow, two_pow_mod_two hm] at h

/-! ### Multiples of `ξ_{ℝ^d,l}` -/

/-- **Theorem 5.17 (3)** of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and
G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350: if
`d` is a power of two, then `w̄_{(d-1)(l-α(l))}((d + 1) ξ_{ℝ^d,l}) ≠ 0`. -/
theorem dualSW_copies_configurationBundle_of_two_pow {t : ℕ} (hd : d = 2 ^ t) (l : ℕ) :
    ((hasRank_configurationBundle d l).copies (d + 1)).dualSW
      ((d - 1) * (l - (Nat.digits 2 l).sum)) ≠ 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (hd ▸ Nat.one_le_two_pow : 1 ≤ d)
  exact dualSW_copies_configurationBundle_ne_zero
    (dualSW_copies_digitBundle_of_two_pow_ne_zero hd l)

/-- **Theorem 5.17 (1)** of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and
G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350:
`w̄_{l-α(l)}(3 ξ_{ℝ²,l}) ≠ 0`. -/
theorem dualSW_copies_configurationBundle_of_eq_two (l : ℕ) :
    ((hasRank_configurationBundle 2 l).copies 3).dualSW (l - (Nat.digits 2 l).sum) ≠ 0 := by
  have h := dualSW_copies_configurationBundle_of_two_pow (d := 2) (t := 1) rfl l
  rwa [show 2 - 1 = 1 from rfl, one_mul] at h

/-- **Theorem 5.17 (5)** of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and
G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350: let
`γ = γ(d)` be the number with `2^{γ-1} ≤ d < 2^γ`. Then
`w̄_{(2^γ-d-1)(l-ε(l))/2}((d + 1) ξ_{ℝ^d,l}) ≠ 0`. In the source `d` and `d + 1` are not powers of
two; the statement holds for all `d ≥ 1`. -/
theorem dualSW_copies_configurationBundle_half {γ : ℕ} (hd : d < 2 ^ γ) (hd' : 2 ^ γ ≤ 2 * d)
    (l : ℕ) :
    ((hasRank_configurationBundle d l).copies (d + 1)).dualSW
      ((2 ^ γ - (d + 1)) * (l / 2)) ≠ 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ d by omega)
  exact dualSW_copies_configurationBundle_ne_zero (dualSW_copies_digitBundle_ne_zero hd hd' l)

/-- **Theorem 5.17 (2)** of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and
G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350: let
`γ = γ(d)` be the number with `2^{γ-1} ≤ d < 2^γ`. Then `w̄_{2^γ-d-1}((d + 1) ξ_{ℝ^d,2}) ≠ 0`. -/
theorem dualSW_copies_configurationBundle_two {γ : ℕ} (hd : d < 2 ^ γ) (hd' : 2 ^ γ ≤ 2 * d) :
    ((hasRank_configurationBundle d 2).copies (d + 1)).dualSW (2 ^ γ - (d + 1)) ≠ 0 := by
  have h := dualSW_copies_configurationBundle_half hd hd' 2
  rwa [Nat.div_self two_pos, mul_one] at h

/-- **Theorem 5.17 (6)** of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and
G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350, in
the printed degree: let `l ≥ 2`, `2^{γ-1} ≤ d < 2^γ` and `2^γ - d - 1 = 2^a z` with an odd number
`z`. Then the dual class of `(d + 1) ξ_{ℝ^d,l}` in the degree
`(2^γ - d - 1 + 2^a)(l - ε(l))/2 - 2^a α(l)` is not zero. -/
theorem dualSW_copies_configurationBundle_of_two_pow_mul {γ a z : ℕ} (hd : d < 2 ^ γ)
    (hd' : 2 ^ γ ≤ 2 * d) (hz : Odd z) (haz : 2 ^ γ - (d + 1) = 2 ^ a * z) {l : ℕ} (hl : 2 ≤ l) :
    ((hasRank_configurationBundle d l).copies (d + 1)).dualSW
      ((2 ^ γ - (d + 1) + 2 ^ a) * (l / 2) - 2 ^ a * (Nat.digits 2 l).sum) ≠ 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ d by omega)
  exact dualSW_copies_configurationBundle_ne_zero
    (dualSW_copies_digitBundle_printed_ne_zero hd hd' hz haz hl)

/-- **Theorem 5.17 (6)** of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and
G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350, in
the degree `(2^γ - d - 1 + 2^a)(l - ε(l))/2 - 2^a (α(l) - ε(l))`. For even `l` this is the printed
degree; for odd `l` it is larger by `2^a` than the printed one. -/
theorem dualSW_copies_configurationBundle_of_two_pow_mul_sub {γ a z : ℕ} (hd : d < 2 ^ γ)
    (hd' : 2 ^ γ ≤ 2 * d) (hz : Odd z) (haz : 2 ^ γ - (d + 1) = 2 ^ a * z) (l : ℕ) :
    ((hasRank_configurationBundle d l).copies (d + 1)).dualSW
      ((2 ^ γ - (d + 1) + 2 ^ a) * (l / 2) - 2 ^ a * ((Nat.digits 2 l).sum - l % 2)) ≠ 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ d by omega)
  exact dualSW_copies_configurationBundle_ne_zero
    (dualSW_copies_digitBundle_of_two_pow_mul_ne_zero hd hd' hz haz l)

/-! ### The bundles `ξ_{ℝ^d,n} ⊞ (d + 1) ξ_{ℝ^d,l}` -/

/-- The bundle `ξ_{ℝ^d,n} ⊞ (d + 1) ξ_{ℝ^d,l}` over `F(ℝ^d, n)/𝔖_n × F(ℝ^d, l)/𝔖_l`. -/
abbrev regularSkewConfigurationBundle (d n l : ℕ) :=
  (configurationBundle d n).prodSum ((configurationBundle d l).copies (d + 1))

theorem hasRank_regularSkewConfigurationBundle (d n l : ℕ) :
    (regularSkewConfigurationBundle d n l).HasRank (n + (d + 1) * l) :=
  (hasRank_configurationBundle d n).prodSum ((hasRank_configurationBundle d l).copies (d + 1))

theorem dualSW_regularSkewConfigurationBundle_ne_zero {k n l i : ℕ}
    (h : (hasRank_regularSkewBundle k n l).dualSW i ≠ 0) :
    (hasRank_regularSkewConfigurationBundle (k + 1) n l).dualSW i ≠ 0 := by
  obtain ⟨g, ⟨φ⟩⟩ := exists_fiberMap_digitBundle k n
  obtain ⟨g', ⟨ψ⟩⟩ := exists_fiberMap_digitBundle k l
  exact (hasRank_regularSkewBundle k n l).dualSW_ne_zero_of_fiberMap
    (hasRank_regularSkewConfigurationBundle (k + 1) n l) (φ.prodSum (ψ.copies (k + 2))) h

/-- **Theorem 5.21 (4)** of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and
G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350: if
`d` is a power of two, then the dual class of `ξ_{ℝ^d,n} ⊞ (d + 1) ξ_{ℝ^d,l}` in the degree
`(d - 1)(n - α(n) + l - α(l))` is not zero. -/
theorem dualSW_regularSkewConfigurationBundle_of_two_pow {t : ℕ} (hd : d = 2 ^ t) (n l : ℕ) :
    (hasRank_regularSkewConfigurationBundle d n l).dualSW
      ((d - 1) * (n - (Nat.digits 2 n).sum + (l - (Nat.digits 2 l).sum))) ≠ 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (hd ▸ Nat.one_le_two_pow : 1 ≤ d)
  exact dualSW_regularSkewConfigurationBundle_ne_zero
    (dualSW_regularSkewBundle_of_two_pow hd n l)

/-- **Theorem 5.21 (1)** of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and
G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350: the
dual class of `ξ_{ℝ²,n} ⊞ 3 ξ_{ℝ²,l}` in the degree `n - α(n) + l - α(l)` is not zero. -/
theorem dualSW_regularSkewConfigurationBundle_of_eq_two (n l : ℕ) :
    (hasRank_regularSkewConfigurationBundle 2 n l).dualSW
      (n - (Nat.digits 2 n).sum + (l - (Nat.digits 2 l).sum)) ≠ 0 := by
  exact dualSW_regularSkewConfigurationBundle_ne_zero
    (dualSW_regularSkewBundle_of_eq_two n l)

/-- **Theorem 5.21 (2)** of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and
G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350: if
`d` is a power of two, then the dual class of `ξ_{ℝ^d,n} ⊞ (d + 1) ξ_{ℝ^d,2}` in the degree
`(d - 1)(n - α(n) + 1)` is not zero. -/
theorem dualSW_regularSkewConfigurationBundle_of_two_pow_two {t : ℕ} (hd : d = 2 ^ t) (n : ℕ) :
    (hasRank_regularSkewConfigurationBundle d n 2).dualSW
      ((d - 1) * (n - (Nat.digits 2 n).sum + 1)) ≠ 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (hd ▸ Nat.one_le_two_pow : 1 ≤ d)
  exact dualSW_regularSkewConfigurationBundle_ne_zero
    (dualSW_regularSkewBundle_of_two_pow_two hd n)

/-- **Theorem 5.21 (6)** of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and
G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350: let
`2^{γ-1} ≤ d < 2^γ`. Then the dual class of `ξ_{ℝ^d,n} ⊞ (d + 1) ξ_{ℝ^d,l}` in the degree
`(d - 1)(n - ε(n))/2 + (2^γ - d - 1)(l - ε(l))/2` is not zero. In the source `d` and `d + 1` are not
powers of two; the statement holds for all `d ≥ 1`. -/
theorem dualSW_regularSkewConfigurationBundle_half {γ : ℕ} (hd : d < 2 ^ γ) (hd' : 2 ^ γ ≤ 2 * d)
    (n l : ℕ) :
    (hasRank_regularSkewConfigurationBundle d n l).dualSW
      ((d - 1) * (n / 2) + (2 ^ γ - (d + 1)) * (l / 2)) ≠ 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ d by omega)
  exact dualSW_regularSkewConfigurationBundle_ne_zero
    (dualSW_regularSkewBundle hd hd' n l)

/-- **Theorem 5.21 (3)** of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and
G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350: let
`2^{γ-1} ≤ d < 2^γ`. Then the dual class of `ξ_{ℝ^d,n} ⊞ (d + 1) ξ_{ℝ^d,2}` in the degree
`(d - 1)(n - ε(n))/2 + 2^γ - d - 1` is not zero. -/
theorem dualSW_regularSkewConfigurationBundle_two {γ : ℕ} (hd : d < 2 ^ γ) (hd' : 2 ^ γ ≤ 2 * d)
    (n : ℕ) :
    (hasRank_regularSkewConfigurationBundle d n 2).dualSW
      ((d - 1) * (n / 2) + (2 ^ γ - (d + 1))) ≠ 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ d by omega)
  exact dualSW_regularSkewConfigurationBundle_ne_zero
    (dualSW_regularSkewBundle_two hd hd' n)

/-- **Theorem 5.21 (5)** of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and
G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350: the
dual class of `ξ_{ℝ^d,n} ⊞ (d + 1) ξ_{ℝ^d,l}` in the degree `(d - 1)(n - ε(n))/2` is not zero. In
the source `d + 1` is a power of two; the statement holds for all `d ≥ 1`. -/
theorem dualSW_regularSkewConfigurationBundle_mul_div_two (hd : 1 ≤ d) (n l : ℕ) :
    (hasRank_regularSkewConfigurationBundle d n l).dualSW ((d - 1) * (n / 2)) ≠ 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  exact dualSW_regularSkewConfigurationBundle_ne_zero
    (dualSW_regularSkewBundle_mul_div_two k n l)

/-- **Theorem 5.21 (7)** of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and
G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350, in
the printed degree: let `l ≥ 2`, let `d` be even, `2^{γ-1} ≤ d < 2^γ` and `2^γ - d - 1 = 2^a z` with
an odd number `z`. Then the dual class of `ξ_{ℝ^d,n} ⊞ (d + 1) ξ_{ℝ^d,l}` in the degree
`d (n - ε(n))/2 - α(n) + ε(n) + (2^γ - d - 1 + 2^a)(l - ε(l))/2 - 2^a α(l)` is not zero. -/
theorem dualSW_regularSkewConfigurationBundle_of_even {γ a z : ℕ} (he : Even d)
    (hd : d < 2 ^ γ) (hd' : 2 ^ γ ≤ 2 * d) (hz : Odd z) (haz : 2 ^ γ - (d + 1) = 2 ^ a * z)
    (n : ℕ) {l : ℕ} (hl : 2 ≤ l) :
    (hasRank_regularSkewConfigurationBundle d n l).dualSW
      (d * (n / 2) - ((Nat.digits 2 n).sum - n % 2) +
        ((2 ^ γ - (d + 1) + 2 ^ a) * (l / 2) - 2 ^ a * (Nat.digits 2 l).sum)) ≠ 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ d by omega)
  exact dualSW_regularSkewConfigurationBundle_ne_zero
    (dualSW_regularSkewBundle_of_even_printed he hd hd' hz haz n hl)

end Configuration

end TopComb
