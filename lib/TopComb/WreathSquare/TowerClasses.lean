module

public import TopComb.Combinatorics.BinomialParity
public import TopComb.StiefelWhitney.Powers
public import TopComb.WreathSquare.KeyLemma

/-!
# Dual Stiefel–Whitney classes of the bundles over the iterated spaces `(X × X × S^k)/±`

Let `ξ = bundle k m`, of rank `2^m`, and `μ[i] = lineBundle k m (m - i)`, of rank `2^{m-i}`, be the
bundles over `WreathTower k m`, whose cohomology ends in the degree
`D = topDegree k m = k (2^m - 1)`. Let `d = k + 1 = 2^t + e` with `0 ≤ e < 2^t`.

* `WreathTower.bundlePow_mul_lineProduct_apply_ne_zero`: the **Key Lemma** for integral multiples
  `N` of `ξ`: the component of degree `D` of `w(ξ)^N w(μ[1])^{r₁} ⋯ w(μ[m])^{r_m}` is not zero if
  the numbers `C(N 2^{i-1} + ∑_{1 ≤ j < i} r_j 2^{i-1-j} + r_i - k (2^{i-1} - 1), k)` are odd for
  `i = 1, …, m`;
* `WreathTower.odd_choose_neg_one`, `WreathTower.odd_choose_neg`,
  `WreathTower.odd_choose_add_mul_two_pow`: three families of exponents with odd coefficients;
* `WreathTower.bundlePow_neg_one_mul_apply_ne_zero`,
  `WreathTower.bundlePow_neg_mul_apply_ne_zero`, `WreathTower.bundlePow_apply_ne_zero`:
  the cases `N = -1`, `N = -(d + 1)` and `N = d - 1 + c 2^{t+1}`;
* `WreathTower.exists_dualSW_bundle_ne_zero`: there is a dual class `w̄_a(ξ) ≠ 0` with
  `D - 2 (2^{m-1} - 1) e ≤ a ≤ D`;
* `WreathTower.exists_dualSW_copies_bundle_ne_zero`: there is a dual class `w̄_b((d + 1) ξ) ≠ 0`
  with `D - 2 (2^m - 1) e ≤ b ≤ D`.

These are Lemma 6.6, Lemma 6.9 and Corollaries 6.10 and 6.12 of P. V. M. Blagojević, F. R. Cohen,
M. C. Crabb, W. Lück and G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2*
(2021), arXiv:2004.12350.
-/

@[expose] public section

noncomputable section

open TopComb.Height TopComb.ProjectionBundle

namespace TopComb.WreathTower

/-! ### Integral multiples -/

/-- The total Stiefel–Whitney class of `bundle k m` as a unit of the cohomology ring. -/
def bundleUnit (k m : ℕ) : (HRing (WreathTower k m))ˣ :=
  (hasRank_bundle k m).totalSWUnit (subsingleton_cohomology k m)

/-- The integral power `w(ξ)^N` of the total Stiefel–Whitney class of `ξ = bundle k m`: the total
class of the virtual bundle `N ξ`. -/
def bundlePow (k m : ℕ) (N : ℤ) : HRing (WreathTower k m) :=
  ((bundleUnit k m ^ N : (HRing (WreathTower k m))ˣ) : HRing (WreathTower k m))

theorem bundlePow_natCast (k m N : ℕ) :
    bundlePow k m N = (hasRank_bundle k m).totalSW ^ N := by
  rw [bundlePow, zpow_natCast, Units.val_pow_eq_pow_val]
  rfl

/-- The dual classes of `n ξ` are the components of `w(ξ)^{-n}`. -/
theorem dualSW_copies_bundle (k m n i : ℕ) :
    ((hasRank_bundle k m).copies n).dualSW i = bundlePow k m (-(n : ℤ)) i :=
  (hasRank_bundle k m).dualSW_copies_eq (subsingleton_cohomology k m) n i

/-- The dual classes of `ξ` are the components of `w(ξ)^{-1}`. -/
theorem dualSW_bundle (k m i : ℕ) : (hasRank_bundle k m).dualSW i = bundlePow k m (-1) i :=
  (hasRank_bundle k m).dualSW_eq_inv (subsingleton_cohomology k m) i

/-- The product `w(μ[1])^{r₁} ⋯ w(μ[m])^{r_m}`: the total class of `r₁ μ[1] ⊕ ⋯ ⊕ r_m μ[m]`, where
`μ[i] = lineBundle k m (m - i)`. -/
def lineProduct (k m : ℕ) (r : ℕ → ℕ) : HRing (WreathTower k m) :=
  ∏ j : Fin m, (hasRank_lineBundle k j.2).totalSW ^ r (m - j)

/-- **The Key Lemma for integral multiples.** Let `ξ = bundle k m`, of rank `2^m`, and
`μ[i] = lineBundle k m (m - i)`, of rank `2^{m-i}`, let `N` be an integer and let `r₁, …, r_m` be
natural numbers. If for all `i = 1, …, m` the binomial coefficient
`C(N 2^{i-1} + ∑_{1 ≤ j < i} r_j 2^{i-1-j} + r_i - k (2^{i-1} - 1), k)` is odd, then the component
of degree `k (2^m - 1)` of `w(ξ)^N w(μ[1])^{r₁} ⋯ w(μ[m])^{r_m}`, the total class of the virtual
bundle `N ξ ⊕ r₁ μ[1] ⊕ ⋯ ⊕ r_m μ[m]`, is not zero. (In the hypothesis `i` stands for `i - 1`.)

This is Lemma 6.6 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler,
*Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350, for `d = k + 1` and
`N = -ℓ`, with the condition for all `i ≤ m`, which the induction uses. -/
theorem bundlePow_mul_lineProduct_apply_ne_zero (k : ℕ) (N : ℤ) (r : ℕ → ℕ) (m : ℕ)
    (hodd : ∀ i < m, Odd (Ring.choose (N * 2 ^ i + ∑ j ∈ Finset.Icc 1 i, (r j : ℤ) * 2 ^ (i - j) +
      r (i + 1) - topDegree k i) k)) :
    (bundlePow k m N * lineProduct k m r) (topDegree k m) ≠ 0 := by
  -- replace `N` by the natural number `N + 2^s` for a large `s`
  obtain ⟨s, h3⟩ : ∃ s, N.natAbs + topDegree k m + k < 2 ^ s := ⟨_, Nat.lt_two_pow_self⟩
  have h2 : k < 2 ^ s := by omega
  have hs : (2 : ℤ) ^ s = ((2 ^ s : ℕ) : ℤ) := by push_cast; rfl
  obtain ⟨P, hP⟩ : ∃ P, P = 2 ^ s := ⟨_, rfl⟩
  rw [← hP] at h3 hs
  obtain ⟨M, hM⟩ : ∃ M : ℕ, (M : ℤ) = N + 2 ^ s :=
    ⟨(N + P).toNat, by rw [hs]; exact Int.toNat_of_nonneg (by omega)⟩
  have h6 : topDegree k m ≤ M := by
    rw [hs] at hM
    omega
  have hu : bundlePow k m N = (hasRank_bundle k m).totalSW ^ M := by
    have h4 : bundleUnit k m ^ P = 1 := by
      rw [hP]
      exact (hasRank_bundle k m).totalSWUnit_pow_two_pow (subsingleton_cohomology k m) (by omega)
    rw [← bundlePow_natCast, bundlePow, bundlePow, hM, hs, zpow_add, zpow_natCast _ P, h4, mul_one]
  have hle : ∀ i < m, topDegree k i ≤ sumRank M r i + r (i + 1) := fun i hi => by
    have h5 : topDegree k i ≤ topDegree k m :=
      Nat.mul_le_mul_left k (Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos hi.le) 1)
    have h7 : M ≤ M * 2 ^ i := Nat.le_mul_of_pos_right M (Nat.two_pow_pos i)
    rw [sumRank]
    omega
  rw [hu]
  refine totalSW_pow_mul_prod_apply_ne_zero k M r
    (fun i => sumRank M r (i - 1) + r i - topDegree k (i - 1)) m
    (fun i hi => Nat.sub_add_cancel (hle i hi)) fun i hi => ?_
  have h8 := hodd i hi
  rw [← odd_intChoose_add_two_pow_mul_iff _ (2 ^ i) h2] at h8
  have h9 : ((sumRank M r i + r (i + 1) - topDegree k i : ℕ) : ℤ) =
      N * 2 ^ i + ∑ j ∈ Finset.Icc 1 i, (r j : ℤ) * 2 ^ (i - j) + r (i + 1) - topDegree k i +
        2 ^ s * 2 ^ i := by
    rw [Nat.cast_sub (hle i hi), sumRank]
    push_cast
    rw [hM]
    ring
  rw [← h9, Ring.choose_natCast] at h8
  exact (Int.odd_natCast _).1 h8

/-! ### The three families of exponents -/

/-- The geometric sum `∑_{1 ≤ j ≤ i} c 2^{i-j} = c (2^i - 1)`. -/
theorem sum_const_mul_two_pow (c : ℤ) (i : ℕ) :
    ∑ j ∈ Finset.Icc 1 i, c * 2 ^ (i - j) = c * (2 ^ i - 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.sub_self, pow_zero, mul_one]
    have h : ∑ j ∈ Finset.Icc 1 i, c * 2 ^ (i + 1 - j) =
        2 * ∑ j ∈ Finset.Icc 1 i, c * 2 ^ (i - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Nat.succ_sub (Finset.mem_Icc.1 hj).2, pow_succ]
      ring
    rw [h, ih]
    ring

/-- The sum `∑_{2 ≤ j ≤ i + 1} c 2^{i+1-j} = c (2^i - 1)`. -/
theorem sum_ite_mul_two_pow (c i : ℕ) :
    ∑ j ∈ Finset.Icc 1 (i + 1), (((if j = 1 then 0 else c : ℕ)) : ℤ) * 2 ^ (i + 1 - j) =
      c * (2 ^ i - 1) := by
  have h : ∀ j ∈ Finset.Icc 1 (i + 1), (((if j = 1 then 0 else c : ℕ)) : ℤ) * 2 ^ (i + 1 - j) =
      (c : ℤ) * 2 ^ (i + 1 - j) - if j = 1 then (c : ℤ) * 2 ^ i else 0 := fun j _ => by
    split_ifs with h
    · rw [h, Nat.add_sub_cancel]
      simp
    · rw [sub_zero]
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, sum_const_mul_two_pow, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩)]
  ring

theorem cast_topDegree (k i : ℕ) : (topDegree k i : ℤ) = k * (2 ^ i - 1) := by
  rw [topDegree, Nat.cast_mul, Nat.cast_sub Nat.one_le_two_pow]
  push_cast
  rfl

variable {k t e : ℕ}

/-- The binomial coefficients of the Key Lemma for `N = -1`, `r₁ = 0`, `r₂ = ⋯ = r_m = 2e` are odd,
if `k + 1 = 2^t + e` with `e < 2^t`. Lemma 6.9 (1) of Blagojević, Cohen, Crabb, Lück and Ziegler
(arXiv:2004.12350); `i` stands for `i - 1`. -/
theorem odd_choose_neg_one (hd : k + 1 = 2 ^ t + e) (he : e < 2 ^ t) (i : ℕ) :
    Odd (Ring.choose ((-1) * 2 ^ i + ∑ j ∈ Finset.Icc 1 i,
      ((if j = 1 then 0 else 2 * e : ℕ) : ℤ) * 2 ^ (i - j) +
        (if i + 1 = 1 then 0 else 2 * e : ℕ) - topDegree k i) k) := by
  have hk : k < 2 ^ (t + 1) := by rw [pow_succ]; omega
  have hd' : (k : ℤ) + 1 = 2 ^ t + e := by exact_mod_cast hd
  cases i with
  | zero => simpa [topDegree_zero] using odd_intChoose_neg_one k
  | succ i =>
    rw [sum_ite_mul_two_pow, cast_topDegree]
    convert odd_intChoose_natCast_add_two_pow_mul (-2 ^ i) hk using 2
    simp only [Nat.add_eq_right, Nat.succ_ne_zero, ite_false]
    push_cast
    have h2 : (e : ℤ) = k + 1 - 2 ^ t := by omega
    rw [h2]
    ring

/-- The binomial coefficients of the Key Lemma for `N = -(d + 1)`, `r₁ = ⋯ = r_m = 2e` are odd, if
`d = k + 1 = 2^t + e` with `e < 2^t`. Lemma 6.9 (2) of Blagojević, Cohen, Crabb, Lück and Ziegler
(arXiv:2004.12350); `i` stands for `i - 1`. -/
theorem odd_choose_neg (hd : k + 1 = 2 ^ t + e) (he : e < 2 ^ t) (i : ℕ) :
    Odd (Ring.choose (-((k + 2 : ℕ) : ℤ) * 2 ^ i + ∑ j ∈ Finset.Icc 1 i,
      ((2 * e : ℕ) : ℤ) * 2 ^ (i - j) + (2 * e : ℕ) - topDegree k i) k) := by
  have hk : k < 2 ^ (t + 1) := by rw [pow_succ]; omega
  have hd' : (k : ℤ) + 1 = 2 ^ t + e := by exact_mod_cast hd
  rw [sum_const_mul_two_pow, cast_topDegree]
  convert odd_intChoose_natCast_add_two_pow_mul (-2 ^ i) hk using 2
  push_cast
  have h2 : (e : ℤ) = k + 1 - 2 ^ t := by omega
  rw [h2]
  ring

/-- The binomial coefficients of the Key Lemma for `N = k + c 2^{t+1}`, `r₁ = ⋯ = r_m = 0` are odd,
if `k < 2^{t+1}`. Lemma 6.9 (3) of Blagojević, Cohen, Crabb, Lück and Ziegler (arXiv:2004.12350);
`i` stands for `i - 1`. -/
theorem odd_choose_add_mul_two_pow (hk : k < 2 ^ (t + 1)) (c : ℤ) (i : ℕ) :
    Odd (Ring.choose ((k + c * 2 ^ (t + 1)) * 2 ^ i + ∑ j ∈ Finset.Icc 1 i,
      ((0 : ℕ) : ℤ) * 2 ^ (i - j) + (0 : ℕ) - topDegree k i) k) := by
  convert odd_intChoose_natCast_add_two_pow_mul (c * 2 ^ i) hk using 2
  rw [cast_topDegree]
  simp only [Nat.cast_zero, zero_mul, Finset.sum_const_zero]
  ring

/-- **The case `N = -1`**, `r₁ = 0`, `r₂ = ⋯ = r_m = 2e`: for `k + 1 = 2^t + e` with `e < 2^t` the
top component of `w(ξ)^{-1} (w(μ[2]) ⋯ w(μ[m]))^{2e}` is not zero. Corollary 6.10 (1) of
Blagojević, Cohen, Crabb, Lück and Ziegler (arXiv:2004.12350). -/
theorem bundlePow_neg_one_mul_apply_ne_zero (hd : k + 1 = 2 ^ t + e) (he : e < 2 ^ t) (m : ℕ) :
    (bundlePow k m (-1) * lineProduct k m fun i => if i = 1 then 0 else 2 * e)
      (topDegree k m) ≠ 0 :=
  bundlePow_mul_lineProduct_apply_ne_zero k (-1) _ m fun i _ => odd_choose_neg_one hd he i

/-- **The case `N = -(d + 1)`**, `r₁ = ⋯ = r_m = 2e`: for `d = k + 1 = 2^t + e` with `e < 2^t` the
top component of `w(ξ)^{-(d+1)} (w(μ[1]) ⋯ w(μ[m]))^{2e}` is not zero. Corollary 6.10 (2) of
Blagojević, Cohen, Crabb, Lück and Ziegler (arXiv:2004.12350). -/
theorem bundlePow_neg_mul_apply_ne_zero (hd : k + 1 = 2 ^ t + e) (he : e < 2 ^ t) (m : ℕ) :
    (bundlePow k m (-((k + 2 : ℕ) : ℤ)) * lineProduct k m fun _ => 2 * e)
      (topDegree k m) ≠ 0 :=
  bundlePow_mul_lineProduct_apply_ne_zero k _ _ m fun i _ => odd_choose_neg hd he i

/-- **The case `N = d - 1 + c 2^{t+1}`**, without the bundles `μ[i]`: for `k < 2^{t+1}` and every
integer `c` the top component of `w(ξ)^{k + c 2^{t+1}}` is not zero. Corollary 6.10 (3) of
Blagojević, Cohen, Crabb, Lück and Ziegler (arXiv:2004.12350), where `d = k + 1 = 2^t + e` with
`e < 2^t`. -/
theorem bundlePow_apply_ne_zero (hk : k < 2 ^ (t + 1)) (c : ℤ) (m : ℕ) :
    bundlePow k m (k + c * 2 ^ (t + 1)) (topDegree k m) ≠ 0 := by
  have h := bundlePow_mul_lineProduct_apply_ne_zero k (k + c * 2 ^ (t + 1)) (fun _ => 0) m
    fun i _ => odd_choose_add_mul_two_pow hk c i
  rwa [lineProduct, Finset.prod_eq_one fun j _ => pow_zero _, mul_one] at h

/-! ### Degrees and dual classes -/

/-- The components of `w(μ[1])^{r₁} ⋯ w(μ[m])^{r_m}` of degree greater than `∑ r_i 2^{m-i}`
vanish. -/
theorem lineProduct_apply_eq_zero (r : ℕ → ℕ) (m : ℕ) {i : ℕ}
    (hi : ∑ j ∈ Finset.Icc 1 m, r j * 2 ^ (m - j) < i) : lineProduct k m r i = 0 := by
  have h : ∀ s : Finset (Fin m), ∀ i, ∑ j ∈ s, r (m - j) * 2 ^ (j : ℕ) < i →
      (∏ j ∈ s, (hasRank_lineBundle k j.2).totalSW ^ r (m - j) : HRing _) i = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro i hi
      rw [Finset.prod_empty, ← cls_one]
      exact cls_apply_ne (by rw [Finset.sum_empty] at hi; omega) _
    | insert a s ha ih =>
      intro i hi
      rw [Finset.prod_insert ha]
      rw [Finset.sum_insert ha] at hi
      exact mul_apply_eq_zero (a := r (m - a) * 2 ^ (a : ℕ)) (b := ∑ j ∈ s, r (m - j) * 2 ^ (j : ℕ))
        (fun i hi => (hasRank_lineBundle k a.2).totalSW_pow_apply_eq_zero (r (m - a)) hi) ih hi
  refine h Finset.univ i ?_
  have h1 := sumRank_eq 0 r m
  rw [sumRank, zero_mul, zero_add, zero_add] at h1
  rwa [← h1]

theorem sum_const_mul_two_pow_nat (c m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, c * 2 ^ (m - j) = c * (2 ^ m - 1) := by
  have h := sum_const_mul_two_pow c m
  zify [Nat.one_le_two_pow (n := m)]
  exact h

theorem sum_ite_mul_two_pow_nat (c m : ℕ) :
    ∑ j ∈ Finset.Icc 1 (m + 1), (if j = 1 then 0 else c) * 2 ^ (m + 1 - j) = c * (2 ^ m - 1) := by
  refine Nat.cast_injective (R := ℤ) ?_
  rw [Nat.cast_sum, Nat.cast_mul c, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (sum_ite_mul_two_pow c m)
  rw [Nat.cast_mul, Nat.cast_pow]
  rfl

/-- **A dual class of `ξ` of large degree.** Let `ξ = bundle k m`, of rank `2^m`, let
`D = topDegree k m = k (2^m - 1)`, and let `k + 1 = 2^t + e` with `e < 2^t`. Then there is a number
`a` with `D - 2 (2^{m-1} - 1) e ≤ a ≤ D` and `w̄_a(ξ) ≠ 0`.

Corollary 6.12, first part, of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and
G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350, for
`d = k + 1`. -/
theorem exists_dualSW_bundle_ne_zero (hd : k + 1 = 2 ^ t + e) (he : e < 2 ^ t) (m : ℕ) :
    ∃ a, topDegree k m - 2 * (2 ^ (m - 1) - 1) * e ≤ a ∧ a ≤ topDegree k m ∧
      (hasRank_bundle k m).dualSW a ≠ 0 := by
  obtain ⟨a, h1, h2, h3⟩ := exists_apply_ne_zero_of_mul
    (bundlePow_neg_one_mul_apply_ne_zero hd he m) fun i => lineProduct_apply_eq_zero _ m
  refine ⟨a, ?_, h2, ?_⟩
  · refine le_trans (Nat.sub_le_sub_left ?_ _) h1
    cases m with
    | zero => exact Nat.zero_le _
    | succ m =>
      refine le_of_eq ?_
      have h := sum_ite_mul_two_pow_nat (2 * e) m
      rw [Nat.add_sub_cancel, h]
      ring
  · rwa [dualSW_bundle]

/-- **A dual class of `(d + 1) ξ` of large degree.** Let `ξ = bundle k m`, of rank `2^m`, let
`D = topDegree k m = k (2^m - 1)`, and let `d = k + 1 = 2^t + e` with `e < 2^t`. Then there is a
number `b` with `D - 2 (2^m - 1) e ≤ b ≤ D` and `w̄_b((d + 1) ξ) ≠ 0`.

Corollary 6.12, second part, of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and
G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350. -/
theorem exists_dualSW_copies_bundle_ne_zero (hd : k + 1 = 2 ^ t + e) (he : e < 2 ^ t) (m : ℕ) :
    ∃ b, topDegree k m - 2 * (2 ^ m - 1) * e ≤ b ∧ b ≤ topDegree k m ∧
      ((hasRank_bundle k m).copies (k + 2)).dualSW b ≠ 0 := by
  obtain ⟨b, h1, h2, h3⟩ := exists_apply_ne_zero_of_mul (bundlePow_neg_mul_apply_ne_zero hd he m)
    fun i => lineProduct_apply_eq_zero _ m
  refine ⟨b, ?_, h2, ?_⟩
  · refine le_trans (Nat.sub_le_sub_left ?_ _) h1
    rw [sum_const_mul_two_pow_nat]
    exact le_of_eq (by ring)
  · rwa [dualSW_copies_bundle]

end TopComb.WreathTower
