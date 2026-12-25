module

public import TopComb.StiefelWhitney.DualProducts
public import TopComb.WreathSquare.TowerReduction

/-!
# Dual Stiefel–Whitney classes of the bundles over the iterated spaces in given degrees

Let `d = k + 1 ≥ 2` and let `ξ = bundle k (m + 1)` be the bundle of rank `2^{m+1}` over
`Q = WreathTower k (m + 1)`, the restriction of the bundle `ξ_{ℝ^d, 2^{m+1}}` over the configuration
space. The reduction of the powers of `w(ξ)` to `𝔽₂[V_1, …, V_{m+1}]/(V_i^d)` shows that the
following dual classes are not zero.

* `dualSW_bundle_mul_two_pow_ne_zero`: `w̄_{n 2^m}(ξ) ≠ 0` for `0 ≤ n ≤ d - 1`; the monomial is
  `V_{m+1}^n`. For `n = d - 1` this is Lemma 5.7.
* `dualSW_bundle_of_even_ne_zero`: `w̄_{d 2^m - 1}(ξ) ≠ 0` for even `d`; the monomial is
  `V_1 ⋯ V_m V_{m+1}^{d-1}`. This is Lemma 5.11.
* `dualSW_bundle_topDegree_ne_zero`, `dualSW_copies_bundle_topDegree_ne_zero`: for `d = 2^t` the
  classes `w̄_D(ξ)` and `w̄_D((d + 1) ξ)` in the top degree `D = (d - 1)(2^m - 1)`, `ξ = bundle k
  m`, are not zero. These are Lemma 5.5 and the case of a power of two in Theorem 5.17 (3).
* `dualSW_copies_bundle_ne_zero`: for `d < 2^γ ≤ 2d` the class
  `w̄_{(2^γ - d - 1) 2^m}((d + 1) ξ)` is not zero; the monomial is `V_{m+1}^{2^γ - d - 1}`. See
  Theorem 5.17 (2), (5).
* `dualSW_copies_bundle_of_two_pow_mul_ne_zero`: if moreover `2^γ - d - 1 = 2^a z` with an odd
  number `z`, then `w̄_n((d + 1) ξ) ≠ 0` for `n = (2^γ - d - 1 + 2^a) 2^m - 2^a`; the monomial is
  `(V_1 ⋯ V_m)^{2^a} V_{m+1}^{2^γ - d - 1}`. See Theorem 5.17 (6). By
  `dualSW_copies_bundle_of_two_pow_mul_sub_ne_zero` the class of degree `n - 2^a` is not zero
  either.

The numbers refer to P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler,
*Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350, where `2^{m+1}` is
written `2^m`. The computations take place in the stable subalgebra, on which the reduction is
multiplicative.
-/

@[expose] public section

noncomputable section

open TopComb.Height TopComb.ProjectionBundle

namespace TopComb.WreathTower

/-! ### Exponent vectors `(u, …, u, n)` -/

/-- The exponent vector `(u, …, u, n)` of length `m + 1`. -/
def edgeExponent (u n m : ℕ) : Fin (m + 1) → ℕ := Fin.snoc (fun _ ↦ u) n

theorem tail_edgeExponent (u n m : ℕ) :
    Fin.tail (edgeExponent u n (m + 1)) = edgeExponent u n m := by
  funext i
  induction i using Fin.lastCases with
  | last =>
    rw [edgeExponent, edgeExponent, Fin.snoc_last, Fin.tail, Fin.succ_last, Fin.snoc_last]
  | cast i =>
    rw [edgeExponent, edgeExponent, Fin.snoc_castSucc, Fin.tail, Fin.succ_castSucc,
      Fin.snoc_castSucc]

theorem edgeExponent_zero (u n m : ℕ) : edgeExponent u n (m + 1) 0 = u := by
  rw [edgeExponent, ← Fin.castSucc_zero, Fin.snoc_castSucc]

/-- The monomial `(V_1 ⋯ V_m)^u V_{m+1}^n` has degree `u (2^m - 1) + n 2^m`. -/
theorem weight_edgeExponent (u n m : ℕ) :
    weight (edgeExponent u n m) = u * (2 ^ m - 1) + n * 2 ^ m := by
  induction m with
  | zero =>
    rw [weight, Fin.sum_univ_one]
    simp [edgeExponent, Fin.snoc]
  | succ m ih =>
    rw [weight_succ, tail_edgeExponent, ih, edgeExponent_zero]
    obtain ⟨q, hq⟩ : ∃ q, 2 ^ m = q + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.two_pow_pos m).ne'
    rw [pow_succ, hq, Nat.add_sub_cancel, show (q + 1) * 2 - 1 = 2 * q + 1 by omega]
    ring

theorem edgeExponent_le {u n k : ℕ} (hu : u ≤ k) (hn : n ≤ k) (m : ℕ) (i : Fin (m + 1)) :
    edgeExponent u n m i ≤ k := by
  induction i using Fin.lastCases with
  | last => rwa [edgeExponent, Fin.snoc_last]
  | cast i => rwa [edgeExponent, Fin.snoc_castSucc]

/-- The coefficient of `(V_1 ⋯ V_m)^u V_{m+1}^n` in the reduction of `w(ξ)^c` is odd if the numbers
`C(c, n)` and `C(c 2^{i+1} - u (2^i - 1) - n 2^i, u)`, `i < m`, are odd. -/
theorem odd_chooseProd_edgeExponent {c u n : ℕ} (hn : Odd (c.choose n)) (m : ℕ)
    (h : ∀ i < m, u * (2 ^ i - 1) + n * 2 ^ i ≤ c * 2 ^ (i + 1) ∧
      Odd ((c * 2 ^ (i + 1) - (u * (2 ^ i - 1) + n * 2 ^ i)).choose u)) :
    Odd (chooseProd c (m + 1) (edgeExponent u n m)) := by
  induction m with
  | zero =>
    have h1 : weight (Fin.tail (edgeExponent u n 0)) = 0 := Finset.sum_of_isEmpty _
    rw [chooseProd, h1, ite_eq_left (Nat.zero_le _), chooseProd, one_mul, pow_zero, mul_one,
      Nat.sub_zero]
    exact hn
  | succ m ih =>
    obtain ⟨h1, h2⟩ := h m (Nat.lt_succ_self m)
    rw [chooseProd, tail_edgeExponent, weight_edgeExponent, ite_eq_left h1, edgeExponent_zero]
    exact (ih fun i hi ↦ h i (by omega)).mul h2

/-! ### Binomial coefficients -/

/-- `C(n + 2^s q, n)` is odd for `n < 2^s`. -/
theorem odd_choose_add_two_pow_mul {n s : ℕ} (hn : n < 2 ^ s) (q : ℕ) :
    Odd ((n + 2 ^ s * q).choose n) := by
  have h := odd_intChoose_natCast_add_two_pow_mul (q : ℤ) hn
  rw [show (n : ℤ) + 2 ^ s * q = ((n + 2 ^ s * q : ℕ) : ℤ) by push_cast; rfl,
    Ring.choose_natCast] at h
  exact (Int.odd_natCast _).1 h

/-- `C(2^a M, 2^a)` is odd for odd `M`. -/
theorem odd_choose_two_pow_mul {M : ℕ} (hM : Odd M) (a : ℕ) :
    Odd ((2 ^ a * M).choose (2 ^ a)) := by
  obtain ⟨q, rfl⟩ := hM
  rw [show 2 ^ a * (2 * q + 1) = 2 ^ a + 2 ^ (a + 1) * q by ring]
  exact odd_choose_add_two_pow_mul (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self a)) q

/-- `C(2^s - 1, n)` is odd for `n < 2^s`. -/
theorem odd_choose_two_pow_sub_one {n s : ℕ} (hn : n < 2 ^ s) : Odd ((2 ^ s - 1).choose n) := by
  have h := (odd_intChoose_add_two_pow_iff (-1) hn).2 (odd_intChoose_neg_one n)
  rw [show (-1 : ℤ) + 2 ^ s = ((2 ^ s - 1 : ℕ) : ℤ) by
    rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring, Ring.choose_natCast] at h
  exact (Int.odd_natCast _).1 h

/-- The coefficient of `(V_1 ⋯ V_m)^{2^a} V_{m+1}^n`, `n = 2^a z` with odd `z`, in the reduction of
`w(ξ)^c` is odd if `2^a` divides `c` and `C(c, n)` is odd. -/
theorem odd_chooseProd_two_pow {c a z : ℕ} (hz : Odd z) (hc : 2 ^ a ∣ c)
    (hn : Odd (c.choose (2 ^ a * z))) (m : ℕ) :
    Odd (chooseProd c (m + 1) (edgeExponent (2 ^ a) (2 ^ a * z) m)) := by
  refine odd_chooseProd_edgeExponent hn m fun i _ ↦ ?_
  obtain ⟨y, rfl⟩ := hc
  have hzy : z ≤ y := by
    by_contra! hlt
    rw [Nat.choose_eq_zero_of_lt (Nat.mul_lt_mul_of_pos_left hlt (Nat.two_pow_pos a))] at hn
    exact absurd hn (by decide)
  have hz1 := hz.pos
  obtain ⟨q, hq⟩ : ∃ q, 2 ^ i = q + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.two_pow_pos i).ne'
  have h1 : q + z * (q + 1) ≤ 2 * (y * (q + 1)) := by nlinarith
  have h2 : 2 ^ a * (2 ^ i - 1) + 2 ^ a * z * 2 ^ i = 2 ^ a * (q + z * (q + 1)) := by
    rw [hq, Nat.add_sub_cancel]
    ring
  have h3 : 2 ^ a * y * 2 ^ (i + 1) = 2 ^ a * (2 * (y * (q + 1))) := by
    rw [pow_succ, hq]
    ring
  rw [h2, h3, ← Nat.mul_sub]
  refine ⟨Nat.mul_le_mul_left _ h1, odd_choose_two_pow_mul ?_ a⟩
  obtain ⟨w, rfl⟩ := hz
  refine Nat.Even.sub_odd h1 (even_two_mul _) ⟨w * (q + 1) + q, by ring⟩

/-! ### Dual classes -/

section Dual

variable {k : ℕ}

/-- `w(ξ)^{-n} = w(ξ)^{2^s - n}` for large `s`. -/
theorem bundlePow_neg_eq_pow {m n s : ℕ} (hs : topDegree k m < 2 ^ s) (hn : n ≤ 2 ^ s) :
    bundlePow k m (-(n : ℤ)) = (hasRank_bundle k m).totalSW ^ (2 ^ s - n) := by
  have h1 : bundleUnit k m ^ 2 ^ s = 1 :=
    (hasRank_bundle k m).totalSWUnit_pow_two_pow (subsingleton_cohomology k m) hs
  have h2 : bundleUnit k m ^ (-(n : ℤ)) = bundleUnit k m ^ (2 ^ s - n) := by
    rw [zpow_neg, zpow_natCast, inv_eq_iff_mul_eq_one, ← pow_add, Nat.add_sub_cancel' hn, h1]
  rw [← bundlePow_natCast, bundlePow, bundlePow, h2, zpow_natCast]

/-- **Nonzero dual classes of `n ξ`** from the coefficient of the monomial `V_1^{e_1} ⋯ V_m^{e_m}`
in the reduction of `w(ξ)^{2^s - n}`. -/
theorem dualSW_copies_bundle_weight_ne_zero (hk : 1 ≤ k) {m n s : ℕ} {e : Fin m → ℕ}
    (hs : topDegree k m < 2 ^ s) (hn : n ≤ 2 ^ s) (he : ∀ i, e i ≤ k)
    (hodd : Odd (chooseProd (2 ^ s - n) m e)) :
    ((hasRank_bundle k m).copies n).dualSW (weight e) ≠ 0 := by
  rw [dualSW_copies_bundle, bundlePow_neg_eq_pow hs hn]
  exact totalSW_pow_apply_ne_zero hk m he hodd

theorem dualSW_bundle_weight_ne_zero (hk : 1 ≤ k) {m s : ℕ} {e : Fin m → ℕ}
    (hs : topDegree k m < 2 ^ s) (he : ∀ i, e i ≤ k) (hodd : Odd (chooseProd (2 ^ s - 1) m e)) :
    (hasRank_bundle k m).dualSW (weight e) ≠ 0 := by
  rw [← HasRank.dualSW_copies_one]
  exact dualSW_copies_bundle_weight_ne_zero hk hs Nat.one_le_two_pow he hodd

/-- **The classes `w̄_{n 2^m}(ξ)`.** Let `ξ = bundle k (m + 1)`, of rank `2^{m+1}`, and `n ≤ k`.
Then `w̄_{n 2^m}(ξ) ≠ 0`; the reduction contains the monomial `V_{m+1}^n`.

For `n = k = d - 1` this is Lemma 5.7 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and
G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350, for
the restriction of the bundle to `WreathTower k (m + 1)`, for all `d ≥ 1`. -/
theorem dualSW_bundle_mul_two_pow_ne_zero (m : ℕ) {n : ℕ} (hn : n ≤ k) :
    (hasRank_bundle k (m + 1)).dualSW (n * 2 ^ m) ≠ 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Nat.le_zero.1 hn, zero_mul, HasRank.dualSW_zero]
    exact one_ne_zero
  obtain ⟨s, hs⟩ : ∃ s, topDegree k (m + 1) + k < 2 ^ s := ⟨_, Nat.lt_two_pow_self⟩
  have h := dualSW_bundle_weight_ne_zero hk (m := m + 1) (s := s) (e := edgeExponent 0 n m)
    (by omega) (edgeExponent_le (Nat.zero_le k) hn m)
    (odd_chooseProd_edgeExponent (odd_choose_two_pow_sub_one (by omega)) m fun i _ ↦ ⟨?_, by
      rw [Nat.choose_zero_right]
      exact odd_one⟩)
  · rwa [weight_edgeExponent, zero_mul, zero_add] at h
  · rw [zero_mul, zero_add]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right two_pos (Nat.le_succ i))

/-- **The class `w̄_{d 2^m - 1}(ξ)` for even `d`.** Let `ξ = bundle k (m + 1)`, of rank `2^{m+1}`,
and let `d = k + 1` be even. Then `w̄_{d 2^m - 1}(ξ) ≠ 0`; the reduction contains the monomial
`V_1 ⋯ V_m V_{m+1}^{d-1}`.

This is Lemma 5.11 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler,
*Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350, for the restriction
of the bundle to `WreathTower k (m + 1)`, for all even `d ≥ 2`. -/
theorem dualSW_bundle_of_even_ne_zero (hd : Even (k + 1)) (m : ℕ) :
    (hasRank_bundle k (m + 1)).dualSW ((k + 1) * 2 ^ m - 1) ≠ 0 := by
  have hk : Odd k := by
    rcases Nat.even_or_odd k with h | h
    · exact absurd hd (Nat.not_even_iff_odd.2 h.add_one)
    · exact h
  obtain ⟨s, hs⟩ : ∃ s, topDegree k (m + 1) + k < 2 ^ s := ⟨_, Nat.lt_two_pow_self⟩
  have h1 := odd_chooseProd_two_pow (c := 2 ^ s - 1) (a := 0) hk (one_dvd _)
    (by rw [pow_zero, one_mul]; exact odd_choose_two_pow_sub_one (by omega)) m
  rw [pow_zero, one_mul] at h1
  have hk' : 1 ≤ k := hk.pos
  have h := dualSW_bundle_weight_ne_zero hk' (by omega) (edgeExponent_le hk' le_rfl m) h1
  rw [weight_edgeExponent, one_mul] at h
  have h2 : (k + 1) * 2 ^ m - 1 = 2 ^ m - 1 + k * 2 ^ m := by
    have := Nat.two_pow_pos m
    rw [add_mul, one_mul]
    omega
  rwa [h2]

/-- **The top degree for `d = 2^t`.** Let `ξ = bundle k m`, of rank `2^m`, and `d = k + 1 = 2^t`.
Then `w̄_{(d-1)(2^m-1)}(ξ) ≠ 0`.

This is Lemma 5.5 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler,
*Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350, for the restriction
of the bundle to `WreathTower k m`. It is a case of Corollary 6.10 (3) there. -/
theorem dualSW_bundle_topDegree_ne_zero {t : ℕ} (hd : k + 1 = 2 ^ t) (m : ℕ) :
    (hasRank_bundle k m).dualSW (k * (2 ^ m - 1)) ≠ 0 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [show k = 0 by omega, zero_mul, HasRank.dualSW_zero]
    exact one_ne_zero
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  have h := bundlePow_apply_ne_zero (k := k) (t := t) (by omega) (-1) m
  have hd' : (k : ℤ) + 1 = 2 ^ (t + 1) := by exact_mod_cast hd
  rw [show (k : ℤ) + -1 * 2 ^ (t + 1) = -1 by rw [← hd']; ring, ← dualSW_bundle] at h
  exact h

/-- **The top degree for `(d + 1) ξ` and `d = 2^t`.** Let `ξ = bundle k m`, of rank `2^m`, and
`d = k + 1 = 2^t`. Then `w̄_{(d-1)(2^m-1)}((d + 1) ξ) ≠ 0`.

This is Theorem 5.17 (3) of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M.
Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350, for the
restriction of the bundle to `WreathTower k m`. -/
theorem dualSW_copies_bundle_topDegree_ne_zero {t : ℕ} (hd : k + 1 = 2 ^ t) (m : ℕ) :
    ((hasRank_bundle k m).copies (k + 2)).dualSW (k * (2 ^ m - 1)) ≠ 0 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [show k = 0 by omega, zero_mul, HasRank.dualSW_zero]
    exact one_ne_zero
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  have h := bundlePow_apply_ne_zero (k := k) (t := t) (by omega) (-2) m
  have hd' : (k : ℤ) + 1 = 2 ^ (t + 1) := by exact_mod_cast hd
  rw [show (k : ℤ) + -2 * 2 ^ (t + 1) = -((k + 2 : ℕ) : ℤ) by rw [← hd']; push_cast; ring,
    ← dualSW_copies_bundle] at h
  exact h

/-- For `d = k + 1 < 2^γ ≤ 2^s` the number `2^s - (d + 1)` is `2^γ - (d + 1) + 2^γ q`. -/
theorem exists_two_pow_sub_eq {γ s : ℕ} (hd : k + 1 < 2 ^ γ) (hs : γ ≤ s) :
    ∃ q, 2 ^ s - (k + 2) = 2 ^ γ - (k + 2) + 2 ^ γ * q := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨q, hq⟩ : ∃ q, 2 ^ r = q + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.two_pow_pos r).ne'
  refine ⟨q, ?_⟩
  rw [pow_add, hq, mul_add, mul_one]
  omega

/-- **The class `w̄_{(2^γ - d - 1) 2^m}((d + 1) ξ)`.** Let `ξ = bundle k (m + 1)`, of rank
`2^{m+1}`, `d = k + 1`, and let `γ` be the number with `2^{γ-1} ≤ d < 2^γ`. Then the dual class of
`(d + 1) ξ` in the degree `(2^γ - d - 1) 2^m` is not zero; the reduction contains the monomial
`V_{m+1}^{2^γ - d - 1}`.

This is Theorem 5.17 (5) of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M.
Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350, for the
restriction of the bundle to `WreathTower k (m + 1)`, and part (2) for `m = 0`. -/
theorem dualSW_copies_bundle_ne_zero {γ : ℕ} (hd : k + 1 < 2 ^ γ) (hd' : 2 ^ γ ≤ 2 * (k + 1))
    (m : ℕ) :
    ((hasRank_bundle k (m + 1)).copies (k + 2)).dualSW ((2 ^ γ - (k + 2)) * 2 ^ m) ≠ 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [show 2 ^ γ - (0 + 2) = 0 by omega, zero_mul, HasRank.dualSW_zero]
    exact one_ne_zero
  obtain ⟨s, hs⟩ : ∃ s, topDegree k (m + 1) + 2 * k + γ + 2 < 2 ^ s := ⟨_, Nat.lt_two_pow_self⟩
  have hγs : γ ≤ s := by
    by_contra! hlt
    have h1 := Nat.pow_le_pow_right two_pos hlt.le
    omega
  obtain ⟨q, hq⟩ := exists_two_pow_sub_eq hd hγs
  have h := dualSW_copies_bundle_weight_ne_zero hk (m := m + 1) (n := k + 2) (s := s)
    (e := edgeExponent 0 (2 ^ γ - (k + 2)) m) (by omega) (by omega)
    (edgeExponent_le (Nat.zero_le k) (by omega) m)
    (odd_chooseProd_edgeExponent (hq ▸ odd_choose_add_two_pow_mul (by omega) q) m
      fun i _ ↦ ⟨?_, by
        rw [Nat.choose_zero_right]
        exact odd_one⟩)
  · rwa [weight_edgeExponent, zero_mul, zero_add] at h
  · rw [zero_mul, zero_add]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right two_pos (Nat.le_succ i))

/-- Numbers for the computation of the dual classes of `(d + 1) ξ`, `d = k + 1`, if
`2^γ - d - 1 = 2^a z` with an odd number `z`: `2^s - (d + 1) = 2^a z + 2^γ q`. -/
theorem exists_two_pow_sub_eq_two_pow_mul {γ a z : ℕ} (hd : k + 1 < 2 ^ γ)
    (hd' : 2 ^ γ ≤ 2 * (k + 1)) (hz : Odd z) (haz : 2 ^ γ - (k + 2) = 2 ^ a * z) (D : ℕ) :
    ∃ s q, D < 2 ^ s ∧ k + 2 ≤ 2 ^ s ∧ 2 ^ s - (k + 2) = 2 ^ a * z + 2 ^ γ * q ∧ a ≤ γ ∧
      2 ^ a ≤ 2 ^ a * z ∧ 2 ^ a * z ≤ k ∧ 1 ≤ k ∧ 2 ^ a * z < 2 ^ γ := by
  have ha : 2 ^ a ≤ 2 ^ a * z := Nat.le_mul_of_pos_right _ hz.pos
  have ha' := Nat.two_pow_pos a
  have hzk : 2 ^ a * z ≤ k := by omega
  obtain ⟨s, hs⟩ : ∃ s, D + 2 * k + γ + 2 < 2 ^ s := ⟨_, Nat.lt_two_pow_self⟩
  have hγs : γ ≤ s := by
    by_contra! hlt
    have h1 := Nat.pow_le_pow_right two_pos hlt.le
    omega
  have haγ : a ≤ γ := by
    by_contra! hlt
    have h1 := Nat.pow_le_pow_right two_pos hlt.le
    omega
  obtain ⟨q, hq⟩ := exists_two_pow_sub_eq hd hγs
  rw [haz] at hq
  exact ⟨s, q, by omega, by omega, hq, haγ, ha, hzk, ha'.trans_le (ha.trans hzk), by omega⟩

/-- **The class of degree `(2^γ - d - 1 + 2^a) 2^m - 2^a` of `(d + 1) ξ`.** Let
`ξ = bundle k (m + 1)`, of rank `2^{m+1}`, `d = k + 1`, let `γ` be the number with
`2^{γ-1} ≤ d < 2^γ`, and let `2^γ - d - 1 = 2^a z` with an odd number `z`. Then the dual class of
`(d + 1) ξ` in the degree `(2^γ - d - 1 + 2^a) 2^m - 2^a` is not zero; the reduction contains the
monomial `(V_1 ⋯ V_m)^{2^a} V_{m+1}^{2^γ - d - 1}`.

This is Theorem 5.17 (6) of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M.
Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350, for the
restriction of the bundle to `WreathTower k (m + 1)`. -/
theorem dualSW_copies_bundle_of_two_pow_mul_ne_zero {γ a z : ℕ} (hd : k + 1 < 2 ^ γ)
    (hd' : 2 ^ γ ≤ 2 * (k + 1)) (hz : Odd z) (haz : 2 ^ γ - (k + 2) = 2 ^ a * z) (m : ℕ) :
    ((hasRank_bundle k (m + 1)).copies (k + 2)).dualSW
      ((2 ^ γ - (k + 2) + 2 ^ a) * 2 ^ m - 2 ^ a) ≠ 0 := by
  obtain ⟨s, q, hs, hks, hq, haγ, ha, hzk, hk, hγ⟩ :=
    exists_two_pow_sub_eq_two_pow_mul hd hd' hz haz (topDegree k (m + 1))
  have h := dualSW_copies_bundle_weight_ne_zero hk (m := m + 1) (n := k + 2) (s := s)
    (e := edgeExponent (2 ^ a) (2 ^ a * z) m) hs hks (edgeExponent_le (ha.trans hzk) hzk m)
    (odd_chooseProd_two_pow hz (hq ▸ Dvd.dvd.add (dvd_mul_right _ _)
        ((pow_dvd_pow 2 haγ).mul_right q)) (hq ▸ odd_choose_add_two_pow_mul hγ q) m)
  rw [weight_edgeExponent] at h
  have h2 : (2 ^ γ - (k + 2) + 2 ^ a) * 2 ^ m - 2 ^ a =
      2 ^ a * (2 ^ m - 1) + 2 ^ a * z * 2 ^ m := by
    obtain ⟨r, hr⟩ : ∃ r, 2 ^ m = r + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.two_pow_pos m).ne'
    rw [haz, hr, Nat.add_sub_cancel]
    refine Nat.sub_eq_of_eq_add ?_
    ring
  rwa [h2]

/-- In the situation of `dualSW_copies_bundle_of_two_pow_mul_ne_zero` the dual class of `(d + 1) ξ`
in the degree `(2^γ - d - 1 + 2^a) 2^m - 2 · 2^a` is not zero either; the reduction contains the
monomial `(V_2 ⋯ V_m)^{2^a} V_{m+1}^{2^γ - d - 1}` for `m ≥ 1` and `V_1^{2^γ - d - 1 - 2^a}` for `m
= 0`. -/
theorem dualSW_copies_bundle_of_two_pow_mul_sub_ne_zero {γ a z : ℕ} (hd : k + 1 < 2 ^ γ)
    (hd' : 2 ^ γ ≤ 2 * (k + 1)) (hz : Odd z) (haz : 2 ^ γ - (k + 2) = 2 ^ a * z) (m : ℕ) :
    ((hasRank_bundle k (m + 1)).copies (k + 2)).dualSW
      ((2 ^ γ - (k + 2) + 2 ^ a) * 2 ^ m - 2 ^ a - 2 ^ a) ≠ 0 := by
  obtain ⟨s, q, hs, hks, hq, haγ, ha, hzk, hk, hγ⟩ :=
    exists_two_pow_sub_eq_two_pow_mul hd hd' hz haz (topDegree k (m + 1))
  have hodd : Odd ((2 ^ s - (k + 2)).choose (2 ^ a * z)) :=
    hq ▸ odd_choose_add_two_pow_mul hγ q
  cases m with
  | zero =>
    have h1 : Odd ((2 ^ s - (k + 2)).choose (2 ^ a * z - 2 ^ a)) := by
      have h2 : Odd (Ring.choose ((2 ^ a * z : ℕ) : ℤ) (2 ^ a * z - 2 ^ a)) := by
        rw [Ring.choose_natCast, Nat.choose_symm ha]
        exact (Int.odd_natCast _).2 (odd_choose_two_pow_mul hz a)
      have h3 := (odd_intChoose_add_two_pow_mul_iff ((2 ^ a * z : ℕ) : ℤ) (q : ℤ)
        (s := γ) (k := 2 ^ a * z - 2 ^ a) ((Nat.sub_le _ _).trans_lt hγ)).2 h2
      rw [show ((2 ^ a * z : ℕ) : ℤ) + 2 ^ γ * q = ((2 ^ a * z + 2 ^ γ * q : ℕ) : ℤ) by
        push_cast; rfl, Ring.choose_natCast, ← hq] at h3
      exact (Int.odd_natCast _).1 h3
    have h := dualSW_copies_bundle_weight_ne_zero hk (m := 1) (n := k + 2) (s := s)
      (e := edgeExponent 0 (2 ^ a * z - 2 ^ a) 0) hs hks
      (edgeExponent_le (Nat.zero_le k) ((Nat.sub_le _ _).trans hzk) 0)
      (odd_chooseProd_edgeExponent h1 0 fun i hi ↦ absurd hi (Nat.not_lt_zero i))
    rwa [weight_edgeExponent, zero_mul, zero_add, pow_zero, mul_one,
      show 2 ^ a * z - 2 ^ a = (2 ^ γ - (k + 2) + 2 ^ a) * 2 ^ 0 - 2 ^ a - 2 ^ a by
        rw [haz, pow_zero, mul_one]; omega] at h
  | succ m =>
    have hdvd : 2 ^ a ∣ 2 ^ s - (k + 2) := hq ▸ Dvd.dvd.add (dvd_mul_right _ _)
      ((pow_dvd_pow 2 haγ).mul_right q)
    have h1 := odd_chooseProd_two_pow hz hdvd hodd m
    have h1' := odd_chooseProd_two_pow hz hdvd hodd (m + 1)
    let e : Fin (m + 2) → ℕ := Fin.cons 0 (edgeExponent (2 ^ a) (2 ^ a * z) m)
    have he : Fin.tail e = edgeExponent (2 ^ a) (2 ^ a * z) m := Fin.tail_cons _ _
    have h2 : Odd (chooseProd (2 ^ s - (k + 2)) (m + 2) e) := by
      rw [chooseProd, tail_edgeExponent] at h1'
      rw [chooseProd, he]
      split_ifs at h1' ⊢ with h3
      · change Odd (_ * Nat.choose _ 0)
        rwa [Nat.choose_zero_right, mul_one]
      · exact h1'
    have h := dualSW_copies_bundle_weight_ne_zero hk (m := m + 2) (n := k + 2) (s := s) (e := e)
      hs hks (Fin.cases (Nat.zero_le k) fun i ↦ edgeExponent_le (ha.trans hzk) hzk m i) h2
    have h4 : weight e = (2 ^ γ - (k + 2) + 2 ^ a) * 2 ^ (m + 1) - 2 ^ a - 2 ^ a := by
      rw [weight_succ, he, weight_edgeExponent]
      change 0 + _ = _
      obtain ⟨r, hr⟩ : ∃ r, 2 ^ m = r + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.two_pow_pos m).ne'
      rw [haz, pow_succ, hr, Nat.add_sub_cancel, Nat.sub_sub]
      refine (Nat.sub_eq_of_eq_add ?_).symm
      ring
    rwa [h4] at h

end Dual

end TopComb.WreathTower
