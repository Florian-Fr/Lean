module

public import ConfigurationSpacesModTwo.Basic
public import TopComb.RegularMaps.LowerBounds
public import TopComb.WreathSquare.TowerDualProducts

/-!
# The Key Lemma and further bounds (Section 6)

Let `d ≥ 1`. The space `Pe(ℝ^d,2^m)/𝒮_{2^m}` is `WreathTower (d - 1) m`. It carries the bundle
`λ_{d,m}` of rank `2^m - 1` and the bundles `μ_{d,m}[i]` of rank `2^{m-i}`, `1 ≤ i ≤ m`, with
`λ_{d,m} = μ_{d,m}[1] ⊕ ⋯ ⊕ μ_{d,m}[m]`. The library has the bundle `WreathTower.bundle (d - 1) m`
of rank `2^m`, the pullback of `ξ_{ℝ^d,2^m}`, which is `λ_{d,m}` plus a trivial line bundle, and
`WreathTower.lineBundle (d - 1) m (m - i) = μ_{d,m}[i]`. Hence

* `lambdaClass d m N` is the total Stiefel–Whitney class of the virtual bundle `λ_{d,m}^{⊕N}` for an
  integer `N`;
* `psiClass d m r` is the total Stiefel–Whitney class of the bundle
  `ψ_{d,m}[r₁,…,r_m] = μ_{d,m}[1]^{⊕r₁} ⊕ ⋯ ⊕ μ_{d,m}[m]^{⊕r_m}`.

The component of degree `n` of a class `x` is `x n`.

* Lemma 6.6, the Key Lemma, with a condition for every `i ≤ m`; `keyLemma_condition` shows that the
  condition for `i = m` alone does not suffice. Lemma 6.9 and Corollary 6.10: three cases;
* Corollaries 6.12, 6.14, 6.15 and Remark 6.13: dual Stiefel–Whitney classes of large degree;

Theorem 6.16 and the complex case are in `ConfigurationSpacesModTwo.Section6Bounds`.
-/

@[expose] public section

noncomputable section

open TopComb TopComb.Height TopComb.ProjectionBundle TopComb.WreathTower TopComb.WreathSquare
open TopComb.Configuration TopComb.RegularMaps

namespace ConfigurationSpacesModTwo

variable {d t e m : ℕ}

/-- The total Stiefel–Whitney class of the virtual bundle `λ_{d,m}^{⊕N}` over `Pe(ℝ^d,2^m)/𝒮_{2^m}`,
for an integer `N`. -/
abbrev lambdaClass (d m : ℕ) (N : ℤ) : HRing (WreathTower (d - 1) m) := bundlePow (d - 1) m N

/-- The total Stiefel–Whitney class of
`ψ_{d,m}[r₁,…,r_m] = μ_{d,m}[1]^{⊕r₁} ⊕ ⋯ ⊕ μ_{d,m}[m]^{⊕r_m}`. -/
abbrev psiClass (d m : ℕ) (r : ℕ → ℕ) : HRing (WreathTower (d - 1) m) := lineProduct (d - 1) m r

/-- The number `(r₁ 2^{i-2} + ⋯ + r_{i-1} 2^0) + r_i - (d - 1 + ℓ) (2^{i-1} - 1) - ℓ` in the
binomial coefficient (95). -/
def keyNumber (d : ℕ) (ℓ : ℤ) (r : ℕ → ℕ) (i : ℕ) : ℤ :=
  ∑ j ∈ Finset.Icc 1 (i - 1), (r j : ℤ) * 2 ^ (i - 1 - j) + r i -
    (d - 1 + ℓ) * (2 ^ (i - 1) - 1) - ℓ

theorem keyNumber_succ (hd : 1 ≤ d) (ℓ : ℤ) (r : ℕ → ℕ) (i : ℕ) :
    keyNumber d ℓ r (i + 1) = -ℓ * 2 ^ i + ∑ j ∈ Finset.Icc 1 i, (r j : ℤ) * 2 ^ (i - j) +
      r (i + 1) - topDegree (d - 1) i := by
  rw [keyNumber, cast_topDegree, Nat.cast_pred hd, Nat.add_sub_cancel]
  ring

/-! ### The Key Lemma -/

/-- **Lemma 6.4 (1).** If `d` is a power of two, then `w̄_{(d-1)(2^m-1)}(λ_{d,m}) ≠ 0`. -/
theorem lemma_6_4_1 {a : ℕ} (hd : d = 2 ^ a) (m : ℕ) :
    lambdaClass d m (-1) ((d - 1) * (2 ^ m - 1)) ≠ 0 := by
  have h1 : 1 ≤ d := hd ▸ Nat.one_le_two_pow
  rw [lambdaClass, ← dualSW_bundle]
  exact dualSW_bundle_topDegree_ne_zero (t := a) (by omega) m

/-- **Lemma 6.4 (2).** `w̄_{(d-1)2^{m-1}}(λ_{d,m}) ≠ 0` for `m ≥ 1`. -/
theorem lemma_6_4_2 (hm : 1 ≤ m) : lambdaClass d m (-1) ((d - 1) * 2 ^ (m - 1)) ≠ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [lambdaClass, ← dualSW_bundle, Nat.add_sub_cancel]
  exact dualSW_bundle_mul_two_pow_ne_zero m le_rfl

/-- **Lemma 6.5.** For `m ≥ 1` the total Stiefel–Whitney class of `μ_{d,m}[m]` is `1 + f`, where `f`
is the class of the last double cover, and `f^d = 0`. The number `m` of the text is `m + 1` here. -/
theorem lemma_6_5 (hd : 1 ≤ d) (m : ℕ) :
    (hasRank_lineBundle (d - 1) m.succ_pos).totalSW = 1 + cls 1 (lastClass (d - 1) m) ∧
      (cls 1 (lastClass (d - 1) m) : HRing (WreathTower (d - 1) (m + 1))) ^ d = 0 :=
  ⟨totalSW_lineBundle_zero (d - 1) m m.succ_pos,
    firstClass_pow_eq_zero (X := WreathTower (d - 1) m) (by omega)⟩

/-- **Lemma 6.6, the Key Lemma.** Let `d ≥ 1`, let `ℓ` be an integer and `r₁, …, r_m ≥ 0`. If the
binomial coefficient `C((r₁ 2^{i-2} + ⋯ + r_{i-1} 2^0) + r_i - (d - 1 + ℓ) (2^{i-1} - 1) - ℓ, d -
1)` is odd for all `i = 1, …, m`, then `w_{(d-1)(2^m-1)}(λ_{d,m}^{-ℓ} ⊕ ψ_{d,m}[r₁,…,r_m]) ≠ 0`.

The text has this condition for `i = m`. The induction on `m` in its proof uses the conditions for
the numbers `r₁, …, r_i` with `i < m` as well; compare `keyLemma_condition`. -/
theorem lemma_6_6 (hd : 1 ≤ d) (m : ℕ) (ℓ : ℤ) (r : ℕ → ℕ)
    (h : ∀ i, 1 ≤ i → i ≤ m → Odd (Ring.choose (keyNumber d ℓ r i) (d - 1))) :
    (lambdaClass d m (-ℓ) * psiClass d m r) ((d - 1) * (2 ^ m - 1)) ≠ 0 :=
  bundlePow_mul_lineProduct_apply_ne_zero (d - 1) (-ℓ) r m fun i hi ↦ by
    rw [← keyNumber_succ hd]
    exact h (i + 1) (by omega) hi

/-- **The condition of the Key Lemma.** For `d = 2`, `m = 2`, `ℓ = 0` and `(r₁, r₂) = (0, 2)` the
binomial coefficient (95) is `C(1, 1) = 1`, and `w_3(ψ_{2,2}[0,2]) = 0`. The coefficient for `i = 1`
is `C(0, 1) = 0`. -/
theorem keyLemma_condition :
    Ring.choose (keyNumber 2 0 (fun j ↦ if j = 2 then 2 else 0) 2) 1 = 1 ∧
      (lambdaClass 2 2 0 * psiClass 2 2 fun j ↦ if j = 2 then 2 else 0) 3 = 0 := by
  constructor
  · rw [Ring.choose_one_right, keyNumber]
    decide
  · rw [lambdaClass, bundlePow, zpow_zero, Units.val_one, one_mul]
    exact lineProduct_apply_eq_zero _ 2 (by decide)

section Parameters

variable (hd : d = 2 ^ t + e) (he : e < 2 ^ t)
include hd he

/-- **Lemma 6.9 (1).** Let `d = 2^t + e` with `0 ≤ e < 2^t`. The binomial coefficient (95) is odd
for `ℓ = 1`, `r₁ = 0` and `r₂ = ⋯ = r_m = 2e`. -/
theorem lemma_6_9_1 (hm : 1 ≤ m) :
    Odd (Ring.choose (keyNumber d 1 (fun j ↦ if j = 1 then 0 else 2 * e) m) (d - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [keyNumber_succ (by omega)]
  exact odd_choose_neg_one (k := d - 1) (by omega) he m

/-- **Lemma 6.9 (2).** Let `d = 2^t + e` with `0 ≤ e < 2^t`. The binomial coefficient (95) is odd
for `ℓ = d + 1` and `r₁ = ⋯ = r_m = 2e`. -/
theorem lemma_6_9_2 (hm : 1 ≤ m) :
    Odd (Ring.choose (keyNumber d (d + 1) (fun _ ↦ 2 * e) m) (d - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [keyNumber_succ (by omega)]
  have h := odd_choose_neg (k := d - 1) (t := t) (e := e) (by omega) he m
  rwa [show ((d - 1 + 2 : ℕ) : ℤ) = d + 1 by omega] at h

/-- **Lemma 6.9 (3).** Let `d = 2^t + e` with `0 ≤ e < 2^t`. The binomial coefficient (95) is odd
for `ℓ = -(d - 1 + k 2^{t+1})`, with any integer `k`, and `r₁ = ⋯ = r_m = 0`. -/
theorem lemma_6_9_3 (k : ℤ) (hm : 1 ≤ m) :
    Odd (Ring.choose (keyNumber d (-(d - 1 + k * 2 ^ (t + 1))) (fun _ ↦ 0) m) (d - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [keyNumber_succ (by omega), neg_neg]
  have h := odd_choose_add_mul_two_pow (k := d - 1) (t := t) (by rw [pow_succ]; omega) k m
  rwa [show ((d - 1 : ℕ) : ℤ) = d - 1 by omega] at h

/-- **Corollary 6.10 (1).** Let `d = 2^t + e` with `0 ≤ e < 2^t`. Then
`w_{(d-1)(2^m-1)}(λ_{d,m}^{-1} ⊕ (μ_{d,m}[2] ⊕ ⋯ ⊕ μ_{d,m}[m])^{⊕2e}) ≠ 0`. -/
theorem corollary_6_10_1 (m : ℕ) :
    (lambdaClass d m (-1) * psiClass d m fun j ↦ if j = 1 then 0 else 2 * e)
      ((d - 1) * (2 ^ m - 1)) ≠ 0 :=
  lemma_6_6 (by omega) m 1 _ fun _ hi _ ↦ lemma_6_9_1 hd he hi

/-- **Corollary 6.10 (2).** Let `d = 2^t + e` with `0 ≤ e < 2^t`. Then
`w_{(d-1)(2^m-1)}(λ_{d,m}^{-(d+1)} ⊕ (μ_{d,m}[1] ⊕ ⋯ ⊕ μ_{d,m}[m])^{⊕2e}) ≠ 0`. -/
theorem corollary_6_10_2 (m : ℕ) :
    (lambdaClass d m (-(d + 1)) * psiClass d m fun _ ↦ 2 * e) ((d - 1) * (2 ^ m - 1)) ≠ 0 :=
  lemma_6_6 (by omega) m (d + 1) _ fun _ hi _ ↦ lemma_6_9_2 hd he hi

/-- **Corollary 6.10 (3).** Let `d = 2^t + e` with `0 ≤ e < 2^t`, and let `k` be an integer. Then
`w_{(d-1)(2^m-1)}(λ_{d,m}^{d-1+k2^{t+1}}) ≠ 0`. -/
theorem corollary_6_10_3 (k : ℤ) (m : ℕ) :
    lambdaClass d m (d - 1 + k * 2 ^ (t + 1)) ((d - 1) * (2 ^ m - 1)) ≠ 0 := by
  have h := bundlePow_apply_ne_zero (k := d - 1) (t := t) (by rw [pow_succ]; omega) k m
  rwa [show ((d - 1 : ℕ) : ℤ) = d - 1 by omega] at h

/-! ### Dual classes of large degree -/

/-- **Corollary 6.12**, first part. Let `d = 2^t + e` with `0 ≤ e < 2^t`. There is an integer `a`
with `(d - 1) (2^m - 1) - 2 (2^{m-1} - 1) e ≤ a ≤ (d - 1) (2^m - 1)` and `w_a(λ_{d,m}^{-1}) ≠ 0`. -/
theorem corollary_6_12_a (m : ℕ) :
    ∃ a, (d - 1) * (2 ^ m - 1) - 2 * (2 ^ (m - 1) - 1) * e ≤ a ∧ a ≤ (d - 1) * (2 ^ m - 1) ∧
      lambdaClass d m (-1) a ≠ 0 := by
  obtain ⟨a, h1, h2, h3⟩ := exists_dualSW_bundle_ne_zero (k := d - 1) (by omega) he m
  exact ⟨a, h1, h2, by rwa [dualSW_bundle] at h3⟩

/-- **Corollary 6.12**, second part. Let `d = 2^t + e` with `0 ≤ e < 2^t`. There is an integer `b`
with `(d - 1) (2^m - 1) - 2 (2^m - 1) e ≤ b ≤ (d - 1) (2^m - 1)` and `w_b(λ_{d,m}^{-(d+1)}) ≠ 0`. -/
theorem corollary_6_12_b (m : ℕ) :
    ∃ b, (d - 1) * (2 ^ m - 1) - 2 * (2 ^ m - 1) * e ≤ b ∧ b ≤ (d - 1) * (2 ^ m - 1) ∧
      lambdaClass d m (-(d + 1)) b ≠ 0 := by
  obtain ⟨b, h1, h2, h3⟩ := exists_dualSW_copies_bundle_ne_zero (k := d - 1) (by omega) he m
  refine ⟨b, h1, h2, ?_⟩
  rwa [dualSW_copies_bundle, show ((d - 1 + 2 : ℕ) : ℤ) = d + 1 by omega] at h3

end Parameters

/-- The sum of the numbers `c (2^b - 1)` over the binary expansion `n = ∑ 2^b`. -/
theorem sum_mul_two_pow_sub_one (c n : ℕ) :
    (n.bitIndices.map fun b ↦ c * (2 ^ b - 1)).sum = c * (n - α n) := by
  have h := sum_map_two_pow_sub_one n.bitIndices
  rw [Nat.sum_map_two_pow_bitIndices, ← sum_digits_two] at h
  rw [List.sum_map_mul_left, α, Nat.sub_eq_of_eq_add h.symm]

/-- The degrees `A` and `B` of Corollary 6.14, for the pullbacks of the bundles to a product of the
spaces `Pe(ℝ^d,2^b)/𝒮_{2^b}`. -/
theorem exists_dualSW_digitBundle_ne_zero {c : ℕ} (hd : c + 1 = 2 ^ t + e) (he : e < 2 ^ t)
    (k : ℕ) :
    (∃ A, (c - e) * (k - α k) + e * (α k - ε k) ≤ A ∧ A ≤ c * (k - α k) ∧
      (hasRank_digitBundle c k).dualSW A ≠ 0) ∧
    ∃ B, (c - 2 * e) * (k - α k) ≤ B ∧ B ≤ c * (k - α k) ∧
      ((hasRank_digitBundle c k).copies (c + 2)).dualSW B ≠ 0 := by
  choose a h1 h2 h3 using exists_dualSW_bundle_ne_zero hd he
  choose b h4 h5 h6 using exists_dualSW_copies_bundle_ne_zero hd he
  constructor
  · refine ⟨(k.bitIndices.map a).sum, (le_sum_regular (by omega) k).trans
      (List.sum_le_sum fun m _ ↦ h1 m), ?_, ?_⟩
    · rw [← sum_mul_two_pow_sub_one]
      exact List.sum_le_sum fun m _ ↦ h2 m
    · have h := dualSW_copies_digitBundle_sum_ne_zero (c := 1) (b := a)
        (fun m ↦ by rw [HasRank.dualSW_copies_one]; exact h3 m) k
      rwa [HasRank.dualSW_copies_one] at h
  · refine ⟨(k.bitIndices.map b).sum, (le_sum_skew c e k).trans
      (List.sum_le_sum fun m _ ↦ h4 m), ?_, dualSW_copies_digitBundle_sum_ne_zero h6 k⟩
    rw [← sum_mul_two_pow_sub_one]
    exact List.sum_le_sum fun m _ ↦ h5 m

/-- **Remark 6.13.** Let `d = 2^t + e` with `0 ≤ e < 2^t`. There are integers `a` and `b` in the
ranges of Corollary 6.12 with `w̄_a(ξ_{ℝ^d,2^m}) ≠ 0` and `w̄_b(ξ_{ℝ^d,2^m}^{⊕(d+1)}) ≠ 0`. -/
theorem remark_6_13 (hd : d = 2 ^ t + e) (he : e < 2 ^ t) (m : ℕ) :
    (∃ a, (d - 1) * (2 ^ m - 1) - 2 * (2 ^ (m - 1) - 1) * e ≤ a ∧
      a ≤ (d - 1) * (2 ^ m - 1) ∧ dualXi d (2 ^ m) a ≠ 0) ∧
    ∃ b, (d - 1) * (2 ^ m - 1) - 2 * (2 ^ m - 1) * e ≤ b ∧ b ≤ (d - 1) * (2 ^ m - 1) ∧
      dualXiMultiple d (2 ^ m) b ≠ 0 := by
  obtain ⟨c, rfl⟩ : ∃ c, d = c + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  obtain ⟨g, ⟨φ⟩⟩ := exists_fiberMap_bundle c m
  obtain ⟨a, h1, h2, h3⟩ := exists_dualSW_bundle_ne_zero hd he m
  obtain ⟨b, h4, h5, h6⟩ := exists_dualSW_copies_bundle_ne_zero hd he m
  exact ⟨⟨a, h1, h2, HasRank.dualSW_ne_zero_of_fiberMap _ _ φ h3⟩,
    b, h4, h5, HasRank.dualSW_ne_zero_of_fiberMap _ _ (φ.copies (c + 2)) h6⟩

/-- **Corollary 6.14.** Let `d = 2^t + e` with `0 ≤ e < 2^t`, and `k ≥ 1`. There are integers `A`
and `B` with `(d - e - 1) (k - α(k)) + e (α(k) - ε(k)) ≤ A ≤ (d - 1) (k - 1)` and
`(d - 2e - 1) (k - α(k)) ≤ B ≤ (d - 1) (k - 1)` such that `w̄_A(ξ_{ℝ^d,k}) ≠ 0` and
`w̄_B(ξ_{ℝ^d,k}^{⊕(d+1)}) ≠ 0`. -/
theorem corollary_6_14 (hd : d = 2 ^ t + e) (he : e < 2 ^ t) {k : ℕ} (hk : 1 ≤ k) :
    (∃ A, (d - e - 1) * (k - α k) + e * (α k - ε k) ≤ A ∧ A ≤ (d - 1) * (k - 1) ∧
      dualXi d k A ≠ 0) ∧
    ∃ B, (d - 2 * e - 1) * (k - α k) ≤ B ∧ B ≤ (d - 1) * (k - 1) ∧
      dualXiMultiple d k B ≠ 0 := by
  obtain ⟨c, rfl⟩ : ∃ c, d = c + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  obtain ⟨g, ⟨φ⟩⟩ := exists_fiberMap_digitBundle c k
  obtain ⟨⟨A, h1, h2, h3⟩, B, h4, h5, h6⟩ := exists_dualSW_digitBundle_ne_zero hd he k
  have h := Nat.mul_le_mul_left c (Nat.sub_le_sub_left (one_le_α hk) k)
  rw [show c + 1 - e - 1 = c - e by omega, show c + 1 - 2 * e - 1 = c - 2 * e by omega]
  exact ⟨⟨A, h1, h2.trans h, HasRank.dualSW_ne_zero_of_fiberMap _ _ φ h3⟩,
    B, h4, h5.trans h, HasRank.dualSW_ne_zero_of_fiberMap _ _ (φ.copies (c + 2)) h6⟩

/-- **Corollary 6.15.** Let `d = 2^t + e` with `0 ≤ e < 2^t`, and `k, l ≥ 1`. There is an integer
`C` with `(d - e - 1) (k - α(k)) + e (α(k) - ε(k)) + (d - 2e - 1) (l - α(l)) ≤ C ≤ (d - 1) (k + l -
2)` such that `w̄_C(ξ_{ℝ^d,k} × ξ_{ℝ^d,l}^{⊕(d+1)}) ≠ 0`. -/
theorem corollary_6_15 (hd : d = 2 ^ t + e) (he : e < 2 ^ t) {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    ∃ C, (d - e - 1) * (k - α k) + e * (α k - ε k) + (d - 2 * e - 1) * (l - α l) ≤ C ∧
      C ≤ (d - 1) * (k + l - 2) ∧ dualXiProduct d k l C ≠ 0 := by
  obtain ⟨c, rfl⟩ : ∃ c, d = c + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  obtain ⟨⟨A, h1, h2, h3⟩, -⟩ := exists_dualSW_digitBundle_ne_zero hd he k
  obtain ⟨-, B, h4, h5, h6⟩ := exists_dualSW_digitBundle_ne_zero hd he l
  have h := Nat.mul_le_mul_left c (Nat.sub_le_sub_left (one_le_α hk) k)
  have h' := Nat.mul_le_mul_left c (Nat.sub_le_sub_left (one_le_α hl) l)
  refine ⟨A + B, ?_, ?_, dualSW_regularSkewConfigurationBundle_ne_zero
    (dualSW_regularSkewBundle_ne_zero h3 h6)⟩
  · rw [show c + 1 - e - 1 = c - e by omega, show c + 1 - 2 * e - 1 = c - 2 * e by omega]
    exact Nat.add_le_add h1 h4
  · rw [show k + l - 2 = (k - 1) + (l - 1) by omega, mul_add]
    exact Nat.add_le_add (h2.trans h) (h5.trans h')

end ConfigurationSpacesModTwo
