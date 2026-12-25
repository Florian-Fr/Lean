module

public import ConfigurationSpacesModTwo.Basic
public import TopComb.RegularMaps.Corollaries

/-!
# Dual Stiefel–Whitney classes and highly regular embeddings (Sections 5.1–5.3)

* Lemmas 5.5, 5.6, 5.7, 5.11, 5.12 and Theorem 5.13: nonzero dual Stiefel–Whitney classes of the
  bundle `ξ_{ℝ^d,k}` over the space of unordered configurations; Theorem 5.17: the bundle
  `ξ_{ℝ^d,l}^{⊕(d+1)}`; Theorem 5.21: the bundle `ξ_{ℝ^d,k} × ξ_{ℝ^d,l}^{⊕(d+1)}`;
* Theorem 5.14: dimensions of `k`-regular embeddings `ℝ^d → ℝ^N`; Theorem 5.18: `l`-skew
  embeddings; Theorem 5.22: `k`-regular-`l`-skew embeddings.

The bounds for `N` are stated with integers. The conditions on `d`, `k` and `l` are those that the
proofs use; the docstrings give the conditions of the text where these are stronger. The theorems on
embeddings hold for continuously differentiable maps with the same condition of independence; see
the library module `TopComb.RegularMaps.Corollaries`.
-/

public section

noncomputable section

open TopComb TopComb.RegularMaps TopComb.Configuration

namespace ConfigurationSpacesModTwo

variable {d k l N : ℕ}

/-- Compare a bound with integers with a bound with natural numbers. -/
local macro "compare_bounds" h:term : tactic => `(tactic| (
  rw [← Nat.cast_le (α := ℤ)]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat, cast_sub_α,
    $h:term]
  linarith))

/-! ### Dual classes of `ξ_{ℝ^d,k}` -/

/-- **Lemma 5.5.** If `d` is a power of two and `k = 2^m`, then `w̄_{(d-1)(k-1)}(ξ_{ℝ^d,k}) ≠ 0`. -/
theorem lemma_5_5 {a m : ℕ} (hd : d = 2 ^ a) (hk : k = 2 ^ m) :
    dualXi d k ((d - 1) * (k - 1)) ≠ 0 := by
  subst hk
  exact dualSW_configurationBundle_two_pow hd m

/-- **Theorem 5.13 (1)**, **Lemma 5.6.** If `d` is a power of two, then
`w̄_{(d-1)(k-α(k))}(ξ_{ℝ^d,k}) ≠ 0`. -/
theorem theorem_5_13_1 {a : ℕ} (hd : d = 2 ^ a) (k : ℕ) :
    dualXi d k ((d - 1) * (k - α k)) ≠ 0 :=
  dualSW_configurationBundle_of_two_pow hd k

/-- **Lemma 5.7.** If `k = 2^m`, `m ≥ 1`, then `w̄_{(d-1)k/2}(ξ_{ℝ^d,k}) ≠ 0`. In the text `d ≥ 3`
is not a power of two; here `d ≥ 1`. -/
theorem lemma_5_7 {m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) (hk : k = 2 ^ m) :
    dualXi d k ((d - 1) * k / 2) ≠ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  subst hk
  rw [Nat.pow_succ', mul_left_comm, Nat.mul_div_cancel_left _ two_pos, ← Nat.pow_succ']
  exact dualSW_configurationBundle_two_pow_half hd hm

/-- **Lemma 5.11.** If `d ≥ 2` is even and `k = 2^m`, `m ≥ 1`, then `w̄_{dk/2-1}(ξ_{ℝ^d,k}) ≠ 0`. In
the text `d ≥ 6` is not a power of two. -/
theorem lemma_5_11 {m : ℕ} (hd : 1 ≤ d) (he : Even d) (hm : 1 ≤ m) (hk : k = 2 ^ m) :
    dualXi d k (d * k / 2 - 1) ≠ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  subst hk
  rw [Nat.pow_succ', mul_left_comm, Nat.mul_div_cancel_left _ two_pos, ← Nat.pow_succ']
  exact dualSW_configurationBundle_two_pow_of_even hd he hm

/-- **Theorem 5.13 (2)**, **Lemma 5.12 (1).** `w̄_{(d-1)(k-ε(k))/2}(ξ_{ℝ^d,k}) ≠ 0`. In the text `d`
is not a power of two; here `d ≥ 1`. -/
theorem theorem_5_13_2 (hd : 1 ≤ d) (k : ℕ) : dualXi d k ((d - 1) * (k - ε k) / 2) ≠ 0 := by
  rw [mul_sub_ε_div_two]
  exact dualSW_configurationBundle_half hd k

/-- **Theorem 5.13 (3)**, **Lemma 5.12 (2).** If `d ≥ 2` is even, then
`w̄_{d(k-ε(k))/2-α(k)+ε(k)}(ξ_{ℝ^d,k}) ≠ 0`. In the text `d` is not a power of two. -/
theorem theorem_5_13_3 (hd : 1 ≤ d) (he : Even d) (k : ℕ) :
    dualXi d k (d * (k - ε k) / 2 + ε k - α k) ≠ 0 := by
  have h := ε_le_α k
  rw [mul_sub_ε_div_two, show d * (k / 2) + ε k - α k = d * (k / 2) - (α k - ε k) by omega]
  exact dualSW_configurationBundle_of_even hd he k

/-! ### Regular embeddings -/

/-- **Theorem 5.14 (1).** If `d` is a power of two, then there is no `k`-regular embedding
`ℝ^d → ℝ^N` for `N ≤ d (k - α(k)) + α(k) - 1`. -/
theorem theorem_5_14_1 {a : ℕ} (hd : d = 2 ^ a) (hN : (N : ℤ) ≤ d * (k - α k) + α k - 1) :
    ¬∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N), IsRegular k f :=
  not_isRegular_two_pow hd (by
    compare_bounds Nat.cast_zero)

/-- **Theorem 5.14 (2).** There is no `k`-regular embedding `ℝ^d → ℝ^N` for
`N ≤ (d - 1) (k - ε(k)) / 2 + k - 1`. In the text `d` is not a power of two; here `d ≥ 1`. -/
theorem theorem_5_14_2 (hd : 1 ≤ d) (hN : (N : ℤ) ≤ (d - 1) * (k - ε k) / 2 + k - 1) :
    ¬∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N), IsRegular k f :=
  not_isRegular_half hd (by
    rw [mul_sub_ε_div_two_int] at hN
    compare_bounds (Nat.cast_pred hd))

/-- **Theorem 5.14 (3).** If `d ≥ 1` is even and not a power of two, then there is no `k`-regular
embedding `ℝ^d → ℝ^N` for `N ≤ d (k - ε(k)) / 2 + k - α(k) + ε(k) - 1`. -/
theorem theorem_5_14_3 (hd : 1 ≤ d) (he : Even d) (hd' : ∀ a, d ≠ 2 ^ a)
    (hN : (N : ℤ) ≤ d * (k - ε k) / 2 + k - α k + ε k - 1) :
    ¬∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N), IsRegular k f :=
  not_isRegular_even hd he hd' (by
    rw [mul_sub_ε_div_two_int] at hN
    compare_bounds Nat.cast_zero)

/-! ### Skew embeddings -/

/-- **Theorem 5.17 (1).** `w̄_{l-α(l)}(ξ_{ℝ²,l}^{⊕3}) ≠ 0`. -/
theorem theorem_5_17_1 (l : ℕ) : dualXiMultiple 2 l (l - α l) ≠ 0 :=
  dualSW_copies_configurationBundle_of_eq_two l

/-- **Theorem 5.17 (2).** `w̄_{2^{γ(d)}-d-1}(ξ_{ℝ^d,2}^{⊕(d+1)}) ≠ 0` for `d ≥ 1`. -/
theorem theorem_5_17_2 (hd : 1 ≤ d) : dualXiMultiple d 2 (2 ^ γ d - d - 1) ≠ 0 :=
  dualSW_copies_configurationBundle_two (lt_two_pow_γ d) (two_pow_γ_le hd)

/-- **Theorem 5.17 (3).** If `d` is a power of two, then
`w̄_{(d-1)(l-α(l))}(ξ_{ℝ^d,l}^{⊕(d+1)}) ≠ 0`. -/
theorem theorem_5_17_3 {a : ℕ} (hd : d = 2 ^ a) (l : ℕ) :
    dualXiMultiple d l ((d - 1) * (l - α l)) ≠ 0 :=
  dualSW_copies_configurationBundle_of_two_pow hd l

/-- **Theorem 5.17 (5).** `w̄_{(2^{γ(d)}-d-1)(l-ε(l))/2}(ξ_{ℝ^d,l}^{⊕(d+1)}) ≠ 0`. In the text
`d ≥ 5`, neither `d` nor `d + 1` is a power of two, and `l ≥ 3`; here `d ≥ 1`. -/
theorem theorem_5_17_5 (hd : 1 ≤ d) (l : ℕ) :
    dualXiMultiple d l ((2 ^ γ d - d - 1) * (l - ε l) / 2) ≠ 0 := by
  rw [mul_sub_ε_div_two]
  exact dualSW_copies_configurationBundle_half (lt_two_pow_γ d) (two_pow_γ_le hd) l

/-- **Theorem 5.17 (6).** Let `2^{γ(d)} - d - 1 = 2^a z` with an odd number `z`, and let `l ≥ 2`.
Then `w̄_{(2^{γ(d)}-d-1+2^a)(l-ε(l))/2-2^a α(l)}(ξ_{ℝ^d,l}^{⊕(d+1)}) ≠ 0`. In the text `d ≥ 5` is
not a power of two, and `l ≥ 3`. For odd `l` the proof in the text gives a class whose degree is
larger by `2^a`; it is not zero either (`theorem_5_17_6_sub`). -/
theorem theorem_5_17_6 {a z : ℕ} (hd : 1 ≤ d) (hz : Odd z) (h : 2 ^ γ d - d - 1 = 2 ^ a * z)
    (hl : 2 ≤ l) :
    dualXiMultiple d l ((2 ^ γ d - d - 1 + 2 ^ a) * (l - ε l) / 2 - 2 ^ a * α l) ≠ 0 := by
  rw [mul_sub_ε_div_two]
  exact dualSW_copies_configurationBundle_of_two_pow_mul (lt_two_pow_γ d) (two_pow_γ_le hd) hz h hl

/-- Theorem 5.17 (6) in the degree `(2^{γ(d)} - d - 1 + 2^a) (l - ε(l)) / 2 - 2^a (α(l) - ε(l))`,
for all `l`. -/
theorem theorem_5_17_6_sub {a z : ℕ} (hd : 1 ≤ d) (hz : Odd z)
    (h : 2 ^ γ d - d - 1 = 2 ^ a * z) (l : ℕ) :
    dualXiMultiple d l ((2 ^ γ d - d - 1 + 2 ^ a) * (l - ε l) / 2 - 2 ^ a * (α l - ε l)) ≠ 0 := by
  rw [mul_sub_ε_div_two]
  exact dualSW_copies_configurationBundle_of_two_pow_mul_sub (lt_two_pow_γ d) (two_pow_γ_le hd)
    hz h l

/-- **Theorem 5.18 (1).** There is no `l`-skew embedding `ℝ² → ℝ^N` for `N ≤ 4 l - α(l) - 2`. -/
theorem theorem_5_18_1 (hl : 1 ≤ l) (hN : (N : ℤ) ≤ 4 * l - α l - 2) :
    ¬∃ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N), IsSkewEmbedding l f :=
  fun ⟨f, hf⟩ ↦ not_isSkew_plane (by compare_bounds Nat.cast_zero) ⟨f, hf.isSkew hl⟩

/-- **Theorem 5.18 (2).** There is no `2`-skew embedding `ℝ^d → ℝ^N` for `N ≤ 2^{γ(d)} + d - 1`,
`d ≥ 1`. -/
theorem theorem_5_18_2 (hd : 1 ≤ d) (hN : (N : ℤ) ≤ 2 ^ γ d + d - 1) :
    ¬∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N), IsSkewEmbedding 2 f :=
  fun ⟨f, hf⟩ ↦ not_isSkew_two hd (by compare_bounds Nat.cast_zero) ⟨f, hf.isSkew one_le_two⟩

/-- **Theorem 5.18 (3).** If `d` is a power of two, then there is no `l`-skew embedding `ℝ^d → ℝ^N`
for `N ≤ 2 d l - (d - 1) α(l) - 2`. -/
theorem theorem_5_18_3 {a : ℕ} (hd : d = 2 ^ a) (hl : 1 ≤ l)
    (hN : (N : ℤ) ≤ 2 * d * l - (d - 1) * α l - 2) :
    ¬∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N), IsSkewEmbedding l f :=
  have hd1 : 1 ≤ d := hd ▸ Nat.one_le_two_pow
  fun ⟨f, hf⟩ ↦ not_isSkew_two_pow hd (by compare_bounds (Nat.cast_pred hd1)) ⟨f, hf.isSkew hl⟩

/-- **Theorem 5.18 (5).** There is no `l`-skew embedding `ℝ^d → ℝ^N` for
`N ≤ (2^{γ(d)} - d - 1) (l - ε(l)) / 2 + (d + 1) l - 2`. In the text `d ≥ 5`, neither `d` nor
`d + 1` is a power of two, and `l ≥ 3`; here `d, l ≥ 1`. -/
theorem theorem_5_18_5 (hd : 1 ≤ d) (hl : 1 ≤ l)
    (hN : (N : ℤ) ≤ (2 ^ γ d - d - 1) * (l - ε l) / 2 + (d + 1) * l - 2) :
    ¬∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N), IsSkewEmbedding l f :=
  fun ⟨f, hf⟩ ↦ not_isSkew_half hd (by
    rw [mul_sub_ε_div_two_int, ← cast_two_pow_γ_sub] at hN
    compare_bounds Nat.cast_zero) ⟨f, hf.isSkew hl⟩

/-- **Theorem 5.18 (6).** Let `2^{γ(d)} - d - 1 = 2^a z` with an odd number `z`. There is no
`l`-skew embedding `ℝ^d → ℝ^N` for `N ≤ (2^{γ(d)} - d - 1 + 2^a) (l - ε(l)) / 2 - 2^a α(l) + (d + 1)
l - 2`. In the text `d ≥ 5` is not a power of two, and `l ≥ 3`; here `d, l ≥ 1`. -/
theorem theorem_5_18_6 {a z : ℕ} (hd : 1 ≤ d) (hl : 1 ≤ l) (hz : Odd z)
    (h : 2 ^ γ d - d - 1 = 2 ^ a * z)
    (hN : (N : ℤ) ≤ (2 ^ γ d - d - 1 + 2 ^ a) * (l - ε l) / 2 - 2 ^ a * α l + (d + 1) * l - 2) :
    ¬∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N), IsSkewEmbedding l f :=
  fun ⟨f, hf⟩ ↦ not_isSkew_half_add hd hz.pos h (by
    rw [mul_sub_ε_div_two_int, ← cast_two_pow_γ_sub] at hN
    compare_bounds Nat.cast_zero) ⟨f, hf.isSkew hl⟩

/-! ### Regular-skew embeddings -/

/-- **Theorem 5.21 (1).** `w̄_{k-α(k)+l-α(l)}(ξ_{ℝ²,k} × ξ_{ℝ²,l}^{⊕3}) ≠ 0`. -/
theorem theorem_5_21_1 (k l : ℕ) : dualXiProduct 2 k l (k - α k + (l - α l)) ≠ 0 :=
  dualSW_regularSkewConfigurationBundle_of_eq_two k l

/-- **Theorem 5.21 (2).** If `d` is a power of two, then
`w̄_{(d-1)(k-α(k)+1)}(ξ_{ℝ^d,k} × ξ_{ℝ^d,2}^{⊕(d+1)}) ≠ 0`. -/
theorem theorem_5_21_2 {a : ℕ} (hd : d = 2 ^ a) (k : ℕ) :
    dualXiProduct d k 2 ((d - 1) * (k - α k + 1)) ≠ 0 :=
  dualSW_regularSkewConfigurationBundle_of_two_pow_two hd k

/-- **Theorem 5.21 (3).** `w̄_{(d-1)(k-ε(k))/2+2^{γ(d)}-d-1}(ξ_{ℝ^d,k} × ξ_{ℝ^d,2}^{⊕(d+1)}) ≠ 0`.
In the text `d ≥ 3` is not a power of two; here `d ≥ 1`. -/
theorem theorem_5_21_3 (hd : 1 ≤ d) (k : ℕ) :
    dualXiProduct d k 2 ((d - 1) * (k - ε k) / 2 + (2 ^ γ d - d - 1)) ≠ 0 := by
  rw [mul_sub_ε_div_two]
  exact dualSW_regularSkewConfigurationBundle_two (lt_two_pow_γ d) (two_pow_γ_le hd) k

/-- **Theorem 5.21 (4).** If `d` is a power of two, then
`w̄_{(d-1)(k-α(k)+l-α(l))}(ξ_{ℝ^d,k} × ξ_{ℝ^d,l}^{⊕(d+1)}) ≠ 0`. -/
theorem theorem_5_21_4 {a : ℕ} (hd : d = 2 ^ a) (k l : ℕ) :
    dualXiProduct d k l ((d - 1) * (k - α k + (l - α l))) ≠ 0 :=
  dualSW_regularSkewConfigurationBundle_of_two_pow hd k l

/-- **Theorem 5.21 (5).** `w̄_{(d-1)(k-ε(k))/2}(ξ_{ℝ^d,k} × ξ_{ℝ^d,l}^{⊕(d+1)}) ≠ 0`. In the text
`d + 1` is a power of two; here `d ≥ 1`. -/
theorem theorem_5_21_5 (hd : 1 ≤ d) (k l : ℕ) :
    dualXiProduct d k l ((d - 1) * (k - ε k) / 2) ≠ 0 := by
  rw [mul_sub_ε_div_two]
  exact dualSW_regularSkewConfigurationBundle_mul_div_two hd k l

/-- **Theorem 5.21 (6).** The class `w̄_i(ξ_{ℝ^d,k} × ξ_{ℝ^d,l}^{⊕(d+1)})` of the degree
`i = (d - 1) (k - ε(k)) / 2 + (2^{γ(d)} - d - 1) (l - ε(l)) / 2` is not zero. In the text `d ≥ 5`,
and neither `d` nor `d + 1` is a power of two; here `d ≥ 1`. -/
theorem theorem_5_21_6 (hd : 1 ≤ d) (k l : ℕ) :
    dualXiProduct d k l ((d - 1) * (k - ε k) / 2 + (2 ^ γ d - d - 1) * (l - ε l) / 2) ≠ 0 := by
  rw [mul_sub_ε_div_two, mul_sub_ε_div_two]
  exact dualSW_regularSkewConfigurationBundle_half (lt_two_pow_γ d) (two_pow_γ_le hd) k l

/-- **Theorem 5.21 (7).** Let `d ≥ 2` be even, `2^{γ(d)} - d - 1 = 2^a z` with an odd number `z`,
and `l ≥ 2`. The class `w̄_i(ξ_{ℝ^d,k} × ξ_{ℝ^d,l}^{⊕(d+1)})` of the degree `i = d (k - ε(k)) / 2 -
α(k) + ε(k) + (2^{γ(d)} - d - 1 + 2^a) (l - ε(l)) / 2 - 2^a α(l)` is not zero. In the text `d ≥ 6`
is not a power of two, and `l ≥ 3`. -/
theorem theorem_5_21_7 {a z : ℕ} (hd : 1 ≤ d) (he : Even d) (hz : Odd z)
    (h : 2 ^ γ d - d - 1 = 2 ^ a * z) (k : ℕ) (hl : 2 ≤ l) :
    dualXiProduct d k l (d * (k - ε k) / 2 + ε k - α k +
      ((2 ^ γ d - d - 1 + 2 ^ a) * (l - ε l) / 2 - 2 ^ a * α l)) ≠ 0 := by
  have hk := ε_le_α k
  rw [mul_sub_ε_div_two, mul_sub_ε_div_two,
    show d * (k / 2) + ε k - α k = d * (k / 2) - (α k - ε k) by omega]
  exact dualSW_regularSkewConfigurationBundle_of_even he (lt_two_pow_γ d) (two_pow_γ_le hd) hz h k
    hl

/-- **Theorem 5.22 (1).** There is no `k`-regular-`l`-skew embedding `ℝ² → ℝ^N` for
`N ≤ 3 l + 2 k - α(k) + l - α(l) - 2`. -/
theorem theorem_5_22_1 (hk : 1 ≤ k) (hN : (N : ℤ) ≤ 3 * l + 2 * k - α k + l - α l - 2) :
    ¬∃ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N), IsRegularSkewEmbedding k l f :=
  fun ⟨f, hf⟩ ↦ not_isRegularSkew_plane (by compare_bounds Nat.cast_zero)
    ⟨f, hf.isRegularSkew (by omega)⟩

/-- **Theorem 5.22 (2).** If `d` is a power of two, then there is no `k`-regular-`2`-skew embedding
`ℝ^d → ℝ^N` for `N ≤ 2 (d + 1) + k - 2 + (d - 1) (k - α(k) + 1)`. -/
theorem theorem_5_22_2 {a : ℕ} (hd : d = 2 ^ a) (hk : 1 ≤ k)
    (hN : (N : ℤ) ≤ (d + 1) * 2 + k - 2 + (d - 1) * (k - α k + 1)) :
    ¬∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N), IsRegularSkewEmbedding k 2 f :=
  have hd1 : 1 ≤ d := hd ▸ Nat.one_le_two_pow
  fun ⟨f, hf⟩ ↦ not_isRegularSkew_two_pow_two hd (by compare_bounds (Nat.cast_pred hd1))
    ⟨f, hf.isRegularSkew (by omega)⟩

/-- **Theorem 5.22 (3).** There is no `k`-regular-`2`-skew embedding `ℝ^d → ℝ^N` for
`N ≤ 2 (d + 1) + k - 2 + (d - 1) (k - ε(k)) / 2 + 2^{γ(d)} - d - 1`. In the text `d` is not a power
of two; here `d ≥ 1`. -/
theorem theorem_5_22_3 (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hN : (N : ℤ) ≤ (d + 1) * 2 + k - 2 + (d - 1) * (k - ε k) / 2 + 2 ^ γ d - d - 1) :
    ¬∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N), IsRegularSkewEmbedding k 2 f :=
  fun ⟨f, hf⟩ ↦ not_isRegularSkew_half_two hd (by
    have h := cast_two_pow_γ_sub d
    rw [mul_sub_ε_div_two_int] at hN
    compare_bounds (Nat.cast_pred hd)) ⟨f, hf.isRegularSkew (by omega)⟩

/-- **Theorem 5.22 (4).** If `d` is a power of two, then there is no `k`-regular-`l`-skew embedding
`ℝ^d → ℝ^N` for `N ≤ (d + 1) l + k - 2 + (d - 1) (k - α(k) + l - α(l))`. The text has here "not a
power of two" and the domain `ℝ²`; the statement is the one that corresponds to Theorem 5.21 (4). -/
theorem theorem_5_22_4 {a : ℕ} (hd : d = 2 ^ a) (hk : 1 ≤ k)
    (hN : (N : ℤ) ≤ (d + 1) * l + k - 2 + (d - 1) * (k - α k + l - α l)) :
    ¬∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N), IsRegularSkewEmbedding k l f :=
  have hd1 : 1 ≤ d := hd ▸ Nat.one_le_two_pow
  fun ⟨f, hf⟩ ↦ not_isRegularSkew_two_pow hd (by compare_bounds (Nat.cast_pred hd1))
    ⟨f, hf.isRegularSkew (by omega)⟩

/-- **Theorem 5.22 (5).** There is no `k`-regular-`l`-skew embedding `ℝ^d → ℝ^N` for
`N ≤ (d + 1) l + k - 2 + (d - 1) (k - ε(k)) / 2`. In the text `d + 1` is a power of two; here
`d ≥ 1`. -/
theorem theorem_5_22_5 (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hN : (N : ℤ) ≤ (d + 1) * l + k - 2 + (d - 1) * (k - ε k) / 2) :
    ¬∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N), IsRegularSkewEmbedding k l f :=
  fun ⟨f, hf⟩ ↦ not_isRegularSkew_half_left hd (by
    rw [mul_sub_ε_div_two_int] at hN
    compare_bounds (Nat.cast_pred hd)) ⟨f, hf.isRegularSkew (by omega)⟩

/-- **Theorem 5.22 (6)**, with the number `l - ε(l)` of Theorem 5.21 (6). There is no
`k`-regular-`l`-skew embedding `ℝ^d → ℝ^N` for `N ≤ (d + 1) l + k - 2 + (d - 1) (k - ε(k)) / 2 +
(2^{γ(d)} - d - 1) (l - ε(l)) / 2`. In the text `d ≥ 5`, and neither `d` nor `d + 1` is a power of
two; here `d ≥ 1`. The form with `l - α(l)` is `theorem_5_22_6`. -/
theorem theorem_5_22_6_half (hd : 1 ≤ d) (hk : 1 ≤ k) (hN : (N : ℤ) ≤ (d + 1) * l + k - 2 +
      (d - 1) * (k - ε k) / 2 + (2 ^ γ d - d - 1) * (l - ε l) / 2) :
    ¬∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N), IsRegularSkewEmbedding k l f :=
  fun ⟨f, hf⟩ ↦ not_isRegularSkew_half hd (by
    rw [mul_sub_ε_div_two_int, mul_sub_ε_div_two_int, ← cast_two_pow_γ_sub] at hN
    compare_bounds (Nat.cast_pred hd)) ⟨f, hf.isRegularSkew (by omega)⟩

/-- **Theorem 5.22 (6).** There is no `k`-regular-`l`-skew embedding `ℝ^d → ℝ^N` for `N ≤ (d + 1) l
+ k - 2 + (d - 1) (k - ε(k)) / 2 + (2^{γ(d)} - d - 1) (l - α(l)) / 2`; the number on the right is a
rational number. In the text `d ≥ 5`, and neither `d` nor `d + 1` is a power of two; here `d ≥ 1`.
-/
theorem theorem_5_22_6 (hd : 1 ≤ d) (hk : 1 ≤ k) (hN : (N : ℚ) ≤ (d + 1) * l + k - 2 +
      (d - 1) * (k - ε k) / 2 + (2 ^ γ d - d - 1) * (l - α l) / 2) :
    ¬∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N), IsRegularSkewEmbedding k l f :=
  fun ⟨f, hf⟩ ↦ not_isRegularSkew_half_digits hd (by
    have h1 : ((2 ^ γ d - d - 1 : ℕ) : ℚ) = 2 ^ γ d - d - 1 := by
      exact_mod_cast congrArg (Int.cast (R := ℚ)) (cast_two_pow_γ_sub d)
    have h2 : (ε k : ℕ) ≤ k := Nat.mod_le k 2
    rw [← Nat.cast_le (α := ℚ)]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, Nat.cast_sub (α_le l),
      Nat.cast_sub h2, Nat.cast_pred hd, h1]
    linarith) ⟨f, hf.isRegularSkew (by omega)⟩

/-- **Theorem 5.22 (7).** Let `d ≥ 2` be even and not a power of two, and let
`2^{γ(d)} - d - 1 = 2^a z` with an odd number `z`. There is no `k`-regular-`l`-skew embedding
`ℝ^d → ℝ^N` for `N ≤ (d + 1) l + k - 2 + d (k - ε(k)) / 2 - α(k) + ε(k) + (2^{γ(d)} - d - 1 + 2^a)
(l - ε(l)) / 2 - 2^a α(l)`. In the text `l ≥ 3`. -/
theorem theorem_5_22_7 {a z : ℕ} (hd : 1 ≤ d) (he : Even d) (hd' : ∀ a, d ≠ 2 ^ a) (hz : Odd z)
    (h : 2 ^ γ d - d - 1 = 2 ^ a * z) (hk : 1 ≤ k)
    (hN : (N : ℤ) ≤ (d + 1) * l + k - 2 + d * (k - ε k) / 2 - α k + ε k +
      (2 ^ γ d - d - 1 + 2 ^ a) * (l - ε l) / 2 - 2 ^ a * α l) :
    ¬∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N), IsRegularSkewEmbedding k l f :=
  fun ⟨f, hf⟩ ↦ not_isRegularSkew_even hd he hd' hz.pos h (by
    rw [mul_sub_ε_div_two_int, mul_sub_ε_div_two_int, ← cast_two_pow_γ_sub] at hN
    compare_bounds Nat.cast_zero) ⟨f, hf.isRegularSkew (by omega)⟩

end ConfigurationSpacesModTwo
