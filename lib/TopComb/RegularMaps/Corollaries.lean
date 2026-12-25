module

public import TopComb.RegularMaps.Complex
public import TopComb.RegularMaps.LowerBounds

/-!
# Further lower bounds for the dimension of regular and skew maps

This file contains the bounds in Theorems 5.14, 5.18, 5.22, 5.26 and 5.28 of P. V. M. Blagojević,
F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler, *Equivariant cohomology of configuration spaces
mod 2* (2021), arXiv:2004.12350, as consequences of Theorem 6.16 there (Corollaries 6.17, 6.18 and
6.19). They have the numbers `RegularMaps.regularBound` and `RegularMaps.skewBound` in common.

*Notation.* `α(k)` is the sum `(Nat.digits 2 k).sum` of the binary digits of `k` and
`ε(k) = k mod 2`. The number `(k - ε(k)) / 2` is the natural number `k / 2`, and `2^γ(d)` with
`γ(d) = ⌊log₂ d⌋ + 1` is `2^(Nat.log 2 d + 1)`. The conditions on `N` are written without
subtractions that could be truncated: `N ≤ A - B - 2` is `N + 2 + B ≤ A`. The maps are regular, skew
and regular-skew maps in the sense of `RegularMaps.IsRegular`, `RegularMaps.IsSkew` and
`RegularMaps.IsRegularSkew`; by `RegularMaps.IsSkewEmbedding.isSkew` and
`RegularMaps.IsRegularSkewEmbedding.isRegularSkew` the statements hold for the embeddings in the
text.

A complex `k`-regular map to `ℂ^N` is a `k`-regular map to `ℝ^{2N}`, and a complex `l`-skew map
`ℂ^d → ℂ^N` is an `l`-skew map `ℝ^{2d} → ℝ^{2N}`. So the bounds for complex maps in Theorems 5.26
and 5.28 follow from those for real maps.
-/

@[expose] public section

noncomputable section

open Module

namespace TopComb.RegularMaps

/-! ### Bounds in terms of the dimension -/

section General

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {d k l : ℕ} {f : E → W}

/-- Theorem 6.16 (1) of arXiv:2004.12350 with the number `regularBound d k`. -/
theorem IsRegular.regularBound_le (hf : IsRegular k f) (hE : finrank ℝ E = d) (hd : 1 ≤ d) :
    regularBound d k ≤ finrank ℝ W := by
  obtain ⟨e, h1, h2⟩ := exists_eq_two_pow_add hd
  rw [regularBound_eq h1 h2]
  exact le_finrank_of_isRegular hE h1 h2 hf

/-- Theorem 6.16 (2) of arXiv:2004.12350 with the number `skewBound d l`. -/
theorem IsSkew.skewBound_le (hf : IsSkew l f) (hE : finrank ℝ E = d) (hd : 1 ≤ d) :
    skewBound d l ≤ finrank ℝ W + 1 := by
  obtain ⟨e, h1, h2⟩ := exists_eq_two_pow_add hd
  rw [skewBound_eq h1 h2]
  exact le_finrank_of_isSkew hE h1 h2 hf

/-- Theorem 6.16 (3) of arXiv:2004.12350 with the numbers `regularBound d k` and `skewBound d l`. -/
theorem IsRegularSkew.regularBound_add_skewBound_le (hf : IsRegularSkew k l f)
    (hE : finrank ℝ E = d) (hd : 1 ≤ d) : regularBound d k + skewBound d l ≤ finrank ℝ W + 1 := by
  obtain ⟨e, h1, h2⟩ := exists_eq_two_pow_add hd
  have h := le_finrank_of_isRegularSkew hE h1 h2 hf
  rw [regularBound_eq h1 h2, skewBound_eq h1 h2]
  omega

end General

variable {N d k l t : ℕ}

theorem not_isRegular_of_lt (hd : 1 ≤ d) (hN : N + 1 ≤ regularBound d k) :
    ¬∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N), IsRegular k f := by
  rintro ⟨f, hf⟩
  have h := hf.regularBound_le finrank_euclideanSpace_fin hd
  rw [finrank_euclideanSpace_fin] at h
  omega

theorem not_isSkew_of_lt (hd : 1 ≤ d) (hN : N + 2 ≤ skewBound d l) :
    ¬∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N), IsSkew l f := by
  rintro ⟨f, hf⟩
  have h := hf.skewBound_le finrank_euclideanSpace_fin hd
  rw [finrank_euclideanSpace_fin] at h
  omega

theorem not_isRegularSkew_of_lt (hd : 1 ≤ d) (hN : N + 2 ≤ regularBound d k + skewBound d l) :
    ¬∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N), IsRegularSkew k l f := by
  rintro ⟨f, hf⟩
  have h := hf.regularBound_add_skewBound_le finrank_euclideanSpace_fin hd
  rw [finrank_euclideanSpace_fin] at h
  omega

/-! ### Regular maps (Theorem 5.14) -/

/-- **Theorem 5.14 (1)** of arXiv:2004.12350. If `d` is a power of `2`, then there is no `k`-regular
map `ℝ^d → ℝ^N` for `N ≤ d (k - α(k)) + α(k) - 1`. -/
theorem not_isRegular_two_pow (hd : d = 2 ^ t)
    (hN : N + 1 ≤ d * (k - (Nat.digits 2 k).sum) + (Nat.digits 2 k).sum) :
    ¬∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N), IsRegular k f := by
  subst hd
  exact not_isRegular_of_lt Nat.one_le_two_pow (by rwa [regularBound_two_pow])

/-- **Theorem 5.14 (2)** of arXiv:2004.12350. There is no `k`-regular map `ℝ^d → ℝ^N` for
`N ≤ (d - 1) (k - ε(k)) / 2 + k - 1`. This holds for all `d ≥ 1`; in the text `d` is not a power
of `2`, since (1) is stronger for powers of `2`. -/
theorem not_isRegular_half (hd : 1 ≤ d) (hN : N + 1 ≤ (d - 1) * (k / 2) + k) :
    ¬∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N), IsRegular k f :=
  not_isRegular_of_lt hd (hN.trans (half_le_regularBound hd k))

/-- **Theorem 5.14 (3)** of arXiv:2004.12350. If `d ≥ 1` is even and not a power of `2`, then there
is no `k`-regular map `ℝ^d → ℝ^N` for `N ≤ d (k - ε(k)) / 2 + k - α(k) + ε(k) - 1`. -/
theorem not_isRegular_even (hd : 1 ≤ d) (hd2 : Even d) (hd' : ∀ t, d ≠ 2 ^ t)
    (hN : N + 1 + (Nat.digits 2 k).sum ≤ d * (k / 2) + k + k % 2) :
    ¬∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N), IsRegular k f :=
  not_isRegular_of_lt hd (by have := even_le_regularBound hd2 hd' k; omega)

/-! ### Skew maps (Theorem 5.18) -/

/-- **Theorem 5.18 (1)** of arXiv:2004.12350. There is no `l`-skew map `ℝ² → ℝ^N` for
`N ≤ 4l - α(l) - 2`. -/
theorem not_isSkew_plane (hN : N + 2 + (Nat.digits 2 l).sum ≤ 4 * l) :
    ¬∃ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N), IsSkew l f :=
  not_isSkew_of_lt one_le_two (by have := skewBound_two_pow 1 l; norm_num at this; omega)

/-- **Theorem 5.18 (2)** of arXiv:2004.12350. There is no `2`-skew map `ℝ^d → ℝ^N` for
`N ≤ 2^γ(d) + d - 1`. -/
theorem not_isSkew_two (hd : 1 ≤ d) (hN : N + 1 ≤ 2 ^ (Nat.log 2 d + 1) + d) :
    ¬∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N), IsSkew 2 f :=
  not_isSkew_of_lt hd (by rw [skewBound_two]; omega)

/-- **Theorem 5.18 (3)** of arXiv:2004.12350. If `d` is a power of `2`, then there is no `l`-skew
map `ℝ^d → ℝ^N` for `N ≤ 2dl - (d - 1) α(l) - 2`. -/
theorem not_isSkew_two_pow (hd : d = 2 ^ t)
    (hN : N + 2 + (d - 1) * (Nat.digits 2 l).sum ≤ 2 * d * l) :
    ¬∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N), IsSkew l f := by
  subst hd
  exact not_isSkew_of_lt Nat.one_le_two_pow (by have := skewBound_two_pow t l; omega)

/-- **Theorem 5.18 (5)** of arXiv:2004.12350. There is no `l`-skew map `ℝ^d → ℝ^N` for
`N ≤ (2^γ(d) - d - 1) (l - ε(l)) / 2 + (d + 1) l - 2`. This holds for all `d ≥ 1`; in the text
`d ≥ 5`, neither `d` nor `d + 1` is a power of `2`, and `l ≥ 3`. -/
theorem not_isSkew_half (hd : 1 ≤ d)
    (hN : N + 2 ≤ (2 ^ (Nat.log 2 d + 1) - d - 1) * (l / 2) + (d + 1) * l) :
    ¬∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N), IsSkew l f :=
  not_isSkew_of_lt hd (hN.trans (half_le_skewBound d l))

/-- **Theorem 5.18 (6)** of arXiv:2004.12350. If `2^γ(d) - d - 1 = 2^a z` with `z ≥ 1`, then there
is no `l`-skew map `ℝ^d → ℝ^N` for
`N ≤ (2^γ(d) - d - 1 + 2^a) (l - ε(l)) / 2 - 2^a α(l) + (d + 1) l - 2`. In the text `z` is odd,
`d ≥ 5`, neither `d` nor `d + 1` is a power of `2`, and `l ≥ 3`. -/
theorem not_isSkew_half_add {a z : ℕ} (hd : 1 ≤ d) (hz : 1 ≤ z)
    (h : 2 ^ (Nat.log 2 d + 1) - d - 1 = 2 ^ a * z)
    (hN : N + 2 + 2 ^ a * (Nat.digits 2 l).sum ≤
      (2 ^ (Nat.log 2 d + 1) - d - 1 + 2 ^ a) * (l / 2) + (d + 1) * l) :
    ¬∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N), IsSkew l f :=
  not_isSkew_of_lt hd (by have := half_add_le_skewBound hz h l; omega)

/-! ### Regular-skew maps (Theorem 5.22) -/

/-- **Theorem 5.22 (1)** of arXiv:2004.12350. There is no `k`-regular-`l`-skew map `ℝ² → ℝ^N` for
`N ≤ 3l + 2k - α(k) + l - α(l) - 2`. -/
theorem not_isRegularSkew_plane
    (hN : N + 2 + (Nat.digits 2 k).sum + (Nat.digits 2 l).sum ≤ 3 * l + 2 * k + l) :
    ¬∃ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N), IsRegularSkew k l f :=
  not_isRegularSkew_of_lt one_le_two (by
    have h1 := skewBound_two_pow 1 l
    have h2 := regularBound_two_pow 1 k
    have := Nat.digit_sum_le 2 k
    norm_num at h1 h2
    omega)

/-- **Theorem 5.22 (4)** of arXiv:2004.12350, for `d` a power of `2` and maps on `ℝ^d`, as in
Theorem 5.21 (4) there. If `d` is a power of `2`, then there is no `k`-regular-`l`-skew map
`ℝ^d → ℝ^N` for `N ≤ (d + 1) l + k - 2 + (d - 1) (k - α(k) + l - α(l))`. -/
theorem not_isRegularSkew_two_pow (hd : d = 2 ^ t)
    (hN : N + 2 ≤ (d + 1) * l + k +
      (d - 1) * (k - (Nat.digits 2 k).sum + (l - (Nat.digits 2 l).sum))) :
    ¬∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N), IsRegularSkew k l f := by
  subst hd
  refine not_isRegularSkew_of_lt Nat.one_le_two_pow (hN.trans (le_of_eq ?_))
  rw [regularBound, Nat.log_pow one_lt_two, skewBound_two_pow', Nat.sub_self]
  ring

/-- **Theorem 5.22 (2)** of arXiv:2004.12350. If `d` is a power of `2`, then there is no
`k`-regular-`2`-skew map `ℝ^d → ℝ^N` for
`N ≤ 2 (d + 1) + k - 2 + (d - 1) (k - α(k) + 1)`. -/
theorem not_isRegularSkew_two_pow_two (hd : d = 2 ^ t)
    (hN : N + 2 ≤ (d + 1) * 2 + k + (d - 1) * (k - (Nat.digits 2 k).sum + 1)) :
    ¬∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N), IsRegularSkew k 2 f :=
  not_isRegularSkew_two_pow hd (by
    rwa [show 2 - (Nat.digits 2 2).sum = 1 by norm_num])

/-- A common form of Theorem 5.22 (3), (5) and (6) of arXiv:2004.12350: there is no
`k`-regular-`l`-skew map `ℝ^d → ℝ^N` for
`N ≤ (d + 1) l + k - 2 + (d - 1) (k - ε(k)) / 2 + (2^γ(d) - d - 1) (l - ε(l)) / 2`. -/
theorem not_isRegularSkew_half (hd : 1 ≤ d)
    (hN : N + 2 ≤ (d + 1) * l + k + (d - 1) * (k / 2) +
      (2 ^ (Nat.log 2 d + 1) - d - 1) * (l / 2)) :
    ¬∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N), IsRegularSkew k l f :=
  not_isRegularSkew_of_lt hd (by
    have := half_le_regularBound hd k
    have := half_le_skewBound d l
    omega)

/-- **Theorem 5.22 (3)** of arXiv:2004.12350. There is no `k`-regular-`2`-skew map `ℝ^d → ℝ^N` for
`N ≤ 2 (d + 1) + k - 2 + (d - 1) (k - ε(k)) / 2 + 2^γ(d) - d - 1`. This holds for all `d ≥ 1`; in
the text `d` is not a power of `2`. -/
theorem not_isRegularSkew_half_two (hd : 1 ≤ d)
    (hN : N + 2 ≤ (d + 1) * 2 + k + (d - 1) * (k / 2) + (2 ^ (Nat.log 2 d + 1) - d - 1)) :
    ¬∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N), IsRegularSkew k 2 f :=
  not_isRegularSkew_half hd (by rwa [Nat.div_self two_pos, mul_one])

/-- **Theorem 5.22 (5)** of arXiv:2004.12350. There is no `k`-regular-`l`-skew map `ℝ^d → ℝ^N` for
`N ≤ (d + 1) l + k - 2 + (d - 1) (k - ε(k)) / 2`. This holds for all `d ≥ 1`; in the text `d + 1` is
a power of `2`. -/
theorem not_isRegularSkew_half_left (hd : 1 ≤ d)
    (hN : N + 2 ≤ (d + 1) * l + k + (d - 1) * (k / 2)) :
    ¬∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N), IsRegularSkew k l f :=
  not_isRegularSkew_half hd (hN.trans (Nat.le_add_right _ _))

/-- **Theorem 5.22 (6)** of arXiv:2004.12350. There is no `k`-regular-`l`-skew map `ℝ^d → ℝ^N` for
`N ≤ (d + 1) l + k - 2 + (d - 1) (k - ε(k)) / 2 + (2^γ(d) - d - 1) (l - α(l)) / 2`; the condition is
multiplied by `2`. This holds for all `d ≥ 1`; in the text `d ≥ 5` and neither `d` nor `d + 1` is a
power of `2`. By `not_isRegularSkew_half` the number `α(l)` can be replaced by `ε(l)`, as in
Theorem 5.21 (6) there. -/
theorem not_isRegularSkew_half_digits (hd : 1 ≤ d)
    (hN : 2 * (N + 2) ≤ 2 * ((d + 1) * l + k) + (d - 1) * (k - k % 2) +
      (2 ^ (Nat.log 2 d + 1) - d - 1) * (l - (Nat.digits 2 l).sum)) :
    ¬∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N), IsRegularSkew k l f :=
  not_isRegularSkew_half hd (by
    obtain ⟨a, u, h1, h2, h3⟩ := exists_digits_eq l
    have h4 : (d - 1) * (k - k % 2) = 2 * ((d - 1) * (k / 2)) := by
      rw [show k - k % 2 = 2 * (k / 2) by omega]
      ring
    have h5 : (2 ^ (Nat.log 2 d + 1) - d - 1) * (l - (Nat.digits 2 l).sum) ≤
        2 * ((2 ^ (Nat.log 2 d + 1) - d - 1) * (l / 2)) := by
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    omega)

/-- **Theorem 5.22 (7)** of arXiv:2004.12350. Let `d ≥ 1` be even and not a power of `2`, and let
`2^γ(d) - d - 1 = 2^a z` with `z ≥ 1`. Then there is no `k`-regular-`l`-skew map `ℝ^d → ℝ^N` for
`N ≤ (d + 1) l + k - 2 + d (k - ε(k)) / 2 - α(k) + ε(k) +
(2^γ(d) - d - 1 + 2^a) (l - ε(l)) / 2 - 2^a α(l)`. In the text `z` is odd, `d ≥ 6` and `l ≥ 3`. -/
theorem not_isRegularSkew_even {a z : ℕ} (hd : 1 ≤ d) (hd2 : Even d) (hd' : ∀ t, d ≠ 2 ^ t)
    (hz : 1 ≤ z) (h : 2 ^ (Nat.log 2 d + 1) - d - 1 = 2 ^ a * z)
    (hN : N + 2 + (Nat.digits 2 k).sum + 2 ^ a * (Nat.digits 2 l).sum ≤
      (d + 1) * l + k + d * (k / 2) + k % 2 +
        (2 ^ (Nat.log 2 d + 1) - d - 1 + 2 ^ a) * (l / 2)) :
    ¬∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N), IsRegularSkew k l f :=
  not_isRegularSkew_of_lt hd (by
    have := even_le_regularBound hd2 hd' k
    have := half_add_le_skewBound hz h l
    omega)

/-! ### Complex regular maps (Theorem 5.26) -/

theorem finrank_real_complexSpace (N : ℕ) : finrank ℝ (EuclideanSpace ℂ (Fin N)) = 2 * N := by
  rw [finrank_real_of_complex, finrank_euclideanSpace_fin]

/-- A complex `k`-regular map `ℝ^d → ℂ^N` needs `2N ≥ regularBound d k`. -/
theorem not_isComplexRegular_of_lt (hd : 1 ≤ d) (hN : 2 * N < regularBound d k) :
    ¬∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin N), IsComplexRegular k f := by
  rintro ⟨f, hf⟩
  have : FiniteDimensional ℝ (EuclideanSpace ℂ (Fin N)) := .complexToReal _
  have h := hf.isRegular.regularBound_le finrank_euclideanSpace_fin hd
  rw [finrank_real_complexSpace] at h
  omega

/-- **Theorem 5.26** of arXiv:2004.12350 for `d` a power of `2`. There is no complex `k`-regular map
`ℝ^d → ℂ^N` for `N < (M + k) / 2`, `M = (d - 1) (k - α(k))`. -/
theorem not_isComplexRegular_two_pow (hd : d = 2 ^ t)
    (hN : 2 * N < (d - 1) * (k - (Nat.digits 2 k).sum) + k) :
    ¬∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin N), IsComplexRegular k f := by
  subst hd
  refine not_isComplexRegular_of_lt Nat.one_le_two_pow (hN.trans_eq ?_)
  rw [regularBound, Nat.log_pow one_lt_two, Nat.sub_self, zero_mul, add_zero]

/-- **Theorem 5.26** of arXiv:2004.12350 for general `d`. There is no complex `k`-regular map
`ℝ^d → ℂ^N` for `N < (M + k) / 2`, `M = (d - 1) (k - ε(k)) / 2`. This `M` is the degree in
Theorem 5.13 (2) there, which the proof in the text uses; the printed `M` is `(d - 1) (k - ε(k))`.
For `d = 5` and `k = 2` there is a complex `k`-regular map with `N = 4`
(`exists_isComplexRegular_two_iff`), and `(M + k) / 2` is `3` for this `M` and `5` for the printed
one. -/
theorem not_isComplexRegular_half (hd : 1 ≤ d) (hN : 2 * N < (d - 1) * (k / 2) + k) :
    ¬∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin N), IsComplexRegular k f :=
  not_isComplexRegular_of_lt hd (hN.trans_le (half_le_regularBound hd k))

/-! ### Complex skew maps (Theorem 5.28) -/

/-- A complex `l`-skew map `ℂ^d → ℂ^N` needs `2N + 1 ≥ skewBound (2d) l`. -/
theorem not_isComplexSkew_of_lt (hd : 1 ≤ d) (hN : 2 * N + 1 < skewBound (2 * d) l) :
    ¬∃ f : EuclideanSpace ℂ (Fin d) → EuclideanSpace ℂ (Fin N), IsComplexSkew l f := by
  rintro ⟨f, hf⟩
  have (n : ℕ) : FiniteDimensional ℝ (EuclideanSpace ℂ (Fin n)) := .complexToReal _
  have h := hf.isSkew.skewBound_le (finrank_real_complexSpace d) (by omega)
  rw [finrank_real_complexSpace] at h
  omega

theorem log_two_mul (hd : 1 ≤ d) : Nat.log 2 (2 * d) = Nat.log 2 d + 1 := by
  rw [mul_comm, Nat.log_mul_base one_lt_two (by omega)]

/-- **Theorem 5.28** of arXiv:2004.12350 for `l = 2`. There is no complex `2`-skew map `ℂ^d → ℂ^N`
for `2N + 3 < 4 (d + 1) + M`, `M = 2^{γ(d)+1} - 2d - 1`; the printed condition
`N ≤ d + (M - l - 2) / 2` is stronger than this one. -/
theorem not_isComplexSkew_two (hd : 1 ≤ d)
    (hN : 2 * N + 2 + 1 < 2 * (d + 1) * 2 + (2 ^ (Nat.log 2 d + 2) - 2 * d - 1)) :
    ¬∃ f : EuclideanSpace ℂ (Fin d) → EuclideanSpace ℂ (Fin N), IsComplexSkew 2 f :=
  not_isComplexSkew_of_lt hd (by
    have h := Nat.lt_pow_succ_log_self one_lt_two (2 * d)
    rw [skewBound_two]
    rw [log_two_mul hd] at h ⊢
    have h1 : 2 ^ (Nat.log 2 d + 1 + 1) = 2 ^ (Nat.log 2 d + 2) := rfl
    omega)

/-- **Theorem 5.28** of arXiv:2004.12350 for `d` a power of `2`. There is no complex `l`-skew map
`ℂ^d → ℂ^N` for `2N + l + 1 < 2 (d + 1) l + M`, `M = (2d - 1) (l - α(l))`; for `l ≥ 1` the printed
condition `N ≤ d + (M - l - 2) / 2` is stronger than this one. -/
theorem not_isComplexSkew_two_pow (hd : d = 2 ^ t)
    (hN : 2 * N + l + 1 < 2 * (d + 1) * l + (2 * d - 1) * (l - (Nat.digits 2 l).sum)) :
    ¬∃ f : EuclideanSpace ℂ (Fin d) → EuclideanSpace ℂ (Fin N), IsComplexSkew l f :=
  not_isComplexSkew_of_lt (by rw [hd]; exact Nat.one_le_two_pow) (by
    have h1 : 2 * d = 2 ^ (t + 1) := by rw [hd, pow_succ, mul_comm]
    have h2 : 2 * (d + 1) * l = (2 * d + 1) * l + l := by ring
    have h3 := skewBound_two_pow' (t + 1) l
    rw [← h1] at h3
    omega)

/-- **Theorem 5.28** of arXiv:2004.12350 for general `d`. There is no complex `l`-skew map
`ℂ^d → ℂ^N` for `2N + l + 1 < 2 (d + 1) l + M`, `M = (2^{γ(d)+1} - 2d - 1) (l - ε(l)) / 2`; for
`l ≥ 1` the printed condition `N ≤ d + (M - l - 2) / 2` is stronger than this one. This holds for
all `d ≥ 1`; in the text `d ≥ 3` is not a power of `2`. -/
theorem not_isComplexSkew_half (hd : 1 ≤ d)
    (hN : 2 * N + l + 1 < 2 * (d + 1) * l + (2 ^ (Nat.log 2 d + 2) - 2 * d - 1) * (l / 2)) :
    ¬∃ f : EuclideanSpace ℂ (Fin d) → EuclideanSpace ℂ (Fin N), IsComplexSkew l f :=
  not_isComplexSkew_of_lt hd (by
    have h1 := half_le_skewBound (2 * d) l
    have h2 : 2 * (d + 1) * l = (2 * d + 1) * l + l := by ring
    rw [log_two_mul hd] at h1
    have h3 : 2 ^ (Nat.log 2 d + 1 + 1) = 2 ^ (Nat.log 2 d + 2) := rfl
    rw [h3] at h1
    omega)

/-- **Theorem 5.28** of arXiv:2004.12350 in the printed form. Let `d, l ≥ 1`, and let `M` be
`2^{γ(d)+1} - 2d - 1` if `l = 2`, or `(2d - 1) (l - α(l))` if `d` is a power of `2`, or
`(2^{γ(d)+1} - 2d - 1) (l - ε(l)) / 2`. There is no complex `l`-skew embedding `ℂ^d → ℂ^N` for
`N ≤ d + (M - l - 2) / 2`. -/
theorem not_isComplexSkewEmbedding_of_le {M : ℕ} (hd : 1 ≤ d) (hl : 1 ≤ l)
    (hM : (l = 2 ∧ M = 2 ^ (Nat.log 2 d + 2) - 2 * d - 1) ∨
      ((∃ t, d = 2 ^ t) ∧ M = (2 * d - 1) * (l - (Nat.digits 2 l).sum)) ∨
        M = (2 ^ (Nat.log 2 d + 2) - 2 * d - 1) * (l / 2))
    (hN : 2 * N + l + 2 ≤ 2 * d + M) :
    ¬∃ f : EuclideanSpace ℂ (Fin d) → EuclideanSpace ℂ (Fin N), IsComplexSkewEmbedding l f := by
  rintro ⟨f, hf⟩
  have h1 : 2 * (d + 1) ≤ 2 * (d + 1) * l := Nat.le_mul_of_pos_right _ hl
  rcases hM with ⟨rfl, rfl⟩ | ⟨⟨t, ht⟩, rfl⟩ | rfl
  · exact not_isComplexSkew_two hd (by omega) ⟨f, hf.isComplexSkew hl⟩
  · exact not_isComplexSkew_two_pow ht (by omega) ⟨f, hf.isComplexSkew hl⟩
  · exact not_isComplexSkew_half hd (by omega) ⟨f, hf.isComplexSkew hl⟩

end TopComb.RegularMaps
