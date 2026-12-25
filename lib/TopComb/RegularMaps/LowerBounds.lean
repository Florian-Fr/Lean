module

public import TopComb.RegularMaps.BinaryDigits
public import TopComb.RegularMaps.DimensionBounds
public import TopComb.WreathSquare.TowerClasses

/-!
# Lower bounds for the dimension of regular and skew maps

Let `d = 2^t + e` with `0 ≤ e < 2^t`, and write `α(k)` for the number of ones in the binary
expansion of `k` and `ε(k) = k mod 2`. For maps from `ℝ^d` to `ℝ^N`:

* `RegularMaps.le_finrank_of_isRegular`: a `k`-regular map needs
  `N ≥ (d - e - 1) (k - α(k)) + e (α(k) - ε(k)) + k`;
* `RegularMaps.le_finrank_of_isSkew`: an `ℓ`-skew map needs
  `N + 1 ≥ (d - 2e - 1) (ℓ - α(ℓ)) + (d + 1) ℓ`;
* `RegularMaps.le_finrank_of_isRegularSkew`: a `k`-regular-`ℓ`-skew map needs
  `N + 1 ≥ (d - e - 1) (k - α(k)) + e (α(k) - ε(k)) + (d - 2e - 1) (ℓ - α(ℓ)) + (d + 1) ℓ + k`.

This is Theorem 6.16 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler,
*Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350, in the printed form
`RegularMaps.not_isRegular`, `RegularMaps.not_isSkew`, `RegularMaps.not_isRegularSkew`, and for
smooth embeddings `RegularMaps.not_isSkewEmbedding`, `RegularMaps.not_isRegularSkewEmbedding`. Skew
maps are only assumed to be continuously differentiable, and neither injectivity nor an embedding is
assumed.

For `k = ∑ 2^m` the proof uses the external sum of the bundles `ξ_m` over the iterated spaces
`WreathTower (d - 1) m`, whose dual classes are bounded from below in `WreathSquare/TowerClasses`.
-/

@[expose] public section

noncomputable section

open Module
open TopComb.ProjectionBundle TopComb.WreathTower

namespace TopComb.RegularMaps

variable {d t e : ℕ}

/-- The lower bound for the degree of a nonzero dual class of a bundle for `k` points. This is the
first part of Corollary 6.14 of arXiv:2004.12350, for the external sum of the bundles `ξ_m`,
`k = ∑ 2^m`, instead of the bundle over the configuration space. -/
theorem hasDualBundle_regular (hd : d = 2 ^ t + e) (he : e < 2 ^ t) (k : ℕ) :
    HasDualBundle (EuclideanSpace ℝ (Fin d)) 1 k
      ((d - e - 1) * (k - (Nat.digits 2 k).sum) + e * ((Nat.digits 2 k).sum - k % 2)) := by
  obtain ⟨c, rfl⟩ : ∃ c, d = c + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have h1 : ∀ m, HasDualBundle (EuclideanSpace ℝ (Fin (c + 1))) 1 (2 ^ m)
      (c * (2 ^ m - 1) - 2 * (2 ^ (m - 1) - 1) * e) := fun m => by
    obtain ⟨a, ha, -, h0⟩ := exists_dualSW_bundle_ne_zero hd he m
    exact ⟨WreathTower c m, Ambient c m, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, bundle c m, hasRank_bundle c m, hasPointMaps_bundle c m,
      HasRank.hasDualClassFrom_copies_one.2 ⟨a, ha, h0⟩⟩
  have h2 := HasDualBundle.list_sum h1 k.bitIndices
  rw [Nat.sum_map_two_pow_bitIndices] at h2
  refine h2.mono ?_
  rw [show c + 1 - e - 1 = c - e by omega]
  exact le_sum_regular (by omega) k

/-- The lower bound for the degree of a nonzero dual class of `d + 1` copies of a bundle for `ℓ`
points; compare the second part of Corollary 6.14 of arXiv:2004.12350. -/
theorem hasDualBundle_skew (hd : d = 2 ^ t + e) (he : e < 2 ^ t) (l : ℕ) :
    HasDualBundle (EuclideanSpace ℝ (Fin d)) (d + 1) l
      ((d - 2 * e - 1) * (l - (Nat.digits 2 l).sum)) := by
  obtain ⟨c, rfl⟩ : ∃ c, d = c + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have h1 : ∀ m, HasDualBundle (EuclideanSpace ℝ (Fin (c + 1))) (c + 1 + 1) (2 ^ m)
      (c * (2 ^ m - 1) - 2 * (2 ^ m - 1) * e) := fun m => by
    obtain ⟨a, ha, -, h0⟩ := exists_dualSW_copies_bundle_ne_zero hd he m
    exact ⟨WreathTower c m, Ambient c m, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, bundle c m, hasRank_bundle c m, hasPointMaps_bundle c m, ⟨a, ha, h0⟩⟩
  have h2 := HasDualBundle.list_sum h1 l.bitIndices
  rw [Nat.sum_map_two_pow_bitIndices] at h2
  refine h2.mono ?_
  rw [show c + 1 - 2 * e - 1 = c - 2 * e by omega]
  exact le_sum_skew c e l

section General

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **The dimension of regular maps.** Let `dim E = d = 2^t + e` with `e < 2^t`. If there is a
`k`-regular map `E → W`, then `dim W ≥ (d - e - 1) (k - α(k)) + e (α(k) - ε(k)) + k`, where `α(k)`
is the sum of the binary digits of `k` and `ε(k) = k mod 2`. This is Theorem 6.16 (1) of P. V. M.
Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler, *Equivariant cohomology of
configuration spaces mod 2* (2021), arXiv:2004.12350. -/
theorem le_finrank_of_isRegular (hE : finrank ℝ E = d) (hd : d = 2 ^ t + e) (he : e < 2 ^ t)
    {k : ℕ} {f : E → W} (hf : IsRegular k f) :
    (d - e - 1) * (k - (Nat.digits 2 k).sum) + e * ((Nat.digits 2 k).sum - k % 2) + k ≤
      finrank ℝ W := by
  have h := (hasDualBundle_regular hd he k).le_finrank_of_isRegular
    (hf.comp_equiv (ContinuousLinearEquiv.ofFinrankEq (finrank_euclideanSpace_fin.trans hE.symm))
      (ContinuousLinearEquiv.ofFinrankEq (F := EuclideanSpace ℝ (Fin (finrank ℝ W)))
        finrank_euclideanSpace_fin.symm))
  rwa [finrank_euclideanSpace_fin] at h

/-- **The dimension of regular-skew maps.** Let `dim E = d = 2^t + e` with `e < 2^t`. If there is a
`k`-regular-`ℓ`-skew map `E → W`, then `dim W + 1` is at least
`(d - e - 1) (k - α(k)) + e (α(k) - ε(k)) + (d - 2e - 1) (ℓ - α(ℓ)) + (d + 1) ℓ + k`. This is
Theorem 6.16 (3) of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler,
*Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350. -/
theorem le_finrank_of_isRegularSkew (hE : finrank ℝ E = d) (hd : d = 2 ^ t + e) (he : e < 2 ^ t)
    {k l : ℕ} {f : E → W} (hf : IsRegularSkew k l f) :
    (d - e - 1) * (k - (Nat.digits 2 k).sum) + e * ((Nat.digits 2 k).sum - k % 2) +
      (d - 2 * e - 1) * (l - (Nat.digits 2 l).sum) + (d + 1) * l + k ≤ finrank ℝ W + 1 := by
  have h := (hasDualBundle_regular hd he k).le_finrank_of_isRegularSkew (by omega)
    (hasDualBundle_skew hd he l)
    (hf.comp_equiv (ContinuousLinearEquiv.ofFinrankEq (finrank_euclideanSpace_fin.trans hE.symm))
      (ContinuousLinearEquiv.ofFinrankEq (F := EuclideanSpace ℝ (Fin (finrank ℝ W)))
        finrank_euclideanSpace_fin.symm))
  rw [finrank_euclideanSpace_fin] at h
  omega

/-- **The dimension of skew maps.** Let `dim E = d = 2^t + e` with `e < 2^t`. If there is an
`ℓ`-skew map `E → W`, then `dim W + 1 ≥ (d - 2e - 1) (ℓ - α(ℓ)) + (d + 1) ℓ`, where `α(ℓ)` is the
sum of the binary digits of `ℓ`. This is Theorem 6.16 (2) of P. V. M. Blagojević, F. R. Cohen, M. C.
Crabb, W. Lück and G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021),
arXiv:2004.12350. -/
theorem le_finrank_of_isSkew (hE : finrank ℝ E = d) (hd : d = 2 ^ t + e) (he : e < 2 ^ t)
    {l : ℕ} {f : E → W} (hf : IsSkew l f) :
    (d - 2 * e - 1) * (l - (Nat.digits 2 l).sum) + (d + 1) * l ≤ finrank ℝ W + 1 := by
  simpa using le_finrank_of_isRegularSkew hE hd he (isRegularSkew_zero_iff.2 hf)

end General

/-! ### The printed form -/

section Printed

variable {N k l : ℕ}

/-- **Theorem 6.16 (1)** of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M.
Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350. Let
`d = 2^t + e`, `t ≥ 1`, `0 ≤ e < 2^t` and `k ≥ 1`. There is no `k`-regular map `ℝ^d → ℝ^N` if
`N ≤ (d - e - 1) (k - α(k)) + e (α(k) - ε(k)) + k - 1`. -/
theorem not_isRegular (_ht : 1 ≤ t) (he : e < 2 ^ t) (hd : d = 2 ^ t + e) (hk : 1 ≤ k)
    (hN : N ≤ (d - e - 1) * (k - (Nat.digits 2 k).sum) +
      e * ((Nat.digits 2 k).sum - k % 2) + k - 1) :
    ¬∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N), IsRegular k f := by
  rintro ⟨f, hf⟩
  have h := le_finrank_of_isRegular finrank_euclideanSpace_fin hd he hf
  rw [finrank_euclideanSpace_fin] at h
  omega

/-- **Theorem 6.16 (2)** of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M.
Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350, for
continuously differentiable maps. Let `d = 2^t + e`, `t ≥ 1`, `0 ≤ e < 2^t` and `ℓ ≥ 1`. There is no
`ℓ`-skew map `ℝ^d → ℝ^N` if `N ≤ (d - 2e - 1) (ℓ - α(ℓ)) + (d + 1) ℓ - 2`. -/
theorem not_isSkew (_ht : 1 ≤ t) (he : e < 2 ^ t) (hd : d = 2 ^ t + e) (hl : 1 ≤ l)
    (hN : N ≤ (d - 2 * e - 1) * (l - (Nat.digits 2 l).sum) + (d + 1) * l - 2) :
    ¬∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N), IsSkew l f := by
  rintro ⟨f, hf⟩
  have h := le_finrank_of_isSkew finrank_euclideanSpace_fin hd he hf
  rw [finrank_euclideanSpace_fin] at h
  have : d + 1 ≤ (d + 1) * l := Nat.le_mul_of_pos_right _ hl
  have : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  omega

/-- **Theorem 6.16 (3)** of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M.
Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350, for
continuously differentiable maps. Let `d = 2^t + e`, `t ≥ 1`, `0 ≤ e < 2^t` and `k, ℓ ≥ 1`. There is
no `k`-regular-`ℓ`-skew map `ℝ^d → ℝ^N` if
`N ≤ (d - e - 1) (k - α(k)) + e (α(k) - ε(k)) + (d - 2e - 1) (ℓ - α(ℓ)) + (d + 1) ℓ + k - 2`. -/
theorem not_isRegularSkew (_ht : 1 ≤ t) (he : e < 2 ^ t) (hd : d = 2 ^ t + e) (hk : 1 ≤ k)
    (hl : 1 ≤ l) (hN : N ≤ (d - e - 1) * (k - (Nat.digits 2 k).sum) +
      e * ((Nat.digits 2 k).sum - k % 2) + (d - 2 * e - 1) * (l - (Nat.digits 2 l).sum) +
        (d + 1) * l + k - 2) :
    ¬∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N), IsRegularSkew k l f := by
  rintro ⟨f, hf⟩
  have h := le_finrank_of_isRegularSkew finrank_euclideanSpace_fin hd he hf
  rw [finrank_euclideanSpace_fin] at h
  have : d + 1 ≤ (d + 1) * l := Nat.le_mul_of_pos_right _ hl
  omega

/-- Theorem 6.16 (2) of arXiv:2004.12350 for smooth embeddings, with affinely independent tangent
spaces as in Definition 5.15 there. -/
theorem not_isSkewEmbedding (ht : 1 ≤ t) (he : e < 2 ^ t) (hd : d = 2 ^ t + e) (hl : 1 ≤ l)
    (hN : N ≤ (d - 2 * e - 1) * (l - (Nat.digits 2 l).sum) + (d + 1) * l - 2) :
    ¬∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N), IsSkewEmbedding l f :=
  fun ⟨f, hf⟩ => not_isSkew ht he hd hl hN ⟨f, hf.isSkew hl⟩

/-- Theorem 6.16 (3) of arXiv:2004.12350 for smooth embeddings, with affinely independent points and
tangent spaces as in Definition 5.19 there. -/
theorem not_isRegularSkewEmbedding (ht : 1 ≤ t) (he : e < 2 ^ t) (hd : d = 2 ^ t + e) (hk : 1 ≤ k)
    (hl : 1 ≤ l) (hN : N ≤ (d - e - 1) * (k - (Nat.digits 2 k).sum) +
      e * ((Nat.digits 2 k).sum - k % 2) + (d - 2 * e - 1) * (l - (Nat.digits 2 l).sum) +
        (d + 1) * l + k - 2) :
    ¬∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N), IsRegularSkewEmbedding k l f :=
  fun ⟨f, hf⟩ => not_isRegularSkew ht he hd hk hl hN ⟨f, hf.isRegularSkew (by omega)⟩

end Printed

end TopComb.RegularMaps
