module

public import TopComb.ClassifyingSpaces.OrbitDimension.LargeDegrees

/-!
# Chapter III, Section 6: the dimensions of the cohomology of `S^q ×_G X`

tom Dieck, *Transformation Groups*, Chapter III, (6.1)–(6.5), pp. 218–219: let `G = ℤ/p` and
`K = 𝔽_p` for a prime `p`, or `G = S¹` and `K = ℚ` for `p = 0`. Let `(X, A)` be a pair of finite
dimensional `G`-complexes such that `dim_K ⊕ Hⁱ(X, A; K)` is finite. For odd `q` let `S^q` be the
unit sphere of `ℂᵈ`, `q = 2 d - 1`, on which `G` acts by scalars. For `m` large and
`k = m - q + dim G` the book shows, with `A` suppressed from the notation:

* (6.2) `dim Hᵐ(S^q ×_G X) = dim Hᵐ(S^q ×_G X^G) + dim Hᵐ(S^q ×_G (X, X^G))`;
* (6.3) `dim Hᵐ(S^q ×_G X^G) = ∑_{k ≤ i} dim Hⁱ(X^G)`, for `p = 0` over the `i ≡ k` mod 2;
* (6.4) `dim Hᵐ(S^q ×_G X) ≤ ∑_{k ≤ i} dim Hⁱ(X)^G`, for `p = 0` over the `i ≡ k` mod 2;
* (6.5) `dim Hᵐ(S^q ×_G (X, X^G)) ≥ dim H^{k - dim G}(X/G, X^G)`.

**Setting.** A pair of `G`-complexes is a `G`-complex `X` with a subcomplex `A`, and the cohomology
is singular cohomology. The group `ℤ/p` acts on `S^q` by the multiplication with `e^{2πij/p}`
(`TopComb.OrbitDimension.Rotated`). The pair `S^q ×_G (X, A)` is `TopComb.OrbitPairs.balanced`, the
pair `(X^G, A^G)` is given by `TopComb.OrbitDimension.restr`, the pair `(X, X^G)`, with `A`, is
`(X, X^G ∪ A)`, and `(X/G, X^G)` is the pair of the orbit spaces `(X/G, (X^G ∪ A)/G)`. The integer
`k` can be negative. The cells of `X` have dimensions less than `e`.

* `p ≠ 0`: `display_III_6_2_prime`, `display_III_6_3_prime`, `display_III_6_4_prime`,
  `lemma_III_6_5_prime`;
* `p = 0`: `display_III_6_2_circle`, `display_III_6_3_circle`, `display_III_6_4_circle`,
  `lemma_III_6_5_circle`;
* (6.2)–(6.5) give (6.6), p. 220: `proposition_III_6_6_prime_of_displays`,
  `proposition_III_6_6_circle_of_displays`.
-/

@[expose] public section

noncomputable section

open Set MulAction Module TopComb TopComb.OrbitDimension TopComb.OrbitPairs
open TopComb.ElementaryLocalization (fixed)
open TopComb.PairLocalization (R)
open TopComb.RelativeDouble (pair orbitSet)
open TopComb.Volovikov.Periodicity (Cg)

namespace TomDieck

/-- The dimension of `Hⁿ(P; K)` for a pair `P` of spaces. -/
abbrev relativeCohomologyDim (K : Type) [Field K] (P : TopPair.{0}) (n : ℕ) : ℕ∞ :=
  rankENat K (R (ModuleCat.of K K) P n)

/-- The unit sphere `S^q` of `ℂᵈ`, `q = 2 d - 1`. -/
abbrev complexUnitSphere (d : ℕ) : Type := Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1

/-! ### The case `p ≠ 0` -/

section Prime

variable (p : ℕ) [Fact p.Prime] {X : Type} [TopologicalSpace X] [MulAction (Cg p) X]
  [ContinuousSMul (Cg p) X] {L : GCWComplex (Cg p) (univ : Set X)} {e : ℕ}
  {A : SubMulAction (Cg p) X} {d q m : ℕ} {k : ℤ}

/-- **Display (6.2)** (p. 219), `p ≠ 0`, for all odd `q` and all `m > 0` that are at least `e`. -/
theorem display_III_6_2_prime (he : L.skeletonLT e = univ) (hA : L.IsSubcomplex (A : Set X) ∅)
    (hq : q + 1 = 2 * d) (hm : 0 < m) (hem : e ≤ m) :
    relativeCohomologyDim (ZMod p) (balanced (Rotated p (complexUnitSphere d)) A) m =
      relativeCohomologyDim (ZMod p) (balanced (Rotated p (complexUnitSphere d))
          (restr (fixed (⊤ : Subgroup (Cg p)) X) A)) m +
        relativeCohomologyDim (ZMod p) (balanced (Rotated p (complexUnitSphere d))
          (unionSub (fixed (⊤ : Subgroup (Cg p)) X) A)) m :=
  rankENat_cyclic_split (ZMod p) p _ (ZMod.natCast_self p) finrank_euclideanSpace_fin (by omega) hm
    he hem hA

/-- **Display (6.3)** (p. 219), `p ≠ 0`: under the hypotheses (6.1) there is an `m₀` such that the
formula holds for all `m ≥ m₀` and all odd `q`, with `k = m - q`. -/
theorem display_III_6_3_prime (he : L.skeletonLT e = univ) (hA : L.IsSubcomplex (A : Set X) ∅)
    (hfin : ∑' i, relativeCohomologyDim (ZMod p) (pair (A : Set X)) i < ⊤) :
    ∃ m₀ : ℕ, ∀ (m d q : ℕ) (k : ℤ), m₀ ≤ m → q + 1 = 2 * d → k = m - q →
      relativeCohomologyDim (ZMod p) (balanced (Rotated p (complexUnitSphere d))
          (restr (fixed (⊤ : Subgroup (Cg p)) X) A)) m =
        ∑' i : {i : ℕ | k ≤ i}, relativeCohomologyDim (ZMod p)
          (pair (restr (fixed (⊤ : Subgroup (Cg p)) X) A :
            Set (fixed (⊤ : Subgroup (Cg p)) X))) i := by
  obtain ⟨m₀, h⟩ := exists_fixed_cyclic_eq_zero (ZMod p) p (ZMod.natCast_self p) he hA hfin
  refine ⟨m₀, fun m d q k hm hq hk ↦ ?_⟩
  exact (rankENat_cyclic_fixed (ZMod p) p _ (ZMod.natCast_self p) finrank_euclideanSpace_fin
    (by omega) m).trans (sum_degrees_eq_tsum (by omega) fun i hi ↦ h i (by omega))

/-- **Display (6.4)** (p. 219), `p ≠ 0`, for all `m` and all odd `q`, with `k = m - q` and the
invariants `Hⁱ(X, A)^G`. -/
theorem display_III_6_4_prime (hfin : ∑' i, relativeCohomologyDim (ZMod p) (pair (A : Set X)) i < ⊤)
    (hq : q + 1 = 2 * d) (hk : k = m - q) :
    relativeCohomologyDim (ZMod p) (balanced (Rotated p (complexUnitSphere d)) A) m ≤
      ∑' i : {i : ℕ | k ≤ i},
        rankENat (ZMod p) (invariants (ModuleCat.of (ZMod p) (ZMod p)) A i) :=
  (rankENat_cyclic_le (ZMod p) p _ finrank_euclideanSpace_fin (by omega) m
    (finite_of_tsum_lt_top (ZMod p) hfin)).trans
      (sum_degrees_le_tsum (f := fun i ↦ rankENat (ZMod p) (invariants _ A i)) (by omega))

/-- **Lemma (6.5)** (p. 219), `p ≠ 0`, for all odd `q`, all `m` with `e ≤ m + 1` and `i = k`,
`k = m - q ≥ 0`. -/
theorem lemma_III_6_5_prime (he : L.skeletonLT e = univ) (hA : L.IsSubcomplex (A : Set X) ∅)
    (hq : q + 1 = 2 * d) (hem : e ≤ m + 1) (hk : k = m - q) {i : ℕ} (hi : i = k) :
    relativeCohomologyDim (ZMod p)
        (pair (orbitSet (unionSub (fixed (⊤ : Subgroup (Cg p)) X) A))) i ≤
      relativeCohomologyDim (ZMod p) (balanced (Rotated p (complexUnitSphere d))
        (unionSub (fixed (⊤ : Subgroup (Cg p)) X) A)) m :=
  le_rankENat_cyclic (ZMod p) p _ finrank_euclideanSpace_fin (by omega) (by omega) he hem
    (isSubcomplex_unionSub hA ⊤) fun _ h ↦ Or.inl h

/-- **Proposition (6.6)** (p. 220), `p ≠ 0`, for pairs of complexes, from (6.2)–(6.5): for all
`k ≥ 0`, `dim Hᵏ(X/G, A/G ∪ X^G) + ∑_{k ≤ i} dim Hⁱ(X^G, A^G) ≤ ∑_{k ≤ i} dim Hⁱ(X, A)^G`. -/
theorem proposition_III_6_6_prime_of_displays (he : L.skeletonLT e = univ)
    (hA : L.IsSubcomplex (A : Set X) ∅)
    (hfin : ∑' i, relativeCohomologyDim (ZMod p) (pair (A : Set X)) i < ⊤) (k : ℕ) :
    relativeCohomologyDim (ZMod p)
          (pair (orbitSet (unionSub (fixed (⊤ : Subgroup (Cg p)) X) A))) k +
        ∑' i : {i : ℕ | (k : ℤ) ≤ i}, relativeCohomologyDim (ZMod p)
          (pair (restr (fixed (⊤ : Subgroup (Cg p)) X) A :
            Set (fixed (⊤ : Subgroup (Cg p)) X))) i ≤
      ∑' i : {i : ℕ | (k : ℤ) ≤ i},
        rankENat (ZMod p) (invariants (ModuleCat.of (ZMod p) (ZMod p)) A i) :=
  orbit_add_fixed_le_cyclic (ZMod p) p (ZMod.natCast_self p) he hA hfin k

end Prime

/-! ### The case `p = 0` -/

section CircleCase

variable {X : Type} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  {L : GCWComplex Circle (univ : Set X)} {e : ℕ} {A : SubMulAction Circle X} {d q m : ℕ} {k : ℤ}

/-- **Display (6.2)** (p. 219), `p = 0`, for all odd `q` and all `m > 0` that are at least `e`. -/
theorem display_III_6_2_circle (he : L.skeletonLT e = univ) (hA : L.IsSubcomplex (A : Set X) ∅)
    (hq : q + 1 = 2 * d) (hm : 0 < m) (hem : e ≤ m) :
    relativeCohomologyDim ℚ (balanced (complexUnitSphere d) A) m =
      relativeCohomologyDim ℚ (balanced (complexUnitSphere d)
          (restr (fixed (⊤ : Subgroup Circle) X) A)) m +
        relativeCohomologyDim ℚ (balanced (complexUnitSphere d)
          (unionSub (fixed (⊤ : Subgroup Circle) X) A)) m :=
  rankENat_circle_split ℚ _ finrank_euclideanSpace_fin (by omega) hm he hem hA

/-- **Display (6.3)** (p. 219), `p = 0`: under the hypotheses (6.1) there is an `m₀` such that the
formula holds for all `m ≥ m₀` and all odd `q`, with `k = m - q + 1`. -/
theorem display_III_6_3_circle (he : L.skeletonLT e = univ) (hA : L.IsSubcomplex (A : Set X) ∅)
    (hfin : ∑' i, relativeCohomologyDim ℚ (pair (A : Set X)) i < ⊤) :
    ∃ m₀ : ℕ, ∀ (m d q : ℕ) (k : ℤ), m₀ ≤ m → q + 1 = 2 * d → k = m - q + 1 →
      relativeCohomologyDim ℚ (balanced (complexUnitSphere d)
          (restr (fixed (⊤ : Subgroup Circle) X) A)) m =
        ∑' i : {i : ℕ | k ≤ i ∧ k ≡ i [ZMOD 2]}, relativeCohomologyDim ℚ
          (pair (restr (fixed (⊤ : Subgroup Circle) X) A :
            Set (fixed (⊤ : Subgroup Circle) X))) i := by
  obtain ⟨m₀, h⟩ := exists_fixed_circle_eq_zero ℚ he hA hfin
  refine ⟨m₀, fun m d q k hm hq hk ↦ ?_⟩
  exact (rankENat_fixed_eq_sum ℚ _ finrank_euclideanSpace_fin (by omega) m).trans
    (sum_even_degrees_eq_tsum (by omega) fun i hi ↦ h i (by omega))

/-- **Display (6.4)** (p. 219), `p = 0`, for all spaces, all `m` and all odd `q`, with
`k = m - q + 1`. -/
theorem display_III_6_4_circle (hq : q + 1 = 2 * d) (hk : k = m - q + 1) :
    relativeCohomologyDim ℚ (balanced (complexUnitSphere d) A) m ≤
      ∑' i : {i : ℕ | k ≤ i ∧ k ≡ i [ZMOD 2]}, relativeCohomologyDim ℚ (pair (A : Set X)) i :=
  (rankENat_balanced_le_sum ℚ _ A finrank_euclideanSpace_fin (by omega) m).trans
    (sum_even_degrees_le_tsum
      (f := fun i ↦ relativeCohomologyDim ℚ (pair (A : Set X)) i) (by omega))

/-- **Lemma (6.5)** (p. 219), `p = 0`, for all odd `q`, all `m` with `e ≤ m + 1` and `i = k - 1`,
`k = m - q + 1 ≥ 1`. -/
theorem lemma_III_6_5_circle (he : L.skeletonLT e = univ) (hA : L.IsSubcomplex (A : Set X) ∅)
    (hq : q + 1 = 2 * d) (hem : e ≤ m + 1) (hk : k = m - q + 1) {i : ℕ} (hi : i = k - 1) :
    relativeCohomologyDim ℚ (pair (orbitSet (unionSub (fixed (⊤ : Subgroup Circle) X) A))) i ≤
      relativeCohomologyDim ℚ (balanced (complexUnitSphere d)
        (unionSub (fixed (⊤ : Subgroup Circle) X) A)) m :=
  le_rankENat_circle ℚ _ finrank_euclideanSpace_fin (by omega) (by omega) he hem hA

/-- **Proposition (6.6)** (p. 220), `p = 0`, for pairs of complexes, from (6.2)–(6.5): for all
`k ≥ 0`, `dim H^{k-1}(X/G, A/G ∪ X^G) + ∑ dim Hⁱ(X^G, A^G) ≤ ∑ dim Hⁱ(X, A)`, with the sums over the
`i ≥ k`, `i ≡ k` mod 2. The first part has `k + 1` in place of `k`, the second part is the case
`k = 0`, in which the first term is zero. -/
theorem proposition_III_6_6_circle_of_displays (he : L.skeletonLT e = univ)
    (hA : L.IsSubcomplex (A : Set X) ∅)
    (hfin : ∑' i, relativeCohomologyDim ℚ (pair (A : Set X)) i < ⊤) :
    (∀ k : ℕ, relativeCohomologyDim ℚ
          (pair (orbitSet (unionSub (fixed (⊤ : Subgroup Circle) X) A))) k +
        ∑' i : {i : ℕ | ((k + 1 : ℕ) : ℤ) ≤ i ∧ ((k + 1 : ℕ) : ℤ) ≡ i [ZMOD 2]},
          relativeCohomologyDim ℚ (pair (restr (fixed (⊤ : Subgroup Circle) X) A :
            Set (fixed (⊤ : Subgroup Circle) X))) i ≤
      ∑' i : {i : ℕ | ((k + 1 : ℕ) : ℤ) ≤ i ∧ ((k + 1 : ℕ) : ℤ) ≡ i [ZMOD 2]},
        relativeCohomologyDim ℚ (pair (A : Set X)) i) ∧
    ∑' i : {i : ℕ | ((0 : ℕ) : ℤ) ≤ i ∧ ((0 : ℕ) : ℤ) ≡ i [ZMOD 2]},
        relativeCohomologyDim ℚ (pair (restr (fixed (⊤ : Subgroup Circle) X) A :
          Set (fixed (⊤ : Subgroup Circle) X))) i ≤
      ∑' i : {i : ℕ | ((0 : ℕ) : ℤ) ≤ i ∧ ((0 : ℕ) : ℤ) ≡ i [ZMOD 2]},
        relativeCohomologyDim ℚ (pair (A : Set X)) i :=
  orbit_add_fixed_le_circle ℚ he hA hfin

end CircleCase

end TomDieck
