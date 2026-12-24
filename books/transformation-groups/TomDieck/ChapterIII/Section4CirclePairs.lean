module

public import TopComb.ClassifyingSpaces.CircleActions.PairSpecialization

/-!
# Chapter III, Section 4. (4.15) for pairs of circle spaces

T. tom Dieck, *Transformation Groups*, III.(4.15), p. 200, with a pair `(X, A)` in place of `X`, in
the case `p = 0`: the group is `G = S¹`. We use singular cohomology, and `H*_G(X, A)` is the
cohomology of the pair of Borel constructions with Milnor's countable join.

The hypothesis is that the localization theorem holds for `X^G ⊆ X` and for `A^G ⊆ A`: a power of
`t` annihilates the kernels and the cokernels of the restrictions. It follows from the hypotheses
of the localization theorem for coefficients in a field of characteristic zero (`K = ℚ` in the
book), in particular for `S¹`-complexes `X` and `A` of finite dimension and finite orbit type.

The isomorphism is one of modules over `K`. The products are recorded separately: `Θ` is
compatible with the products of `H*_G(X)` and `H*_G(X, A)` and with the relative cup product. The
`ℤ/2`-grading is recorded by the parity of the degrees. The fixed point set `A^G` is the subspace
`X^G ∩ A` of `X^G`.
-/

@[expose] public section

noncomputable section

open Set MulAction TopComb TopComb.CircleBorel TopComb.CirclePairs TopComb.CircleRelative
open scoped TensorProduct

namespace TomDieck

variable {K : Type} {X : Type} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  {A : SubMulAction Circle X}

section Hypotheses

variable [Field K] [CharZero K]

/-- **The localization theorem for** `X` **and** `A` (p. 200): if the fixed point sets of `X` and of
`A` are taut and the complement of `X^G` in `X` has finite subgroup type, then the restrictions
`H*_G(X; K) → H*_G(X^G; K)` and `H*_G(A; K) → H*_G(A^G; K)` are isomorphisms after inverting `t`. -/
theorem display_III_4_15_circle_pair_hypotheses [T2Space X]
    (hX : IsCircleTaut K (fixedSetSubMulAction Circle X))
    (hA : IsCircleTaut K (fixedSetSubMulAction Circle A))
    (hfin : IsFiniteSubgroupType (subMulActionCompl (fixedSetSubMulAction Circle X))) :
    IsCircleLocalIso K (fixedSetSubMulAction Circle X) ∧
      IsCircleLocalIso K (fixedSetSubMulAction Circle A) :=
  isCircleLocalIso_pair hX hA hfin

/-- **The localization theorem for** `X` **and** `A` (p. 200) for `S¹`-complexes: it suffices that
`X` and `A` are `S¹`-complexes of finite dimension and that `X` has finite orbit type. -/
theorem display_III_4_15_circle_pair_complex_hypotheses
    (L : GCWComplex Circle (univ : Set X)) {d : ℕ} (hd : L.skeletonLT d = univ)
    (M : GCWComplex Circle (univ : Set A)) {e : ℕ} (he : M.skeletonLT e = univ)
    (hfin : (range (stabilizer Circle : X → Subgroup Circle)).Finite) :
    IsCircleLocalIso K (fixedSetSubMulAction Circle X) ∧
      IsCircleLocalIso K (fixedSetSubMulAction Circle A) :=
  isCircleLocalIso_pair_of_complex K L hd M he hfin

end Hypotheses

section Pairs

variable [CommRing K]

section Localized

variable (hX : IsCircleLocalIso K (fixedSetSubMulAction Circle X))
  (hA : IsCircleLocalIso K (fixedSetSubMulAction Circle A))

include hX hA

/-- **The localization theorem used in (4.15)** (p. 200) for a pair: some power of the generator
`c ∈ H²(BG; K)` annihilates the kernel and the cokernel of the restriction
`H*_G(X, A; K) → H*_G(X^G, A^G; K)`. -/
theorem display_III_4_15_circle_pair_localization :
    ∃ r, (∀ x, borelPairPull K (CircleEuler.fixedInclusion X) (fixedInclusion_mem A) x = 0 →
      chern K ^ r • x = 0) ∧
    ∀ y, ∃ x, borelPairPull K (CircleEuler.fixedInclusion X) (fixedInclusion_mem A) x =
      chern K ^ r • y :=
  powerLocalIso_fixedPair hX hA

/-- **Display (4.15)** (p. 200) for a pair `(X, A)` and `p = 0`: there is an isomorphism
`H*_G(X, A; K) ⊗_{H*(BG; K)} K_η ≅ H*(X^G, A^G; K)`. It maps `x ⊗ 1` to `Θ(x)`, the restriction of
`x` to `H*_G(X^G, A^G; K) ≅ H*(X^G, A^G; K)[t]` evaluated at `t = 1`. -/
theorem display_III_4_15_circle_pair :
    ∃ e : (PairCohomology.Total K (CircleRelative.borel A) ⊗[BaseRing K] EtaModule K) ≃ₗ[K]
        PairCohomology.Total K (underlying (fixed A)),
      ∀ x, e (x ⊗ₜ 1) = pairSpecialization K A x :=
  exists_tensorPairEquiv hX hA

/-- **Display (4.15)** (p. 200) for a pair and `p = 0`, as a presentation: the homomorphism
`Θ : H*_G(X, A; K) → H*(X^G, A^G; K)` is surjective, and its kernel is `(c - 1) H*_G(X, A; K)`. -/
theorem display_III_4_15_circle_pair_kernel :
    Function.Surjective (pairSpecialization K A) ∧
      ∀ x, pairSpecialization K A x = 0 ↔ ∃ z, x = (chern K - 1) • z :=
  pairSpecialization_of_localIso hX hA

end Localized

/-- **Display (4.15)** (p. 200) for a pair, the graded algebras: `Θ(a x) = Θ(a) Θ(x)` for
`a ∈ H*_G(X; K)` and `x ∈ H*_G(X, A; K)`, the homomorphism `Θ` preserves the cup product of
`H*_G(X, A; K)`, and it preserves the parity of degrees. -/
theorem display_III_4_15_circle_pair_products :
    (∀ a x, pairSpecialization K A (pairCup K A a x) =
      fixedSpecialization K X a • pairSpecialization K A x) ∧
    (∀ x y, pairSpecialization K A (pairCup K A (pairForget K A x) y) =
      PairCohomology.forget K (underlying (fixed A)) (pairSpecialization K A x) •
        pairSpecialization K A y) ∧
    ∀ (n i : ℕ) (y : PairCohomology.Group K (CircleRelative.borel A) n), i % 2 ≠ n % 2 →
      pairSpecialization K A (PairCohomology.of n y) i = 0 :=
  ⟨pairSpecialization_cup, pairSpecialization_relative_cup,
    fun _ _ y hi ↦ pairSpecialization_parity y hi⟩

/-- **Display (4.15)** (p. 200) for pairs, naturality: the homomorphism `Θ` is natural for
equivariant maps `f : (X, A) → (Y, B)`. -/
theorem display_III_4_15_circle_pair_natural {Y : Type} [TopologicalSpace Y] [MulAction Circle Y]
    [ContinuousSMul Circle Y] {B : SubMulAction Circle Y} (f : EquivariantMap Circle X Y)
    (h : ∀ x ∈ A, f x ∈ B) (y : PairCohomology.Total K (CircleRelative.borel B)) :
    pairSpecialization K A (PairCohomology.map (borelPairMap f h) y) =
      PairCohomology.map (underlyingPairMap (A := fixed A) (B := fixed B) (fixedEquivariant f)
        fun x hx ↦ h x.1 hx) (pairSpecialization K B y) :=
  pairSpecialization_natural f h y

/-- **Display (4.15)** (p. 200) for pairs, the exact sequences: the homomorphisms `Θ` for `(X, A)`,
`X` and `A` are compatible with the maps `H*(X, A) → H*(X)` and with the connecting maps
`H*(A) → H*(X, A)`. -/
theorem display_III_4_15_circle_pair_sequences :
    (∀ x, PairCohomology.forget K (underlying (fixed A)) (pairSpecialization K A x) =
      fixedSpecialization K X (pairForget K A x)) ∧
    ∀ y, pairSpecialization K A (pairDelta K A y) = underlyingDelta K (fixed A)
      (cohomologyRingMap (TopCat.ofHom (fixedPairEquiv A).toContinuousMap)
        (fixedSpecialization K A y)) :=
  ⟨pairSpecialization_forget, pairSpecialization_delta⟩

end Pairs

/-- **Display (4.15)** (p. 200) for a pair of `S¹`-complexes of finite dimension, where `X` has
finite orbit type, and coefficients in a field of characteristic zero:
`H*_G(X, A; K) ⊗_{H*(BG; K)} K_η ≅ H*(X^G, A^G; K)`. -/
theorem display_III_4_15_circle_pair_complex [Field K] [CharZero K]
    (L : GCWComplex Circle (univ : Set X)) {d : ℕ} (hd : L.skeletonLT d = univ)
    (M : GCWComplex Circle (univ : Set A)) {e : ℕ} (he : M.skeletonLT e = univ)
    (hfin : (range (stabilizer Circle : X → Subgroup Circle)).Finite) :
    ∃ e : (PairCohomology.Total K (CircleRelative.borel A) ⊗[BaseRing K] EtaModule K) ≃ₗ[K]
        PairCohomology.Total K (underlying (fixed A)),
      ∀ x, e (x ⊗ₜ 1) = pairSpecialization K A x :=
  have h := isCircleLocalIso_pair_of_complex K L hd M he hfin
  exists_tensorPairEquiv h.1 h.2

end TomDieck
