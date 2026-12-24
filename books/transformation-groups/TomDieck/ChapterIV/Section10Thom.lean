module

public import TopComb.KTheory.EquivariantThom.ComplexRepresentations
public import TopComb.KTheory.EquivariantThom.PairThom

/-!
# Chapter IV, Section 10. The suspension isomorphisms of `K_G` for complex representations

T. tom Dieck, *Transformation Groups*, p. 291, uses that equivariant K-theory is part of a stable
equivariant cohomology theory. For a finite group `G` this file has the suspension isomorphisms
`K̃_G(Y) ≅ K̃_G(S^V ∧ Y)` for the complex representations `V`, the Thom isomorphisms for the trivial
bundles with fibre `V`.

* `V : ComplexRep G` is a complex representation on a finite-dimensional normed space, as in
  Section II.6, and `S^V = OnePoint V` is its one-point compactification.
* `complexBottK V ∈ K_G(S^V)` is the Bott class `b_V`. Its pullback to the projective completion
  `P(V ⊕ ℂ)` is `∑ᵢ (-1)ⁱ [Λⁱ V] [Lⁱ]`, for the conjugate `L` of the tautological line bundle.
* For pairs `P = (X, A)` and the degrees `m ∈ ℤ`, `V` is a unitary representation, and
  `repIntegralK V m P` is the group `K̃_G^m(S^V ∧ X/A)`, with the conventions for
  `K_G^m(X, A) = integralK m P` of `TomDieck.definition_IV_10_21_integral`.

Compare M. F. Atiyah, *Bott periodicity and the index of elliptic operators*, Quart. J. Math. 19
(1968), 113–140, and G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §3.
-/

@[expose] public section

noncomputable section

namespace TomDieck

open CategoryTheory TauCeti TopComb TopComb.BurnsideRing TopComb.PointedGSpace
open TopComb.EquivariantThom TopComb.ExteriorCharacters

universe u v w

section Representation

variable {G : Type u} [Group G] [Finite G] (V : ComplexRep G)

/-- For **IV, Section 10**, p. 291: the restrictions of **the Bott class** `b_V ∈ K_G(S^V)`. Its
restriction to `∞` is zero, so that `b_V` is an element of `K̃_G(S^V)`, and its restriction to the
fixed point `0` is **the Euler class** `λ₋₁(V) = ∑ᵢ (-1)ⁱ [Λⁱ V]` in `R(G)`. The restrictions are
stated for the constant maps `X → S^V`; for a point `X` the group `K_G(X)` is `R(G)`. -/
theorem bott_class_IV_10_thom (X : Type v) [TopologicalSpace X] [MulAction G X] :
    pullContinuousK (constInfty V X) continuous_const (complexBottK V) = 0 ∧
      pullContinuousK (constZero V X) continuous_const (complexBottK V) =
        productBundleK G X (lambda (FDRep.of (Representation.ofDistribMulAction ℂ G V))) :=
  ⟨pull_infty_complexBottK V X, pull_origin_complexBottK V X⟩

/-- For **IV, Section 10**, p. 291, **the Thom isomorphism** `K̃_G(Y) ≅ K̃_G(S^V ∧ Y)` for a complex
representation `V` of a finite group `G` and a pointed compact Hausdorff `G`-space `Y`. It is linear
over `R(G)`, and it is the product with the Bott class: the pullback of the image of `y` along
`Y × S^V → S^V ∧ Y` is `y × b_V`, and this pullback is injective. -/
theorem thom_isomorphism_IV_10 {Y : PointedGSpace.{v} G} (hY : IsCompactT2 Y) :
    (∃ e : reducedContinuousK Y ≃ₗ[repRing ℂ G] reducedContinuousK ((suspension V).obj Y),
      (∀ y, e y = complexThom V hY y) ∧
      ∀ y, pullContinuousK (repQuot V Y) (continuous_repQuot V Y) (e y).1 =
        pullContinuousK (baseFst G Y (OnePoint V)) continuous_baseFst y.1 *
          pullContinuousK (baseSnd G Y (OnePoint V)) continuous_baseSnd (complexBottK V)) ∧
    ∀ z z' : reducedContinuousK ((suspension V).obj Y),
      pullContinuousK (repQuot V Y) (continuous_repQuot V Y) z.1 =
        pullContinuousK (repQuot V Y) (continuous_repQuot V Y) z'.1 → z = z' :=
  ⟨⟨complexThom V hY, fun _ ↦ rfl, pull_complexThom V hY⟩,
    fun _ _ ↦ pull_repQuot_complex_injective hY⟩

/-- For **IV, Section 10**, p. 291: the Thom isomorphism is linear over `K_G(Y)`. On `Y × S^V` the
image of `a y` is the product of `a` and the image of `y`. -/
theorem thom_isomorphism_IV_10_linear {Y : PointedGSpace.{v} G} (hY : IsCompactT2 Y)
    (a : ContinuousK G Y) (y y' : reducedContinuousK Y) (h : y'.1 = a * y.1) :
    pullContinuousK (repQuot V Y) (continuous_repQuot V Y) (complexThom V hY y').1 =
      pullContinuousK (baseFst G Y (OnePoint V)) continuous_baseFst a *
        pullContinuousK (repQuot V Y) (continuous_repQuot V Y) (complexThom V hY y).1 := by
  rw [pull_complexThom, pull_complexThom, h, map_mul, mul_assoc]

/-- For **IV, Section 10**, p. 291: the Thom isomorphisms are natural for pointed `G`-maps. -/
theorem thom_isomorphism_IV_10_natural {Y Y' : PointedGSpace.{v} G} (hY : IsCompactT2 Y)
    (hY' : IsCompactT2 Y') (f : Y ⟶ Y') (y : reducedContinuousK Y') :
    complexThom V hY (reducedKMap f y) =
      reducedKMap ((suspension V).map f) (complexThom V hY' y) :=
  complexThom_natural V hY hY' f y

/-- For **IV, Section 10**, p. 291: the composition of the Thom isomorphism with the restriction
along `Y = S⁰ ∧ Y → S^V ∧ Y`, `y ↦ 0 ∧ y`, is the multiplication with the Euler class
`λ₋₁(V) ∈ R(G)`. -/
theorem euler_class_IV_10_thom {Y : PointedGSpace.{v} G} (hY : IsCompactT2 Y)
    (y : reducedContinuousK Y) :
    reducedKMap (zeroSection V Y) (complexThom V hY y) =
      lambda (FDRep.of (Representation.ofDistribMulAction ℂ G V)) • y :=
  reducedKMap_zeroSection_complexThom V hY y

/-- For **IV(10.22), Exercise 7**: for a representation `V` without trivial direct summand the class
`λ₋₁(V)` of `TomDieck.euler_class_IV_10_thom` is an element of the set `S ⊂ R(G)` of Euler classes
in `TomDieck.exercise_IV_10_22_7`. -/
theorem euler_class_IV_10_22_7 (hV : ∀ v : V, (∀ g : G, g • v = v) → v = 0) :
    lambda (FDRep.of (Representation.ofDistribMulAction ℂ G V)) ∈ eulerSubmonoid ℂ G :=
  ⟨FDRep.of (Representation.ofDistribMulAction ℂ G V), hV, rfl⟩

/-- For **IV, Section 10**, p. 291: each complex representation is isomorphic to a unitary
representation, so that the statements below for unitary representations apply to it. -/
theorem unitary_model_IV_10 : ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℂ W)
    (_ : DistribMulAction G W) (_ : SMulCommClass G ℂ W) (_ : IsIsometricSMul G W)
    (e : V ≃ₗ[ℂ] W), ∀ (g : G) (x : V), e (g • x) = g • e x :=
  ⟨UnitaryModel V, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    UnitaryModel.equiv V, UnitaryModel.equiv_smul V⟩

end Representation

section Unitary

variable {G : Type u} [Group G] [TopologicalSpace G] [Finite G] (V : Type) [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V]
  [IsIsometricSMul G V]

omit [TopologicalSpace G] in
/-- For **IV, Section 10**, p. 291: the pullback of the Bott class `b_V` of a unitary representation
along the map `P(V ⊕ ℂ) → S^V` which collapses `P(V)` is `∑ᵢ (-1)ⁱ [Λⁱ V] [Lᵢ]`, where `Lᵢ` is the
`i`-th power of the conjugate of the tautological line bundle. -/
theorem bott_class_IV_10_projective :
    pullContinuousK (chartHom G V) continuous_chartHom (repBottK G V) =
      ∑ i ∈ Finset.range (Module.finrank ℂ V + 1), (-1) ^ i *
        (productBundleK G _ (SplitK0.of (power (repObj G V) i)) *
          SplitK0.of (lineBundle G (ExtRep V) i)) :=
  pull_chartHom_repBottK

/-- For **IV, Section 10**, p. 291: the Thom isomorphism `K_G(X) ≅ K̃_G(S^V ∧ X₊)` for a compact
Hausdorff `G`-space `X` without base point. The pullback of the image of `a` along
`X × S^V → S^V ∧ X₊` is `a × b_V`. -/
theorem thom_isomorphism_IV_10_space (X : Type u) [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] [CompactSpace X] [T2Space X] :
    ∃ e : ContinuousK G X ≃ₗ[repRing ℂ G]
        reducedContinuousK ((suspension V).obj (GTopPair.ofSpace X : GTopPair G).quotSpace),
      ∀ a, pullContinuousK (prodMap (OnePoint V) (inclQuot (G := G) X))
          (continuous_prodMap _ (isClopenDecomposition_quotSpace X).left.continuous)
          (pullContinuousK (repQuot V _) (continuous_repQuot V _) (e a).1) =
        pullContinuousK (baseFst G X (OnePoint V)) continuous_baseFst a *
          pullContinuousK (baseSnd G X (OnePoint V)) continuous_baseSnd (repBottK G V) :=
  ⟨spaceThom V X, pull_spaceThom V X⟩

variable (P : GTopPair G) [CompactSpace P.carrier] [T2Space P.carrier]
  (hP : IsClosed (P.sub : Set P.carrier))

/-- For **IV, Section 10**, p. 291: **the Thom isomorphisms**
`K_G^{-n}(X, A) ≅ K̃_G^{-n}(S^V ∧ X/A)` for a compact Hausdorff `G`-space `X`, a closed `G`-subspace
`A` and `n ≥ 0`. They commute with the connecting homomorphisms `K_G^{-n-1}(A) → K_G^{-n}(X, A)` and
with the periodicity isomorphisms. -/
theorem thom_isomorphism_IV_10_degrees (n : ℕ) :
    (∀ y : degreeK n P, degreeKThom V P hP n y =
      reducedKMap (repTwist (TrivialRep G n) V P.quotSpace)
        (thomEquiv V ((isCompactT2_quotSpace P hP).suspension n) y)) ∧
    (∀ z : degreeK (n + 1) (GTopPair.ofSpace P.sub : GTopPair G),
      repDegreeKBoundary V P hP n (subThom V P hP (n + 1) z) =
        degreeKThom V P hP n (degreeKBoundary n P hP z)) ∧
    ∀ y : degreeK n P, repDegreeKBott V P hP n (degreeKThom V P hP n y) =
      degreeKThom V P hP (n + 2) (degreeKBott n P hP y) :=
  ⟨fun _ ↦ rfl, repDegreeKBoundary_degreeKThom V P hP n, repDegreeKBott_degreeKThom V P hP n⟩

/-- For **IV, Section 10**, p. 291: the Thom isomorphisms `K_G^m(X, A) ≅ K̃_G^m(S^V ∧ X/A)` in all
integral degrees `m`. They commute with the connecting homomorphisms `K_G^m(A) → K_G^{m+1}(X, A)`
and with the periodicity isomorphisms `K_G^{m+2}(X, A) ≅ K_G^m(X, A)`. -/
theorem thom_isomorphism_IV_10_integral (m : ℤ) :
    ∃ e : integralK m P ≃ₗ[repRing ℂ G] repIntegralK V m P,
      (∀ y, e y = integralKThom V P hP m y) ∧
      (∀ z : integralK m (GTopPair.ofSpace P.sub : GTopPair G),
        repIntegralKBoundary V P hP m (integralSubThom V P hP m z) =
          integralKThom V P hP (m + 1) (integralKBoundary P hP m z)) ∧
      ∀ y : integralK (m + 2) P,
        repIntegralKBott V P hP m (integralKThom V P hP (m + 2) y) =
          e (integralKBott P hP m y) :=
  ⟨integralKThom V P hP m, fun _ ↦ rfl, repIntegralKBoundary_integralKThom V P hP m,
    repIntegralKBott_integralKThom V P hP m⟩

variable {P} in
/-- For **IV, Section 10**, p. 291: the Thom isomorphisms in integral degrees are natural for maps
of pairs. -/
theorem thom_isomorphism_IV_10_integral_natural {Q : GTopPair G} [CompactSpace Q.carrier]
    [T2Space Q.carrier] (hQ : IsClosed (Q.sub : Set Q.carrier)) (m : ℤ) (f : P ⟶ Q)
    (y : integralK m Q) :
    integralKThom V P hP m (integralKMap m f y) =
      repIntegralKMap V m f (integralKThom V Q hQ m y) :=
  integralKThom_natural V hP hQ m f y

end Unitary

end TomDieck
