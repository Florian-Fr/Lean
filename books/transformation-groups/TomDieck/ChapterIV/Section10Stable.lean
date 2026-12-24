module

public import TopComb.KTheory.EquivariantStable.SphereSequence
public import TopComb.KTheory.EquivariantStable.StemCharacters

/-!
# Chapter IV, Section 10. Equivariant K-theory as a stable equivariant cohomology theory

T. tom Dieck, *Transformation Groups*, p. 291: equivariant K-theory is part of a stable equivariant
cohomology theory, and hence `K_G(X)` is a module over the Burnside ring. This file has the theory
for finite groups `G` and compact Hausdorff `G`-spaces, the comparison of the two structures of a
module over `A(G)` ((10.22), Exercise 6, p. 292), and the statements of Section III.3 on Euler
classes, localization and the exact sequence of the sphere `S(V)` for equivariant K-theory.

* `C` is a class of pointed compact Hausdorff `G`-spaces on which each element of `G` acts
  continuously, as a full subcategory of the category of pointed `G`-spaces, and `compactT2 G` is
  the class of all these spaces.
* `stableK C hC` is the theory. It is a stable cohomology theory in the sense of (II.6.8), p. 144,
  graded over `R(G) × ℤ`. Its groups are `h^{(r, m)}(X) = K̃_G^m(X) = K̃_G(S^{|m|} ∧ X)`, with the
  conventions of `TomDieck.definition_IV_10_21_integral`, and the suspension isomorphisms for the
  complex representations `V` are the Thom isomorphisms, the products with the Bott classes `b_V`.
* `eulerElement V = λ₋₁(V) = ∑ᵢ (-1)ⁱ [Λⁱ V]` is the Euler class of `V` in `R(G)`, p. 292.
* `V.Sphere` is the unit sphere `S(V)`, `sphereSnd V Y` is the projection `S(V) × Y → Y`, and
  `SphereCofibre.half V X` is the space `S(V)⁺ ∧ X` with the projection `SphereCofibre.proj V X`
  to `X`.

Compare G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), 129–151.
-/

@[expose] public section

noncomputable section

namespace TomDieck

open CategoryTheory TauCeti TopComb TopComb.BurnsideRing TopComb.PointedGSpace
open TopComb.EquivariantThom TopComb.EquivariantStable Set

universe u v

/-! ### The Bott classes and the Thom isomorphisms -/

section Bott

variable {G : Type u} [Group G] [Finite G]

/-- For **IV, Section 10**, p. 291: **the Bott classes are natural for linear isomorphisms**
`e : U → V` of complex representations, `e^* b_V = b_U`. -/
theorem bott_class_IV_10_natural {U V : ComplexRep G} (e : U ≃ₗ[ℂ] V)
    (he : ∀ (g : G) u, e (g • u) = g • e u) :
    pullContinuousK (linSphereHom e he) (continuous_linSphereHom e he) (complexBottK V) =
      complexBottK U :=
  pull_linSphereHom_complexBottK e he

/-- For **IV, Section 10**, p. 291: **the Bott classes are multiplicative**. The pullback of
`b_{U ⊕ V}` along `S^V × S^U → S^{U ⊕ V}` is the external product `b_V × b_U`. -/
theorem bott_class_IV_10_prod (U V : ComplexRep G) :
    pullContinuousK (sphereSumHom (G := G) (LinearEquiv.refl ℂ (U × V)) fun _ _ ↦ rfl)
      (continuous_sphereSumHom _ _) (complexBottK (U.prod V)) =
        pullContinuousK (baseFst G (OnePoint V) (OnePoint U)) continuous_baseFst (complexBottK V) *
          pullContinuousK (baseSnd G (OnePoint V) (OnePoint U)) continuous_baseSnd
            (complexBottK U) :=
  pull_sphereSumHom_complexBottK U V

/-- For **IV, Section 10**, p. 291: the Bott classes are compatible with the restriction along a
homomorphism `φ : H → G` of finite groups. -/
theorem bott_class_IV_10_restriction {H : Type u} [Group H] [Finite H] (φ : H →* G)
    (V : ComplexRep G) :
    resK (resSphereHom φ V) (continuous_resSphereHom φ V) (complexBottK V) =
      complexBottK (resRep φ V) :=
  resK_complexBottK φ V

/-- For **IV, Section 10**, p. 291: the Bott class `b_V` of a unitary representation does not depend
on the inner product, and it is natural for linear isomorphisms which need not be isometries. -/
theorem bott_class_IV_10_innerProduct {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V] [IsIsometricSMul G V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] [DistribMulAction G W]
    [SMulCommClass G ℂ W] [IsIsometricSMul G W] (e : V ≃ₗ[ℂ] W)
    (he : ∀ (g : G) v, e (g • v) = g • e v) :
    pullContinuousK (linSphereHom e he) (continuous_linSphereHom e he) (repBottK G W) =
      repBottK G V :=
  pull_linSphereHom_repBottK e he

/-- For **IV, Section 10**, p. 291: **the composition of the Thom isomorphisms** of `V` and `U` is
the Thom isomorphism of `U ⊕ V`, for the homeomorphism `S^U ∧ S^V ∧ Y ≅ S^{U ⊕ V} ∧ Y`, and an
isomorphism `e : U → V` of representations maps the Thom isomorphism of `V` to the one of `U`. -/
theorem thom_isomorphism_IV_10_prod (U V : ComplexRep G) {Y : PointedGSpace.{v} G}
    (hY : IsCompactT2 Y) (y : reducedContinuousK Y) :
    reducedKMap (suspensionProd U V Y) (complexThom (U.prod V) hY y) =
        complexThom U (isCompactT2_complexSuspension V hY) (complexThom V hY y) ∧
      ∀ (e : U ≃ₗ[ℂ] V) (he : ∀ (g : G) u, e (g • u) = g • e u),
        reducedKMap (suspensionCongr e he Y) (complexThom V hY y) = complexThom U hY y :=
  ⟨complexThom_prod hY U V y, fun e he ↦ complexThom_congr hY e he y⟩

end Bott

/-! ### The stable theory -/

section Theory

variable {G : Type u} [Group G] [Finite G] (C : ObjectProperty (PointedGSpace.{v} G))
  (hC : ∀ X, C X → IsCompactT2 X)

/-- **IV, Section 10**, p. 291: **equivariant K-theory is a stable equivariant cohomology theory**,
for a finite group `G`. The theory is graded over `R(G) × ℤ` with the inclusions of the two factors
as the homomorphisms `R(G) → R(G) × ℤ` and `ℤ → R(G) × ℤ` of (II.6.8). -/
def stable_theory_IV_10 : StableCohomologyTheory.{v, u, max 1 u v} C (repRing ℂ G × ℤ) :=
  stableK C hC

/-- **The groups and the maps of the theory**: in the degree `(r, m)` the theory has the groups
`K̃_G^m(X) = K̃_G(S^{|m|} ∧ X)` and the induced homomorphisms, the degree of `V ∈ R(G)` is `(V, 0)`,
and the degree of `m ∈ ℤ` is `(0, m)`. -/
theorem stable_theory_IV_10_groups :
    (∀ r, (stable_theory_IV_10 C hC).ρ r = (r, 0)) ∧
      (∀ m, (stable_theory_IV_10 C hC).ι m = (0, m)) ∧
      (∀ (a : repRing ℂ G × ℤ) (X : C.FullSubcategory),
        ((stable_theory_IV_10 C hC).h a).obj (.op X) =
          .of (reducedContinuousK ((suspension (TrivialRep G a.2.natAbs)).obj X.obj))) ∧
      ∀ (a : repRing ℂ G × ℤ) {X Y : C.FullSubcategory} (f : X ⟶ Y)
        (y : reducedContinuousK ((suspension (TrivialRep G a.2.natAbs)).obj Y.obj)),
        ((stable_theory_IV_10 C hC).h a).map f.op
            (show ((stable_theory_IV_10 C hC).h a).obj (.op Y) from y) =
          reducedKMap ((suspension (TrivialRep G a.2.natAbs)).map f.hom) y :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩

/-- **The suspension isomorphisms of the theory**: `σ^V : K̃_G^m(X) → K̃_G^m(S^V ∧ X)` is the Thom
isomorphism, followed by the identification of the degrees `m` and `m + 0`. For a pointed compact
Hausdorff `G`-space `Y` and `n ≥ 0` the Thom isomorphism `complexDegreeThom V n hY` in the degree
`-n` is the Thom isomorphism of `Sⁿ ∧ Y` followed by the exchange of `Sⁿ` and `S^V`. -/
theorem stable_theory_IV_10_suspension :
    (∀ (V : ComplexRep G) (a : repRing ℂ G × ℤ) (X : C.FullSubcategory)
      (hX : C ((suspension V).obj X.obj))
      (y : reducedContinuousK ((suspension (TrivialRep G a.2.natAbs)).obj X.obj)),
      (stable_theory_IV_10 C hC).σRep V a X hX y =
        (degreeShift C (congrArg Int.natAbs (add_zero a.2).symm)).app (.op ⟨_, hX⟩)
          (show (suspendedK C a.2.natAbs).obj (.op ⟨_, hX⟩) from
            complexDegreeThom V a.2.natAbs (hC _ X.property) y)) ∧
      ∀ (V : ComplexRep G) (n : ℕ) {Y : PointedGSpace.{v} G} (hY : IsCompactT2 Y)
        (y : reducedContinuousK ((suspension (TrivialRep G n)).obj Y)),
        complexDegreeThom V n hY y = reducedKMap (repTwist (TrivialRep G n) V Y)
          (complexThom V (hY.suspension n) y) :=
  ⟨fun _ _ _ _ _ ↦ rfl, fun V n _ hY y ↦ complexDegreeThom_apply V n hY y⟩

/-- **The groups of spaces and pairs**: for a pair `P = (X, A)` for which `X/A` belongs to `C`, the
group of the theory in the degree `(r, m)` is the group `K_G^m(X, A)` of
`TomDieck.definition_IV_10_21_integral`; and `K_G^0(X) ≅ K_G(X)`. -/
theorem stable_theory_IV_10_pairs [TopologicalSpace G] (C : ObjectProperty (PointedGSpace.{u} G))
    (hC : ∀ X, C X → IsCompactT2 X) :
    (∀ (r : repRing ℂ G) (m : ℤ) (P : GTopPair G) (hP : C P.quotSpace),
      ((stable_theory_IV_10 C hC).h (r, m)).obj (.op ⟨_, hP⟩) = .of (integralK m P)) ∧
    ∀ (X : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X],
      Nonempty (degreeK 0 (GTopPair.ofSpace X : GTopPair G) ≃ₗ[repRing ℂ G] ContinuousK G X) :=
  ⟨fun _ _ _ _ ↦ rfl, fun X _ _ _ ↦ ⟨degreeZeroEquiv X⟩⟩

/-- For **IV, Section 10**, p. 291: the pointed compact Hausdorff `G`-spaces form a class to which
the constructions of Section II.6 and Section II.9 apply: it contains the one-point spaces and the
spaces `Y⁺`, and it is closed under suspensions with complex representations and with the line,
smash products with finite `G`-sets and mapping cones. -/
theorem stable_theory_IV_10_compact {G : Type u} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] :
    IsTransferStable (compactT2.{u, u} G) ∧ IsSuspensionStable (compactT2.{u, v} G) ∧
      ContainsPoints (compactT2.{u, v} G) ∧
      ∀ (Y : Type v) [TopologicalSpace Y] [MulAction G Y] [CompactSpace Y] [T2Space Y]
        [ContinuousConstSMul G Y], compactT2 G (addBasepoint Y) :=
  ⟨isTransferStable_compactT2, isSuspensionStable_compactT2, containsPoints_compactT2,
    fun Y _ _ _ _ _ ↦ compactT2_addBasepoint Y⟩

end Theory

/-! ### The operation of the Burnside ring -/

section Burnside

variable {G : Type} [Group G] [Finite G]

/-- For **IV(10.22), Exercise 6**, p. 292: let `f : S^V → S^V` be a pointed `G`-map and
`f^* b_V = r b_V` with `r ∈ R(G)`. If the fixed point set of the cyclic subgroup `C` generated by
`g` is not zero, then the character of `r` has the value `deg f^C` at `g`. -/
theorem exercise_IV_10_22_6_character (V : ComplexRep G) (f : SphereSelfMap G V) :
    ∃ r : repRing ℂ G, pullContinuousK (selfMapHom f) (continuous_selfMapHom f) (complexBottK V) =
        r • complexBottK V ∧
      ∀ g : G, 0 < Module.finrank ℝ (repFixed V (Subgroup.zpowers g)) →
        repRingCharacter ℂ G r g = (sphereFixedDegree f (Subgroup.zpowers g) : ℂ) :=
  have ⟨r, hr⟩ := exists_pull_selfMap_complexBottK f
  ⟨r, hr, fun _ hg ↦ character_selfMap_coefficient hg hr⟩

variable [TopologicalSpace G] [DiscreteTopology G] {C : ObjectProperty (PointedGSpace.{0} G)}
  (hC : ∀ X, C X → IsCompactT2 X) (hT : IsTransferStable C)

/-- **IV(10.22), Exercise 6**, p. 292, for finite groups `G` and all groups of the theory. The
stability of the theory makes `K̃_G^*(X)` into a module over `ω₀ᴳ ≅ A(G)`, and the operation of
`b ∈ A(G)` is the multiplication by `χ_G(b) ∈ R(G)`. -/
theorem exercise_IV_10_22_6_stable (a : repRing ℂ G × ℤ) (X : C.FullSubcategory)
    (b : BurnsideRing G)
    (x : reducedContinuousK ((suspension (TrivialRep G a.2.natAbs)).obj X.obj)) :
    letI := (stable_theory_IV_10 C hC).stemModule hT a X
    (burnsideStemEquiv G b • (show ((stable_theory_IV_10 C hC).h a).obj (.op X) from x) :
      ((stable_theory_IV_10 C hC).h a).obj (.op X)) =
        (show ((stable_theory_IV_10 C hC).h a).obj (.op X) from linearization ℂ G b • x) :=
  burnside_smul_stableK hC hT a X b x

end Burnside

/-! ### Euler classes and localization -/

section Euler

variable {G : Type u} [Group G] [Finite G] (V : ComplexRep G)

/-- **The Euler classes of equivariant K-theory**, p. 194 and p. 292: in the stable theory the
multiplication by the Euler class of `V` is the multiplication by `λ₋₁(V) ∈ R(G)`, up to the
identification of the degrees `m` and `m + 0`. -/
theorem euler_class_IV_10_stable {C : ObjectProperty (PointedGSpace.{v} G)}
    (hC : ∀ X, C X → IsCompactT2 X) (hS : IsSuspensionStable C) (a : repRing ℂ G × ℤ)
    (X : C.FullSubcategory)
    (y : reducedContinuousK ((suspension (TrivialRep G a.2.natAbs)).obj X.obj)) :
    (stable_theory_IV_10 C hC).eulerMap hS V a X y =
      (degreeShift C (congrArg Int.natAbs (add_zero a.2).symm)).app _
        (show (suspendedK C a.2.natAbs).obj (.op X) from eulerElement V • y) :=
  stableK_eulerMap_apply V hC hS a X y

/-- **Proposition III.(3.10)**, p. 194, for equivariant K-theory: if there is a `G`-map from the
compact Hausdorff `G`-space `X` to `V ∖ {0}`, then `λ₋₁(V)` annihilates `K_G(X)`. -/
theorem proposition_III_3_10_equivariantK {X : Type v} [TopologicalSpace X] [MulAction G X]
    [CompactSpace X] [T2Space X] [ContinuousConstSMul G X] (u : EquivariantMap G X V)
    (hu : ∀ x, u x ≠ 0) (x : ContinuousK G X) : eulerElement V • x = 0 :=
  eulerElement_smul_eq_zero V u hu x

end Euler

section Localization

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  (S : AddSubmonoid (ComplexRepClass G)) {X : PointedGSpace.{v} G} [ContinuousSMul G X]
  (K : RelGCWComplex G (univ : Set X) {X.pt}) {d : ℕ} (hd : K.skeletonLT d = univ)
  (hX : IsCompactT2 X)

include K hd hX in
/-- **Display III.(3.9)**, p. 194, for equivariant K-theory, in terms of elements. Let `X` be a
pointed compact `G`-complex. There is one representation `V` of the class `S` for which `λ₋₁(V)`
annihilates the kernel and the cokernel of the restrictions `K̃_G^{-n}(X) → K̃_G^{-n}(X^S)`, for all
`n ≥ 0`. -/
theorem display_III_3_9_equivariantK_elements :
    ∃ V : ComplexRep G, ComplexRepClass.mk V ∈ S ∧ ∀ n : ℕ,
      (∀ x, reducedKMap ((suspension (TrivialRep G n)).map
        (X.subIncl (localizedSub S X) (pt_mem_localizedSub S X))) x = 0 →
          eulerElement V • x = 0) ∧
      ∀ y, ∃ x, reducedKMap ((suspension (TrivialRep G n)).map
        (X.subIncl (localizedSub S X) (pt_mem_localizedSub S X))) x = eulerElement V • y :=
  exists_localization S K hd hX

open scoped Classical in
/-- **Display III.(3.9)**, p. 194, for equivariant K-theory: the inclusion of `X^S` in a pointed
compact `G`-complex `X` induces an isomorphism `S⁻¹K̃_G^*(X) ≅ S⁻¹K̃_G^*(X^S)`. -/
theorem display_III_3_9_equivariantK :
    Function.Bijective ((stable_theory_IV_10 (compactT2.{u, v} G) fun _ h ↦ h).localizedRes
      isSuspensionStable_compactT2 S
      (subHom ⟨X, hX⟩ (localizedSub S X) (pt_mem_localizedSub S X)
        (isCompactT2_sub hX _ _ (isClosed_localizedSub S K hd)))) :=
  bijective_localizedRes_compactK S K hd hX

end Localization

/-! ### The exact sequence of the sphere `S(V)` -/

section Gysin

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  (V : ComplexRep G)

/-- For **III.(3.12)**, p. 195: **the Gysin sequence in equivariant K-theory**. For a pointed
compact Hausdorff `G`-space `X` and `n ≥ 0` the sequence
`K̃_G^{-n-1}(X) → K̃_G^{-n-1}(S(V)⁺ ∧ X) → K̃_G^{-n}(X) → K̃_G^{-n}(X) → K̃_G^{-n}(S(V)⁺ ∧ X)`
of `R(G)`-modules is exact. The third map is the multiplication by `λ₋₁(V)`, and the first and the
last map are induced by the projection. The second map `δ` composed with the Thom isomorphism is
induced by the boundary map `S^V ∧ X → S¹ ∧ S(V)⁺ ∧ X`. -/
theorem gysin_III_3_12_equivariantK (n : ℕ) {X : PointedGSpace.{u} G} (hX : IsCompactT2 X) :
    ∃ δ : reducedContinuousK ((suspension (TrivialRep G (n + 1))).obj (SphereCofibre.half V X))
        →ₗ[repRing ℂ G] reducedContinuousK ((suspension (TrivialRep G n)).obj X),
      (∀ z, complexDegreeThom V n hX (δ z) = reducedKMap ((suspension (TrivialRep G n)).map
        (SphereCofibre.boundary V X)) (lowerK n (SphereCofibre.half V X) z)) ∧
      Function.Exact (reducedKMap ((suspension (TrivialRep G (n + 1))).map
        (SphereCofibre.proj V X))) δ ∧
      Function.Exact δ (fun y ↦ eulerElement V • y) ∧
      Function.Exact (fun y : reducedContinuousK ((suspension (TrivialRep G n)).obj X) ↦
        eulerElement V • y) (reducedKMap ((suspension (TrivialRep G n)).map
          (SphereCofibre.proj V X))) :=
  ⟨sphereBoundary V n hX, complexDegreeThom_sphereBoundary V n hX,
    exact_sphere_sphereBoundary V n hX, exact_sphereBoundary_eulerElement V n hX,
    exact_eulerElement_sphere V n hX⟩

/-- For **III.(3.12)**, p. 195, in the degree `0`: an element of `K_G(Y)`, for a compact Hausdorff
`G`-space `Y`, has restriction zero to `S(V) × Y` if and only if it is a multiple of `λ₋₁(V)`, and
the kernel of `R(G) → K_G(S(V))` is the ideal which `λ₋₁(V)` generates. -/
theorem kernel_III_3_12_equivariantK :
    (∀ {Y : Type u} [TopologicalSpace Y] [MulAction G Y] [CompactSpace Y] [T2Space Y]
      [ContinuousConstSMul G Y] (x : ContinuousK G Y),
      pullContinuousK (sphereSnd V Y) (continuous_sphereSnd V Y) x = 0 ↔
        ∃ y, x = eulerElement V • y) ∧
    ∀ r : repRing ℂ G, productBundleK G V.Sphere r = 0 ↔ eulerElement V ∣ r :=
  ⟨pull_sphere_eq_zero_iff V, productBundleK_sphere_eq_zero_iff V⟩

end Gysin

end TomDieck
