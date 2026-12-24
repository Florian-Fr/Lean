module

public import TopComb.BurnsideRingLie.Restriction.FixedOrbitBundles
public import TopComb.BurnsideRingLie.Restriction.FixedPointEquivalence
public import TopComb.BurnsideRingLie.Restriction.RetractPushforward
public import TopComb.BurnsideRingLie.Restriction.SimplyConnectedInvariants
public import TopComb.BurnsideRingLie.Restriction.SmashInvariants

/-!
# Chapter IV, Section 1: the exercises (1.34)

T. tom Dieck, *Transformation Groups*, IV (1.34), pp. 239–240, Exercises 1, 2, 4, 6, 7 and 8.
Exercise 3 asks for the proofs of (1.15), (1.17) and (1.18), which are theorems of this package.
Exercise 5 is `TomDieck.exercise_IV_1_34_5` in `Section1More`.

* **Exercise 1.** `X^K/NK` is `TopComb.FixedOrbitSpace K X`, and `χ_c(X^K_(H)/NK)` is
  `TopComb.fixedStratumEulerChar K X (H)`.
* **Exercises 4 and 6.** `U(G; X)` for compact `G`-ENRs over `X` is
  `TopComb.RetractClassGroupOver X`; `RetractClassGroupOver.of Z` is the class of `Z`.
* **Exercise 7.** The objects are pointed `G`-spaces. A class `C` of them with property (i), (ii) is
  a `TopComb.PointedGSpace.IsConeClass`. The mapping cone of a map which is not cellular has the
  homotopy type of a pointed `G`-complex but need not be one, therefore the statements are for
  classes of pointed `G`-spaces. An additive invariant is a `TopComb.MappingConeInvariant C A`, and
  `(K(C), k)` is `TopComb.ConeGroup C` with `TopComb.ConeGroup.univ C`.
* **Exercise 8.** `ρ_H(X) = GX^H/GX^{>H}` is `(TopComb.PointedGSpace.orbitPart (H)).obj X`, and
  `C(H)` is `TopComb.PointedGSpace.ofType C (H)`. The classes `C` are those of pointed
  `G`-complexes with finitely many orbit types which with `X` contain the subspaces `X_U` of the
  points with orbit type in an upper set `U`, and the quotients `X/X_U`
  (`TopComb.PointedGSpace.IsOrbitTypeClass`). The finite pointed `G`-complexes form such a class.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory MulAction TopComb TopComb.PointedGSpace DirectSum
open TopComb.RetractClassGroupOver (of)
open scoped unitInterval

namespace TomDieck

universe u v w

/-! ### Exercises 1 and 2 -/

section Strata

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

omit [IsTopologicalGroup G] [T2Space G] in
/-- **IV(1.34), Exercise 1** (p. 239), the Euler characteristic: for a compact `G`-ENR `X` and a
closed subgroup `K` of `G` the space `X^K/NK` is a compact ENR, so that `χ(X^K/NK)` is defined, and
`χ(X^K/NK) = ∑ χ_c(X^K_(H)/NK)`, the sum over the finitely many orbit types `(H)` of `X`. Moreover
`χ_c(X^K_(H)/NK) = χ_c(X_(H)/G) |(G/H)^K/NK|`. -/
theorem exercise_IV_1_34_1 {X : Type u} [TopologicalSpace X] [MulAction G X] [CompactSpace X]
    (h : IsGENR G X) {K : Subgroup G} (hK : IsClosed (K : Set G)) :
    (IsENR (FixedOrbitSpace K X) ∧ CompactSpace (FixedOrbitSpace K X)) ∧
    Cech.eulerChar (FixedOrbitSpace K X) ∅ =
      ∑ o ∈ (h.finite_range_orbitTypeOf hG.out).toFinset, fixedStratumEulerChar K X o ∧
    ∀ x : X, fixedStratumEulerChar K X (orbitTypeOf G x) =
      orbitTypeEulerChar X (orbitTypeOf G x) * fixedOrbitNumber K (orbitTypeOf G x) :=
  ⟨h.isENR_fixedOrbitSpace hG.out hK,
    h.eulerChar_fixedOrbitSpace_eq_sum hG.out hK, h.fixedStratumEulerChar_eq hG.out hK⟩

omit [T2Space G] in
/-- **IV(1.34), Exercise 1** (p. 239), the bundle: for a completely regular Hausdorff `G`-space `X`
and a subgroup `K` the map `X^K_(H)/NK → X_(H)/G` is a fibre bundle with fibre `(G/H)^K/NK`. -/
theorem exercise_IV_1_34_1_bundle {X : Type u} [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] [T2Space X] [CompletelyRegularSpace X] (H K : Subgroup G)
    (q : orbitRel.Quotient G (pointsOfTypeIn {OrbitType.mk H} X)) :
    ∃ (A : Set (orbitRel.Quotient G (pointsOfTypeIn {OrbitType.mk H} X)))
      (ψ : FixedOrbitSpace K (G ⧸ H) × A ≃ₜ
        ↥(fixedOrbitProj K (pointsOfTypeIn {OrbitType.mk H} X) ⁻¹' A)),
      IsOpen A ∧ q ∈ A ∧
        ∀ p, fixedOrbitProj K (pointsOfTypeIn {OrbitType.mk H} X) (ψ p) = p.2 := by
  obtain ⟨A, -, ψ, hA, hq, -, h, -⟩ := exists_trivialization_fixedOrbitProj
    (Y := pointsOfTypeIn {OrbitType.mk H} X) isOrbitOfType_pointsOfTypeIn
    (fun y => exists_isSlice_of_isFiniteDimRealLieGroup hG.out y) K q
  exact ⟨A, ψ, hA, hq, h⟩

omit [IsTopologicalGroup G] [T2Space G] in
/-- **IV(1.34), Exercise 2** (p. 239): for a closed subgroup `H` the spaces `(G/H)ᵏ`, for all `k`
together, have only finitely many conjugacy classes of isotropy groups. -/
theorem exercise_IV_1_34_2 {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    (⋃ k : ℕ, range (orbitTypeOf G : (Fin k → G ⧸ H) → OrbitType G)).Finite :=
  finite_orbitTypes_pow hG.out hH

end Strata

/-! ### Exercises 4 and 6 -/

section Retracts

attribute [local instance] RetractClassGroupOver.fact_prod

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)] [FiniteFixedOrbits G]

/-- **IV(1.34), Exercise 4** (p. 239) for (1.21): let `H` be a closed subgroup of `G` and `X` an
`H`-space. For a compact `H`-ENR `f : Z → X` the space `G ×_H Z` is a `G`-ENR, and
`[f] ↦ [G ×_H f]` is a well-defined isomorphism `U(H; X) ≅ U(G; G ×_H X)`. -/
theorem exercise_IV_1_34_4_induction {H : Subgroup G} [CompactSpace H]
    [Fact (TopologicalGroup.IsFiniteDimRealLieGroup H)] [FiniteFixedOrbits H]
    (hH : IsClosed (H : Set G)) (X : GSpaceCat.{u} H) :
    (∀ Z : CompactGENROver X, IsGENR G (GSpaceCat.induce H Z.space)) ∧
    ∃ e : RetractClassGroupOver X ≃+ RetractClassGroupOver (GSpaceCat.induce H X),
      ∀ Z : CompactGENROver X, e (of Z) = of (Z.induce hH) :=
  ⟨fun Z => (Z.induce hH).isGENR, RetractClassGroupOver.induceEquiv X hH,
    RetractClassGroupOver.induceEquiv_of hH⟩

/-- **IV(1.34), Exercise 4** (p. 239) for (1.22): for a continuous homomorphism `φ : Γ → G` of
compact Lie groups and a `G`-space `X`, a compact `G`-ENR `f : Z → X`, considered as a `Γ`-space, is
a `Γ`-ENR, and `[f] ↦ [f]` is a well-defined homomorphism `U(G; X) → U(Γ; X)`. -/
theorem exercise_IV_1_34_4_restriction {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ]
    [Fact (TopologicalGroup.IsFiniteDimRealLieGroup Γ)] [FiniteFixedOrbits Γ] (φ : Γ →ₜ* G)
    (X : GSpaceCat.{u} G) :
    (∀ Z : CompactGENROver X, IsGENR Γ (GSpaceCat.res φ Z.space)) ∧
    ∃ r : RetractClassGroupOver X →+ RetractClassGroupOver (GSpaceCat.res φ X),
      ∀ Z : CompactGENROver X, r (of Z) = of (Z.res φ) :=
  ⟨fun Z => (Z.res φ).isGENR, RetractClassGroupOver.restrict φ X,
    RetractClassGroupOver.restrict_of φ⟩

/-- **IV(1.34), Exercise 4** (p. 239) for (1.23): for compact Lie groups `G` and `Γ`, a `G`-space
`X` and a `Γ`-space `Y`, the product of a compact `G`-ENR `f : Z → X` and a compact `Γ`-ENR
`g : W → Y` is a compact `(G × Γ)`-ENR, and `([f], [g]) ↦ [f × g]` is a well-defined bilinear map
`U(G; X) × U(Γ; Y) → U(G × Γ; X × Y)`. -/
theorem exercise_IV_1_34_4_product {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ]
    [hΓ : Fact (TopologicalGroup.IsFiniteDimRealLieGroup Γ)] [FiniteFixedOrbits Γ]
    [FiniteFixedOrbits (G × Γ)] (X : GSpaceCat.{u} G) (Y : GSpaceCat.{u} Γ) :
    (∀ (Z : CompactGENROver X) (W : CompactGENROver Y),
      IsGENR (G × Γ) (Z.space.extProd W.space)) ∧
    ∃ m : RetractClassGroupOver X →+ RetractClassGroupOver Y →+ RetractClassGroupOver (X.extProd Y),
      ∀ (Z : CompactGENROver X) (W : CompactGENROver Y),
        m (of Z) (of W) = of (Z.extProd hG.out hΓ.out W) :=
  ⟨fun Z W => (Z.extProd hG.out hΓ.out W).isGENR, RetractClassGroupOver.extMul X Y,
    RetractClassGroupOver.extMul_of⟩

/-- **IV(1.34), Exercise 4** (p. 239), the internal product of (1.24): for `G`-spaces `X` and `Y`
the assignment `([f], [g]) ↦ [f × g]` with the diagonal action of `G` is a well-defined bilinear map
`U(G; X) × U(G; Y) → U(G; X × Y)`. -/
theorem exercise_IV_1_34_4_internal_product [FiniteFixedOrbits (G × G)] (X Y : GSpaceCat.{u} G) :
    ∃ m : RetractClassGroupOver X →+ RetractClassGroupOver Y →+
        RetractClassGroupOver (GSpaceCat.res (diagHom G) (X.extProd Y)),
      ∀ (Z : CompactGENROver X) (W : CompactGENROver Y),
        m (of Z) (of W) = of (Z.diagProd hG.out W) :=
  ⟨(AddMonoidHom.compHom (RetractClassGroupOver.restrict (diagHom G) (X.extProd Y))).comp
      (RetractClassGroupOver.extMul X Y), RetractClassGroupOver.restrict_extMul_of⟩

/-- **IV(1.34), Exercise 6** (p. 239): composition with a `G`-map `φ : X → Y` induces a homomorphism
`φ_* : U(G; X) → U(G; Y)`, `[f] ↦ [φ f]`, for compact `G`-ENRs `f : Z → X`; and for finite
`G`-complexes. -/
theorem exercise_IV_1_34_6 {X Y : GSpaceCat.{u} G} (φ : X ⟶ Y) :
    (∃ r : RetractClassGroupOver X →+ RetractClassGroupOver Y,
      ∀ Z : CompactGENROver X, r (of Z) = of (Z.comp φ)) ∧
    ∃ r : UniversalAdditiveGroupOver X →+ UniversalAdditiveGroupOver Y,
      ∀ (Z : FiniteGComplex G) (f : Z.space ⟶ X),
        r (UniversalAdditiveGroupOver.mk f) = UniversalAdditiveGroupOver.mk (f ≫ φ) :=
  ⟨⟨RetractClassGroupOver.map φ, RetractClassGroupOver.map_of φ⟩,
    UniversalAdditiveGroupOver.map φ, fun _ f => UniversalAdditiveGroupOver.map_mk φ f⟩

end Retracts

/-! ### Exercise 7 -/

section MappingCones

/-- **IV(1.34), Exercise 7** (p. 239), existence: a class `C` of pointed `G`-spaces has a universal
additive invariant `(K(C), k)`. If the homotopy types of the objects of `C` form a set (of the
universe `w`), so does `K(C)`. -/
theorem exercise_IV_1_34_7_universal {G : Type v} [Group G]
    (C : ObjectProperty (PointedGSpace.{u} G)) :
    (∀ {A : Type w} [AddCommGroup A] (K : MappingConeInvariant C A),
      ∃! φ : ConeGroup C →+ A, ∀ X, φ ((ConeGroup.univ C).k X) = K.k X) ∧
    ∀ [Small.{w} (Quotient (ConeGroup.homotopyTypeSetoid C))], Small.{w} (ConeGroup C) :=
  ⟨fun K => ConeGroup.existsUnique_lift K, ConeGroup.small⟩

/-- **IV(1.34), Exercise 7** (p. 239), the product: if the class `C` consists of locally compact
spaces, contains `S⁰` and is closed under `∧`, then `(k(X), k(Y)) ↦ k(X ∧ Y)` is a well-defined
product, and `K(C)` becomes a commutative ring with unit `k(S⁰)`. -/
theorem exercise_IV_1_34_7_ring {G : Type v} [Group G] {C : ObjectProperty (PointedGSpace.{u} G)}
    (hC : IsSmashClass C) :
    ∃ R : CommRing (ConeGroup C), R.toAddCommGroup = inferInstanceAs (AddCommGroup (ConeGroup C)) ∧
      R.one = (ConeGroup.univ C).k ⟨_, hC.sphereZero⟩ ∧
      ∀ X Y : C.FullSubcategory, R.mul ((ConeGroup.univ C).k X) ((ConeGroup.univ C).k Y) =
        (ConeGroup.univ C).k ⟨_, hC.smash X.property Y.property⟩ :=
  ⟨ConeGroup.commRing hC, rfl, rfl, ConeGroup.univ_mul_univ hC⟩

variable {G : Type} [Group G] [TopologicalSpace G] {C : ObjectProperty (PointedGSpace.{0} G)}

/-- **IV(1.34), Exercise 7** (p. 240), the subclass `C₁` of the objects `X` of `C` with simply
connected fixed point sets `X^H`, for a class `C` of well-pointed `G`-spaces with mapping cones: the
homomorphism `K(C₁) → K(C)` induced by the inclusion is an isomorphism. -/
theorem exercise_IV_1_34_7_simply_connected (hC : IsConeClass C)
    (hw : ∀ X, C X → IsWellPointed X) :
    ∃ e : ConeGroup (simplyConnectedPart C) ≃+ ConeGroup C,
      ∀ X : (simplyConnectedPart C).FullSubcategory,
        e ((ConeGroup.univ (simplyConnectedPart C)).k X) =
          (ConeGroup.univ C).k ⟨X.obj, X.property.1⟩ :=
  ⟨ConeGroup.simplyConnectedEquiv hC hw, ConeGroup.inclusion_univ fun _ h => h.1⟩

/-- **IV(1.34), Exercise 7** (p. 240): if `(A, k)` is a universal additive invariant for `C₁`, then
`k` extends to an additive invariant for `C` with values in `A`, which is universal for `C`. The
exercise is for pointed `G`-complexes; these are well-pointed (`isWellPointed_of_isGComplex`). -/
theorem exercise_IV_1_34_7_extension (hC : IsConeClass C) (hw : ∀ X, C X → IsWellPointed X)
    {A : Type v} [AddCommGroup A] (K : MappingConeInvariant (simplyConnectedPart C) A)
    (hK : ∀ {B : Type w} [AddCommGroup B] (J : MappingConeInvariant (simplyConnectedPart C) B),
      ∃! φ : A →+ B, ∀ X, φ (K.k X) = J.k X) :
    ∃ K' : MappingConeInvariant C A,
      (∀ X : (simplyConnectedPart C).FullSubcategory, K'.k ⟨X.obj, X.property.1⟩ = K.k X) ∧
      ∀ {B : Type w} [AddCommGroup B] (J : MappingConeInvariant C B),
        ∃! φ : A →+ B, ∀ X, φ (K'.k X) = J.k X :=
  ⟨K.extend hC hw, K.extend_k hC hw, fun J => K.isUniversal_extend hC hw hK J⟩

end MappingCones

/-! ### Exercise 8 -/

section OrbitTypes

open scoped Classical in
/-- **IV(1.34), Exercise 8** (p. 240): `(⨁ K(C(H)), k)` with `k(X) = (k_H(ρ_H(X)) | (H))` is a
universal additive invariant for `C`, for a compact group `G`; the sum is over the conjugacy classes
of closed subgroups. For every `(H)` and every additive invariant `b` for `C(H)` the assignment
`X ↦ b(ρ_H(X))` is an additive invariant for `C`. -/
theorem exercise_IV_1_34_8 {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {C : ObjectProperty (PointedGSpace.{u} G)} (hC : IsOrbitTypeClass C) :
    (∀ (c : ClosedOrbitType G) {A : Type w} [AddCommGroup A]
      (b : MappingConeInvariant (ofType C c.1) A), ∃ K : MappingConeInvariant C A,
        ∀ X : C.FullSubcategory,
          K.k X = b.k ⟨(orbitPart c.1).obj X.obj, hC.orbitPart c X.property⟩) ∧
    ∃ K : MappingConeInvariant C (⨁ c : ClosedOrbitType G, ConeGroup (ofType C c.1)),
      (∀ (X : C.FullSubcategory) (c : ClosedOrbitType G),
        K.k X c = (ConeGroup.univ (ofType C c.1)).k
          ⟨(orbitPart c.1).obj X.obj, hC.orbitPart c X.property⟩) ∧
      ∀ {A : Type w} [AddCommGroup A] (J : MappingConeInvariant C A),
        ∃! φ : (⨁ c : ClosedOrbitType G, ConeGroup (ofType C c.1)) →+ A,
          ∀ X, φ (K.k X) = J.k X :=
  ⟨fun c _ _ b => ⟨b.orbitPart hC c, b.orbitPart_k hC c⟩, MappingConeInvariant.total hC,
    MappingConeInvariant.total_k_apply hC, fun J => J.existsUnique_total hC⟩

open scoped Classical in
/-- **IV(1.34), Exercise 8** (p. 240) for the class of the pointed finite `G`-complexes, `G` a
compact group: it satisfies the conditions of `exercise_IV_1_34_8`, and
`⨁ K(C(H)) ≅ K(C)`, induced by the inclusions `C(H) ⊆ C`. -/
theorem exercise_IV_1_34_8_finite (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [LocallyCompactSpace G] :
    IsOrbitTypeClass (isFiniteGComplex G) ∧
    ∃ e : (⨁ c : ClosedOrbitType G, ConeGroup (ofType (isFiniteGComplex G) c.1)) ≃+
        ConeGroup (isFiniteGComplex G),
      ∀ (c : ClosedOrbitType G) (X : (ofType (isFiniteGComplex G) c.1).FullSubcategory),
        e (DirectSum.of (fun c : ClosedOrbitType G =>
          ConeGroup (ofType (isFiniteGComplex G) c.1)) c ((ConeGroup.univ _).k X)) =
            (ConeGroup.univ (isFiniteGComplex G)).k ⟨X.obj, X.property.1⟩ :=
  ⟨isOrbitTypeClass_finite, ConeGroup.orbitTypeEquiv isOrbitTypeClass_finite, fun c X =>
    (DirectSum.toAddMonoid_of _ c _).trans (ConeGroup.inclusion_univ (fun _ h => h.1) X)⟩

/-- **IV(1.34), Exercise 8** (p. 240), the fixed point functor: let `H` be a closed subgroup of the
compact group `G`, let `C` be a class of pointed Hausdorff `G`-spaces with only orbits of type `G/H`
apart from the base point, and let `D` be a class of pointed `WH`-spaces with only free orbits apart
from the base point, such that `X ↦ X^H` maps `C` to `D` and `Y ↦ G⁺ ∧_{NH} Y` maps `D` to `C`.
Then `k(X) ↦ k(X^H)` is an isomorphism `K(C) ≅ K(D)`. -/
theorem exercise_IV_1_34_8_fixed_points {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {H : Subgroup G} (hH : IsClosed (H : Set G))
    {C : ObjectProperty (PointedGSpace.{u} G)}
    {D : ObjectProperty (PointedGSpace.{u} (NormalizerQuotient H))}
    (hC : ∀ X, C X → ContinuousSMul G X ∧ T2Space X ∧
      ∀ x : X, x ≠ X.pt → orbitTypeOf G x = OrbitType.mk H)
    (hD : ∀ Y, D Y → ContinuousSMul (NormalizerQuotient H) Y ∧ T1Space Y ∧
      ∀ y : Y, y ≠ Y.pt → orbitTypeOf (NormalizerQuotient H) y = OrbitType.mk ⊥)
    (hCD : ∀ X, C X → D ((fixedFunctor H).obj X))
    (hDC : ∀ Y, D Y → C ((inducedFunctor H).obj Y)) :
    ∃ e : ConeGroup C ≃+ ConeGroup D, ∀ X : C.FullSubcategory,
      e ((ConeGroup.univ C).k X) = (ConeGroup.univ D).k ⟨_, hCD _ X.property⟩ :=
  ⟨ConeGroup.fixedPointsEquiv hH hC hD hCD hDC, ConeGroup.fixedPointsEquiv_univ hH hC hD hCD hDC⟩

end OrbitTypes

end TomDieck
