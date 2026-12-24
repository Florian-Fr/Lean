module

public import TopComb.BurnsideRing.Exercises.EulerClasses
public import TopComb.KTheory.EquivariantThom.DegreeThom

/-!
# The Thom isomorphism for pairs in all integral degrees

Let `V` be a unitary representation of the finite group `G`, and let `(X, A)` be a pair of a compact
Hausdorff `G`-space and a closed `G`-subspace. The groups `K_G^m` of the pointed space `S^V ∧ X/A`
are denoted by `TopComb.EquivariantThom.repIntegralK`; as for `TopComb.integralK` the groups in the
positive degrees are defined by periodicity. The product with the Bott class of `V` gives
isomorphisms `K_G^m(X, A) ≅ K̃_G^m(S^V ∧ X/A)`, `m ∈ ℤ`
(`TopComb.EquivariantThom.integralKThom`).

* They are natural for maps of pairs (`TopComb.EquivariantThom.integralKThom_natural`).
* They commute with the periodicity isomorphisms
  (`TopComb.EquivariantThom.repIntegralKBott_integralKThom`).
* They commute with the connecting homomorphisms
  (`TopComb.EquivariantThom.repIntegralKBoundary_integralKThom`).

For a compact Hausdorff `G`-space `X` the isomorphism `K_G(X) ≅ K̃_G(S^V ∧ X₊)` is
`TopComb.EquivariantThom.spaceThom`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Topology Set

universe u

namespace TopComb.EquivariantThom

open BurnsideRing PointedGSpace GTopPair ExteriorCharacters

variable {G : Type u} [Group G] [Finite G] (V : Type) [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V]
  [IsIsometricSMul G V]

omit [IsIsometricSMul G V] in
/-- The Euler class of a representation without nonzero fixed vectors belongs to the multiplicative
subset of the Euler classes in the representation ring. -/
theorem lambda_mem_eulerSubmonoid (hV : ∀ v : V, (∀ g : G, g • v = v) → v = 0) :
    lambda (repObj G V) ∈ eulerSubmonoid ℂ G := ⟨repObj G V, hV, rfl⟩

variable [TopologicalSpace G]

/-! ### The groups of `S^V ∧ X/A` -/

section Groups

/-- The group `K̃_G^{-n}(S^V ∧ X/A)`. -/
abbrev repDegreeK (n : ℕ) (P : GTopPair G) : Submodule (repRing ℂ G)
    (ContinuousK G ((suspension (TrivialRep G n)).obj ((suspension V).obj P.quotSpace))) :=
  reducedContinuousK ((suspension (TrivialRep G n)).obj ((suspension V).obj P.quotSpace))

/-- The homomorphism `K̃_G^{-n}(S^V ∧ X'/A') → K̃_G^{-n}(S^V ∧ X/A)` of a map of pairs. -/
def repDegreeKMap (n : ℕ) {P Q : GTopPair G} (f : P ⟶ Q) :
    repDegreeK V n Q →ₗ[repRing ℂ G] repDegreeK V n P :=
  reducedKMap ((suspension (TrivialRep G n)).map ((suspension V).map (quotSpaceMap f)))

/-- The group `K̃_G^m(S^V ∧ X/A)`, `m ∈ ℤ`; in positive degrees it is defined by periodicity. -/
abbrev repIntegralK (m : ℤ) (P : GTopPair G) : Submodule (repRing ℂ G)
    (ContinuousK G ((suspension (TrivialRep G m.natAbs)).obj
      ((suspension V).obj P.quotSpace))) := repDegreeK V m.natAbs P

/-- The homomorphism `K̃_G^m(S^V ∧ X'/A') → K̃_G^m(S^V ∧ X/A)` of a map of pairs. -/
def repIntegralKMap (m : ℤ) {P Q : GTopPair G} (f : P ⟶ Q) :
    repIntegralK V m Q →ₗ[repRing ℂ G] repIntegralK V m P := repDegreeKMap V m.natAbs f

variable (P : GTopPair G) [CompactSpace P.carrier] [T2Space P.carrier]
  (hP : IsClosed (P.sub : Set P.carrier))

/-- The periodicity isomorphism `K̃_G^{-n}(S^V ∧ X/A) ≅ K̃_G^{-n-2}(S^V ∧ X/A)`. -/
def repDegreeKBott (n : ℕ) : repDegreeK V n P ≃ₗ[repRing ℂ G] repDegreeK V (n + 2) P :=
  pointedBott n (isCompactT2_suspension V (isCompactT2_quotSpace P hP))

/-- The periodicity isomorphism `K̃_G^{m+2}(S^V ∧ X/A) ≅ K̃_G^m(S^V ∧ X/A)`, `m ∈ ℤ`. -/
def repIntegralKBott : ∀ m : ℤ, repIntegralK V (m + 2) P ≃ₗ[repRing ℂ G] repIntegralK V m P
  | .ofNat k => (repDegreeKBott V P hP k).symm
  | .negSucc 0 => LinearEquiv.refl _ (repDegreeK V 1 P)
  | .negSucc 1 => repDegreeKBott V P hP 0
  | .negSucc (n + 2) => repDegreeKBott V P hP (n + 1)

include hP in
omit [Finite G] in
theorem isCompactT2_quotSpace_sub : IsCompactT2 (ofSpace P.sub : GTopPair G).quotSpace :=
  have : CompactSpace P.sub := isCompact_iff_compactSpace.1 hP.isCompact
  isCompactT2_quotSpace_ofSpace P.sub

/-- The connecting homomorphism `K̃_G^{-n-1}(S^V ∧ A₊) → K̃_G^{-n}(S^V ∧ X/A)`. -/
def repDegreeKBoundary (n : ℕ) :
    repDegreeK V (n + 1) (ofSpace P.sub : GTopPair G) →ₗ[repRing ℂ G] repDegreeK V n P :=
  pointedBoundary n (isCompactT2_suspension V (isCompactT2_quotSpace_sub P hP))
    (isCompactT2_suspension V (isCompactT2_quotSpace_ofSpace P.carrier))
    (isCompactT2_suspension V (isCompactT2_quotSpace P hP))
    (isClosedEmbedding_repMap (isCompactT2_quotSpace_sub P hP)
      (isCompactT2_quotSpace_ofSpace P.carrier) (isClosedEmbedding_fromSub P hP))
    (isCollapse_repMap (isCompactT2_quotSpace_ofSpace P.carrier) (isCompactT2_quotSpace P hP)
      (isCollapse_toPair P hP))

/-- The connecting homomorphism `K̃_G^m(S^V ∧ A₊) → K̃_G^{m+1}(S^V ∧ X/A)`, `m ∈ ℤ`. -/
def repIntegralKBoundary : ∀ m : ℤ, repIntegralK V m (ofSpace P.sub : GTopPair G) →ₗ[repRing ℂ G]
    repIntegralK V (m + 1) P
  | .ofNat k => repDegreeKBoundary V P hP (k + 1) ∘ₗ
      (pointedBott k (isCompactT2_suspension V (isCompactT2_quotSpace_sub P hP))).toLinearMap
  | .negSucc 0 => repDegreeKBoundary V P hP 0
  | .negSucc (n + 1) => repDegreeKBoundary V P hP (n + 1)

end Groups

/-! ### The Thom isomorphisms -/

section Thom

variable (P : GTopPair G) [CompactSpace P.carrier] [T2Space P.carrier]
  (hP : IsClosed (P.sub : Set P.carrier))

/-- **The Thom isomorphism** `K_G^{-n}(X, A) ≅ K̃_G^{-n}(S^V ∧ X/A)`, `n ≥ 0`. -/
def degreeKThom (n : ℕ) : degreeK n P ≃ₗ[repRing ℂ G] repDegreeK V n P :=
  degreeThom V n (isCompactT2_quotSpace P hP)

/-- The Thom isomorphism of the closed subspace `A` in the degree `-n`. -/
def subThom (n : ℕ) : degreeK n (ofSpace P.sub : GTopPair G) ≃ₗ[repRing ℂ G]
    repDegreeK V n (ofSpace P.sub : GTopPair G) :=
  degreeThom V n (isCompactT2_quotSpace_sub P hP)

/-- The Thom isomorphisms commute with the periodicity isomorphisms. -/
theorem repDegreeKBott_degreeKThom (n : ℕ) (y : degreeK n P) :
    repDegreeKBott V P hP n (degreeKThom V P hP n y) =
      degreeKThom V P hP (n + 2) (degreeKBott n P hP y) :=
  pointedBott_degreeThom V n (isCompactT2_quotSpace P hP) y

/-- **The Thom isomorphisms commute with the connecting homomorphisms**
`K_G^{-n-1}(A) → K_G^{-n}(X, A)`. -/
theorem repDegreeKBoundary_degreeKThom (n : ℕ)
    (z : degreeK (n + 1) (ofSpace P.sub : GTopPair G)) :
    repDegreeKBoundary V P hP n (subThom V P hP (n + 1) z) =
      degreeKThom V P hP n (degreeKBoundary n P hP z) :=
  pointedBoundary_degreeThom V n (isCompactT2_quotSpace_sub P hP)
    (isCompactT2_quotSpace_ofSpace P.carrier) (isCompactT2_quotSpace P hP)
    (isClosedEmbedding_fromSub P hP) (isCollapse_toPair P hP) z

/-- **The Thom isomorphism** `K_G^m(X, A) ≅ K̃_G^m(S^V ∧ X/A)`, `m ∈ ℤ`. -/
def integralKThom (m : ℤ) : integralK m P ≃ₗ[repRing ℂ G] repIntegralK V m P :=
  degreeKThom V P hP m.natAbs

/-- The Thom isomorphism of the closed subspace `A` in the degree `m ∈ ℤ`. -/
def integralSubThom (m : ℤ) : integralK m (ofSpace P.sub : GTopPair G) ≃ₗ[repRing ℂ G]
    repIntegralK V m (ofSpace P.sub : GTopPair G) := subThom V P hP m.natAbs

/-- The Thom isomorphisms commute with the periodicity isomorphisms in all integral degrees. -/
theorem repIntegralKBott_integralKThom : ∀ (m : ℤ) (y : integralK (m + 2) P),
    repIntegralKBott V P hP m (integralKThom V P hP (m + 2) y) =
      integralKThom V P hP m (integralKBott P hP m y)
  | .ofNat k => fun y ↦ by
    obtain ⟨y, rfl⟩ := (degreeKBott k P hP).surjective y
    refine ((repDegreeKBott V P hP k).symm_apply_eq.2
      (repDegreeKBott_degreeKThom V P hP k y).symm).trans ?_
    exact congrArg (degreeKThom V P hP k) ((degreeKBott k P hP).symm_apply_apply y).symm
  | .negSucc 0 => fun _ ↦ rfl
  | .negSucc 1 => repDegreeKBott_degreeKThom V P hP 0
  | .negSucc (n + 2) => repDegreeKBott_degreeKThom V P hP (n + 1)

/-- **The Thom isomorphisms commute with the connecting homomorphisms** in all integral degrees. -/
theorem repIntegralKBoundary_integralKThom : ∀ (m : ℤ)
    (z : integralK m (ofSpace P.sub : GTopPair G)),
    repIntegralKBoundary V P hP m (integralSubThom V P hP m z) =
      integralKThom V P hP (m + 1) (integralKBoundary P hP m z)
  | .ofNat k => fun z ↦ by
    have h := pointedBott_degreeThom V k (isCompactT2_quotSpace_sub P hP) z
    exact (congrArg (repDegreeKBoundary V P hP (k + 1)) h).trans
      (repDegreeKBoundary_degreeKThom V P hP (k + 1) (subBott P hP k z))
  | .negSucc 0 => repDegreeKBoundary_degreeKThom V P hP 0
  | .negSucc (n + 1) => repDegreeKBoundary_degreeKThom V P hP (n + 1)

variable {P} {Q : GTopPair G} [CompactSpace Q.carrier] [T2Space Q.carrier]
  (hQ : IsClosed (Q.sub : Set Q.carrier))

/-- The Thom isomorphisms are natural for maps of pairs. -/
theorem integralKThom_natural (m : ℤ) (f : P ⟶ Q) (y : integralK m Q) :
    integralKThom V P hP m (integralKMap m f y) =
      repIntegralKMap V m f (integralKThom V Q hQ m y) :=
  degreeThom_natural V m.natAbs (isCompactT2_quotSpace P hP) (isCompactT2_quotSpace Q hQ)
    (quotSpaceMap f) y

end Thom

/-! ### The Thom isomorphism for a space without base point -/

section Space

variable (X : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [CompactSpace X]
  [T2Space X]

/-- **The Thom isomorphism** `K_G(X) ≅ K̃_G(S^V ∧ X₊)` for a compact Hausdorff `G`-space `X`. -/
def spaceThom : ContinuousK G X ≃ₗ[repRing ℂ G]
    reducedContinuousK ((suspension V).obj (ofSpace X : GTopPair G).quotSpace) :=
  (reducedQuotEquiv X).symm.trans (thomEquiv V (isCompactT2_quotSpace_ofSpace X))

/-- The isomorphism is the external product with the Bott class: the pullback of the image of `a`
along `X × S^V → S^V ∧ X₊` is `a × b_V`. -/
theorem pull_spaceThom (a : ContinuousK G X) :
    pullContinuousK (prodMap (OnePoint V) (inclQuot (G := G) X)) (continuous_prodMap _
        (isClopenDecomposition_quotSpace X).left.continuous)
      (pullContinuousK (repQuot V _) (continuous_repQuot V _) (spaceThom V X a).1) =
        pullContinuousK (baseFst G X (OnePoint V)) continuous_baseFst a *
          pullContinuousK (baseSnd G X (OnePoint V)) continuous_baseSnd (repBottK G V) := by
  have h := pull_thomEquiv V (isCompactT2_quotSpace_ofSpace X) ((reducedQuotEquiv X).symm a)
  refine (congrArg _ h).trans ((pull_prodMap_thomProd V (inclQuot (G := G) X)
    (isClopenDecomposition_quotSpace X).left.continuous _).trans ?_)
  exact congrArg (thomProd G V X) ((reducedQuotEquiv X).apply_symm_apply a)

end Space

end TopComb.EquivariantThom
