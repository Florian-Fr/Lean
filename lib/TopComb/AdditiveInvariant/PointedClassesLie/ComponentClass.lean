module

public import TopComb.AdditiveInvariant.PointedClassesLie.OrbitClasses
public import TopComb.GCW.LefschetzCompact.HomologyClass
public import TopComb.TransformationGroups.OrbitFundamentalGroup

/-!
# The classes of free complexes for a compact Lie group

Let `G` be a compact Lie group with the component `G₀` of the unit element, and `𝔄_G(1)` the class
of the pointed `G`-complexes of finite type which are free outside the base point. Then
`K(𝔄_G(1)) ≅ K₀(ℤ[G/G₀])` (`ConeGroup.componentClassEquiv`). The isomorphism maps `k(X)` to the
class of the reduced singular chains of the orbit space `X/G₀`, a complex of finite type with a free
action of the finite group `G/G₀`. For a finite group `G` this is `ConeGroup.projectiveClassEquiv`,
with `X/G₀ = X`.

* `ConeGroup.componentClassEquiv_eulerChar`, `ConeGroup.componentClassEquiv_of_concentrated`: the
  values of the isomorphism;
* `exists_isFreeFiniteTypeGComplex_component`: the realization of finitely generated projective
  modules.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidAlgebra TauCeti Set TopComb.PointedGSpace TopComb.GTopPair

namespace TopComb

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)

include hG

/-- The homology groups of a compact Lie group are finitely generated. -/
theorem finite_singH_of_isFiniteDimRealLieGroup (n : ℕ) :
    Module.Finite ℤ ((singH n).obj (TopCat.of G)) :=
  have := hG.isTopologicalGroup
  have := hG.t2Space
  (isGENR_of_isPretransitive (X := G) hG).isENR.finite_singH n

/-- The component group of a compact Lie group is finite and discrete, and the component of the unit
element is path connected. -/
theorem finite_components_of_isFiniteDimRealLieGroup [IsTopologicalGroup G] :
    Finite (G ⧸ Subgroup.connectedComponentOfOne G) ∧
      DiscreteTopology (G ⧸ Subgroup.connectedComponentOfOne G) ∧
        PathConnectedSpace (Subgroup.connectedComponentOfOne G) :=
  have := locallyPathConnectedSpace_of_isFiniteDimRealLieGroup hG
  ⟨finite_quotient_connectedComponentOfOne, OrbitProjection.discrete_components G,
    OrbitProjection.pathConnected_component G⟩

variable [IsTopologicalGroup G]

/-- **The orbit space `X/G₀`** of an object `X` of `𝔄_G(1)` is an object of `𝔄_{G/G₀}(1)`. -/
theorem IsFreeFiniteTypeGComplex.component {X : PointedGSpace.{0} G}
    (hX : IsFreeFiniteTypeGComplex X) :
    IsFreeFiniteTypeGComplex (PointedGSpace.orbit (Subgroup.connectedComponentOfOne G) X) :=
  have := hG.t2Space
  have hc := finite_components_of_isFiniteDimRealLieGroup hG
  have := hc.1
  have := hc.2.1
  hX.orbit (finite_singH_of_isFiniteDimRealLieGroup hG)

/-- **The isomorphism `K(𝔄_G(1)) ≅ K₀(ℤ[G/G₀])`** for a compact Lie group `G`: `k(X)` is mapped to
the class of the reduced singular chains of `X/G₀`. -/
def ConeGroup.componentClassEquiv : ConeGroup (IsFreeFiniteTypeGComplex (G := G)) ≃+
    ProjectiveClassGroup ℤ[G ⧸ Subgroup.connectedComponentOfOne G] :=
  have := hG.t2Space
  have hc := finite_components_of_isFiniteDimRealLieGroup hG
  have := hc.1
  have := hc.2.1
  have := hc.2.2
  ConeGroup.orbitClassEquiv (finite_singH_of_isFiniteDimRealLieGroup hG) _

/-- The value of the isomorphism at `k(X)` is the class of the reduced singular chains of `X/G₀`. -/
theorem ConeGroup.componentClassEquiv_univ
    (X : (IsFreeFiniteTypeGComplex (G := G)).FullSubcategory) :
    have hc := finite_components_of_isFiniteDimRealLieGroup hG
    have := hc.1
    have := hc.2.1
    ConeGroup.componentClassEquiv hG ((ConeGroup.univ _).k X) =
      projectiveClass ⟨orbit (Subgroup.connectedComponentOfOne G) X.obj,
        X.property.component hG⟩ := by
  have := hG.t2Space
  have hc := finite_components_of_isFiniteDimRealLieGroup hG
  have := hc.1
  have := hc.2.1
  have := hc.2.2
  exact ConeGroup.orbitClassEquiv_freeClass (finite_singH_of_isFiniteDimRealLieGroup hG) _
    X.property

/-- **The values of the isomorphism on resolutions**: if a bounded complex `P` of finitely generated
projective modules over the group ring of `G/G₀` is quasi-isomorphic to the reduced singular chains
of `X/G₀`, then `k(X)` is mapped to `∑ (-1)ⁿ [Pₙ]`. -/
theorem ConeGroup.componentClassEquiv_eulerChar
    (X : (IsFreeFiniteTypeGComplex (G := G)).FullSubcategory)
    [ContinuousSMul G X.obj]
    {P : CochainComplex
      (finiteProjectiveModules ℤ[G ⧸ Subgroup.connectedComponentOfOne G]).FullSubcategory ℤ}
    {s : Finset ℤ} (hs : ∀ n ∉ s, IsZero (P.X n))
    (f : forgetProjective.obj P ⟶ (groupRingComplex (G ⧸ Subgroup.connectedComponentOfOne G)).obj
      (pairActionComplex (GTopPair.spaceAction
        (⟨orbit (Subgroup.connectedComponentOfOne G) X.obj, ptSub _⟩ :
          GTopPair (G ⧸ Subgroup.connectedComponentOfOne G))) ℤ)) (hf : QuasiIso f) :
    ConeGroup.componentClassEquiv hG ((ConeGroup.univ _).k X) = SplitK0.eulerChar.{0} P s := by
  have hc := finite_components_of_isFiniteDimRealLieGroup hG
  have := hc.1
  have := hc.2.1
  exact (ConeGroup.componentClassEquiv_univ hG X).trans
    (projectiveClass_eq_eulerChar ⟨_, X.property.component hG⟩ hs f hf)

/-- **The values of the isomorphism on complexes with one homology group**: if the reduced homology
of `X/G₀` is concentrated in degree `n` and isomorphic to the finitely generated projective module
`P`, then `k(X)` is mapped to `(-1)ⁿ [P]`. -/
theorem ConeGroup.componentClassEquiv_of_concentrated
    (X : (IsFreeFiniteTypeGComplex (G := G)).FullSubcategory) [ContinuousSMul G X.obj] (n : ℕ)
    (P : (finiteProjectiveModules ℤ[G ⧸ Subgroup.connectedComponentOfOne G]).FullSubcategory)
    (h : ∀ q ≠ n, Subsingleton
      (reducedHomology (orbit (Subgroup.connectedComponentOfOne G) X.obj) q))
    (e : reducedHomology (orbit (Subgroup.connectedComponentOfOne G) X.obj) n
      ≃ₗ[ℤ[G ⧸ Subgroup.connectedComponentOfOne G]] P.obj) :
    ConeGroup.componentClassEquiv hG ((ConeGroup.univ _).k X) = (-1) ^ n •
      (SplitK0.of.{0} P : ProjectiveClassGroup ℤ[G ⧸ Subgroup.connectedComponentOfOne G]) := by
  have hc := finite_components_of_isFiniteDimRealLieGroup hG
  have := hc.1
  have := hc.2.1
  exact (ConeGroup.componentClassEquiv_univ hG X).trans
    (projectiveClass_eq_of_concentrated ⟨_, X.property.component hG⟩ n h P e)

/-- **Realization of projective modules**: every finitely generated projective module over the group
ring of `G/G₀` is the only non-zero reduced homology group, in degree `2`, of the orbit space `X/G₀`
of an object `X` of `𝔄_G(1)`. -/
theorem exists_isFreeFiniteTypeGComplex_component (P : Type) [AddCommGroup P]
    [Module ℤ[G ⧸ Subgroup.connectedComponentOfOne G] P]
    [Module.Finite ℤ[G ⧸ Subgroup.connectedComponentOfOne G] P]
    [Module.Projective ℤ[G ⧸ Subgroup.connectedComponentOfOne G] P] :
    ∃ (X : PointedGSpace.{0} G) (_ : ContinuousSMul G X), IsFreeFiniteTypeGComplex X ∧
      (∀ q ≠ 2, Subsingleton
        (reducedHomology (orbit (Subgroup.connectedComponentOfOne G) X) q)) ∧
        Nonempty (reducedHomology (orbit (Subgroup.connectedComponentOfOne G) X) 2
          ≃ₗ[ℤ[G ⧸ Subgroup.connectedComponentOfOne G]] P) :=
  have := hG.t2Space
  have hc := finite_components_of_isFiniteDimRealLieGroup hG
  have := hc.1
  have := hc.2.1
  have := hc.2.2
  exists_isFreeFiniteTypeGComplex_of_projective_lie
    (finite_singH_of_isFiniteDimRealLieGroup hG) _ P

end TopComb
