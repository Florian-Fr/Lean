module

public import TopologicalFLM.LocalDimension
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Uniqueness
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Contractible

@[expose] public section
noncomputable section
namespace TopologicalFLM.Geometry

open CategoryTheory TauCeti Topology ContinuousMap ConnectedCover

/-- Local cohomological vanishing on the base of a contractible principal cover implies
group cohomological vanishing for its group of sheets, with arbitrary integral coefficients. -/
theorem cd_of_contractible_cover {X E G : Type} [TopologicalSpace X] [TopologicalSpace E]
    [Group G] [MulAction G E] [ContractibleSpace E] {p : C(E,X)}
    (hp : IsQuotientCoveringMap p G) {d : ℕ} (h : LocalLE X d) : CdLE G d := by
  intro A n hn
  let q := TopCat.ofHom p
  have hp' : IsQuotientCoveringMap q G := hp
  let e := hp'.cohomologyIsoGroupCohomology (p := q) ℤ A n
  exact e.toLinearEquiv.toEquiv.subsingleton_congr.mp
    (h (hp'.associatedLocalSystem (p := q) ℤ A) n hn)

/-- Brown's comparison on an arbitrary path-connected aspherical space of CW type.
Pull Milnor's cover back along a homotopy equivalence to the classifying space. -/
theorem cd_of_aspherical_local (X : Type) [TopologicalSpace X] [CWType X] [PathConnectedSpace X]
    (ht : Truncated.IsType X 1) (x : X) (d : ℕ) (h : LocalLE X d) : CdLE (FundamentalGroup X x) d := by
  let G := FundamentalGroup X x
  have hx : IsAspherical X x := isAspherical_iff.mpr ⟨inferInstance, fun n => ht (n+2) (by omega) x⟩
  obtain ⟨e, _, _⟩ := hx.exists_homotopyEquiv_classifyingSpace (MulEquiv.refl G)
  let p : C(universalGSpace G, classifyingSpace G) :=
    ⟨classifyingSpaceProj G, continuous_classifyingSpaceProj G⟩
  have hp : IsQuotientCoveringMap p G := isQuotientCoveringMap_classifyingSpaceProj G
  have : ContractibleSpace (Pull hp e.toFun) :=
    (hp.isCoveringMap.pullbackHomotopyEquiv e).contractibleSpace
  exact cd_of_contractible_cover (Pull.quotient hp e.toFun) h

/-- The general dimension result only needs homotopy invariance and cellular vanishing of
the direct local cochain complex. -/
theorem LocalInput.of_homotopy_cellular
    (h : ∀ (X : Type) [TopologicalSpace X] (f : C(X,X)), f.Homotopic (ContinuousMap.id X) →
      ∀ (L : Local X) n, Function.Injective (LocalCoefficientSystem.cohomologyPullback (TopCat.ofHom f) L n))
    (c : ∀ d (Z : Sampling.FiniteModel.{0} d), LocalLE Z.set d) : LocalInput :=
  ⟨h,c,cd_of_aspherical_local⟩

end TopologicalFLM.Geometry
