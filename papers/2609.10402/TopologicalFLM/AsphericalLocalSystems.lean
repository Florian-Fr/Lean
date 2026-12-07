module

public import TopologicalFLM.AsphericalDimension
public import TauCeti.AlgebraicTopology.LocalCoefficient.Representation

public section
noncomputable section
namespace TopologicalFLM.Geometry

open CategoryTheory TauCeti LocalCoefficientSystem ConnectedCover ContinuousMap

/-- Every local system on the base of a simply connected principal cover is
associated to a representation of the group of sheets. -/
theorem exists_associated_system {E X : TopCat.{0}} {p : E ⟶ X} {G : Type} [Group G] [MulAction G E]
    [SimplyConnectedSpace E] [PathConnectedSpace X] (hp : IsQuotientCoveringMap p G)
    (k : Type) [CommRing k] (L : LocalCoefficientSystem.{0,0,0} k X) (x : X) :
    ∃ A : Rep.{0} k G, Nonempty (hp.associatedLocalSystem (p := p) k A ≅ L) := by
  obtain ⟨z,hz⟩ := hp.surjective x
  let s : p ⁻¹' {x} := ⟨z,hz⟩
  let a := (hp.fundamentalGroupEquiv s).trans (MulEquiv.inv' G).symm
  let A := Rep.of ((monodromyRepresentation L x).comp a.symm.toMonoidHom)
  let η := hp.associatedLocalSystemFiberIso (p := p) k A s
  refine ⟨A,⟨TauCeti.Groupoid.natIsoOfEnd (FundamentalGroupoid.nonempty_hom _) η ?_⟩⟩
  intro f
  let γ := FundamentalGroup.fromArrow f
  have hρ : ModuleCat.ofHom (A.ρ (hp.fiberEquivGroup s (hp.isCoveringMap.monodromy f s))⁻¹) = L.map f := by
    have hkey : (hp.fiberEquivGroup s (hp.isCoveringMap.monodromy f s))⁻¹ = a γ := rfl
    rw [hkey]
    ext v
    change monodromyRepresentation L x (a.symm (a γ)) v = L.map f v
    rw [a.symm_apply_apply]
    rfl
  apply (cancel_epi η.inv).1
  rw [← Category.assoc, hp.associatedLocalSystemFiberIso_inv_map (p := p),
    hp.associatedLocalSystemFiberIso_inv_comp_hom (p := p), hρ, Iso.inv_hom_id_assoc]

/-- On a path-connected aspherical space of CW type, vanishing for all local systems
above degree `d` is equivalent to integral group cohomological dimension at most `d`. -/
theorem local_dimension_iff_group (X : Type) [TopologicalSpace X] [CWType X] [PathConnectedSpace X]
    (ht : Truncated.IsType X 1) (x : X) (d : ℕ) : LocalLE X d ↔ CdLE (FundamentalGroup X x) d := by
  refine ⟨cd_of_aspherical_local X ht x d,?_⟩
  intro h L n hn
  let G := FundamentalGroup X x
  have hx : IsAspherical X x := isAspherical_iff.mpr ⟨inferInstance, fun j => ht (j+2) (by omega) x⟩
  obtain ⟨e,_,_⟩ := hx.exists_homotopyEquiv_classifyingSpace (MulEquiv.refl G)
  let p : C(universalGSpace G,classifyingSpace G) := ⟨classifyingSpaceProj G,continuous_classifyingSpaceProj G⟩
  have hp : IsQuotientCoveringMap p G := isQuotientCoveringMap_classifyingSpaceProj G
  have : ContractibleSpace (Pull hp e.toFun) := (hp.isCoveringMap.pullbackHomotopyEquiv e).contractibleSpace
  let q := TopCat.ofHom (Pull.fst hp e.toFun)
  have hq : IsQuotientCoveringMap q G := Pull.quotient hp e.toFun
  obtain ⟨A,⟨j⟩⟩ := exists_associated_system (p := q) hq ℤ L x
  have hz := (hq.cohomologyIsoGroupCohomology (p := q) ℤ A n).toLinearEquiv.toEquiv.subsingleton_congr.2 (h A n hn)
  let a := cohomologyCoefficientMap j.hom n
  let b := cohomologyCoefficientMap j.inv n
  have eq : b ≫ a = 𝟙 _ := by simp [a,b,← cohomologyCoefficientMap_comp]
  have inj : Function.Injective b := fun _ _ he =>
    (show Function.LeftInverse a b from fun z => ConcreteCategory.congr_hom eq z).injective he
  exact inj.subsingleton

/-- All integral local systems on an aspherical homotopy triangulation satisfy the
same cohomological dimension bound as its fundamental group. -/
theorem local_dimension_unconditional {V X : Type} [Fintype V] [TopologicalSpace X] [PathConnectedSpace X]
    (K : AbstractSimplicialComplex V) (e : HomotopyEquiv K.Realization X) (ht : Truncated.IsType X 1) :
    LocalLE X (Postnikov.dimension 1 (Fintype.card V)) := by
  have := Postnikov.cw K
  have := e.symm.cwType
  let x := Classical.arbitrary X
  exact (local_dimension_iff_group X ht x _).2 (cohomological_dimension_unconditional K e ht x)

end TopologicalFLM.Geometry
