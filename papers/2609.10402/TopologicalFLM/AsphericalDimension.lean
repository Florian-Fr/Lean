module

public import TopComb.Cohomology.Dimension.CellularCover
public import TopComb.Cohomology.Dimension.Resolution
public import TopComb.Covering.EquivariantLift
import all TauCeti.Topology.CWComplex.Comparison
import all TauCeti.Topology.CWComplex.Classical.Covering
public import TopComb.Cohomology.Dimension.Domination
public import TopologicalFLM.LocalDimension
public import TopologicalFLM.UniversalFactor

public section
noncomputable section
namespace TopologicalFLM.Geometry
open TopComb TopComb.Geometry

open Set Topology Topology.RelCWComplex TauCeti CategoryTheory ContinuousMap ConnectedCover

variable {B D E U G : Type} [TopologicalSpace B] [T2Space B] [TopologicalSpace D] [T2Space D]
    [TopologicalSpace E] [TopologicalSpace U] [Group G] [MulAction G E] [MulAction G U]

/-- The fundamental group of an aspherical homotopy triangulation on `N` vertices has
integral cohomological dimension at most the dimension in the Postnikov factorization. -/
theorem cohomological_dimension {V X : Type} [Fintype V] [TopologicalSpace X]
    [PathConnectedSpace X] (K : AbstractSimplicialComplex V) (e : HomotopyEquiv K.Realization X)
    (ht : Truncated.IsType X 1) (x : X) :
    CdLE (FundamentalGroup X x) (Postnikov.dimension 1 (Fintype.card V)) := by
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let _ := K.realizationCWComplex
  have : CWType X := e.symm.cwType
  let G := FundamentalGroup X x
  have hx : IsAspherical X x := isAspherical_iff.mpr ⟨inferInstance,fun n => ht (n+2) (by omega) x⟩
  obtain ⟨b,_,_⟩ := hx.exists_homotopyEquiv_classifyingSpace (MulEquiv.refl G)
  let u := e.trans b
  let p : C(universalGSpace G,classifyingSpace G) := ⟨classifyingSpaceProj G,continuous_classifyingSpaceProj G⟩
  have hp : IsQuotientCoveringMap p G := isQuotientCoveringMap_classifyingSpaceProj G
  have : ContractibleSpace (Pull hp u.toFun) := (hp.isCoveringMap.pullbackHomotopyEquiv u).contractibleSpace
  obtain ⟨Z,f,g,H⟩ := domination K e ht
  let _ := cwComplexUniv Z.set
  have h := ((Homotopic.refl e.invFun).comp (H.comp (Homotopic.refl e.toFun))).trans e.left_inv
  apply cd_of_cw_domination (Pull.quotient hp u.toFun) (f.comp e.toFun) (e.invFun.comp g) h
  intro n hn
  exact ((toRelativeCWComplex Z.set).toRelCWComplexCellEquiv n).isEmpty_congr.2 (Z.dim n hn)

end TopologicalFLM.Geometry
