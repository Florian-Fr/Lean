module

public import TopologicalFLM.PostnikovSection
public import TopologicalFLM.UniversalFactor
public import TauCeti.AlgebraicTopology.Homotopy.CWApproximation.Sigma

@[expose] public section
noncomputable section
open Finset
namespace TopologicalFLM.Postnikov

open Sampling TauCeti ContinuousMap Topology
open scoped Topology.Homotopy
universe u v
variable (r : ℕ) (X : Type u) [TopologicalSpace X]
/-- A CW Postnikov section, also for spaces with several components. -/
abbrev sectionCW := sigmaCWApproximation (P r (TopCat.of X))
variable [CWType X]
def sectionMap : C(X,sectionCW r X) :=
  ((isWeakHomotopyEquivalence_sigmaCWApproximationMap (P r (TopCat.of X))).exists_comp_homotopic
    (eta r (TopCat.of X)).hom).choose
variable [T2Space X]
theorem section_connected : (sectionMap r X).IsNConnected (r+1) := by
  let h := isWeakHomotopyEquivalence_sigmaCWApproximationMap (P r (TopCat.of X))
  apply h.isNConnected_comp_iff.mp
  exact (connected r (TopCat.of X)).of_homotopic (h.exists_comp_homotopic (eta r (TopCat.of X)).hom).choose_spec.symm
omit [CWType X] in
theorem section_truncated : Truncated.IsType (sectionCW r X) r := by
  intro n hn y
  let B := P r (TopCat.of X)
  have := truncated r (TopCat.of X) n hn (sigmaCWApproximationMap B y)
  exact ((isWeakHomotopyEquivalence_sigmaCWApproximationMap B).bijective n y).1.subsingleton

variable {V : Type u} [Fintype V] (K : AbstractSimplicialComplex V)
theorem cw : CWType K.Realization := by
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let _ := K.realizationCWComplex
  infer_instance
attribute [local instance] cw
/-- Theorem 7. The Postnikov map is (r+1)-connected and its CW target
has vanishing higher homotopy groups. The same j works for every r-type. -/
theorem postnikov_factor (hr : 1 ≤ r) (hN : 2 ≤ Fintype.card V) :
    constant r ≤ (2 : ℝ)^(40*r^2) ∧
    (sectionMap r K.Realization).IsNConnected (r+1) ∧ Truncated.IsType (sectionCW r K.Realization) r ∧
    ∃ (Z : FiniteModel.{u} (dimension r (Fintype.card V))) (j : C(K.Realization,Z.set))
      (g : C(Z.set,sectionCW r K.Realization)), (g.comp j).Homotopic (sectionMap r K.Realization) ∧
      (ConnectedSpace K.Realization → ConnectedSpace Z.set) ∧ Universal.{v} r j := by
  obtain ⟨Z,j,v,h,hconn⟩ := neighborhood_factor K r hN
  obtain ⟨b,hb⟩ := Neighborhood.extend_low K (section_truncated r K.Realization) (sectionMap r K.Realization)
  refine ⟨constant_quadratic r hr,section_connected r K.Realization,section_truncated r K.Realization,
    Z,j,b.comp v,((Homotopic.refl b).comp h).trans hb,hconn,fun T _ ht f => ?_⟩
  obtain ⟨f',hf⟩ := Neighborhood.extend_low K ht f
  exact ⟨f'.comp v,((Homotopic.refl f').comp h).trans hf⟩
end TopologicalFLM.Postnikov
