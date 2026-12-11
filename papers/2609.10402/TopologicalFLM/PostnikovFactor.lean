module

public import TopComb.Homotopy.PostnikovSection
public import TopologicalFLM.UniversalFactor
public import TauCeti.AlgebraicTopology.Homotopy.CWApproximation.Sigma

@[expose] public section
noncomputable section
open Finset
namespace TopologicalFLM.Postnikov
open TopComb TopComb.Postnikov

open Sampling TauCeti ContinuousMap Topology
open scoped Topology.Homotopy
universe u v
variable (r : ℕ) (X : Type u) [TopologicalSpace X]
variable [CWType X]
variable [T2Space X]

variable {V : Type u} [Fintype V] (K : AbstractSimplicialComplex V)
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
