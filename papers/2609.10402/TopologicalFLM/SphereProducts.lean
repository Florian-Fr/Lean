module

public import TopologicalFLM.GeneratedClasses
public import TopComb.Cohomology.SphereProducts

@[expose] public section
noncomputable section
open Finset
namespace TopologicalFLM.Postnikov
open TopComb TopComb.Postnikov

open CategoryTheory Linear MonoidalCategory CartesianMonoidalCategory TauCeti Module Topology
attribute [local instance 1500] ModuleCat.instLinear

variable {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)

/-- Corollaries 8 and 26, products of spheres of positive dimensions bounded by r. -/
theorem sphere_product (l : List ℕ) {r} (hne : l ≠ []) (hr : ∀ d ∈ l,0 < d ∧ d ≤ r)
    (e : ContinuousMap.HomotopyEquiv K.Realization (spheres l)) : Estimates r l.sum (Fintype.card V) := by
  obtain ⟨x,hx,h⟩ := generated_top l hne hr
  have hd : 0 < l.sum := by
    cases l with
    | nil => contradiction
    | cons a l => have := (hr a (by simp)).1; rw [List.sum_cons];omega
  exact homotopy_generated_bound K (nodes K hd (pull_ne e h)) e hx h
end TopologicalFLM.Postnikov
