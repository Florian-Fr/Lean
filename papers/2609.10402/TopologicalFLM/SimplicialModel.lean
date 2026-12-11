module

public import TopologicalFLM.OrbitMatrix

@[expose] public section
noncomputable section
namespace TopologicalFLM.GroupMatrix
open TopComb

open Set Topology Finset TauCeti ConnectedCover EquivariantMorse Permutations Filter
open scoped Classical Permutations Manifold ContDiff
variable {Γ I J : Type} [Group Γ] [Fintype I] [Fintype J] [MulAction Γ I] [MulAction Γ J]

variable [Fintype Γ] [Nontrivial I] [Nontrivial J]
variable (K : AbstractSimplicialComplex J) [MulAction Γ K.Realization]
/-- The action on the realization is specified by its barycentric coordinates.
The carrier list may be taken to be the facets. -/
structure Carrier (Γ I : Type) [Group Γ] [MulAction Γ J] [MulAction Γ I] [MulAction Γ K.Realization] where
  F : I → Finset J
  cover : ∀ s ∈ K,∃ i,s ⊆ F i
  permutes : ∀ (t : Γ) i j,t • j ∈ F (t • i) ↔ j ∈ F i
  separates : ∀ (t : Γ),t ≠ 1 → ∀ i j,j ∈ F i → t • j ∉ F i
  action : Equivariant Γ (Neighborhood.coord K)

theorem simplicial_model (density : DensityInput) (lift : CoverLiftInput) (A : Carrier K Γ I) :
    ∃ (W : FreeModel Γ ⌊4*Real.log (Fintype.card J)*Real.log (Fintype.card I)⌋₊)
      (j : C(K.Realization,W.total)),Equivariant Γ j := by
  refine incidence_model density lift A.F A.permutes A.separates (Neighborhood.coord K) A.action
    (Neighborhood.coord_prob K) (fun x => ?_)
  obtain ⟨i,hi⟩ := A.cover _ (K.support_mem x)
  exact ⟨i,fun j hj => hi (Finsupp.mem_support_iff.mpr hj)⟩
end TopologicalFLM.GroupMatrix
