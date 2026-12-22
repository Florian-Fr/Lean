module

public import GHSpheres.KatzDecomposition
public import GHSpheres.KatzJoin

/-!
# From the upper factor to a topological join

The lower factor has a compact model given by the sphere. A compact model
of the order complex of the zero-spanning faces thus suffices to express
the homotopy type using the ordinary join of spaces.
-/

@[expose] public section

noncomputable section

namespace GHSpheres.Katz

open TopComb TopComb.Rips AbstractSimplicialComplex
open scoped ContinuousMap

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]

private theorem nonempty_vertices {α : Type*} {L : AbstractSimplicialComplex α}
    {T : Type*} [TopologicalSpace T] [Nonempty T] (e : L.Realization ≃ₕ T) :
    Nonempty α := by
  obtain ⟨y⟩ := ‹Nonempty T›
  obtain ⟨x, -⟩ := (L.isRelLowerSet_faces (support_mem L (e.invFun y))).1
  exact ⟨x⟩

/-- Substitute a compact model of the upper factor in the join decomposition. -/
theorem join_of_upper {K : AbstractSimplicialComplex (S 2)}
    (h : Nonempty (K.Realization ≃ₕ ((lowerPart K).join (upperPart K)).Realization) ∧
      Nonempty ((lowerPart K).Realization ≃ₕ S 2))
    (d : (upperPart K).Realization ≃ₕ X) :
    Nonempty (K.Realization ≃ₕ QuotientJoin (S 2) X) := by
  obtain ⟨⟨j⟩, ⟨e⟩⟩ := h
  have := nonempty_vertices e
  have := nonempty_vertices d
  exact ⟨j.trans (Join.equivalence e d).some⟩

end GHSpheres.Katz
