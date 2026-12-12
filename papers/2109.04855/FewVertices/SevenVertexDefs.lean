module

public import FewVertices.Defs

@[expose] public section

/-! # The seven-vertex complex in Remark 11 -/

namespace FewVertices

/-- The eleven tetrahedra of Remark 11, with `0` denoting its vertex `v`. -/
def remark11Facets : Finset (Finset (Fin 7)) :=
  {{1,2,3,4}, {3,4,5,6}, {5,6,1,2},
   {0,1,2,3}, {0,2,3,4}, {0,3,4,5}, {0,4,5,6}, {0,5,6,1}, {0,6,1,2},
   {0,1,3,5}, {0,2,4,6}}

/-- The abstract complex of all nonempty subfaces of the listed tetrahedra. -/
def sevenVertexComplex : TopComb.Cx 6 where
  faces := {s | s.Nonempty ∧ ∃ t ∈ remark11Facets, s ⊆ t}
  nonempty_of_mem _ hs := hs.1
  down_closed _ hs _ hsub hne := by
    obtain ⟨_,t,ht,hs⟩ := hs
    exact ⟨hne,t,ht,hsub.trans hs⟩

end FewVertices
