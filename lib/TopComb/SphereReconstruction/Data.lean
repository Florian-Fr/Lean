module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic

/-!
# A shelling of a complex on nine vertices

The tetrahedra are ordered by a shelling. The facet indices start at zero.
-/

@[expose] public section

namespace TopComb.SphereReconstruction.Example

/-- Facets in shelling order. -/
def facet : Fin 24 → Finset (Fin 9)
  | 0 => {0, 4, 7, 8}
  | 1 => {0, 1, 4, 8}
  | 2 => {0, 3, 7, 8}
  | 3 => {1, 4, 5, 8}
  | 4 => {1, 2, 4, 5}
  | 5 => {1, 2, 5, 8}
  | 6 => {0, 3, 6, 7}
  | 7 => {4, 5, 7, 8}
  | 8 => {0, 4, 5, 7}
  | 9 => {0, 5, 6, 7}
  | 10 => {0, 4, 5, 6}
  | 11 => {3, 5, 7, 8}
  | 12 => {2, 3, 5, 8}
  | 13 => {0, 2, 3, 8}
  | 14 => {0, 2, 3, 6}
  | 15 => {3, 5, 6, 7}
  | 16 => {0, 1, 4, 6}
  | 17 => {0, 1, 6, 8}
  | 18 => {3, 4, 5, 6}
  | 19 => {0, 2, 6, 8}
  | 20 => {2, 3, 4, 5}
  | 21 => {2, 3, 4, 6}
  | 22 => {1, 2, 6, 8}
  | _ => {1, 2, 4, 6}

/-- Two tetrahedra are adjacent when their intersection is a triangle. -/
abbrev Adj (i j : Fin 24) : Prop := (facet i ∩ facet j).card = 3

end TopComb.SphereReconstruction.Example
