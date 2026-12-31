import RandomThresholds.PlanarEnumerationTreeRealization
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
variable {V : Type} [LinearOrder V] [Finite V]

omit [Finite V] in
mutual
theorem tree_edge_vertices {e : Finset V} (T : BlockTree V)
    (h : treeHasEdge e T) (v : V) (hv : v∈e) : treeHasVertex v T := by
  cases T with
  | node b m ch =>
    rcases h with hb|hc
    · exact Or.inl (mem_vertices_of_mem hb hv)
    · exact Or.inr (forest_edge_vertices ch hc v hv)
theorem forest_edge_vertices {e : Finset V} (ch : BlockForest V)
    (h : forestHasEdge e ch) (v : V) (hv : v∈e) : forestHasVertex v ch := by
  cases ch with
  | nil => exact h
  | cons x T ch =>
    rcases h with hT|hc
    · exact Or.inl (tree_edge_vertices T hT v hv)
    · exact Or.inr (forest_edge_vertices ch hc v hv)
end

#print axioms graft_edge_iff
end RandomThresholds.PlanarEnumeration
