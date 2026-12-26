module

public import TopComb.PolygonComplexes.Polygons
public import TopComb.PolygonComplexes.SimplyConnected

/-!
# Complexes of cycles in graphs, overview

Let `𝒞` be a family of cycles in a graph `G`, given as subgraphs. Attaching a 2-cell to `G` along
every member of `𝒞` gives a regular cell complex of dimension at most two. The basis complexes of
greedoids are of this form. In this directory the complex is represented by the poset `Cell 𝒞` of
its closed cells: the vertices, the edges and the members of `𝒞`.

* `TopComb.PolygonComplexes.Walks`: homotopies of walks in a graph with respect to a family of
  closed walks (`WalkHomotopic`), the closed walks of a family of cycles (`CellLoop`), a criterion
  for all walks with the same ends to be homotopic (`homotopic_of_forall_adj`), and walks in one
  cycle (`homotopic_of_le_cycle`).
* `TopComb.PolygonComplexes.Polygons`: triangles and squares, and the homotopies across them
  (`homotopic_of_triangle`, `homotopic_of_square`).
* `TopComb.PolygonComplexes.Cells`: the poset `Cell 𝒞`, its spherical lower intervals
  (`hasSphericalLowerIntervals_cell`), the finite regular CW complex with this face poset
  (`exists_isRegularCW_cell`), and the cells of an induced subgraph (`nonempty_cellEmbeddingIso`).
* `TopComb.PolygonComplexes.SimplyConnected`: the complex is simply connected if and only if `G` is
  connected and any two walks with the same ends are homotopic (`isConnBelow_two_cell_iff`).

The example attaches 2-cells along all triangles of a complete graph.
-/

public section

open SimpleGraph TopologicalSpace TauCeti.AbstractSimplicialComplex

namespace TopComb.PolygonComplexes

/-- The complete graph with 2-cells along all triangles is simply connected. -/
example {V : Type*} [Nonempty V] :
    IsConnBelow 2 (orderComplex (Cell {C : (completeGraph V).Subgraph |
      ∃ (v : V) (w : (completeGraph V).Walk v v), w.IsCycle ∧ w.length = 3 ∧ w.toSubgraph = C}
        )).Realization := by
  classical
  refine (isConnBelow_two_cell_iff ?_).2 ⟨connected_top, fun {u v} p q => ?_⟩
  · rintro C ⟨v, w, hw, -, h⟩
    exact ⟨v, w, hw, h⟩
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine homotopic_of_forall_adj (cellLoop_backtrack _) (v₀ := v₀)
    (fun v => if h : v₀ = v then Walk.nil.copy rfl h else .cons h .nil) (fun u v h => ?_) p q
  by_cases hu : v₀ = u
  · subst hu
    simp only [dite_true, dite_eq_right h.ne]
    rfl
  by_cases hv : v₀ = v
  · subst hv
    rw [dite_eq_right hu, dite_eq_left rfl]
    exact homotopic_nil_of_mem (.backtrack (G := completeGraph V) hu)
  rw [dite_eq_right hu, dite_eq_right hv]
  exact homotopic_of_triangle (G := completeGraph V) (h₃ := Ne.symm hv)
    ⟨_, _, isCycle_triangle _ _ _, rfl, rfl⟩

end TopComb.PolygonComplexes
