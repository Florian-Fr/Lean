module

public import TopComb.ConnectedPartitions.Overview
public import TopComb.HigherBasisComplexes.Overview

/-!
# Section 6: partitions of graphs and higher basis complexes

A. Björner, *Topological methods*, Theorem 6.1, p. 1830, and p. 1833.

`G.IsVertexConnected k` says that `G` has more than `k` vertices and that no two vertices can be
separated by removing fewer than `k` other vertices.

Page 1833 mentions a higher-dimensional basis complex of a `k`-connected interval greedoid without
defining it. Here it is read as the poset `basisCells F k` of sets of bases, ordered by inclusion:
see `section_6_higherBasisComplex_mem`. For `k = 3` its cells of dimension at most two are the bases,
edges, triangles and squares of the basis complex (`section_6_higherBasisComplex_three`).
`IsConnBelow (k - 1) X` says that `X` is `(k - 2)`-connected.
-/

@[expose] public section

open Finset TauCeti.AbstractSimplicialComplex TopComb TopComb.Greedoids TopComb.PolygonComplexes
  TopComb.HigherBasisComplexes TopologicalSpace

namespace TopologicalMethods

/-- **Theorem 6.1** (Lovász 1977, Győri 1978; p. 1830). Let `G = (V, E)` be a `k`-connected graph,
`v₁, …, v_k` different vertices, and `n₁, …, n_k` positive integers with `n₁ + ⋯ + n_k = |V|`. Then
there is a partition of `V` into sets `V₁, …, V_k` such that `v_i ∈ V_i`, `|V_i| = n_i`, and `V_i`
spans a connected subgraph of `G`, for all `i`. -/
theorem theorem_6_1 {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hG : G.IsVertexConnected k) {v : Fin k → V} (hv : Function.Injective v) {n : Fin k → ℕ}
    (hn : ∀ i, 0 < n i) (hsum : ∑ i, n i = Fintype.card V) :
    ∃ U : Fin k → Finset V, (Pairwise fun i j => Disjoint (U i) (U j)) ∧ (∀ x, ∃ i, x ∈ U i) ∧
      ∀ i, v i ∈ U i ∧ (U i).card = n i ∧ (G.induce (U i : Set V)).Connected := by
  classical
  exact ConnectedPartitions.exists_connected_partition hG.isVertexReachable hv hn hsum

variable {E : Type*} [DecidableEq E] {F : Greedoid E} {k : ℕ}

/-- **The higher basis complex** (p. 1833), the reading used here: its cells are the sets `c` of
bases for which there are a set `A` with at least `r - (k - 1)` elements and a matroid `M` on `E` such
that `c` is the set of the bases of `M`, all of them contain `A`, and every independent set of `M`
that contains `A` is feasible. -/
theorem section_6_higherBasisComplex_mem {c : Set (Finset E)} : c ∈ basisCells F k ↔
    ∃ (A : Finset E) (M : Matroid E), F.rank ≤ A.card + (k - 1) ∧
      (∀ B : Finset E, B ∈ c ↔ M.IsBase (B : Set E)) ∧ (∀ B ∈ c, F.IsBase B) ∧ (∀ B ∈ c, A ⊆ B) ∧
      ∀ I : Finset E, M.Indep (I : Set E) → A ⊆ I → F.Feasible I :=
  ⟨fun ⟨A, M, h, h'⟩ => ⟨A, M, h, h'.1, h'.2, h'.3, h'.4⟩,
    fun ⟨A, M, h, h1, h2, h3, h4⟩ => ⟨A, M, h, h1, h2, h3, h4⟩⟩

variable [Finite E]

/-- **The connectivity of higher basis complexes** (p. 1833): for a `k`-connected interval greedoid,
`k ≥ 1`, the higher basis complex is `(k - 2)`-connected. -/
theorem section_6_higherBasisComplex (hF : F.IsInterval) (hk : F.IsKConnected k) (hk1 : 1 ≤ k) :
    IsConnBelow (k - 1) (orderComplex (basisCells F k)).Realization :=
  isConnBelow_basisCells hF hk hk1

/-- **The case `k = 3`** (pp. 1831–1833): mapping a cell of the basis complex, which is a basis, an
edge, a triangle or a square, to the set of its vertices is an isomorphism to the poset of the
cells of the higher basis complex of order `3` whose dimension is at most two. The dimension is that
of the convex hull of the indicator vectors of the bases. -/
theorem section_6_higherBasisComplex_three (F : Greedoid E) :
    ∃ e : BasisCell F ≃o {c : basisCells F 3 // cellDim c.1 ≤ 2},
      ∀ d, (e d).1.1 = Subtype.val '' d.1.verts :=
  ⟨basisCellIso F, coe_basisCellIso⟩

/-- **A simplicial version** (p. 1833): for a `k`-connected interval greedoid of rank `r`, `k ≥ 1`,
consider the simplicial complex on the set of the bases whose simplices are the sets of bases for
which there is a set `A` with at least `r - (k - 1)` elements such that all sets between `A` and a
member are feasible. It is `(k - 2)`-connected. -/
theorem section_6_simplicialBasisComplex (hF : F.IsInterval) (hk : F.IsKConnected k)
    (hk1 : 1 ≤ k) : IsConnBelow (k - 1) (basisSimplices F k).Realization ∧
      ∀ σ : Finset (Base F), σ ∈ basisSimplices F k ↔ σ.Nonempty ∧ ∃ A : Finset E,
        F.rank ≤ A.card + (k - 1) ∧ ∀ B ∈ σ, A ⊆ B.1 ∧ ∀ C, A ⊆ C → C ⊆ B.1 → F.Feasible C :=
  ⟨isConnBelow_basisSimplices hF hk hk1, fun _ => Iff.rfl⟩

end TopologicalMethods
