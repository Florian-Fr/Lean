module

public import TopComb.Hom.Configuration
public import TopComb.Polytope.SimplexDifference

/-!
# Chapter 9, Section 2: complete bipartite subgraphs of complete graphs

D. N. Kozlov, *Combinatorial Algebraic Topology*, Example 9.19 (4), p. 139.

The complete graph `K_n` is `LoopGraph.complete n`, and the poset of the cells of `Bip(G)` is
`bipCells G.Adj`, as in `Section2.lean`. The simplex `Δ^{n-1}` is the standard simplex with `n`
vertices, and `simplexDifference (Fin n)` is the Minkowski sum `Δ^{n-1} + (-Δ^{n-1})`.
-/

@[expose] public section

open TopComb TopComb.HomComplex TopComb.Polytope PaperLib
open scoped Pointwise

namespace CombinatorialAlgebraicTopology

/-- **Example 9.19 (4)** (p. 139), for the posets of faces. The poset of the cells of `Bip(K_n)` is
isomorphic to the poset of the nonempty proper faces of the Minkowski sum `Δ^{n-1} + (-Δ^{n-1})`:
the cell `(A, B)` corresponds to the face `conv {e_a | a ∈ A} + conv {-e_b | b ∈ B}`. -/
theorem example_9_19_4 (n : ℕ) :
    ∃ e : bipCells (LoopGraph.complete n).Adj ≃o
        polytopeProperFaces (simplexDifference (Fin n)),
      ∀ p, (e p).1 = convexHull ℝ ((fun a => Pi.single a (1 : ℝ)) '' (p.1.1.1 : Set _)) +
        convexHull ℝ ((fun b => -Pi.single b (1 : ℝ)) '' (p.1.2.1 : Set _)) :=
  ⟨bipCompleteIso (Fin n), fun _ => simplexDifferenceFace_eq_convexHull _ _⟩

/-- **Example 9.19 (4)** (p. 139), for the spaces. The space of `Bip(K_n) = Hom(K₂, K_n)` is
homeomorphic to the relative boundary of the Minkowski sum `Δ^{n-1} + (-Δ^{n-1})` by the map
`(x, y) ↦ x - y`, which maps the closed cell `(A, B)` onto the face
`conv {e_a | a ∈ A} + conv {-e_b | b ∈ B}`. -/
theorem example_9_19_4_homeomorph (n : ℕ) :
    ∃ Φ : HomSp (LoopGraph.complete 2).Adj (LoopGraph.complete n).Adj ≃ₜ
        intrinsicFrontier ℝ (simplexDifference (Fin n)),
      (∀ x, (Φ x : Fin n → ℝ) = x.pt 0 - x.pt 1) ∧
      ∀ η : HomCell (LoopGraph.complete 2).Adj (LoopGraph.complete n).Adj,
        (fun x => (Φ x : Fin n → ℝ)) '' HomSp.closedCell η.1 =
          convexHull ℝ ((fun a => Pi.single a (1 : ℝ)) '' ((η.1 0).1 : Set _)) +
            convexHull ℝ ((fun b => -Pi.single b (1 : ℝ)) '' ((η.1 1).1 : Set _)) :=
  ⟨homEdgeHomeomorph (Fin n), fun _ => rfl, fun η =>
    (image_homEdgeHomeomorph_closedCell η).trans (simplexDifferenceFace_eq_convexHull _ _)⟩

end CombinatorialAlgebraicTopology
