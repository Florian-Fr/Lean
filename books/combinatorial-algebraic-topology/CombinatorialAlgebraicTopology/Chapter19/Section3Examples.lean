module

public import CombinatorialAlgebraicTopology.Chapter19.Section3Bound
public import TopComb.Hom.HomologyTestExamples
public import TopComb.Hom.LayeredGraphPaths
public import TopComb.Hom.TetrahedronPathCells

/-!
# Chapter 19, Section 3: examples of homology tests

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 19.3.4, Examples 1–3, pp. 341–345.

The complex `Bip(G)` of the book is `Hom(K₂, G)`. The bound given by a homology test is
`HomComplex.homologyTestBound`, see `CombinatorialAlgebraicTopology.Chapter19.Section3Bound`.
-/

@[expose] public section

open TopComb TopComb.HomComplex SimpleGraph CategoryTheory.Limits
open scoped ContinuousMap

namespace CombinatorialAlgebraicTopology

/-! ### Example 1 -/

/-- **Section 19.3.4, Example 1** (p. 341), the complexes. Let `G` be the disjoint union of an edge
and a triangle. Then `Bip(G)` is the disjoint union of two isolated points and a circle, the complex
`Hom(K₃, G)` consists of six isolated points, and `Hom(C₅, G)` is the disjoint union of two
circles. -/
theorem example_19_3_4_1_complexes :
    Nonempty (HomSp (⊤ : SimpleGraph (Fin 2)).Adj edgeTriangle.Adj ≃ₜ Fin 2 ⊕ Circle) ∧
      Nonempty (HomSp (⊤ : SimpleGraph (Fin 3)).Adj edgeTriangle.Adj ≃ₜ Fin 6) ∧
      Nonempty (HomSp (cycleGraph 5).Adj edgeTriangle.Adj ≃ₜ Bool × Circle) :=
  ⟨nonempty_homeomorph_edge_edgeTriangle, nonempty_homeomorph_triangle_edgeTriangle,
    ⟨pentagonEdgeTriangleHomeomorph⟩⟩

/-- **Section 19.3.4, Example 1** (p. 341), the homology groups: `H̃₀(Bip(G); ℤ₂) = ℤ₂²` and
`H̃₀(Hom(K₃, G); ℤ₂) = ℤ₂⁵`. -/
theorem example_19_3_4_1_homology :
    Module.finrank Height.F ((TauCeti.reducedSingularHomologyFunctor Height.R 0).obj
      (TopCat.of (HomSp (⊤ : SimpleGraph (Fin 2)).Adj edgeTriangle.Adj))) = 2 ∧
    Module.finrank Height.F ((TauCeti.reducedSingularHomologyFunctor Height.R 0).obj
      (TopCat.of (HomSp (⊤ : SimpleGraph (Fin 3)).Adj edgeTriangle.Adj))) = 5 :=
  ⟨finrank_reducedHomology_edge_edgeTriangle, finrank_reducedHomology_triangle_edgeTriangle⟩

/-- **Section 19.3.4, Example 1** (p. 341), the bounds. The homology tests with `K₂`, `K₃` and `C₅`
give the bounds `2`, `3` and `3`, and `χ(G) = 3`. -/
theorem example_19_3_4_1 :
    edgeTriangle.chromaticNumber = 3 ∧
      homologyTestBound (⊤ : SimpleGraph (Fin 2)) edgeTriangle = 2 ∧
      homologyTestBound (⊤ : SimpleGraph (Fin 3)) edgeTriangle = 3 ∧
      homologyTestBound (cycleGraph 5) edgeTriangle = 3 :=
  ⟨chromaticNumber_edgeTriangle, homologyTestBound_edge_edgeTriangle,
    homologyTestBound_triangle_edgeTriangle, homologyTestBound_pentagon_edgeTriangle⟩

/-! ### Example 2 -/

section Two

variable {l : ℕ} (hl : 4 ≤ l)

include hl

/-- **Section 19.3.4, Example 2** (pp. 341–342), the maximal cells of `Bip(G)`. The vertices of the
attached path are `0, …, l + 1`, and the other two vertices of `K₄` are `l + 2` and `l + 3`. A cell
`[A, B]` is maximal if and only if it is one of the four tetrahedra `[{x}, N(x)]`, `[N(x), {x}]`
with `x = 0` or `x = l + 1`, or one of the `2l` edges `[{x}, {x - 1, x + 1}]`,
`[{x - 1, x + 1}, {x}]` with `1 ≤ x ≤ l`, or a maximal cell of `Bip(K₄)`, that is `A` and `B` are
complementary nonempty sets of vertices of `K₄`, with `A` and `B` different from `{0}` and
`{l + 1}`. -/
theorem example_19_3_4_2_maximal_cells (p : bipCells (tetrahedronPath l).Adj) :
    IsMax p ↔ (∃ x : Fin (l + 4), x.val ≤ l + 1 ∧
      ((p.1.1.1 = {x} ∧ p.1.2.1 = tetrahedronPathNeighbors l x) ∨
        (p.1.1.1 = tetrahedronPathNeighbors l x ∧ p.1.2.1 = {x}))) ∨
      ((∀ x : Fin (l + 4), (x.val = 0 ∨ l + 1 ≤ x.val) ↔ x ∈ p.1.1.1 ∪ p.1.2.1) ∧
        Disjoint p.1.1.1 p.1.2.1 ∧
        ∀ x : Fin (l + 4), x.val = 0 ∨ x.val = l + 1 → p.1.1.1 ≠ {x} ∧ p.1.2.1 ≠ {x}) :=
  isMax_bipCells_tetrahedronPath_iff hl p

/-- **Section 19.3.4, Example 2** (pp. 341–342), the complex `Bip(G)`. Let `G` arise from `K₄` by
attaching a path of length `l + 1`, `l ≥ 4`, to two of its vertices. Then
`Bip(G) ≃ S² ∨ S¹ ∨ S¹`. -/
theorem example_19_3_4_2_bip :
    Nonempty (HomSp (⊤ : SimpleGraph (Fin 2)).Adj (tetrahedronPath l).Adj ≃ₕ
      TopCat.sphereWedge.{0} (![2, 1, 1] : Fin 3 → ℕ)) :=
  nonempty_homotopyEquiv_edge_tetrahedronPath hl

/-- **Section 19.3.4, Example 2** (p. 342), the homology groups: `H̃₀(Bip(G); ℤ₂) = 0` and
`H̃₁(Bip(G); ℤ₂) = ℤ₂²`. -/
theorem example_19_3_4_2_homology :
    IsZero ((TauCeti.reducedSingularHomologyFunctor Height.R 0).obj
      (TopCat.of (HomSp (⊤ : SimpleGraph (Fin 2)).Adj (tetrahedronPath l).Adj))) ∧
    Module.finrank Height.F ((TauCeti.reducedSingularHomologyFunctor Height.R 1).obj
      (TopCat.of (HomSp (⊤ : SimpleGraph (Fin 2)).Adj (tetrahedronPath l).Adj))) = 2 :=
  ⟨isZero_reducedHomology_edge_tetrahedronPath hl,
    (finrank_reducedHomology_edge_tetrahedronPath hl).1⟩

/-- **Section 19.3.4, Example 2** (p. 342), the complexes `Hom(K₃, G) ≅ Hom(K₃, K₄)`,
`Hom(C₅, G) ≅ Hom(C₅, G')` and `Hom(C₅, G) ≃ Hom(C₅, K₄)`, where `G'` arises from `K₄` by attaching
one edge to each of the two vertices. -/
theorem example_19_3_4_2_complexes :
    Nonempty (HomSp (⊤ : SimpleGraph (Fin 3)).Adj (tetrahedronPath l).Adj ≃ₜ
      HomSp (⊤ : SimpleGraph (Fin 3)).Adj (⊤ : SimpleGraph (Fin 4)).Adj) ∧
    Nonempty (HomSp (cycleGraph 5).Adj (tetrahedronPath l).Adj ≃ₜ
      HomSp (cycleGraph 5).Adj tetrahedronTwoEdges.Adj) ∧
    Nonempty (HomSp (cycleGraph 5).Adj (tetrahedronPath l).Adj ≃ₕ
      HomSp (cycleGraph 5).Adj (⊤ : SimpleGraph (Fin 4)).Adj) :=
  ⟨⟨(triangleTetrahedronPathHomeomorph (by omega)).symm⟩,
    ⟨(pentagonTetrahedronPathHomeomorph hl).symm⟩,
    nonempty_homotopyEquiv_pentagon_tetrahedronPath hl⟩

/-- **Section 19.3.4, Example 2** (p. 342): the complexes `Hom(K₃, G)` and `Hom(C₅, G)` are
connected. -/
theorem example_19_3_4_2_connected :
    PathConnectedSpace (HomSp (⊤ : SimpleGraph (Fin 3)).Adj (tetrahedronPath l).Adj) ∧
      PathConnectedSpace (HomSp (cycleGraph 5).Adj (tetrahedronPath l).Adj) :=
  ⟨pathConnectedSpace_triangle_tetrahedronPath (by omega),
    pathConnectedSpace_pentagon_tetrahedronPath hl⟩

/-- **Section 19.3.4, Example 2** (pp. 341–342), the bounds. The homology tests with `K₂`, `K₃` and
`C₅` give the bounds `3`, `4` and `4`, and `χ(G) = 4`. -/
theorem example_19_3_4_2 :
    (tetrahedronPath l).chromaticNumber = 4 ∧
      homologyTestBound (⊤ : SimpleGraph (Fin 2)) (tetrahedronPath l) = 3 ∧
      homologyTestBound (⊤ : SimpleGraph (Fin 3)) (tetrahedronPath l) = 4 ∧
      homologyTestBound (cycleGraph 5) (tetrahedronPath l) = 4 :=
  ⟨chromaticNumber_tetrahedronPath (by omega), homologyTestBound_edge_tetrahedronPath hl,
    homologyTestBound_triangle_tetrahedronPath (by omega),
    homologyTestBound_pentagon_tetrahedronPath hl⟩

end Two

/-! ### Example 3 -/

/-- **Section 19.3.4, Example 3** (pp. 342–343), the chromatic numbers. Let `G` be the graph of
Figure 19.8 and `G'` the graph without the edge `e`. Then `χ(G) = 4` and `χ(G') = 3`. -/
theorem example_19_3_4_3_chromaticNumber :
    layeredGraphEdge = layeredGraph ⊔ SimpleGraph.edge (0, 0) (3, 0) ∧
      layeredGraphEdge.chromaticNumber = 4 ∧ layeredGraph.chromaticNumber = 3 :=
  ⟨layeredGraphEdge_eq, chromaticNumber_layeredGraphEdge, chromaticNumber_layeredGraph⟩

/-- **Section 19.3.4, Example 3** (p. 343): the cells of `Bip(G)` that contain the vertex
`v₁ = [{a₁}, {d₁}]` are the cells `[A, B]` with `a₁ ∈ A` and `d₁ ∈ B` that are faces of
`[{a₁}, {a₂, a₃, b₂, b₃, d₁}]`, `[{a₁, c₂, c₃, d₂, d₃}, {d₁}]`, `[{a₁, c₃}, {b₂, d₁}]` or
`[{a₁, c₂}, {b₃, d₁}]`. The vertices `aᵢ`, `bᵢ`, `cᵢ`, `dᵢ` are `(0, i - 1)`, …, `(3, i - 1)`. -/
theorem example_19_3_4_3_star {p : NonemptyFinset (Fin 4 × Fin 3) × NonemptyFinset (Fin 4 × Fin 3)}
    (h₁ : (0, 0) ∈ p.1.1) (h₂ : (3, 0) ∈ p.2.1) :
    p ∈ bipCells layeredGraphEdge.Adj ↔
      (p.1.1 ⊆ {(0, 0)} ∧ p.2.1 ⊆ {(0, 1), (0, 2), (1, 1), (1, 2), (3, 0)}) ∨
      (p.1.1 ⊆ {(0, 0), (2, 1), (2, 2), (3, 1), (3, 2)} ∧ p.2.1 ⊆ {(3, 0)}) ∨
      (p.1.1 ⊆ {(0, 0), (2, 2)} ∧ p.2.1 ⊆ {(1, 1), (3, 0)}) ∨
      (p.1.1 ⊆ {(0, 0), (2, 1)} ∧ p.2.1 ⊆ {(1, 2), (3, 0)}) :=
  mem_bipCells_layeredGraphEdge_iff h₁ h₂

/-- **Section 19.3.4, Example 3** (p. 343): the complex `Bip(G')` is connected. More precisely, it
is homotopy equivalent to a circle. -/
theorem example_19_3_4_3_bip_subgraph :
    Nonempty (HomSp (⊤ : SimpleGraph (Fin 2)).Adj layeredGraph.Adj ≃ₕ Circle) :=
  nonempty_homotopyEquiv_edge_layeredGraph

/-- **Section 19.3.4, Example 3** (pp. 343–344), the complex `Bip(G)`. It is simply connected,
`H̃₁(Bip(G); ℤ₂) = 0` and `H̃₂(Bip(G); ℤ₂) ≠ 0`. More precisely, `Bip(G) ≃ S²`. -/
theorem example_19_3_4_3_bip :
    SimplyConnectedSpace (HomSp (⊤ : SimpleGraph (Fin 2)).Adj layeredGraphEdge.Adj) ∧
    IsZero ((TauCeti.reducedSingularHomologyFunctor Height.R 1).obj
      (TopCat.of (HomSp (⊤ : SimpleGraph (Fin 2)).Adj layeredGraphEdge.Adj))) ∧
    ¬ IsZero ((TauCeti.reducedSingularHomologyFunctor Height.R 2).obj
      (TopCat.of (HomSp (⊤ : SimpleGraph (Fin 2)).Adj layeredGraphEdge.Adj))) ∧
    Nonempty (HomSp (⊤ : SimpleGraph (Fin 2)).Adj layeredGraphEdge.Adj ≃ₕ
      TopCat.sphere.{0} 2) := by
  refine ⟨simplyConnectedSpace_edge_layeredGraphEdge,
    isZero_reducedHomology_edge_layeredGraphEdge (by decide), fun hz => ?_,
    nonempty_homotopyEquiv_edge_layeredGraphEdge⟩
  have h := finrank_reducedHomology_edge_layeredGraphEdge
  have := ModuleCat.subsingleton_of_isZero hz
  rw [Module.finrank_zero_of_subsingleton] at h
  exact absurd h (by decide)

/-- **Section 19.3.4, Example 3** (p. 344), the graph `G'`. The complex `Hom(C₅, G')` is homotopy
equivalent to `Hom(C₅, K₃)`, which is the disjoint union of two circles, so that it has two
connected components. -/
theorem example_19_3_4_3_pentagon :
    Nonempty (HomSp (cycleGraph 5).Adj layeredGraph.Adj ≃ₕ
      HomSp (cycleGraph 5).Adj (⊤ : SimpleGraph (Fin 3)).Adj) ∧
    Nonempty (HomSp (cycleGraph 5).Adj (⊤ : SimpleGraph (Fin 3)).Adj ≃ₜ Bool × Circle) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_layeredGraph (cycleGraph 5).Adj
  exact ⟨⟨e.symm⟩, ⟨pentagonTriangleHomeomorph.symm⟩⟩

/-- **Section 19.3.4, Example 3** (pp. 344–345), the path of Figure 19.9. The homomorphisms
`(c₁, c₂, d₁, c₃, b₂)` and `(c₁, c₂, b₃, a₁, b₂)` are in different components of `Hom(C₅, G')`, and
in `Hom(C₅, G)` both are joined to `(c₁, c₂, d₁, a₁, b₂)`. -/
theorem example_19_3_4_3_path :
    ¬ Joined (HomSp.ofRelHom layeredWalkFst) (HomSp.ofRelHom layeredWalkSnd) ∧
    Joined (HomSp.ofRelHom (layeredIncl.comp layeredWalkFst)) (HomSp.ofRelHom layeredWalkMid) ∧
    Joined (HomSp.ofRelHom layeredWalkMid) (HomSp.ofRelHom (layeredIncl.comp layeredWalkSnd)) :=
  ⟨not_joined_layeredWalk, joined_layeredWalk⟩

/-- **Section 19.3.4, Example 3** (p. 344): the complex `Hom(C₅, G)` is connected. -/
theorem example_19_3_4_3_connected :
    PathConnectedSpace (HomSp (cycleGraph 5).Adj layeredGraphEdge.Adj) :=
  pathConnectedSpace_pentagon_layeredGraphEdge

/-- **Section 19.3.4, Example 3** (pp. 342–344), the bounds. The homology tests with `K₂` and `C₅`
give the bound `4`, which is the chromatic number of `G`. -/
theorem example_19_3_4_3 :
    homologyTestBound (⊤ : SimpleGraph (Fin 2)) layeredGraphEdge = 4 ∧
      homologyTestBound (cycleGraph 5) layeredGraphEdge = 4 :=
  ⟨homologyTestBound_edge_layeredGraphEdge, homologyTestBound_pentagon_layeredGraphEdge⟩

end CombinatorialAlgebraicTopology
