module

public import TopComb.Polytopes.SchulzDiagram
public import TopComb.Polytopes.SquarePyramidDiagrams
public import TopComb.Polytopes.TwoDiskSpheres
public import TopComb.Polytopes.NeighborlyDiagrams
public import TopComb.Polytopes.TriangleProductDiagrams

/-!
# Lecture 5: special 3-diagrams

G. M. Ziegler, *Lectures on Polytopes*, Sections 5.2 and 5.4 and the Notes, pp. 137–144: the
Schlegel diagram of a product of two triangles, Examples 5.10, 5.11 and 5.12, and the polars of the
cyclic polytopes of dimension four.

* The face lattice of a diagram `D` is `GeometricPolyhedralComplex.DiagramLattice D`; it contains
  the empty set, the cells, the underlying polytope `base` and a greatest element. The element of a
  cell is `cellElement`.
* Example 5.10: the pictures of the book are replaced by integral coordinates of the eight vertices.
* Example 5.11: the prism over a square pyramid is `[-1, 1] × Pyr`, where `Pyr` has the vertices
  `(±1, ±1, 0)` and `(0, 0, 1)`. A pencil is a family of affine subspaces that have a common point
  or are pairwise parallel.
* Example 5.12: a topological diagram enters only through its face poset, the poset of the vertex
  sets of its cells.
* p. 144: the Schlegel diagram of a polar of `C₄(n)` consists of `n - 1` polytopes of dimension
  three; the remaining facet of the polar is the one on which the diagram is based.
-/

public section

open Set Convex TopComb TopComb.Polytopes GeometricPolyhedralComplex DiagramLattice
open TopComb.PolytopeTverberg

namespace LecturesOnPolytopes

private theorem range_vec_four {α : Type*} (a b c d : α) : range ![a, b, c, d] = {a, b, c, d} := by
  ext x
  simp only [mem_range, Fin.exists_fin_succ, mem_insert_iff, mem_singleton_iff]
  simp [eq_comm]

/-! ### The product of two triangles -/

/-- **The Schlegel diagram of a product of two triangles** (p. 137): it decomposes a triangular
prism into five polytopes of dimension three, each of which is combinatorially a triangular prism.
This holds for every facet `K` on which the diagram is based, and for every point `y` beyond it. -/
theorem page_137_triangles {E E' W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {P : Set E} {Q : Set E'}
    {T : Set W} (hP : IsSimplex P) (hd : affineDim P = 2) (hQ : IsSimplex Q) (hd' : affineDim Q = 2)
    (hT : IsSimplex T) (hdT : affineDim T = 2) (hPQ : IsPolytope (P ×ˢ Q)) {K : Set (E × E')}
    (hK : IsFacet (P ×ˢ Q) K) {y : E × E'} (hy : IsBeyond (P ×ˢ Q) K y) :
    (schlegelDiagram hPQ hK hy).IsDiagram 3 ∧ ⋃₀ (schlegelDiagram hPQ hK hy).cells = K ∧
      AffinelyIsomorphic K (Icc (0 : ℝ) 1 ×ˢ T) ∧
      {C ∈ (schlegelDiagram hPQ hK hy).cells | affineDim C = 3}.ncard = 5 ∧
      ∀ C ∈ (schlegelDiagram hPQ hK hy).cells, affineDim C = 3 →
        Nonempty (FaceLattice C ≃o FaceLattice (Icc (0 : ℝ) 1 ×ˢ T)) :=
  schlegelDiagram_triangle_prod hP hd hQ hd' hT hdT hPQ hK hy

/-! ### Example 5.10 -/

/-- **Schulz' diagram** (Example 5.10, pp. 139–140): the points `v₀, …, v₇` with the coordinates
`(0,0,1)`, `(1,0,3)`, `(0,1,4)`, `(0,0,0)`, `(3,0,0)`, `(0,4,0)`, `(1,1,1)`, `(-2,-1,11)` are the
vertices of a `3`-diagram with ten cells of dimension three. The underlying polytope is the
tetrahedron `v₃v₄v₅v₇`. -/
theorem example_5_10 : schulzDiagram.IsDiagram 3 ∧
    schulzDiagram.vertices = range (latticePoint schulzCoords) ∧
    schulzDiagram.vertices.ncard = 8 ∧
    ⋃₀ schulzDiagram.cells = latticeHull schulzCoords {3, 4, 5, 7} ∧
    IsSimplex (⋃₀ schulzDiagram.cells) ∧
    {C ∈ schulzDiagram.cells | affineDim C = 3} = (range fun s => latticeHull schulzCoords
      ((![{1, 2, 4, 5, 6}, {0, 1, 2, 6}, {3, 4, 5, 6}, {0, 1, 3, 4, 6}, {0, 2, 3, 5, 6},
        {0, 1, 2, 7}, {1, 2, 4, 7}, {2, 4, 5, 7}, {0, 1, 3, 4, 7}, {0, 2, 3, 5, 7}] :
          Fin 10 → Finset (Fin 8)) s)) ∧
    {C ∈ schulzDiagram.cells | affineDim C = 3}.ncard = 10 := by
  refine ⟨isDiagram_schulzDiagram, vertices_schulzDiagram, ?_, sUnion_cells_schulzDiagram, ?_, ?_,
    ncard_cells_schulzDiagram⟩
  · rw [vertices_schulzDiagram, ← image_univ, ncard_image_of_injective _
      (latticePoint_injective _ schulzCoords_injective), ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  · rw [sUnion_cells_schulzDiagram]
    exact isSimplex_schulzBase
  · ext C
    rw [mem_ofPred_eq, mem_cells_schulzDiagram_and_affineDim_iff]
    exact ⟨fun ⟨s, hs⟩ => ⟨s, hs.symm⟩, fun ⟨s, hs⟩ => ⟨s, hs.symm⟩⟩

/-- **Schulz' diagram is not polytopal** (Example 5.10, pp. 139–140): it is not combinatorially
equivalent to a Schlegel diagram. Moreover, its face lattice, with the underlying tetrahedron as an
additional facet, is not the face lattice of a polytope in any space. -/
theorem example_5_10_not_schlegel : ¬ schulzDiagram.IsCombinatoriallySchlegel ∧
    ∀ (n : ℕ) (P : Set (EuclideanSpace ℝ (Fin n))), IsPolytope P →
      ¬ Nonempty (DiagramLattice schulzDiagram ≃o FaceLattice P) :=
  ⟨not_isCombinatoriallySchlegel_schulzDiagram,
    fun _ _ hP => not_nonempty_schulzDiagram_latticeIso hP⟩

/-! ### Example 5.11 -/

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Barnette's first diagram** (Example 5.11, p. 141): the prism over a square pyramid has a
Schlegel diagram in `ℝ³` that is based on the cubical facet `[-1, 1] × square`. -/
theorem example_5_11 : ∃ D : GeometricPolyhedralComplex (EuclideanSpace ℝ (Fin 3)), D.IsSchlegel ∧
    D.IsDiagram 3 ∧ ∃ φ : DiagramLattice D ≃o FaceLattice (Icc (-1 : ℝ) 1 ×ˢ squarePyramid),
      (φ base).1 = Icc (-1 : ℝ) 1 ×ˢ pyramidSquare :=
  let ⟨D, h1, h2, φ, hφ⟩ := exists_isSchlegel_squarePyramidPrism
  ⟨D, h1, h2, φ, congrArg Subtype.val hφ⟩

/-- **The lines of five edges form a pencil** (Example 5.11, p. 141). Let `D` be a `3`-diagram with
the face lattice of the prism `[-1, 1] × Pyr` over a square pyramid. The edges of `D` that
correspond to `[-1, 1] × v`, where `v` is the apex or a vertex of the square, span lines that are
all parallel or have a common point. -/
theorem example_5_11_pencil {D : GeometricPolyhedralComplex E} (h : D.IsDiagram 3)
    (φ : DiagramLattice D ≃o FaceLattice (Icc (-1 : ℝ) 1 ×ˢ squarePyramid))
    {L : Option (Fin 4) → Set E} (hL : ∀ i, L i ∈ D.cells)
    (hφ : ∀ i, (φ (cellElement (hL i))).1 = Icc (-1 : ℝ) 1 ×ˢ {pyramidVertex i}) :
    (∃ p, ∀ i, p ∈ affineSpan ℝ (L i)) ∨
      ∀ i j, (affineSpan ℝ (L i)).Parallel (affineSpan ℝ (L j)) := by
  have h1 : (fun i => affineSpan ℝ (φ.symm (squarePyramidPrismLine i)).carrier) =
      fun i => affineSpan ℝ (L i) := funext fun i => congrArg (fun x => affineSpan ℝ x.carrier)
    ((φ.symm_apply_eq.2 (Subtype.ext (hφ i).symm) :
      φ.symm (squarePyramidPrismLine i) = cellElement (hL i)))
  have h2 := (h.facetsRealize_carrier (by norm_num)).isPencil φ
  exact (congrArg IsPencil h1).mp h2

/-- **The skew cube is combinatorially a cube** (Example 5.11, pp. 141–142): the polytope with the
vertices `(0,0,0)`, `(12,0,0)`, `(0,12,0)`, `(8,12,0)`, `(0,0,12)`, `(12,0,8)`, `(0,8,12)`,
`(9,9,9)` has the face lattice of the cubical facet of the prism over a square pyramid. -/
theorem example_5_11_cube :
    skewCube = convexHull ℝ {!₂[0, 0, 0], !₂[12, 0, 0], !₂[0, 12, 0], !₂[8, 12, 0], !₂[0, 0, 12],
      !₂[12, 0, 8], !₂[0, 8, 12], !₂[9, 9, 9]} ∧
    Nonempty (FaceLattice (Icc (-1 : ℝ) 1 ×ˢ pyramidSquare) ≃o FaceLattice skewCube) := by
  refine ⟨?_, nonempty_orderIso_cube_skewCube⟩
  rw [skewCube, latticeHull, Finset.coe_univ, image_univ]
  refine congrArg _ (Subset.antisymm ?_ ?_)
  · rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp [latticePoint, skewCubeCoords]
  · rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [⟨0, by simp [latticePoint, skewCubeCoords]⟩,
      ⟨1, by simp [latticePoint, skewCubeCoords]⟩,
      ⟨2, by simp [latticePoint, skewCubeCoords]⟩, ⟨3, by simp [latticePoint, skewCubeCoords]⟩,
      ⟨4, by simp [latticePoint, skewCubeCoords]⟩, ⟨5, by simp [latticePoint, skewCubeCoords]⟩,
      ⟨6, by simp [latticePoint, skewCubeCoords]⟩, ⟨7, by simp [latticePoint, skewCubeCoords]⟩]

/-- **The base of a diagram cannot be prescribed** (Example 5.11, pp. 141–142): no `3`-diagram with
the face lattice of the prism over a square pyramid has a skew cube as its underlying polytope. -/
theorem example_5_11_diagram {D : GeometricPolyhedralComplex E} (h : D.IsDiagram 3)
    (φ : DiagramLattice D ≃o FaceLattice (Icc (-1 : ℝ) 1 ×ˢ squarePyramid)) :
    ¬ AffinelyIsomorphic skewCube (⋃₀ D.cells) :=
  (h.facetsRealize_carrier (by norm_num)).not_affinelyIsomorphic_skewCube φ isCoatom_base

/-- **The shape of a facet of a polytope of dimension four cannot be prescribed** (Example 5.11,
pp. 141–142): no facet of a polytope that is combinatorially equivalent to the prism over a square
pyramid is affinely isomorphic to the skew cube. -/
theorem example_5_11_facet {P F : Set V} (hP : IsPolytope P)
    (e : FaceLattice P ≃o FaceLattice (Icc (-1 : ℝ) 1 ×ˢ squarePyramid)) (hF : IsFacet P F) :
    ¬ AffinelyIsomorphic skewCube F := by
  have hd : 1 ≤ affineDim P := by
    rw [affineDim_eq_of_orderIso hP isPolytope_squarePyramidPrism e, affineDim_squarePyramidPrism]
    norm_num
  exact (facetsRealize_faceLattice hP).not_affinelyIsomorphic_skewCube e (x := ⟨F, hF.1⟩)
    ((isCoatom_iff_isFacet hP hd).2 hF)

/-! ### Example 5.12 -/

/-- **Two quadrangles in a tetrahedron** (Example 5.12, pp. 142–143). Let `p` and `q` be interior
points of the tetrahedron `abcd`. If `b, c, p, q` lie in a plane and `a, d, p, q` lie in a plane,
then `b, c, p, q` are not in convex position: `q` lies in the triangle `bcp` or `p` lies in the
triangle `bcq`. -/
theorem example_5_12_quadrangles {a b c d p q : EuclideanSpace ℝ (Fin 3)}
    (h : AffineIndependent ℝ ![b, c, a, d]) (hp : p ∈ interior (convexHull ℝ {b, c, a, d}))
    (hq : q ∈ interior (convexHull ℝ {b, c, a, d})) (h₁ : Coplanar ℝ {b, c, p, q})
    (h₂ : Coplanar ℝ {a, d, p, q}) :
    q ∈ convexHull ℝ {b, c, p} ∨ p ∈ convexHull ℝ {b, c, q} := by
  let B : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    ⟨![b, c, a, d], h, h.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)⟩
  have hB : range B = {b, c, a, d} := by
    exact range_vec_four b c a d
  have hcoord : ∀ x ∈ interior (convexHull ℝ {b, c, a, d}), (∀ i, 0 < B.coord i x) ∧
      B.coord 0 x + B.coord 1 x + B.coord 2 x + B.coord 3 x = 1 ∧
      x = B.coord 0 x • b + B.coord 1 x • c + B.coord 2 x • a + B.coord 3 x • d := by
    intro x hx
    rw [← hB, B.interior_convexHull] at hx
    refine ⟨hx, ?_, ?_⟩
    · rw [← B.sum_coord_apply_eq_one x, Fin.sum_univ_four]
    · conv_lhs => rw [← B.linear_combination_coord_eq_self x, Fin.sum_univ_four]
      rfl
  have hplane : ∀ v : Fin 4 → EuclideanSpace ℝ (Fin 3), Coplanar ℝ (range v) →
      ¬ AffineIndependent ℝ v := by
    intro v hv hi
    have h1 := (coplanar_iff_finrank_le_two).1 hv
    rw [hi.finrank_vectorSpan (n := 3) (by simp)] at h1
    omega
  obtain ⟨p0, p1, p2⟩ := hcoord p hp
  obtain ⟨q0, q1, q2⟩ := hcoord q hq
  refine mem_convexHull_of_coplanar h p0 q0 p1 q1 p2 q2 (hplane _ ?_) (hplane _ ?_)
  · rwa [range_vec_four]
  · rwa [range_vec_four]

/-- **Barnette's topological diagram cannot be straightened** (Example 5.12, pp. 142–143). The
vertices `0, 1, 2, 3` are those of the tetrahedron, `4, 5` are the vertices in the interior of the
subdivided quadrangle, and the two balls are divided into cones with the apex `6` and `7`. The
twelve cells of dimension three have the vertex sets that are listed here; `twoDiskFaces` is the
poset of the vertex sets of all cells, with the empty set. No `3`-diagram in any space has this face
poset. -/
theorem example_5_12 {D : GeometricPolyhedralComplex E} (h : D.IsDiagram 3) :
    twoDiskCells = {{0, 1, 4, 6}, {2, 3, 5, 6}, {1, 2, 4, 5, 6}, {0, 3, 4, 5, 6}, {0, 1, 2, 6},
      {0, 2, 3, 6}, {0, 1, 4, 7}, {2, 3, 5, 7}, {1, 2, 4, 5, 7}, {0, 3, 4, 5, 7}, {0, 1, 3, 7},
      {1, 2, 3, 7}} ∧
    ¬ Nonempty (D.FacePoset ≃o {S // S ∈ twoDiskFaces}) :=
  ⟨by decide +kernel, h.not_nonempty_facePoset_orderIso_twoDiskFaces⟩

/-! ### The polars of the cyclic polytopes -/

/-- **The Schlegel diagrams of the polars of `C₄(n)`** (p. 144): let `P` be combinatorially polar to
the cyclic polytope `C₄(n)` with `n = N + 1 ≥ 5` vertices. Every Schlegel diagram of `P` is a simple
`3`-diagram with `n - 1 = N` polytopes of dimension three, any two of which meet in a common
facet. -/
theorem page_144_polar {N : ℕ} (hN : 4 ≤ N) {t : Fin (N + 1) → ℝ} (ht : StrictMono t) {P F : Set V}
    {y : V} (hP : IsPolytope P) (h : IsCombinatoriallyPolar (cyclicPolytope 4 t) P)
    (hF : IsFacet P F) (hy : IsBeyond P F y) :
    (schlegelDiagram hP hF hy).IsDiagram 3 ∧ (schlegelDiagram hP hF hy).IsSimpleDiagram 3 ∧
      {C ∈ (schlegelDiagram hP hF hy).cells | affineDim C = 3}.ncard = N ∧
      ∀ C ∈ (schlegelDiagram hP hF hy).cells, ∀ D ∈ (schlegelDiagram hP hF hy).cells,
        affineDim C = 3 → affineDim D = 3 → C ≠ D → IsFacet C (C ∩ D) ∧ IsFacet D (C ∩ D) := by
  obtain ⟨hd, hs, hcard, hadj⟩ := polar_cyclicPolytope_four ht hN hP h
  have hD : (schlegelDiagram hP hF hy).IsDiagram 3 := isDiagram_schlegelDiagram hP hF hy hd
  refine ⟨hD, (isSimpleDiagram_schlegelDiagram_iff hP hF hy (by norm_num) hd).2 hs, ?_,
    fun C hC D hD' hdC hdD hCD => ?_⟩
  · have := hD.ncard_cells_add_one_of_latticeIso hP (by omega) (schlegelLatticeIso hP hF hy)
    omega
  · exact (hD.isFacet_inter_of_latticeIso hP (by omega) (schlegelLatticeIso hP hF hy)
      (fun F G hF hG hFG => by
        rw [hd, (hadj F G hF hG hFG).2]
        exact ⟨(hadj F G hF hG hFG).1, rfl⟩) (by omega) hC hD' hdC hdD hCD).2

/-- **There is no four color theorem for diagrams in space** (p. 144): for every `k` there is a
simple `3`-diagram, the Schlegel diagram of a polytope, such that for every coloring of its
polytopes of dimension three with `k` colors two of them with a common facet have the same color. -/
theorem page_144_colors (k : ℕ) :
    ∃ D : GeometricPolyhedralComplex (EuclideanSpace ℝ (Fin 3)), D.IsSchlegel ∧ D.IsDiagram 3 ∧
      D.IsSimpleDiagram 3 ∧ ∀ color : Set (EuclideanSpace ℝ (Fin 3)) → Fin k,
        ∃ C ∈ D.cells, ∃ C' ∈ D.cells, affineDim C = 3 ∧ affineDim C' = 3 ∧ C ≠ C' ∧
          IsFacet C (C ∩ C') ∧ IsFacet C' (C ∩ C') ∧ color C = color C' :=
  exists_isSchlegel_not_colorable k

end LecturesOnPolytopes
