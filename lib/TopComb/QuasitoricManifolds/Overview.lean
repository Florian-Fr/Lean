module

public import TopComb.QuasitoricManifolds.Charts
public import TopComb.QuasitoricManifolds.CohenMacaulay
public import TopComb.QuasitoricManifolds.Examples
public import TopComb.QuasitoricManifolds.Nonexistence
public import TopComb.QuasitoricManifolds.OrbitBall
public import TopComb.QuasitoricManifolds.Polygons
public import TopComb.QuasitoricManifolds.SquareRing
public import TopComb.QuasitoricManifolds.SquareSurfaces

/-!
# Quasitoric manifolds and small covers

This is the entry module of `TopComb.QuasitoricManifolds`. A characteristic function for a
simplicial complex `K` assigns to each vertex a vector in `S^d`, for `S = ℤ` or `S = ℤ/2`, such that
the vectors of every face are a part of a basis. The space `M(K, Λ)` is the quotient of the (real)
moment-angle complex of `K` by the kernel of the corresponding homomorphism of tori (of groups
`{1, -1}ⁿ`). If `K` is the boundary complex of the dual of a simple polytope, this is the quasitoric
manifold (the small cover) of M. W. Davis and T. Januszkiewicz, *Convex polytopes, Coxeter orbifolds
and torus actions*, Duke Math. J. 62 (1991), 417–451. The names are used here for every `K`; the
space `M(K, Λ)` need not be a manifold in general.

## The spaces

* `IsCharacteristic K Λ`: characteristic functions, written as matrices with a column for each
  vertex. `characterKernel G Λ`: the kernel of the homomorphism `G^ι → G^d`.
* `quasitoricSpace K Λ` and `smallCover K Λ`: the spaces, as cases of `toricSpace G E K Λ`. The
  kernel acts freely (`eq_one_of_smul_eq`).
* The group `G^d` acts on `M(K, Λ)`, and the orbit space is `orbitCube K`, a cubical model of the
  cone over `K`: `continuousSMul_residualAction`, `orbitCubeHomeomorph`. If the polyhedron of `K` is
  a sphere, the orbit space is a closed ball: `nonempty_orbitSpace_homeomorph_closedBall`.
* If the polyhedron of `K` is a sphere, then `M(K, Λ)` is a compact manifold:
  `nonempty_chartedSpace_quasitoricSpace`, `nonempty_chartedSpace_smallCover`. The action of `G^d`
  is locally standard: `isOpenEmbedding_standardChart`, `smul_standardChart`.

## Cohomology

* The cohomology ring is the face ring modulo the linear forms of the rows of `Λ`. For a
  triangulation `K` of a sphere: `exists_quasitoricCohomologyEquiv_int_of_homeomorph_sphere`
  (integral coefficients) and `exists_smallCoverCohomologyEquiv_of_homeomorph_sphere` (coefficients
  in `𝔽₂`). The same for shellable complexes and arbitrary rings of coefficients:
  `exists_quasitoricCohomologyEquiv_of_isShellingOrder`. The variables correspond to the
  characteristic classes of the canonical line bundles of the vertices, see `IsVertexMap`.
* The Betti numbers are the `h`-numbers of `K`: `finrank_quasitoricCohomology`,
  `finrank_smallCoverCohomology`, and for Cohen–Macaulay complexes
  `finrank_quasitoricCohomology_of_isCohenMacaulay`,
  `finrank_smallCoverCohomology_of_isCohenMacaulay`.
* The method: `surjective_and_ker_tower` computes the cohomology of `X ×_T Gⁿ` for a principal
  `T`-bundle `X → B` and homomorphisms `T → G` whose classes are a regular sequence. It is applied
  to a free model of the moment-angle complex, and `bijective_ringPull_joinToToric` compares the
  orbit spaces. `LineClass` treats the first Chern class and the first Stiefel–Whitney class at the
  same time.

## Examples

* Projective spaces: `nonempty_quasitoricSpace_homeomorph_projective`,
  `nonempty_smallCover_homeomorph_projective`.
* Products: `nonempty_toricSpace_join_homeomorph`.
* The square: `squareCharacteristic a` gives quotients of `S³ × S³` and of `S¹ × S¹` by explicit
  actions (`mem_characterKernel_squareCharacteristic`), with the cohomology rings
  `R[x, y]/(x², y (y + a x))`: `exists_quasitoricCohomologyEquiv_square`,
  `exists_smallCoverCohomologyEquiv_square`. The quotients of `S³ × S³` are known as the Hirzebruch
  surfaces; the description as bundles of projective lines is not proved here.
* **The small covers of the square are the torus and the Klein bottle**:
  `nonempty_smallCover_square_zero_homeomorph`, `nonempty_smallCover_square_one_homeomorph`.
* Polygons: `isCharacteristic_polygonCharacteristic`, with the Betti numbers
  `finrank_smallCoverCohomology_polygon` and `finrank_quasitoricCohomology_polygon`.
* Colourings: `isCharacteristic_colorCharacteristic`.
* Cyclic polytopes with many vertices have no characteristic function:
  `not_isCharacteristic_cyclicPts`.

In the statements on cohomology the set of vertices and the ring of coefficients are in `Type`, the
universe of singular cohomology. The examples below are about the square.
-/

public section

open Module TauCeti TopComb.PolyhedralProducts PreAbstractSimplicialComplex

namespace TopComb.QuasitoricManifolds

/-- The `h`-numbers of the square are `1, 2, 1`. -/
example : square.hNumber 2 0 = 1 ∧ square.hNumber 2 1 = 2 ∧ square.hNumber 2 2 = 1 := by
  simp only [hNumber_square]
  decide

/-- The torus and the Klein bottle have the mod 2 Betti number `b₁ = 2`. -/
example (a : ZMod 2) : finrank (ZMod 2) (CohomologyGroup (ZMod 2)
    (TopCat.of (smallCover square (squareCharacteristic a))) 1) = 2 := by
  have key : ∀ (K : PreAbstractSimplicialComplex (Fin 2 ⊕ Fin 2)), ofFacets squareFacets = K →
      IsCharacteristic K (squareCharacteristic a) → (finrank (ZMod 2) (CohomologyGroup (ZMod 2)
        (TopCat.of (smallCover K (squareCharacteristic a))) 1) : ℤ) = K.hNumber 2 1 := by
    rintro _ rfl hΛ
    exact finrank_smallCoverCohomology (by decide) isShellingOrder_squareFacets hΛ 1
  have h := key square ofFacets_squareFacets (isCharacteristic_squareCharacteristic a)
  rw [hNumber_square] at h
  exact_mod_cast h

/-- The second integral cohomology group of a Hirzebruch surface has rank `2`. -/
example (a : ℤ) : finrank ℤ (CohomologyGroup ℤ
    (TopCat.of (quasitoricSpace square (squareCharacteristic a))) 2) = 2 := by
  have key : ∀ (K : PreAbstractSimplicialComplex (Fin 2 ⊕ Fin 2)), ofFacets squareFacets = K →
      IsCharacteristic K (squareCharacteristic a) → (finrank ℤ (CohomologyGroup ℤ
        (TopCat.of (quasitoricSpace K (squareCharacteristic a))) 2) : ℤ) = K.hNumber 2 1 := by
    rintro _ rfl hΛ
    exact (finrank_quasitoricCohomology ℤ (by decide) isShellingOrder_squareFacets hΛ 1).2
  have h := key square ofFacets_squareFacets (isCharacteristic_squareCharacteristic a)
  rw [hNumber_square] at h
  exact_mod_cast h

/-- The small cover of the square for the direct sum of two matrices is the torus `ℝP¹ × ℝP¹`. -/
example : Nonempty (smallCover square (sumCharacteristic (simplexCharacteristic (ZMod 2) 1)
    (simplexCharacteristic (ZMod 2) 1)) ≃ₜ RealProjectiveSpace 1 × RealProjectiveSpace 1) := by
  obtain ⟨h⟩ := nonempty_toricSpace_join_homeomorph (G := ℤˣ) (E := ℝ)
    (simplexCharacteristic (ZMod 2) 1) (simplexCharacteristic (ZMod 2) 1)
    (PreAbstractSimplicialComplex.simplexBoundary Finset.univ)
    (PreAbstractSimplicialComplex.simplexBoundary Finset.univ)
  obtain ⟨e⟩ := nonempty_smallCover_homeomorph_projective 1
  exact ⟨h.trans (e.prodCongr e)⟩

end TopComb.QuasitoricManifolds
