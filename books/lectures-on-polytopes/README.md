# Lectures on polytopes

> G. M. Ziegler, *Lectures on Polytopes*, Graduate Texts in Mathematics 152, Springer, 1995, corrected and
> updated printing 2007, ISBN 978-0-387-94365-7.

The statements of the book are given here in its form and named by its numbering: `theorem_2_7_iii` is part
(iii) of Theorem 2.7, `example_0_6` is Example 0.6. A statement without a number has the number of its page and
a short name, for instance `page_61_decomposition`. The page numbers are the printed ones. The proofs are in
the shared library.

Every result is proved without `sorry` and without literature hypotheses, and depends only on the axioms
`propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in `LecturesOnPolytopes`.
[`formalization.yaml`](formalization.yaml) records the same information in machine-readable form.

## Results

There is one table for each lecture. A result is listed only if it is proved in Lean. For some definitions
there is a statement that the notion of the library is the printed one. The parts of a lecture that are not
covered are described after its table; exercises are not covered in general, and
those that are proved are listed in the tables.

### Lecture 0: introduction and examples

Convex hulls, simplices, pyramids and products, cyclic polytopes, permutahedra, associahedra, hypersimplices and
Birkhoff polytopes.

| Item | Lean | Statement |
| --- | --- | --- |
| Affine subspaces, p. 3 | `page_3_affineSubspace` | Four descriptions: by equations, as affine images of `ℝ^k`, and as affine hulls of finite sets. |
| The convex hull as the set of convex combinations, p. 4 | `page_4_convexHull`, `page_4_convexHull_finite` | The convex hull of a set consists of the convex combinations of its finite subfamilies; for a finite set, of all its points. |
| Affine isomorphism, p. 5 | `page_5_affinelyIsomorphic_iff`, `page_5_affinelyIsomorphic_equivalence`, `page_5_affinelyIsomorphic_invariants` | An equivalence relation; affinely isomorphic polytopes have the same dimension and isomorphic face lattices. |
| 0.2 Example, dimension at most one, p. 5 | `example_0_2_points_segments`, `example_0_2_affinelyIsomorphic` | Points and segments; any two of the same dimension are affinely isomorphic. |
| 0.2 Example, polygons, p. 6 | `example_0_2`, `example_0_2_regularPolygon`, `example_0_2_representative`, `example_0_2_cyclic_order` | The combinatorial type is determined by the number of the vertices, and the regular polygons represent all types; the cyclic order of the vertices. |
| 0.3 Example, simplices, p. 7 | `example_0_3` | The hull of `d + 1` affinely independent points is a polytope of dimension `d`, and these points are its vertices. |
| 0.3 Example, the standard simplex, p. 7 | `example_0_3_standard` | The nonnegative vectors with coordinate sum 1 form the hull of the standard basis vectors. |
| 0.3 Example, the type of a simplex, p. 7 | `example_0_3_affinelyIsomorphic` | Any two simplices of the same dimension are affinely isomorphic. |
| 0.4 Example, cubes, p. 7 | `example_0_4_cube`, `example_0_4_simple` | The two descriptions and the dimension; the cube is simple. |
| 0.4 Example, crosspolytopes, p. 8 | `example_0_4_crosspolytope`, `example_0_4_crosspolytope_dim`, `example_0_4_simplicial`, `example_0_4_polar` | The two descriptions and the dimension; the crosspolytope is simplicial, and it is the polar of the cube. |
| Points and inequalities in general position, p. 8 | `page_8_general_position`, `page_8_generic_inequalities` | Generic points give simplicial polytopes, generic inequalities simple ones. |
| 0.5 Example, pyramids, p. 9 | `example_0_5_pyramid`, `example_0_5_pyramid_faces`, `example_0_5_pyramid_faceCount` | A pyramid is a polytope of dimension `dim P + 1`; its faces are the faces of the base and the pyramids over them; `f_k(pyr P) = f_k + f_(k-1)`. |
| 0.5 Example, the type of a pyramid, p. 9 | `example_0_5_pyramid_type`, `example_0_5_pyramid_simplex` | It depends only on the base; a pyramid is a simplex if and only if its base is one. |
| 0.5 Example, bipyramids, p. 9 | `example_0_5_bipyramid`, `example_0_5_bipyramid_faces`, `example_0_5_bipyramid_type`, `example_0_5_bipyramid_crosspolytope` | Dimension, proper faces and combinatorial type; bipyramids over crosspolytopes are crosspolytopes. |
| 0.5 Example, products, p. 10 | `example_0_5_product` | The product of two nonempty polytopes is a polytope, and the dimensions add up. |
| 0.5 Example, faces of products, p. 10 | `example_0_5_product_faces`, `example_0_5_product_faceCount` | The nonempty faces are the products of nonempty faces; `f_k(P × Q) = ∑ f_i(P) f_(k-i)(Q)`. |
| 0.5 Example, prisms, p. 10 | `example_0_5_prism`, `example_0_5_prism_combinatorial`, `example_0_5_prism_cube` | Prisms and bipyramids are polar to each other; prisms over cubes are cubes. |
| 0.5 Example, the product of two triangles, p. 10 | `example_0_5_triangles`, `example_0_5_triangles_polar` | Dimension 4, 9 vertices, 6 facets, any two of which are adjacent; the polar has pairwise adjacent vertices and is not a simplex. |
| 0.5 Example, products of polygons, p. 10 | `example_0_5_polygons`, `example_0_5_polygons_prism` | The numbers of vertices and facets. |
| 0.6 Example, cyclic polytopes, p. 11 | `example_0_6` | The vertices of a cyclic polytope are the chosen points of the moment curve. |
| 0.6 Example, the combinatorial type, p. 11 | `example_0_6_type` | For `n > d ≥ 2` the combinatorial type of `C_d(n)` does not depend on the parameters. |
| 0.6 Example, the inequalities of `C_4(8)`, p. 12 | `page_12_inequalities` | The 20 inequalities describe the polytope and correspond to its facets. |
| 0.6 Example, the facets of `C_4(8)`, p. 13 | `page_13_facets` | There are 20 facets with 4 vertices each, 10 facets at every vertex, and at least 3 at every pair of vertices. |
| The Vandermonde determinant (proof of 0.7), p. 14 | `page_14_vandermonde`, `page_14_generalPosition` | The value of the determinant; any `d + 1` or fewer different points of the moment curve are affinely independent. |
| 0.7 Theorem, cyclic polytopes are simplicial, p. 14 | `theorem_0_7_simplicial` | For `n > d ≥ 2` the cyclic polytope is a simplicial polytope of dimension `d`. |
| 0.7 Theorem, Gale's evenness condition, p. 14 | `theorem_0_7` | A set `S` of `d` vertices spans a facet if and only if between any two vertices outside `S` there is an even number of elements of `S`. |
| 0.8 Corollary, neighborliness, p. 15 | `corollary_0_8` | Any at most `d / 2` vertices of a cyclic polytope span a face. |
| 0.9 Example, projections, pp. 16–17 | `example_0_9` | The image of a polytope under an affine map is a polytope. |
| Neighborly polytopes, p. 16 | `page_16_neighborly`, `page_16_cyclic` | The definition by faces; `C_d(n)` is `⌊d/2⌋`-neighborly. |
| The bound for neighborly polytopes, p. 16 | `page_16_neighborly_bound` | A `d`-polytope that is `(⌊d/2⌋ + 1)`-neighborly is a simplex. |
| The number of facets, p. 16 | `page_16_facets_le` | No `d`-polytope with `n` vertices has more facets than `C_d(n)`. |
| 0.9 Example, affine images of simplices, p. 16 | `example_0_9_simplex` | Every nonempty polytope is an affine image of a simplex. |
| 0.10 Example, the permutahedron, p. 17 | `example_0_10` | It has dimension `d - 1`; its `d!` vertices are the permutations of `(1, …, d)`. |
| 0.10 Example, the permutahedron as a zonotope, p. 17 | `example_0_10_zonotope` | It is a sum of a point and of the segments `[0, e_i - e_j]`, `i < j`. |
| 0.9 Example, affine images of crosspolytopes and cubes, p. 17 | `example_0_9_centrally_symmetric`, `example_0_9_zonotope` | The centrally symmetric polytopes and the zonotopes. |
| 0.10 Example, the edges of the permutahedron, p. 17 | `example_0_10_edges`, `example_0_10_simple` | Two vertices are adjacent if and only if the permutations differ by an adjacent transposition; the permutahedron is simple. |
| 0.10 Example, faces of the permutahedron, p. 18 | `example_0_10_faces` | The nonempty faces correspond to the ordered partitions of the coordinates; `k + 1` blocks give a face of dimension `d - (k + 1)`. |
| The associahedron (after 0.10), p. 18 | `page_18_associahedron`, `page_18_associahedron_edges` | Its vertices correspond to the complete bracketings of `n` letters, in number a Catalan number; two vertices are adjacent if and only if the bracketings differ by one application of the associative law. |
| The associahedron is simple, p. 18 | `page_18_associahedron_simple` | Every vertex lies on as many facets as the dimension. |
| 0.11 Example, hypersimplices, p. 19 | `example_0_11` | The hull of the 0/1-vectors with coordinate sum `k` is given by `0 ≤ x_i ≤ 1` and `∑ x_i = k`. |
| 0.11 Example, vertices and dimension, pp. 19–20 | `example_0_11_vertices` | The hypersimplex has dimension `d - 1` and `binom(d, k)` vertices. |
| 0.11 Example, facets, p. 20 | `example_0_11_facets` | There are `2d` facets for `2 ≤ k ≤ d - 2`, and `d` for `k = 1` and `k = d - 1`. |
| 0.11 Example, the octahedron, p. 20 | `example_0_11_octahedron` | `Δ_3(2)` is an octahedron, up to an affine isomorphism. |
| 0.12 Example, the Birkhoff polytope, p. 20 | `example_0_12` | The hull of the permutation matrices is the set of the doubly stochastic matrices; it has `d!` vertices. |
| 0.12 Example, dimension and facets, p. 20 | `example_0_12_dimension`, `example_0_12_facets`, `example_0_12_facets_two` | `P(d)` has dimension `(d - 1)²` and, for `d ≥ 3`, exactly `d²` facets; `P(2)` has two. |
| Exercise 0.0, p. 23 | `exercise_0_0` | A 3-polytope with pairwise adjacent vertices is a simplex. |
| Exercise 0.10, p. 25 | `exercise_0_10` | The faces of dimension at most `2k - 1` of a `k`-neighborly polytope are simplices. |

**Not formalized:** regular polytopes (pp. 8–9); the matrix of incidences of `C_4(8)` as a table, with its
symmetry (p. 13); that neighborly polytopes have the largest possible number of facets (p. 16), which is
proved for simplicial polytopes in Lecture 8 (`corollary_8_28_maximal`); the travelling salesman
polytopes (0.13).

### Lecture 1: polytopes, polyhedra, and cones

The main theorems for polytopes, cones and polyhedra, the elimination of Fourier and Motzkin, the Farkas lemmas,
recession cones, homogenizations, and the theorem of Carathéodory.

| Item | Lean | Statement |
| --- | --- | --- |
| Conical hulls, p. 28 | `page_28_cone`, `page_28_cone_empty`, `page_28_cone_finite` | The conical hull consists of the nonnegative combinations of finitely many vectors; that of the empty set is `{0}`. |
| H-polyhedra, p. 28 | `page_28_halfspaces` | The sets `{x ∣ A x ≤ z}` are the intersections of finitely many closed half-spaces. |
| 1.1 Theorem, the main theorem for polytopes, p. 29 | `theorem_1_1` | A set is the hull of finitely many points if and only if it is a bounded intersection of finitely many half-spaces. |
| Sums and projections, p. 29 | `page_29_sum_projection` | Minkowski sums and projections of polytopes are polytopes. |
| V-polyhedra, p. 29 | `page_29_generators` | The V-polyhedra in `ℝ^d` are the sets `conv V + cone Y` for the columns of two matrices. |
| Polytopes as bounded polyhedra, p. 29 | `page_29_polytope` | A set is a polytope if and only if it is a bounded V-polyhedron; a V-polyhedron is bounded if and only if it contains no ray. |
| Sections, p. 29 | `page_29_intersection` | The intersection of a polytope with an affine subspace or with a polyhedron is a polytope. |
| 1.2 Theorem, the main theorem for polyhedra, p. 30 | `theorem_1_2`, `theorem_1_2_matrix` | A set is of the form `conv V + cone Y` if and only if it is of the form `{x ∣ A x ≤ z}`. |
| 1.3 Theorem, the main theorem for cones, p. 30 | `theorem_1_3` | A set is a finitely generated cone if and only if it is an intersection of finitely many linear half-spaces. |
| Slices, p. 31 | `page_31_slice_halfspaces`, `page_31_slice_generators` | The slice at height 1 of a polyhedron given by inequalities is one; the slice of a cone with generators of nonnegative height is a sum of a convex hull and a conical hull of finite sets. |
| The cone `C(P)` by inequalities, p. 31 | `page_31_cone_halfspaces` | It is an H-polyhedron, and `P` is its slice `x₀ = 1`. |
| The cone `C(P)` by generators, p. 31 | `page_31_cone_generators` | The vectors `(1, v)` and `(0, y)` generate it; it is a V-polyhedron and an H-polyhedron, and `P` is its slice `x₀ = 1`. |
| V-polyhedra as projections, p. 32 | `page_32_generators` | `conv V + cone Y` is a projection of an H-polyhedron. |
| Projections, p. 32 | `page_32_projection` | Affine images of H-polyhedra are H-polyhedra. |
| Elimination and projection, p. 32 | `page_32_elimination`, `page_32_product` | The two descriptions of `elim_k P` and `proj_k P`; `elim_k P` is the product of `proj_k P` and a line. |
| 1.4 Theorem, the elimination of Fourier and Motzkin, p. 35 | `theorem_1_4`, `theorem_1_4_rows` | `elim_k P(A, z) = P(A^{/k}, z^{/k})`, and `proj_k P(A, z)` is its section `x_k = 0`; the rows of `A^{/k}` are written out in the second form. |
| The cone `C₀(A)`, p. 35 | `page_35_cone` | The cone `{(x, w) ∣ A x ≤ w}` is generated by the vectors `± (e_i, A e_i)` and `(0, e_j)`. |
| Intersections with affine subspaces, p. 36 | `page_36_intersection` | The intersection of a V-polyhedron with an affine subspace is a V-polyhedron. |
| Hyperplane sections of a hull, p. 36 | `page_36_hyperplane` | `conv V ∩ {x_k = 0} = conv V^{/k}`. |
| 1.5 Lemma, elimination for cones, p. 37 | `lemma_1_5` | `elim_k P(A, 0) = P(A^{/k}, 0)`, the projection, and the set of the rows of `A^{/k}`. |
| 1.6 Lemma, hyperplane sections of cones, p. 38 | `lemma_1_6` | `cone Y ∩ {x_k = 0} = cone Y^{/k}`. |
| The number of rows, p. 39 | `page_39_rows` | At most `⌊m² / 4⌋` rows after one step for `m ≥ 4` or a column without zeros; at most `max m ⌊m² / 4⌋` in general; `⌊m² / 4⌋` is attained. |
| 1.7 Proposition, Farkas lemma I, p. 40 | `proposition_1_7` | Either `A x ≤ z` has a solution, or `c ≥ 0`, `c A = 0`, `c z < 0` has one, but not both. |
| 1.8 Proposition, Farkas lemma II, p. 41 | `proposition_1_8` | Either `A x = z`, `x ≥ 0` has a solution, or `c A ≥ 0`, `c z < 0` has one, but not both. |
| 1.9 Proposition, Farkas lemma III, p. 41 | `proposition_1_9` | `a x ≤ a₀` is valid on `P(A, z)` if and only if it is a nonnegative combination of the rows, or such a combination shows that `P(A, z)` is empty. |
| 1.10 Proposition, Farkas lemma IV, p. 42 | `proposition_1_10`, `proposition_1_10_functional` | Either `x` lies in `conv V + cone Y`, or a linear inequality separates `x` from this set, but not both. |
| 1.11 Definition, the lineality space, p. 43 | `definition_1_11` | The vectors `y` such that `y` and `-y` lie in the recession cone. |
| The decomposition by the lineality space, p. 43 | `page_43_decomposition`, `page_43_lineality` | `P = lineal P + (P ∩ U)` for a complement `U`, and `P ∩ U` has lineality space `0`; for `P(A, z)` the lineality space is the kernel of `A`. |
| The recession cone, p. 44 | `page_44_recessionCone` | It is a convex cone. |
| 1.12 Proposition, part (i), p. 44 | `proposition_1_12_i` | The recession cone of `P(A, z)` is `P(A, 0)`. |
| 1.12 Proposition, part (ii), p. 44 | `proposition_1_12_ii` | The recession cone of `conv V + cone Y` is `cone Y`. |
| 1.13 Definition, the homogenization, p. 44 | `homog`, `definition_1_13` | The printed set, as a union; for nonempty closed convex sets it is the homogenization of the library. |
| 1.14 Proposition, part (i), p. 45 | `proposition_1_14_i` | The homogenization of `P(A, z)` is given by `x₀ ≥ 0` and `A x ≤ x₀ z`. |
| Homogenizations are cones, p. 45 | `page_45_homogenization` | The homogenization of a convex set is a convex cone, and the set is its slice `x₀ = 1`. |
| 1.14 Proposition, part (ii), p. 45 | `proposition_1_14_ii` | The homogenization of `conv V + cone Y` is generated by the vectors `(1, v)` and `(0, y)`. |
| 1.15 Proposition, Carathéodory's theorem, p. 46 | `proposition_1_15_i`, `proposition_1_15_ii` | A vector of `cone X` is a nonnegative combination of at most `dim cone X` columns, a point of `conv X` a convex combination of at most `dim conv X + 1` columns. |

**Not formalized:** the example of an elimination on p. 33 and the remarks on algorithms for linear programming (p. 39).

### Lecture 2: faces of polytopes

Vertices and faces, the face lattice, relative interiors and polarity.

| Item | Lean | Statement |
| --- | --- | --- |
| Vertices and facets, p. 51 | `page_51_vertices`, `page_51_facets` | The vertices are the minimal nonempty faces, the facets the maximal proper ones. |
| 2.2 Proposition, vertices, p. 52 | `proposition_2_2_i`, `proposition_2_2_ii` | A polytope is the hull of its vertices, and every finite set with this hull contains the vertices. |
| 2.3 Proposition, parts (i)–(iii), p. 53 | `proposition_2_3_i`, `proposition_2_3_ii`, `proposition_2_3_iii` | A face is a polytope with the vertices of `P` in it; intersections of faces are faces; the faces of a face are the faces contained in it. |
| 2.3 Proposition, part (iv), p. 53 | `proposition_2_3_iv` | A face is the intersection of the polytope with the affine hull of the face. |
| Vertex figures, p. 54 | `page_54_vertex_figure`, `page_54_exists_vertex_figure`, `page_54_combinatorial_type` | The definition by a hyperplane that separates the vertex from the others; existence; the combinatorial type does not depend on the hyperplane. |
| 2.4 Proposition, p. 55 | `proposition_2_4` | The faces that contain the vertex correspond to the faces of the vertex figure, with dimension one less. |
| The face lattice of a vertex figure, p. 55 | `page_55_face_lattice` | It is isomorphic to the interval `[{v}, P]` by `F ↦ F ∩ P/v`. |
| Atoms and coatoms, p. 56 | `page_56_atoms_coatoms` | The atoms of the face lattice are the vertices, the coatoms the facets. |
| 2.7 Theorem, part (i), the face lattice, p. 57 | `theorem_2_7_i` | The faces form a finite lattice, graded by `dim F + 1`; the meet is the intersection. |
| 2.7 Theorem, part (ii), intervals, p. 57 | `theorem_2_7_ii` | Every interval is the face lattice of a polytope of dimension `r(F) - r(G) - 1`. |
| 2.7 Theorem, part (iii), the diamond property, p. 57 | `theorem_2_7_iii` | Every interval of length two has four elements. |
| 2.7 Theorem, part (iv), the opposite lattice, p. 57 | `theorem_2_7_iv` | The opposite of the face lattice is the face lattice of a polytope of the same dimension. |
| 2.7 Theorem, part (v), p. 57 | `theorem_2_7_v` | The face lattice is atomic and coatomic. |
| Faces from facets, p. 58 | `page_58_faces`, `page_58_vertex_sets` | The faces are the intersections of facets; the same for their vertex sets. |
| Combinatorial equivalence, p. 58 | `page_58_equivalence` | The face lattices are isomorphic if and only if a bijection of the vertices respects the vertex sets of the faces, or of the facets. |
| Piecewise linear homeomorphisms, p. 58 | `page_58_piecewise_linear_facets`, `page_58_piecewise_linear_faces`, `page_58_realization` | Two polytopes are combinatorially equivalent if and only if there is a piecewise linear homeomorphism that identifies the facets; every isomorphism of the face lattices is induced by one. |
| Homeomorphisms and cell complexes, p. 58 | `page_58_homeomorphism`, `page_58_cell_complexes` | The same with arbitrary homeomorphisms, and with isomorphisms of the complexes of nonempty faces. |
| 2.8 Lemma, interior points, p. 59 | `lemma_2_8` | The conditions (i)–(iv) are equivalent, and equivalent to `y` being an interior point. |
| Relative interiors (after 2.9), p. 60 | `page_60_relint_nonempty` | The relative interior of a nonempty polytope is nonempty. |
| The existence of interior points, p. 60 | `page_60_interior` | A nonempty polytope in `ℝ^d` has interior points if and only if its dimension is `d`. |
| 2.9 Lemma, points of the relative interior, p. 60 | `lemma_2_9` | The conditions (i)–(iv) are equivalent, and equivalent to `y` being in the relative interior. |
| The barycenter of the vertices, p. 60 | `page_60_barycenter` | It lies in the relative interior. |
| The decomposition of a polytope, p. 61 | `page_61_decomposition` | A polytope is the disjoint union of the relative interiors of its faces. |
| The origin as an interior point, p. 61 | `page_61_origin` | Up to an affine map a polytope of dimension `k` lies in `ℝ^k` with `0` in its interior. |
| Polytopes with the origin in the interior, p. 61 | `page_61_inequalities` | The origin is an interior point if and only if the polytope is `P(A, 1)` for a finite set `A` of rows. |
| 2.11 Theorem, parts (i)–(iv), polarity, p. 62 | `theorem_2_11_i`, `theorem_2_11_ii`, `theorem_2_11_iii`, `theorem_2_11_iv` | Polarity reverses inclusions; `P ⊆ P^ΔΔ`; the polar and the double polar are convex and contain `0`. |
| 2.11 Theorem, part (v), the double polar, p. 62 | `theorem_2_11_v` | A polytope that contains `0` is equal to its double polar. |
| 2.11 Theorem, part (vi), the polar of a hull, p. 62 | `theorem_2_11_vi` | The polar of `conv V` is given by the inequalities `a v ≤ 1`, `v ∈ V`. |
| Polar polytopes, p. 62 | `page_62_polar_polytope` | If the origin is an interior point, the polar is a polytope with this property. |
| 2.11 Theorem, part (vii), p. 62 | `theorem_2_11_vii` | If `P = P(A, 1)`, then `P^Δ = conv A`. |
| 2.12 Theorem, dual faces, p. 63 | `theorem_2_12` | `F^◇` is the hull of the rows that are tight on `F`, and is described by the vertices. |
| 2.13 Corollary, p. 64 | `corollary_2_13_i`, `corollary_2_13_ii`, `corollary_2_13_iii` | `F^◇` is a face of `P^Δ`; `F^◇◇ = F`; `F ⊆ G` if and only if `G^◇ ⊆ F^◇`. |
| 2.14 Corollary, p. 64 | `corollary_2_14`, `page_64_translation` | The face lattice of `P^Δ` is the opposite of that of `P`; vertices correspond to facets, and `dim F + dim F^◇ = d - 1`. |
| Combinatorially polar polytopes, p. 64 | `page_64_combinatorially_polar` | Every polytope has one; if `0` is an interior point, `P^Δ` is an example. |
| Facets and vertex figures, p. 64 | `page_64_facets_vertex_figures` | The facets of `P` and the vertex figures of `P^Δ` have opposite face lattices. |
| 2.15 Theorem, forms (2), (3) and (6), p. 65 | `theorem_2_15_ii_iii`, `theorem_2_15_vi` | A set is a polytope if and only if it is the hull of a finite set, or of its finitely many extreme points, or a bounded intersection of finitely many half-spaces. |
| 2.15 Theorem, forms (1), (4), (5), (7), p. 65 | `theorem_2_15_i`, `theorem_2_15_iv`, `theorem_2_15_v`, `theorem_2_15_vii` | A set is a polytope if and only if it is an affine image of a simplex, a union of all simplices with vertices in a finite set, an affine image of the `d`-skeleton of a simplex, or bounded with one half-space for each of its finitely many facets. |
| 2.15 Theorem, the facet inequalities, p. 65 | `theorem_2_15_vii_irredundant`, `page_65_unique` | No facet inequality can be omitted; if `0` is an interior point, each facet has exactly one valid inequality `a x ≤ 1` with equality on it, and `a` is a vertex of the polar. |
| 2.16 Proposition, simplicial polytopes, p. 65 | `proposition_2_16_simplicial` | The conditions (i)–(v) are equivalent. |
| 2.16 Proposition, simple polytopes, p. 66 | `proposition_2_16_simple` | The conditions (i)–(v) are equivalent. |
| 2.16 Proposition, polarity, p. 66 | `proposition_2_16_polar`, `page_66_invariance` | For combinatorially polar polytopes one is simple if and only if the other is simplicial; both notions depend only on the combinatorial type, also for polytopes in different spaces. |
| Simple polytopes and polar polytopes (p. 8 and 2.16, p. 66) | `page_8_polar` | `P` is simplicial if and only if `P^Δ` is simple, and conversely. |
| Edges at a vertex (addition to p. 66) | `page_66_edges_span_face` | In a simple polytope any `k` neighbors of a vertex span exactly one face of dimension `k`. |
| Perturbations of the vertices, p. 66 | `page_66_perturbation` | Small perturbations of the vertices of a simplicial polytope of full dimension do not change the combinatorial type. |
| 2.17 Proposition, p. 66 | `proposition_2_17` | Every simple and every simplicial polytope is combinatorially equivalent to a polytope with integral vertices in the same space. |
| The face lattice of the homogenization, p. 67 | `page_67_homogenization` | `homog P` is a pointed cone, and `F ↦ homog F` is an isomorphism from the face lattice of `P` to that of `homog P`. |
| Sections of the homogenization, p. 67 | `page_67_section` | An admissible hyperplane section of `homog P` is a polytope with the face lattice of `P`. |
| Projective transformations as linear maps, p. 67 | `page_67_projective` | The image of `P` under an admissible linear automorphism of `ℝ^(d + 1)` is a combinatorially equivalent polytope. |
| Unbounded polyhedra (addition to p. 67) | `page_67_polyhedra`, `page_67_diamond`, `page_67_ray` | The faces of a polyhedron and of its recession cone form the face lattice of the homogenization, which is that of a polytope; the faces of a ray alone do not have the diamond property. |
| Simple and simplicial polytopes, p. 67 | `page_67_simple_and_simplicial`, `exercise_0_1_simple_and_simplicial` | A polytope of dimension at least 3 that is simple and simplicial is a simplex; in general, a simplex or of dimension at most 2. |
| Admissible hyperplanes, p. 68 | `page_68_admissible`, `page_68_vertices` | The condition of admissibility needs to be checked only at the vertices. |
| The determinant condition, p. 68 | `page_68_determinant` | The map from the hyperplane to `ℝ^d` is bijective if and only if the determinant of the block matrix is not zero. |
| The formula for projective transformations, p. 68 | `page_68_projective` | `{(B x + z) / (a x + α) + z' ∣ x ∈ P}` is a polytope whose faces are the images of the faces of `P`. |
| Compositions and affine subspaces, p. 68 | `page_68_composition`, `page_68_subspaces` | Projective transformations are bijections of open half-spaces, closed under composition and inverses; the image of an affine subspace has the same dimension. |
| Hyperplanes and lines, p. 69 | `page_69_hyperplane`, `page_69_lines` | A hyperplane that does not meet `P` can be moved to infinity; lines through a point of it become parallel. |
| Exercise 2.9, face figures, p. 71 | `exercise_2_9`, `exercise_2_9_iterated` | The face lattice of `P/F` is the interval `[F, P]`, and the dimension is `dim P - dim F - 1`; face figures are iterated vertex figures. |
| Exercise 2.17, p. 74 | `exercise_2_17` | Two given vertices become the unique lowest and the unique highest point. |

**Not formalized:** perturbations of the inequalities of a simple polytope (p. 66), of which only the polar form for
the vertices of simplicial polytopes is given; which regular polytopes are simple or simplicial, and that the regular
dodecahedron and icosahedron have no rational coordinates (pp. 66–67). The definitions 2.1, 2.5, 2.6 and 2.10 are those
of the library (`Convex.IsFace`, `Convex.FaceLattice`, `StrongDual.oneSidedPolar`) and of Mathlib.

### Lecture 3: graphs of polytopes

Points beyond faces, lines and functionals in general position, orientations by linear functionals, diameters,
0/1-polytopes, the reconstruction of simple polytopes from their graphs, and the theorem of Balinski.

| Item | Lean | Statement |
| --- | --- | --- |
| Points beyond a face, p. 78 | `page_78_beyond`, `page_78_ray` | The description by the inequalities of the facets; on a ray through a point in the relative interior of a face the points close to it are beyond the face. |
| 3.3 Definition, general position, p. 79 | `definition_3_3` | A functional that separates the vertices is not constant on an edge. |
| 3.1 Definition, lines in general position, p. 79 | `definition_3_1` | The conditions on the inequalities of the facets. |
| 3.2 Lemma, p. 79 | `lemma_3_2` | The direction `u + (λ, …, λ^d)` is in general position for all small `λ > 0`. |
| 3.5 Definition, the graph of a polytope, p. 80 | `definition_3_5`, `definition_3_5_face` | Two vertices are adjacent if and only if the segment between them is a face; the graph of a face is the induced subgraph. |
| Linear programs, p. 80 | `page_80_maximum` | The points at which a functional is maximal form a nonempty face with a vertex. |
| 3.4 Lemma, p. 80 | `lemma_3_4` | The functional `c + (λ, …, λ^d)` is in general position for all small `λ > 0`. |
| 3.6 Lemma, the cone of the edges at a vertex, p. 81 | `lemma_3_6` | A polytope lies in the cone at a vertex `v` that is spanned by the neighbors of `v`. |
| 3.7 Theorem, the induced orientation, p. 82 | `theorem_3_7` | It is acyclic with exactly one sink, the only point at which the functional is maximal. |
| Increasing edge paths (after 3.7), p. 82 | `page_82_increasing_paths` | From every vertex a strictly increasing edge path leads to the maximum. |
| Diameters, p. 83 | `page_83_diameter`, `page_83_max_diameter`, `page_83_diameter_le` | The diameter by paths, and the number `Δ(d, n)`, which is attained. |
| Polygons, p. 83 | `page_83_dimension_two`, `page_83_polygon` | `Δ(2, n) = ⌊n/2⌋` for `n ≥ 3`; this is the diameter of every polygon with `n` edges. |
| Pointed polyhedra, p. 83 | `page_83_pointed`, `page_83_bounded`, `page_83_polyhedron_adj`, `page_83_polyhedron_connected` | Polyhedra with a vertex; the graph is defined by the bounded edges, and it is finite and connected. |
| The number `Δ_u(d, n)`, p. 83 | `page_83_max_diameter_unbounded`, `page_83_diameter_le_unbounded` | The largest diameter of the graph of a pointed polyhedron of dimension `d` with at most `n` facets. |
| Unbounded polyhedra in the plane, p. 83 | `page_83_dimension_two_unbounded` | `Δ_u(2, n) = n - 2`. |
| Polytopes with few facets, p. 84 | `page_84_facets_at_vertex`, `page_84_common_facet`, `page_84_reduction`, `page_84_reduction_two_mul` | With fewer than `2d` facets any two vertices lie on a common facet, and `Δ(d, n) ≤ Δ(d - 1, n - 1) ≤ ⋯ ≤ Δ(n - d, 2(n - d))`. |
| Cubes, p. 84 | `page_84_cube`, `page_84_lower_bound` | `Δ(d, 2d) ≥ d`, by the cube. |
| Increasing paths, p. 86 | `page_86_top`, `page_86_increasing_paths`, `page_86_bounded_le` | The maximum of a functional in general position, and the numbers `H(d, n) ≤ H_u(d, n)`. |
| Bounds with the exponents `log₂ d + 2` and `2 log₂ d + 3`, p. 87 | `page_87_bounds` | They hold for `n ≥ 2`. |
| The chain of inequalities, p. 88 | `page_88_inequalities` | `Δ(d, n) ≤ Δ_u(d, n) ≤ H_u(d, n)`. |
| 3.10 Theorem, Kalai's bound, pp. 87–88 | `theorem_3_10`, `theorem_3_10_bounds`, `theorem_3_10_arbitrary` | `H_u(d, n) ≤ 2n binom(d + ⌊log₂ n⌋ - 1, d - 1) ≤ 2n^(log₂ d + 1)`. |
| Active facets (proof of 3.10), p. 88 | `page_88_active_facets` | The bound with the number of the active facets; the number `H̄(d, n)` of the book occurs only here and in the recursion. |
| The recursion (proof of 3.10), p. 89 | `page_89_recursion` | `H̄(d, n) ≤ H̄(d, n - k) + H̄(d - 1, n - 1) + H̄(d, k - 1)`. |
| The sharper form and the binomial inequality, p. 90 | `page_90_bounds`, `page_90_choose` | The bound with `d - 1` in place of `d`. |
| The bound of Kalai and Kleitman, p. 90 | `page_90_kalai_kleitman`, `page_90_two_mul` | `H_u(d, n) ≤ n^(log₂ d + 1)`, and the case `n = 2d`. |
| 3.11 Theorem, 0/1-polytopes, p. 92 | `theorem_3_11` | The diameter is at most the dimension, with equality only for cubes, and at most `n - d`. |
| 3.12 Theorem of Blind and Mani, p. 93 | `theorem_3_12` | Every isomorphism of the graphs of two simple polytopes is induced by an isomorphism of the face lattices. |
| Increasing paths in 0/1-polytopes, p. 93 | `page_93_monotone`, `page_93_strictly_monotone` | The same bound for increasing paths to the maximum, and the case of equality. |
| Good orientations (proof of 3.12), p. 94 | `page_94_good_orientations` | `h₀ + 2 h₁ + 4 h₂ + ⋯` is at least the number of the nonempty faces, with equality if and only if every face has exactly one sink. |
| Faces in the graph (after 3.12), p. 94 | `page_94_faces` | The vertex sets of the `k`-faces of a simple polytope are the connected `k`-regular induced subgraphs that are initial for a good acyclic orientation. |
| 3.14 Theorem of Balinski, p. 95 | `theorem_3_14` | The graph of a polytope of dimension `d` is `d`-connected. |
| 3.13 Remark, part (2), p. 95 | `remark_3_13_neighborly`, `remark_3_13_cyclic`, `remark_3_13_two` | Polytopes that are not combinatorially equivalent can have complete graphs with equally many vertices, for example `C_4(6)` and the 5-simplex. |

**Not formalized:** the theorem of Klee and Walkup on the `d`-step conjecture, the reduction to simple
polytopes, the reduction for `Δ_u` and the cases of equality (p. 84); the lower bound of Klee and Walkup for
`Δ_u` and the example of Todd (p. 86); the remark on `H` for polygons (p. 87); the other bounds for `Δ(d, n)`
that are quoted on pp. 84–90; the theorems of Perles on skeleta in 3.13. See also the remarks on later results
below.

### Lecture 4: Steinitz' theorem for 3-polytopes

Steinitz' theorem and its consequences, minors of graphs, reductions by ΔY transformations, and grids.

| Item | Lean | Statement |
| --- | --- | --- |
| 4.1 Theorem of Steinitz, p. 103 | `theorem_4_1`, `theorem_4_1_planar`, `theorem_4_1_connected`, `theorem_4_1_rational` | A simple graph is the graph of a 3-polytope if and only if it is finite, planar and 3-connected; the polytope can be chosen with rational vertices. |
| Whitney's theorem for 3-polytopes, p. 105 | `page_105_whitney_facets`, `page_105_whitney_lattice`, `page_105_whitney` | The facets correspond to the induced cycles that do not separate the graph; two 3-polytopes are combinatorially equivalent if and only if their graphs are isomorphic. |
| Minors, p. 106 | `minor_iff`, `minor_edges` | Minors given by branch sets are those that arise by deletions and contractions of edges; the edges of a minor correspond to edges of the graph. |
| Triangles in the graph, p. 106 | `page_106_triangle` | A triangle that does not separate the graph of a 3-polytope bounds a facet. |
| 4.2 Lemma, p. 107 | `lemma_4_2_i`, `lemma_4_2_ii`, `lemma_4_2_dual`, `lemma_4_2_exception` | Y-to-Δ transformations preserve 2-connectedness; both transformations, with series and parallel reductions, preserve 3-connectedness for all graphs except `K₄`. |
| The dual graph, p. 107 | `page_107_dual_graph`, `page_107_polar`, `page_107_dual_connected` | Two facets are adjacent if they share an edge; this graph is the graph of the polar polytope, and it is planar and 3-connected. |
| 4.3 Lemma, p. 108 | `lemma_4_3`, `lemma_4_3_wye`, `lemma_4_3_delta` | If a simple ΔY transformation of a finite planar 3-connected graph gives the graph of a 3-polytope, then the graph itself is the graph of a 3-polytope; rational vertices stay rational. |
| 4.4 Lemma, p. 110 | `lemma_4_4`, `lemma_4_4_class` | Every minor of a ΔY-reducible graph is ΔY-reducible. |
| Grid graphs, p. 110 | `gridGraph_card`, `gridGraph_iso` | `G(m, n)` has `mn` vertices and `m(n - 1) + n(m - 1)` edges, and it is isomorphic to `G(n, m)`. |
| 4.5 Lemma, p. 111 | `lemma_4_5`, `lemma_4_5_large` | Every finite planar graph is a minor of a grid graph, and of all grid graphs that are large enough. |
| 4.6 Lemma, p. 112 | `lemma_4_6`, `lemma_4_6_reducible`, `planar_isDeltaWyeReducible` | Grid graphs, and hence all finite planar graphs, are ΔY-reducible. For `m, n ≥ 3` the grid, after the series reductions at its four corners, reduces to `K₄` by 3-connected graphs. |
| 4.7 Corollary, p. 113 | `corollary_4_7` | Every finite 3-connected planar graph reduces to `K₄` by simple ΔY transformations with 3-connected graphs and triangles that do not separate them. |
| 4.8 Corollary, p. 113 | `corollary_4_8`, `corollary_4_8_integral` | Every 3-polytope is combinatorially equivalent to one with rational vertices, and to one with integral vertices. |
| 4.9 Corollary, p. 114 | `corollary_4_9`, `corollary_4_9_outer` | Every finite planar 3-connected graph has a drawing with straight edges and convex regions; the outer region can be prescribed. |
| Exercise 4.7, p. 120 | `exercise_4_7` | A finite simple graph is planar if and only if it has a drawing with straight edges. |

**Not formalized:** the uniqueness of the embedding of a 3-connected planar graph for arbitrary topological
drawings (p. 105); the results on prescribed facets, shadow boundaries and symmetries that are quoted on
p. 114; the semialgebraic description of realization spaces (p. 115) and the Theorems 4.11–4.13. The
realization space of Definition 4.10 is used in Example 6.24.

### Lecture 5: Schlegel diagrams for 4-polytopes

Polytopal complexes, regular subdivisions, piles of cubes, subdivisions in low dimensions, Schlegel diagrams and
`d`-diagrams, with examples of 3-diagrams that are not Schlegel diagrams.

| Item | Lean | Statement |
| --- | --- | --- |
| 5.1 Definition, polytopal complexes, p. 127 | `definition_5_1`, `definition_5_1_dim` | The three conditions of the book describe the finite polyhedral complexes of the library, with the empty set added; the dimension. |
| The face poset, p. 128 | `page_128_meet`, `page_128_lattice`, `page_128_rank`, `page_128_greatest` | Intersections are meets; with a greatest element added it is a lattice; the rank is the dimension plus 1; a greatest element exists if and only if the complex consists of the faces of one polytope. |
| Combinatorial and affine equivalence, p. 128 | `page_128_combinatorially_equivalent`, `page_128_affine_isomorphism`, `page_128_affinely_isomorphic` | Isomorphisms of face posets, and maps that are affine on every cell. |
| Subcomplexes, p. 129 | `page_129_subcomplex` | A set of cells is a subcomplex if and only if it contains the nonempty faces of its cells. |
| 5.2 Example (i) and (ii), the complexes of a polytope, p. 129 | `example_5_2_i`, `example_5_2_ii` | All faces, and the faces of the boundary. |
| 5.2 Example (iii), subdivisions, p. 129 | `example_5_2_iii`, `example_5_2_iii_triangulation`, `example_5_2_iii_vertices` | The subdivisions of a point configuration are the complexes with the convex hull as underlying set and with vertices among the points; triangulations; subdivisions without additional vertices. |
| 5.3 Definition, the printed form, pp. 129–130 | `definition_5_3_regular`, `definition_5_3_subdivision`, `definition_5_3_lower_faces`, `definition_5_3_labels` | The projections of the lower faces of a polytope form a subdivision of its projection; the two descriptions of lower faces; the relation to heights. |
| 5.3 Definition, by labels, p. 129 | `definition_5_3` | A subdivision is regular if and only if its cells are the contact sets of the affine functions below some heights. |
| Subdivisions of a segment, p. 130 | `page_130_segment`, `page_130_segment_complex` | They are regular; by labels and for complexes. |
| Subdivisions of a polygon, p. 130 | `page_130_polygon`, `page_130_polygon_complex` | Subdivisions of a convex polygon without additional vertices are regular; by labels and for complexes. |
| Regular subdivisions and convex functions, p. 130 | `page_130_minimum`, `page_130_convex_function` | The function `min {t ∣ (x, t) ∈ P}` is convex and affine on the cells; conversely a piecewise linear convex function gives a regular subdivision. |
| 5.4 Example, piles of cubes, pp. 131–132 | `example_5_4`, `example_5_4_vertices`, `example_5_4_cubes`, `example_5_4_regular`, `example_5_4_strictConvexOn`, `example_5_4_squares` | The complex, its vertices and cubes; it is regular, with a sum of strictly convex functions, for example squares, as heights. |
| A subdivision that is not regular, p. 132 | `page_132`, `page_132_cycle`, `page_132_labels` | The triangulation of a triangle with six vertices and seven triangles; it is not regular, by the cyclic inequalities for the heights. |
| 5.5 Definition, Schlegel diagrams, p. 132 | `definition_5_5` | The cells of `D(P, F)` are the images of the nonempty faces other than `P` and `F` under the projection from a point beyond the facet `F`. |
| 5.6 Proposition, p. 133 | `proposition_5_6` | `D(P, F)` is a finite complex with underlying set `F`, and it is combinatorially equivalent to the complex of the proper faces other than `F`. |
| Exercise 5.8, pp. 133 and 146 | `page_134_projective`, `exercise_5_8` | The projection is the restriction of a projective map; for the 3-cube the two complexes are not affinely isomorphic. |
| The boundary and the face lattice, p. 134 | `page_134_boundary`, `page_134_reconstruction`, `page_134_order`, `page_134_type` | A cell meets the boundary of `F` in a face of `F`; the face lattice of `P` consists of the cells, `F` and `P`; equivalent Schlegel diagrams come from combinatorially equivalent polytopes. |
| The product of two triangles, p. 137 | `page_137_triangles` | Each of its Schlegel diagrams decomposes a triangular prism into five triangular prisms. |
| The lifted pile of cubes, p. 137 | `page_137_liftedPile`, `page_137_type`, `page_137_ones` | The hull of the lifted lattice points of a box; its vertices, its dimension, and the independence of its combinatorial type from the convex functions. |
| Facets of the lifted pile, corrected, p. 137 | `page_137_facets`, `page_137_four`, `page_137_two_ones`, `page_137_faces` | The list of the facets; if at least two `z_i` are at least 2, then there are `z_1 ⋯ z_d + 2 d + 1` of them; the exceptional case with two ones, and the f-vector in dimension 4 (Exercise 5.5, p. 146). |
| The Schlegel diagram of the lifted pile, p. 137 | `page_137_schlegel` | The diagram on the facet above the box contains the pile of cubes as a subcomplex. |
| 5.7 Definition, `d`-diagrams, p. 138 | `definition_5_7`, `definition_5_7_simplicial`, `definition_5_7_simple` | Diagrams, simplicial diagrams and simple diagrams. |
| Schlegel diagrams are diagrams, p. 138 | `page_138_schlegel`, `page_138_isSchlegel`, `page_138_not_diagram` | The Schlegel diagram of a polytope of dimension `d + 1` is a `d`-diagram; the property is invariant under affine maps; the complex of all faces of a polytope is regular but not a diagram. |
| Simple and simplicial diagrams, p. 138 | `page_138_simplicial`, `page_138_simple`, `page_138_simplicial_lattice`, `page_138_simple_lattice` | `D(P, F)` is simplicial, or simple, if and only if `P` is; the descriptions by intervals of the face lattice. |
| 5.8 Theorem, p. 138 | `theorem_5_8`, `page_139_graph`, `page_139_lattice` | Every 2-diagram is combinatorially equivalent to a Schlegel diagram; its graph is planar and 3-connected, and determines the diagram. |
| 5.9 Proposition, p. 139 | `proposition_5_9`, `proposition_5_9_simplex` | Schlegel diagrams are regular subdivisions; for diagrams in a simplex the converse holds. |
| Regular diagrams that are not Schlegel diagrams, 5.9, p. 139 | `proposition_5_9_converse` | A regular 2-diagram of a square that is not a Schlegel diagram; so the converse in 5.9 does not hold in general. Compare Exercise 5.7, p. 146. |
| Diagrams and polytopes, p. 139 | `page_139_realizable`, `page_139_pair`, `page_139_invertible`, `page_139_polar` | A diagram is equivalent to a Schlegel diagram if and only if its lattice is the face lattice of a polytope; Schlegel diagrams are invertible and have polar diagrams. |
| 5.10 Example of Schulz, p. 139 | `example_5_10`, `example_5_10_not_schlegel` | A 3-diagram with 8 vertices that is not combinatorially equivalent to a Schlegel diagram. |
| 5.11 Example of Barnette, p. 141 | `example_5_11`, `example_5_11_pencil`, `example_5_11_cube`, `example_5_11_diagram`, `example_5_11_facet` | In every 3-diagram of the type of the prism over a square pyramid five edges lie on lines that are parallel or have a common point; so the shape of the cubical facet, or of the base of the diagram, cannot be prescribed. |
| 5.12 Example of Barnette, p. 142 | `example_5_12_quadrangles`, `example_5_12` | The face poset of a topological 3-diagram that is not the face poset of a 3-diagram. |
| Diagrams with many adjacent cells, p. 144 | `page_144_polar`, `page_144_colors` | The Schlegel diagrams of the polar of `C_4(n)` are simple, and their `n - 1` cells are pairwise adjacent; so no number of colors suffices for all simple 3-diagrams. |
| Exercise 5.2, p. 145 | `exercise_5_2_schlegel` | A diagram is a Schlegel diagram if and only if its cells are given by a convex function that is zero on the boundary and negative inside. |
| Exercise 5.4, products of subdivisions, p. 146 | `exercise_5_4` | A product of subdivisions is regular if and only if every factor is regular. |

**Not formalized:** complexes with unbounded polyhedra in 5.1; the example of a complex with its face poset
on p. 128; the figures on pp. 134–137; diagrams with few vertices, and the diagrams without inverse or
polar diagrams that are quoted on p. 139; that simple `d`-diagrams with `d ≥ 3` are Schlegel diagrams, and
the simplicial examples that are quoted on p. 143; the cell decompositions of spheres by diagrams (p. 142), and
the topological diagram of 5.12 as a cell complex.

### Lecture 6: duality, Gale diagrams, and applications

Oriented matroids of point and vector configurations, affine dependences, duality, deletion and contraction,
Gale diagrams, polytopes with few vertices, and Lawrence polytopes.

| Item | Lean | Statement |
| --- | --- | --- |
| Affine dependences, p. 150 | `page_150_dependence` | The hulls of the positive and of the negative points of a dependence have a common point. |
| Circuits and Radon partitions, p. 151 | `page_151_circuits`, `page_151_common_point` | The signed circuits are the minimal Radon partitions, and then the two hulls meet in exactly one point. |
| 6.1 Definition, signed vectors and circuits, p. 152 | `definition_6_1` | The signs of the affine dependences, and those of minimal support. |
| Dimensions, p. 153 | `page_153_dimension` | The affine value vectors have dimension `d + 1`, the affine dependences dimension `n - d - 1`. |
| 6.2 Definition, signed covectors and cocircuits, p. 154 | `definition_6_2_covectors`, `definition_6_2_cocircuits` | The covectors of a point configuration are the signs of the values of affine functions; the cocircuits are the nonzero covectors of minimal support. |
| Cofaces and cofacets, p. 154 | `page_154_cofaces`, `page_154_cofacets`, `page_154_unions`, `page_154_face_lattice` | The supports of the nonnegative covectors are the complements of the faces, those of the nonnegative cocircuits the complements of the facets; the face lattice is given by these supports. |
| 6.3 Example, two octahedra, p. 155 | `example_6_3`, `example_6_3_lists`, `example_6_3_numbers`, `example_6_3_affine` | Two octahedra with the same face lattice and different oriented matroids, with the lists of circuits and cocircuits. |
| Acyclic vector configurations, p. 156 | `page_156_acyclic` | A functional that is positive on all vectors exists if and only if there is no nontrivial nonnegative dependence. |
| 6.4 Proposition, p. 157 | `proposition_6_4` | The spaces of values and of dependences are orthogonal complements, of dimensions `r` and `n - r`. |
| 6.5 Definition, the four families, p. 158 | `definition_6_5` | Vectors, covectors, circuits and cocircuits of a vector configuration. |
| 6.6 Definition, orthogonality of sign vectors, p. 160 | `definition_6_6`, `definition_6_6_orthogonal` | Two sign vectors are orthogonal if their supports are disjoint or if they agree in one position of the common support and are opposite in another one. |
| Orthogonal sign vectors, p. 161 | `page_161_orthogonal` | Two sign vectors are orthogonal if and only if there are orthogonal real vectors with these signs. |
| 6.7 Lemma, conformal sums, p. 161 | `lemma_6_7` | Every vector of a subspace is a conformal sum of vectors with minimal sign vectors. |
| 6.8 Proposition, p. 161 | `proposition_6_8` | `SIGN(U^⊥)` is the set of the sign vectors orthogonal to `SIGN(U)`, or to its minimal elements. |
| 6.9 Corollary, the four families determine each other, p. 162 | `corollary_6_9`, `corollary_6_9_orthogonal` | Each family determines the others; covectors and vectors are obtained from each other by orthogonality. |
| 6.10 Definition, duality, p. 163 | `definition_6_10`, `definition_6_10_rank` | The dual exchanges vectors and covectors, circuits and cocircuits; the ranks add to the number of elements. |
| 6.11 Proposition, deletion, p. 164 | `proposition_6_11` | The four families of a configuration without one of its vectors. |
| 6.12 Proposition, contraction, p. 165 | `proposition_6_12`, `proposition_6_12_zero` | The projection along a vector gives the contraction, with its four families of sign vectors. |
| 6.13 Example, faces and vertex figures, p. 165 | `example_6_13_face`, `example_6_13_vertex_figure` | A face corresponds to a deletion, a vertex figure to a contraction. |
| 6.14 Theorem, the dual configuration, p. 166 | `theorem_6_14_existence`, `theorem_6_14_uniqueness`, `theorem_6_14_family` | Existence, the two equivalent conditions, and uniqueness up to linear isomorphisms. |
| 6.15 Corollary, p. 166 | `corollary_6_15` | Duality exchanges circuits and cocircuits, vectors and covectors. |
| 6.16 Corollary, acyclic and totally cyclic configurations, p. 167 | `corollary_6_16_acyclic`, `corollary_6_16_totally_cyclic`, `corollary_6_16_dual`, `page_167_totally_cyclic` | The equivalent conditions for both notions; duality exchanges them. |
| 6.17 Definition, Gale diagrams, p. 168 | `definition_6_17_linear`, `definition_6_17_affine`, `page_168_circuits` | Existence of linear and affine Gale diagrams, and uniqueness of the linear ones up to linear isomorphisms and positive factors; the circuits of the points are the cocircuits of the diagram. |
| Faces in Gale diagrams (addition to Section 6.4, p. 168) | `section_6_4_faces`, `section_6_4_faces_affine` | A set of points spans a face if and only if `0` is in the relative interior of the hull of the other vectors of the diagram; the affine form. |
| 6.18 Example, the diagrams of the octahedra, p. 169 | `example_6_18_linear`, `example_6_18_affine` | The printed matrices are Gale transforms; the affine diagrams consist of signed points on a line. |
| 6.19 Theorem, p. 170 | `theorem_6_19` | A configuration is a Gale diagram of a polytope with `n` vertices if and only if every cocircuit has at least two positive elements. |
| Polytopes with `d + 1` vertices, p. 171 | `page_171_simplex` | They are simplices. |
| 6.20 Corollary, p. 171 | `corollary_6_20`, `corollary_6_20_zero` | The condition for affine Gale diagrams, and the case of `d + 2` vertices. |
| Special points and pyramids, p. 171 | `page_171_special`, `page_171_pyramids`, `page_171_pyramid_faces` | A vector of the diagram is `0` if and only if the point is not in the affine hull of the others; additional zeros give iterated pyramids. |
| Polytopes with `d + 2` vertices, p. 171 | `page_171_number_of_types`, `page_171_iterated_pyramids`, `page_171_diagrams`, `page_171_equivalence`, `page_171_simplex_vertices`, `page_171_simplex_gale` | There are `⌊d²/4⌋` combinatorial types, of which `⌊d/2⌋` are simplicial; they are iterated pyramids over simplicial ones, and the type is given by the numbers of positive and negative elements of the Gale diagram. |
| 3-polytopes with five vertices, p. 171 | `page_171_dimension_three`, `page_171_two_polytopes` | The bipyramid over a triangle and the square pyramid. |
| 6.21 Example, a nonrational polytope, p. 172 | `example_6_21`, `example_6_21_field`, `example_6_21_configurations` | An 8-polytope with 12 vertices that is not combinatorially equivalent to a polytope with rational vertices; every field of coordinates contains the root of 5. |
| 6.21 Example, the three properties, pp. 172–173 | `example_6_21_property_1`, `example_6_21_property_2`, `example_6_21_property_3` | The configuration in the plane has no rational realization; it is an affine Gale diagram; the faces of the polytope determine its collinear triples. |
| 6.22 Example, p. 174 | `example_6_22`, `example_6_22_affine` | A 4-polytope with 7 facets, one of them a cube whose shape cannot be prescribed. |
| 6.22 Example, the polar polytope, pp. 174–175 | `page_174_self_polar`, `page_174_bipyramid`, `example_6_22_gale`, `example_6_22_vertex_figure_gale`, `example_6_22_vertex_figure` | The bipyramid over the square pyramid with its Gale diagram; its vertex figure at one vertex is an octahedron whose shape cannot be prescribed. |
| 6.23 Example, a hexagon that cannot be prescribed, p. 175 | `example_6_23`, `example_6_23_numbers`, `example_6_23_affine`, `example_6_23_conic` | A 5-polytope with 10 facets and 12 vertices has a hexagon as a face; in every combinatorially equivalent polytope the vertices of this hexagon lie on a conic, so its shape cannot be prescribed. |
| The Gale diagram in 6.23, p. 175 | `page_175_gale`, `page_176_triangle`, `page_176_hexagon`, `page_176_circuits` | The printed vectors are a Gale diagram of the polar polytope, with a triangular face, the diagram of a hexagon with its long diagonals, and the list of the positive circuits. |
| 6.24 Example, a disconnected realization space, pp. 177–178 | `example_6_24`, `example_6_24_realization_space`, `example_6_24_labels` | A polytope of dimension 24 with 28 vertices has two realizations that are not joined by a path of combinatorially equivalent labelled configurations; its realization space has exactly two components. |
| 6.24 Example, fourteen points in the plane, pp. 177–178 | `example_6_24_plane`, `page_178_parameter`, `page_178_determinant`, `page_178_oriented_matroid` | The configurations with the given collinear triples depend on a parameter `s ≠ 0`; one determinant is `32 s²`, so `s` and `-s` give the same oriented matroid. |
| 6.24 Example, the Gale diagram, p. 178 | `page_178_gale`, `page_178_realizations` | The fourteen vectors and their negatives are a Gale diagram of the polytope, and all realizations arise in this way. |
| Equal oriented matroids, p. 179 | `page_179_equivalent`, `page_179_gale`, `page_179_labels` | Configurations with equal oriented matroids, or with Gale diagrams that have equal oriented matroids, have the same faces. |
| 6.25 Definition, rigid configurations, p. 179 | `definition_6_25`, `definition_6_25_apply`, `page_179_cocircuits`, `definition_6_25_cocircuits` | All configurations with the same faces have the same oriented matroid; the form with nonnegative cocircuits. |
| Examples of rigidity, p. 179 | `page_179_prism`, `page_179_octahedron` | Prisms over simplices are rigid, and the regular octahedron is not. |
| 6.26 Theorem and Definition, Lawrence polytopes, corrected, p. 180 | `theorem_6_26`, `definition_6_26` | For a Gale transform `G` of a configuration `V`, the family `(G, -G)` is a Gale diagram of a polytope of dimension `n + d` with `2n` vertices if and only if `V` contains no zero vector. |
| Lawrence extensions, p. 180 | `page_180_unique`, `page_180_coordinates`, `page_180_successive`, `page_180_affine`, `page_180_single` | Uniqueness of the polytope up to equivalence, explicit coordinates, and extensions one after another. |
| The Lawrence polytope of numbers, p. 181 | `page_181_prism` | Nonzero numbers give the prism over a simplex. |
| 6.27 Theorem, p. 181 | `theorem_6_27`, `theorem_6_27_polytope`, `theorem_6_27_configuration`, `page_181_pairs` | Lawrence polytopes are rigid; two of them are equivalent with the same labels if and only if the configurations have the same oriented matroid. |

**Not formalized:** the cocircuits of a point configuration by the hyperplanes that are spanned by points
(pp. 154 and 157); polytopes with `d + 3` vertices (p. 172); the results on prescribed facets that are
quoted on pp. 172–174; that the hexagon in the third fact on p. 176 is a face figure of `Q`; the fifth fact on
p. 176 in terms of Gale diagrams; the results on realization spaces that are quoted on pp. 177–179; universality (6.28, 6.29) and the remarks on it on pp. 179–182.

### Lecture 7: fans, arrangements, zonotopes, and tilings

Fans, normal fans of projections and sums, zonotopes with their zones, simplicial regions of arrangements with Shannon's
theorem, the axioms of oriented matroids, and the topological representation theorem.

| Item | Lean | Statement |
| --- | --- | --- |
| 7.1 Definition, fans, p. 191 | `definition_7_1`, `page_192_pointed`, `page_192_simplicial`, `page_192_partition` | Fans as families of cones; pointed and simplicial fans; the relative interiors of the cones of a complete fan partition the space. |
| 7.2 Example, face fans, p. 192 | `example_7_2` | The cones over the proper faces form a pointed fan, which is complete if and only if the origin is an interior point. |
| 7.3 Example, normal fans, p. 193 | `example_7_3`, `page_193_linear_programming`, `page_193_separation` | The normal fan is complete, with the order of the faces reversed; its use in linear programming, and the use of the face fan for separation. |
| 7.4 Example, fans of arrangements, p. 193 | `example_7_4` | A central arrangement gives a complete fan, whose cones correspond to the covectors. |
| 7.5 Example, p. 194 | `example_7_5` | A complete simplicial fan in `ℝ³` that is not the face fan of a polytope. |
| 7.6 Definition, p. 194 | `definition_7_6`, `page_195_refinement` | Direct sums, common refinements and restrictions of fans. |
| 7.7 Lemma, p. 195 | `lemma_7_7` | The normal fan of a product is the direct sum of the normal fans. |
| 7.8 Example, the cube, p. 195 | `example_7_8`, `example_7_8_sum`, `example_7_8_signs` | The normal fan of the cube is the face fan of the crosspolytope and the fan of the coordinate hyperplanes; its cones correspond to the sign vectors. |
| 7.9 Definition, projections of polytopes, p. 196 | `definition_7_9` | The image of a polytope is a polytope; for a polytope of full dimension its dimension is the rank of the map. |
| 7.10 Lemma, p. 196 | `lemma_7_10` | The preimages of faces under a projection are faces, and inclusions are preserved and reflected. |
| 7.11 Lemma, p. 197 | `lemma_7_11`, `page_197_polar`, `page_197_section` | The normal fan of a projection is a restriction of the normal fan; polars of projections are sections, and the face fan of a section is the restriction of the face fan. |
| 7.12 Proposition, Minkowski sums, p. 198 | `proposition_7_12`, `proposition_7_12_sum`, `page_198_projection` | The normal fan of a sum is the common refinement of the normal fans. |
| 7.13 Definition, zonotopes, p. 199 | `definition_7_13`, `image_zonotope_eq` | A zonotope is the image of a cube and the sum of a point and of centered segments; comparison with sums of segments `[0, v]`. |
| 7.14 Example, cubes and polygons, p. 199 | `example_7_14_cube`, `example_7_14`, `example_7_14_labelling` | The cube is the zonotope of the unit vectors; every centrally symmetric polygon is a zonotope, as a sum of half of its edges. |
| Symmetry and faces of zonotopes, p. 200 | `page_200_symmetric`, `page_200_faces` | Zonotopes are centrally symmetric, and their nonempty faces are zonotopes. |
| 7.15 Example, the permutahedron, p. 200 | `example_7_15` | It is the zonotope of the vectors `(e_j - e_i) / 2`, `i < j`, with center `((d + 1) / 2, …, (d + 1) / 2)`. |
| Symmetry of the 2-faces, p. 200 | `page_200_two_faces` | A polytope is a zonotope if and only if all its 2-faces are centrally symmetric. |
| The 24-cell, p. 201 | `page_201_twentyFourCell` | It has 24 vertices and 24 facets, its facets are regular octahedra, and it is not a zonotope. |
| Faces of the cube and sign vectors, p. 202 | `page_202_cube`, `page_203_preimage` | The nonempty faces of the cube correspond to the sign vectors, with the order reversed; the preimage of a face of a zonotope in the cube. |
| The face lattice of a zonotope, p. 203 | `page_203_face_lattice`, `page_205_face` | It is the poset of covectors with the order reversed and with an added least element; the face on which a linear function is largest. |
| 7.16 Theorem, p. 203 | `theorem_7_16`, `theorem_7_16_cones`, `page_204_segment`, `page_205_essential` | The normal fan of a zonotope is the fan of the arrangement of the hyperplanes orthogonal to its vectors; the faces and normal cones by sign vectors. |
| 7.17 Corollary, p. 205 | `corollary_7_17`, `corollary_7_17_arrangement`, `corollary_7_17_facets`, `corollary_7_17_vertices` | The nonempty faces correspond to the covectors and to the faces of the arrangement, facets to cocircuits and to rays, vertices to regions. |
| Zones, p. 206 | `page_206_zone`, `page_206_zone_hyperplane`, `page_206_cover`, `page_206_parallel`, `page_206_edges` | The faces that have a given segment as a summand; the zones cover the boundary, parallel vectors have the same zone, and every edge belongs to one zone. |
| Simple configurations of vectors, p. 206 | `page_206_exists_simple`, `page_206_unique` | Every zonotope is given by nonzero vectors without parallel pairs, and these are unique up to order and signs. |
| Simple zonotopes, p. 206 | `page_206_simple` | A zonotope is simple if and only if its arrangement is simplicial; the same for single vertices and regions. |
| 7.19 Example, p. 207 | `example_7_19` | An octagon as a zonotope, with its vertices; the arrangement is simplicial and has 8 regions. |
| 7.18 Corollary, p. 207 | `corollary_7_18`, `corollary_7_18_polytopal` | If the vectors span the space, the face fan of the polar of the zonotope is the fan of the arrangement; the fan of an arrangement is a face fan if and only if the arrangement is essential. |
| Shannon's theorem, p. 208 | `page_207_simplicial_region`, `page_208_shannon`, `page_208_opposite`, `page_208_all_adjacent` | An arrangement of `n` hyperplanes in `ℝ^d` has at least `2n` simplicial regions, of which at least `2d` are adjacent to a given hyperplane; at least `2(n - d)` are not adjacent to it if the other hyperplanes have only the origin in common. |
| 7.20 Theorem, corrected, p. 208 | `theorem_7_20`, `theorem_7_20_prism` | A zonotope of dimension `d` with `n` zones has at least `2n` simple vertices; at least `2d` of them are on edges of a given zone, and at least `2(n - d)` are not if the vector of the zone lies in the span of the others. The prism over a hexagon shows that both changes are needed. |
| 7.21 Definition, oriented matroids, p. 209 | `definition_7_21`, `definition_7_21_rank` | The covector axioms (V0)–(V3), and the rank as the length of a longest chain of covectors. |
| 7.22 Proposition, p. 209 | `proposition_7_22`, `page_209_realizable` | The sign vectors of a subspace are the covectors of an oriented matroid; these are the realizable ones. |
| The topological representation theorem, p. 215 | `page_215_arrangement`, `page_215_representation` | Arrangements of pseudospheres in the sphere of dimension `n` give oriented matroids, of rank `n + 1` if the pseudospheres have no common point; every oriented matroid of this rank without loops and parallel elements arises in this way. |
| The topological representation theorem, uniqueness, pp. 215–216 | `page_216_uniqueness` | Two arrangements are related by a homeomorphism if and only if their oriented matroids agree up to relabeling and reorientation. |
| 7.27 Definition, stretchable arrangements, p. 216 | `definition_7_27`, `definition_7_27_equivalent` | An arrangement is stretchable if and only if its oriented matroid is realizable; the notion is invariant under equivalence. |
| The theorem of Pappus, p. 216 | `page_216_pappus` | For vectors of rank 3: if eight of the nine triples of the configuration are dependent, and all triples outside it are independent, then the ninth triple is dependent as well. |
| 7.28 Example, non-Pappus arrangements, p. 216 | `example_7_28` | An oriented matroid of rank 3 on 10 elements and its deletion to 9 elements, in which exactly eight of the nine Pappus triples are dependent, are not realizable; they belong to arrangements of pseudocircles that are not stretchable. |
| Projections of zonotopes, p. 217 | `page_217_front_facets` | The images of the lower facets of a zonotope cover its projection; they are zonotopes of full dimension that meet in common faces. |
| 7.29 Definition, p. 218 | `IsZonotope`, `IsZonotopalTilingOfRank`, `IsRegularZonotopalTiling`, `definition_7_29`, `definition_7_29_regular` | Zonotopal tilings and regular ones; a regular tiling is given by one height for each vector. |
| 7.30 Lemma, p. 218 | `lemma_7_30` | A regular tiling corresponds to the arrangement of the hyperplanes `φ(v_i) = h_i`; its lift is realizable, and each arrangement of pseudospheres with this oriented matroid is stretchable. |
| 7.32 Theorem, from lifts to tilings, p. 222 | `theorem_7_32_tiling_of_lift`, `theorem_7_32_unique` | The covectors of a lift that are positive on the additional element give a zonotopal tiling; the sign vectors of the tiles determine the lift. |
| 7.32 Theorem, the conditions, p. 222 | `theorem_7_32_loop`, `theorem_7_32_parallel` | The additional element must not be a loop; for the vectors `(1, 1)` two different lifts give the same tiles without sign vectors. |
| 7.33 Definition, p. 223 | `definition_7_33` | A vertex of a tiling is simple if its degree is `d - 1` (vertices of the zonotope) or `d` (all others). |
| 7.34 Corollary, corrected, p. 223 | `corollary_7_34`, `corollary_7_34_strips`, `corollary_7_34_hexagon` | A regular tiling has at least `d` simple vertices that are vertices of the zonotope, and at least `n - d` others if the zonotope is not itself a tile; two examples for the changes. |
| 7.35 (i), a tiling with few simple vertices, p. 224 | `theorem_7_35_i` | A tiling of rank 4 with 7 zones that has exactly 7 simple vertices, three of them on the boundary; it is not regular. |
| Exercise 7.1, p. 225 | `exercise_7_1` | Polarity exchanges the face fan and the normal fan. |

**Not formalized:** the figures on p. 194 and the results quoted there on complete simplicial fans;
McMullen's theorem on centrally symmetric faces of a fixed dimension and the counterexamples in the same paper
(pp. 200–201), and the example on p. 201 with simple and nonsimple vertices; 7.23 and 7.24 in the printed
form; pseudoline arrangements in the plane as families of curves (7.25, 7.26); the tiling in the figures
on pp. 219–220; the construction of zones (7.31); that every zonotopal tiling comes from a lift (the
second half of 7.32, the theorem of Bohne and Dress); 7.35(ii) and (iii), and the results that are quoted
on pp. 217 and 223–224.

### Lecture 8: shellability and the upper bound theorem

Shellings, f-vectors and h-vectors, the upper bound theorem with the cases of equality, shadows in the reverse
lexicographic order, unimodality, and the theorems of Sperner, Kruskal and Katona, Macaulay, Billera, Lee and Stanley, and
Björner.

| Item | Lean | Statement |
| --- | --- | --- |
| 8.1 Definition, shellings, p. 233 | `definition_8_1` | The recursive definition for complexes of cells. |
| 8.2 Example (i), points and graphs, p. 234 | `example_8_2_i_points`, `example_8_2_i_graphs`, `example_8_2_i_orders` | Every order of points is a shelling; a graph is connected if and only if its complex is shellable, and an order of the edges is a shelling if and only if every initial part is connected. |
| 8.2 Example (ii), planar complexes, p. 234 | `example_8_2_ii_first`, `example_8_2_ii_second`, `example_8_2_ii_third` | Two complexes that are not shellable, with shellings of their numbered parts, and a shellable one. |
| 8.2 Example (iii), simplices, p. 234 | `example_8_2_iii` | Every order of the facets of a simplex is a shelling. |
| 8.2 Example (iv), cubes, p. 234 | `example_8_2_iv`, `example_8_2_iv_facets` | Every order of the facets of a cube in which the first and the last one are opposite is a shelling. |
| 8.3 Remark, part (i), p. 234 | `remark_8_3_i` | For complexes of polytopes the condition on the first facet holds automatically. |
| 8.2 (v) Example, piles of cubes, p. 234 | `example_8_2_v` | The pile of cubes `P_d(z)` is pure and shellable, with the lexicographic order of the cubes as a shelling. |
| 8.3 Remark, part (ii), simplicial complexes, p. 235 | `remark_8_3_ii`, `remark_8_3_ii_pure` | For pure simplicial complexes the definition is equivalent to condition 8.1(ii′). |
| 8.4 (i) Example, polygons, p. 235 | `example_8_4_i` | Every subdivision of a 2-polytope is extendably shellable. |
| 8.4 (ii) Example, 3-polytopes, p. 235 | `example_8_4_ii`, `example_8_4_ii_last` | The boundary of a 3-polytope is extendably shellable; the last facet of a shelling can be prescribed. |
| 8.5 Definition, p. 235 | `definition_8_5`, `definition_8_5_subcomplex` | Extendable shellability by lists of facets, and by shellable subcomplexes as in the book. |
| Cubes and simplices, p. 235 | `page_235_cubes`, `page_235_simplices` | The boundaries of the polytopes of the type of a cube and of all simplices are extendably shellable. |
| 8.6 Lemma, p. 236 | `lemma_8_6` | The pile `P_3(9,9,4)` is not extendably shellable. |
| Stars and links, p. 237 | `page_237_star_link`, `page_237_pure` | The definitions; in a pure complex they are pure. |
| 8.7 Lemma, p. 237 | `lemma_8_7_star`, `lemma_8_7_link` | A shelling of a simplicial complex restricts to the star and to the link of a vertex. |
| 8.8 Theorem, nonshellable triangulations, p. 237 | `theorem_8_8` | Every tetrahedron has a triangulation that is not shellable. |
| 8.8 Theorem, the ball of Rudin, p. 237 | `theorem_8_8_rudin`, `theorem_8_8_removal` | A triangulation of an explicit tetrahedron into 41 tetrahedra with 14 vertices, all on the boundary, that is not shellable; no 40 of the tetrahedra form a combinatorial ball. |
| The complex of a polytope and its boundary, p. 239 | `page_239_boundary` | One of them is shellable if and only if the other one is. |
| 8.10 Lemma, reversal, p. 240 | `lemma_8_10` | The reverse of a shelling of the boundary of a polytope is a shelling. |
| 8.11 Theorem of Bruggesser and Mani, p. 240 | `theorem_8_11` | The boundary complex of a polytope is shellable. |
| 8.12 Theorem, p. 240 | `theorem_8_12` | There is a shelling that begins with the facets visible from a given outer point. |
| Visible facets, p. 241 | `page_241_visible` | A face is visible from `x` if and only if some affine function is not positive on `P`, zero on the face and positive at `x`. |
| Line shellings, p. 242 | `page_242_line_shelling`, `page_242_line_shelling_general`, `page_242_visible_first`, `page_242_reversed` | The order of the facets along a line, also with facets parallel to it; the facets visible from a point come first; the reversed line gives the reversed order. |
| 8.13 Corollary, p. 243 | `corollary_8_13_facets`, `corollary_8_13_line`, `corollary_8_13_vertex` | A shelling with prescribed first and last facet, and one that begins with the facets at a vertex. |
| 8.14 Corollary, p. 243 | `corollary_8_14`, `corollary_8_14_regular`, `corollary_8_14_order` | Schlegel diagrams and regular subdivisions are shellable; a shelling of the boundary with `F` as its last facet gives a shelling of `D(P, F)`. |
| 8.8 Theorem with 8.14, p. 243 | `theorem_8_8_not_regular` | Every tetrahedron has a triangulation that is not a regular subdivision, with all vertices on the boundary. |
| 8.15 Theorem, p. 243 | `theorem_8_15`, `theorem_8_15_seven` | There is a 4-polytope that is not extendably shellable, for example the lifted pile for `(7,7,3)`; the pile for `(7,5,5)` is not covered. |
| 8.15 Theorem, large piles, p. 244 | `theorem_8_15_pile`, `theorem_8_15_large` | A 4-polytope whose boundary contains a copy of `P_3(9,9,4)` is not extendably shellable, in particular the lifted piles for `z_1, z_2 ≥ 9` and `z_3 ≥ 4`. |
| 8.16 Definition, the f-vector, p. 245 | `definition_8_16` | For simplicial complexes: `f_(-1) = 1`, and `f_i` counts the faces with `i + 1` vertices. |
| 8.17 Corollary, the formula of Euler and Poincaré, p. 246 | `corollary_8_17` | `f_0 - f_1 + ⋯ + (-1)^(d-1) f_(d-1) = 1 - (-1)^d`. |
| Euler characteristics (proof of 8.17), p. 246 | `page_246_additive`, `page_246_polytope`, `page_246_boundary`, `page_246_partial_shelling` | Additivity; the values for a polytope, for its boundary, and for a proper initial part of a shelling. |
| Restriction sets, p. 247 | `page_247_restriction` | The faces are partitioned into the intervals from the restriction set `R_j` to the facet `F_j`. |
| Partitionable complexes, p. 247 | `page_247_partitionable`, `page_247_one_part_for_each_facet`, `page_247_shellable` | The definition; shellable complexes are partitionable. |
| The f-vector and the h-vector of a partition, p. 248 | `page_248_f_vector`, `page_248_h_vector` | `h_i` is the number of the parts with `∣R_j∣ = i`. |
| A shellable example, p. 248 | `page_248_example_shelling`, `page_248_example_partition`, `page_248_example_vectors` | The complex with the h-vector `(1, 4, 2)`. |
| The f-polynomial and the h-polynomial, p. 249 | `page_249_polynomials`, `page_249_f_of_h` | `f(x) = h(x + 1)`, and the f-vector in terms of the h-vector. |
| An example that is not shellable, p. 249 | `page_249_example_partition`, `page_249_example` | A partitionable complex with the h-vector `(1, 3, 0)`. |
| 8.18 Definition, the h-vector, p. 250 | `definition_8_18`, `page_250_entries` | The formula for `h_k`; the entries `h_0`, `h_1`, `h_d` and the sum of all entries. |
| 8.19 Theorem, p. 250 | `theorem_8_19_partitionable`, `theorem_8_19_shellable` | The h-vector of a partitionable complex is nonnegative, and `h_i` counts the restriction sets of size `i`. |
| Stanley's difference table, p. 250 | `page_250_difference_table` | The last row is the h-vector. |
| 8.20 Examples, p. 251 | `example_8_20_i`, `example_8_20_ii`, `example_8_20_iii` | Three f-vectors with their h-vectors. |
| 8.21 Theorem, the equations of Dehn and Sommerville, p. 252 | `theorem_8_21` | `h_k = h_(d-k)` for simplicial polytopes. |
| 8.22 Example, the octahedron, p. 252 | `example_8_22_shelling`, `example_8_22_reversed`, `example_8_22_complements` | A shelling with its restriction sets, and the reversed one. |
| Ridges and facets, p. 252 | `page_252_ridges_and_facets` | `2 f_(d-2) = d f_(d-1)` for simplicial polytopes. |
| The equations of Dehn and Sommerville for the f-vector, p. 253 | `page_253_expanded_form`, `page_253_elegant_form`, `page_253_forms_equivalent`, `page_253_euler_poincare` | The two forms and their equivalence; the case `k = 0` is the formula of Euler and Poincaré. |
| Independence and completeness, p. 253 | `page_253_linearIndependent`, `page_253_row`, `page_253_complete` | `⌊(d + 1)/2⌋` of the equations are linearly independent, and they span all linear relations between the face numbers of simplicial `d`-polytopes. |
| 8.23 Theorem, the upper bound theorem, inequality, p. 254 | `theorem_8_23_inequality` | A polytope of dimension `d ≥ 2` with `n` vertices has at most as many `k`-faces as the cyclic polytope `C_d(n)`. |
| 8.23 Theorem, equality, p. 254 | `theorem_8_23_equality`, `page_255_equality_simplicial` | Equality for some `k` with `⌊d/2⌋ ≤ k ≤ d` holds only for neighborly polytopes, and for some `k > ⌊d/2⌋` only for simplicial ones. |
| The face numbers of cyclic polytopes, p. 254 | `page_254_cyclic_faces` | They are given by the numerical function `cyclicFaceNumber`. |
| Neighborly polytopes, p. 254 | `page_254_bound`, `page_254_bound_equality`, `page_255_neighborly_fvector` | `f_(k-1) ≤ binom(n, k)`, with equality exactly for `k`-neighborly polytopes; neighborly simplicial polytopes have the f-vector of `C_d(n)`. |
| 8.24 Lemma, perturbation, p. 254 | `lemma_8_24` | Close to the vertices of a polytope there are vertices of a simplicial polytope with at least as many faces in each dimension, and with more in the upper half if `P` is not simplicial. |
| 8.26 Lemma, inequality, p. 255 | `lemma_8_26_inequality` | `h_k ≤ binom (n - d - 1 + k) k`. |
| (8.25), p. 255 | `formula_8_25`, `page_255_half_determines`, `page_255_halfSum_odd`, `page_255_halfSum_even` | The f-vector in terms of the first half of the h-vector. |
| 8.26 Lemma, equality, p. 255 | `lemma_8_26_equality`, `lemma_8_26_simplex` | For `n ≥ d + 2`: equality for all `k ≤ l` if and only if `l ≤ ⌊d/2⌋` and the polytope is `l`-neighborly; the simplex. |
| (8.27), p. 256 | `formula_8_27a_complex`, `formula_8_27a`, `inequality_8_27b`, `equality_8_27b`, `inequality_8_27`, `equality_8_27` | The sum of the h-vectors of the links, and `(k + 1) h_(k+1) ≤ (n - d + k) h_k`, with the cases of equality. |
| The h-vectors of links, p. 257 | `page_257_link_le`, `page_257_link_equality` | `h_k(link v) ≤ h_k`, with the case of equality. |
| 8.28 Corollary, p. 257 | `corollary_8_28`, `corollary_8_28_maximal`, `corollary_8_28_facets` | The f-vector of a simplicial neighborly polytope is the largest one. |
| Seidel's bound and the growth of the number of facets, p. 258 | `page_258_seidel_faces`, `page_258_seidel`, `page_258_growth` | At most `2 ∑_(i ≤ d/2) binom(n, i)` facets; for fixed `d` the number for `C_d(n)` grows as `n^⌊d/2⌋`. |
| 8.29 Lemma (Sperner), p. 259 | `lemma_8_29` | `f_k / f_(k-1) ≤ (n - k)/(k + 1)`, with equality if and only if all sets of `k + 1` vertices are faces. |
| 8.30 Lemma, p. 259 | `lemma_8_30` | `h_k ≤ binom(n - d - 1 + k, k)` for `n ≥ dk - (k - 1)²`, with the case of equality. |
| 8.31 Corollary, p. 260 | `corollary_8_31` | The upper bound theorem for complexes with `h_i = h_(d-i)` and many vertices. |
| The reverse lexicographic order, p. 261 | `page_261_order`, `page_261_segment` | The order on finite sets of numbers and its initial segments. |
| Binomial expansions and shadows, p. 262 | `page_262_expansion`, `page_262_shadow` | The expansion exists and is unique; the shadow of the first `n + 1` sets has `∂_k(n + 1)` elements and is an initial segment. |
| 8.32 Theorem of Kruskal and Katona, p. 263 | `theorem_8_32`, `page_263_necessity` | The three conditions of the book on a sequence to be the f-vector of a simplicial complex are equivalent. |
| Multisets, p. 264 | `page_264_card`, `page_264_monomials` | Their number; multisets, vectors of multiplicities, and monomials. |
| (8.33), p. 264 | `display_8_33`, `page_265_order`, `page_265_segment` | The bijection between multisets and sets preserves the reverse lexicographic order; the first multisets of size `k`. |
| The numbers `∂^k(n)`, p. 266 | `page_266_divisors`, `page_266_formula` | They count the multisets of size `k - 1` contained in the first `n` multisets of size `k`; a recursive formula. |
| The facets of a multiset, p. 266 | `page_266_facets` | The map `Φ_d` as the composition that the book describes, and its formula. |
| 8.34 Theorem of Macaulay, parts (i)–(iii), p. 267 | `theorem_8_34_i_iii` | A sequence counts the elements of a multicomplex, or of a compressed one, if and only if `h_0 = 1` and `∂^k(h_k) ≤ h_(k-1)`. |
| A bound for M-sequences and shellable complexes, p. 267 | `page_267_bound`, `page_267_shellable` | `h_k ≤ binom (h_1 + k - 1) k`. |
| 8.34 Theorem of Macaulay, p. 267 | `theorem_8_34`, `page_267_shelling`, `theorem_8_34_iv_i` | The five conditions are equivalent, among them that the sequence is the h-vector of a shellable complex; the shelling of the proof. |
| M-sequences, p. 268 | `page_268_mSequence`, `page_268_example` | M-sequences are the sequences with condition (iii); `(1, 3, 3, h_3)` is one if and only if `h_3 ≤ 4`. |
| 8.35 Theorem, the g-theorem, p. 269 | `theorem_8_35` | A sequence is the g-vector of a simplicial polytope if and only if it is an M-sequence. |
| The f-vector and the g-vector, p. 269 | `page_269_dehnSommerville`, `page_269_f_of_g`, `page_269_matrix` | `f_(k-1)` as a combination of the numbers `g_j`; the entries of `M_d`. |
| 8.36 Theorem, p. 270 | `theorem_8_36`, `theorem_8_36_all` | The map `g ↦ g · M_d` is a bijection from the M-sequences with `g_1 = n - d - 1` to the f-vectors of simplicial `d`-polytopes with `n` vertices; the form without the number of vertices. |
| The matrices for small dimensions, p. 270 | `page_270_matrices`, `page_271_matrix_seven`, `page_270_dim_three`, `page_270_dim_four`, `page_271_dim_seven` | `M_1, …, M_4` and `M_7`; the f-vectors for `d = 3, 4, 7`. |
| 8.37 Lemma, p. 270 | `lemma_8_37` | The entries of `M_d` are nonnegative, 0 below the diagonal, 1 on it, and greater than 1 above it, with one exception for even `d`. |
| 8.38 Corollary, p. 271 | `corollary_8_38_bounds`, `corollary_8_38_attained` | The lower and the upper bound for the number of faces of each dimension, both attained. |
| 8.38 Corollary, equality, p. 271 | `corollary_8_38_upper`, `corollary_8_38_upper_entry`, `corollary_8_38_lower`, `corollary_8_38_lower_entry` | The g-vectors for which the bounds hold with equality, for the f-vector and for each entry. |
| 8.39 Theorem of Björner, p. 271 | `theorem_8_39`, `page_271_unimodal`, `page_271_rows` | The f-vector of a simplicial `d`-polytope increases up to dimension `⌊d/2⌋` and decreases from dimension `⌊3(d - 1)/4⌋`; the rows of `M_d`. |
| 8.39, sharpness, p. 272 | `theorem_8_39_best_possible` | The largest entry can be at every place between the two. |
| Unimodality in small dimensions, p. 272 | `page_272_unimodal`, `page_272_top_heavy` | The f-vectors of simplicial `d`-polytopes are unimodal for `d ≤ 10`; `f_i < f_(d-2-i)` and `f_i ≤ f_(d-1-i)` for `i ≤ (d - 3)/2` (Exercise 8.34). |
| 8.40 Example, p. 272 | `page_273_family`, `example_8_40_dim_20`, `example_8_40_dim_30`, `page_274_mSequence`, `example_8_40_eckhoff` | Simplicial polytopes of dimension 20 with 4203045807626 vertices, and of dimension 30 with 65602 and with 1320 vertices, whose f-vectors are not unimodal; the f-vectors. |
| 8.41 Example, gluing along a facet, p. 274 | `example_8_41_gluing` | If a facet `F` of `P` and a facet of `P'` are projectively equivalent, then a projective image of `P'` meets `P` in `F` and has a convex union with `P`; the proper faces of the union are those of the two polytopes without `F`. |
| 8.41 Example, two simplices, p. 274 | `example_8_41_capped_prism` | A connected sum of two simplices has the face lattice of a prism with a cap. |
| 8.41 Example, connected sums, pp. 274–275 | `example_8_41` | A simplicial and a simple polytope of dimension `d ≥ 2` have a connected sum at each facet and each vertex, and its f-vector is the sum of the two f-vectors, with one vertex and one facet less. |
| The ball of Rudin in convex position (Notes), p. 275 | `page_275_convex_position` | A nonshellable triangulation of a 3-polytope with 14 vertices that uses only these vertices. |
| 8.41 Example, the maximum of the f-vector, p. 275 | `page_275_peak`, `page_275_polar_peak` | For `d ≥ 3` and large `n` the f-vector of `C_d(n)` increases strictly up to dimension `⌊3(d - 1)/4⌋` and then decreases strictly; for the polar the maximum is in dimension `⌈(d - 1)/4⌉`. |
| 8.41 Example, f-vectors that are not unimodal, p. 275 | `page_275_nonunimodal` | For `d ≥ 8` and large `n` the f-vector of a connected sum of `C_d(n)` and a polar is not unimodal. |
| 8.41 Example, dimensions 8 and 9, p. 275 | `example_8_41_dim_8`, `example_8_41_dim_9`, `example_8_41_exists` | The connected sums of `C_8(25)` and of `C_9(18)` with their polars exist, have the printed f-vectors and are not unimodal; they have 7149 and 1447 vertices. |

**Not formalized:** the remark 8.3(iii) on the weaker condition of Bruggesser and Mani; the triangulation
of the cube in 8.9; the pile `P_4(7,5,5)` in 8.15(3), and the results quoted on p. 244; the remark on p.
260 that 8.30 needs many vertices; the unique expansion with multiset coefficients (p. 265); the closed
formula for `∂^k(n)` (p. 266); the unimodality of f-vectors for `d ≤ 15` and for `d ≤ 19`, which the book
quotes on p. 272 (it is proved here for `d ≤ 10`).

### Lecture 9: fiber polytopes, and beyond

Induced subdivisions, fiber polytopes with the theorem of Billera and Sturmfels, monotone path polytopes with the
permutahedron, secondary polytopes with the associahedron, the permuto-associahedron, and mapping polytopes.

| Item | Lean | Statement |
| --- | --- | --- |
| 9.1 Definition, induced subdivisions, p. 292 | `definition_9_1`, `definition_9_1_poset`, `page_293_determined` | The printed definition by families of faces; the correspondence with subdivisions of the projected points whose cells belong to faces, ordered by refinement; the maximal members determine the family. |
| The example of a pentagon, p. 293 | `page_293_pentagon`, `page_293_pentagon_order` | The projection of a pentagon to a segment has exactly three induced subdivisions. |
| Tight subdivisions, p. 293 | `page_293_tight`, `page_294_minimal` | They are the minimal elements of the poset of induced subdivisions. |
| 9.2 Definition, coherent subdivisions, p. 294 | `definition_9_2`, `definition_9_2_faces` | The cells given by a functional `c` belong to the lower faces of the image under `(π, c)`; they are images of faces of `P`. |
| 9.2 Definition, in terms of lower faces, p. 294 | `definition_9_2_lower_faces`, `definition_9_2_induced` | The coherent subdivision for `c` consists of the preimages of the lower faces of the image under `(π, c)`, and it is induced. |
| 9.3 Example, p. 294 | `example_9_3_polytope`, `example_9_3` | A path on a bipyramid over a triangle is a tight and regular subdivision, but not coherent. |
| 9.4 Definition, the fiber polytope, p. 296 | `definition_9_4` | The set of the averages of the continuous sections of `π`. |
| Integrals of affine functions, p. 296 | `page_296_integral`, `page_296_simplex` | The integral over a polytope is the volume times the value at the barycenter; for a simplex this is the mean of the values at the vertices. |
| Convexity, and the fiber of the barycenter, p. 296 | `page_296_convex`, `page_296_fiber` | The fiber polytope is convex and lies in the part of `P` above the barycenter of `Q`. |
| 9.6 Theorem of Billera and Sturmfels, p. 298 | `theorem_9_6`, `theorem_9_6_faces` | The fiber polytope is a polytope of dimension `dim P - dim Q`; its nonempty faces correspond to the coherent subdivisions, ordered by refinement. |
| 9.5 Lemma, p. 298 | `lemma_9_5`, `page_298_vertices` | The minimal coherent subdivisions are the tight ones; they correspond to the vertices of the fiber polytope, which are the averages of the coherent sections. |
| Special cases, p. 299 | `page_299_point`, `page_299_product`, `page_299_identity`, `page_299_equal_dimension`, `page_299_edge`, `page_299_lower_upper` | `Q` is a point; products; `dim P = dim Q`; for `dim P = dim Q + 1` the fiber polytope is a segment between the averages over the lower and over the upper faces. |
| 9.7 Definition, monotone path polytopes, p. 300 | `definition_9_7`, `page_300_section`, `page_300_formula` | The fiber polytope for a linear function; the section of a monotone path and the formula for its average. |
| The vertices of the monotone path polytope, p. 300 | `page_300_vertices`, `page_301_vertex_iff` | They correspond to the coherent monotone paths of edges. |
| 9.8 Example, the permutahedron, pp. 301–303 | `example_9_8` | The monotone path polytope of the cube is the image of the permutahedron under `x ↦ (1 + 1 / (2 n)) (1, …, 1) - (1 / n) x`. |
| 9.8 Example, inequalities, p. 304 | `example_9_8_inequalities` | It is given by `∑ x_i = n / 2` and `∑_{i ∈ A} x_i ≤ a (2 n - a) / (2 n)` for the proper nonempty sets `A` with `a` elements. |
| 9.9 Definition, secondary polytopes, p. 305 | `definition_9_9`, `page_305_dimension` | The secondary polytope is `(d + 1) vol(Q)` times the fiber polytope of the projection from a simplex; it has dimension `n - d`. |
| 9.10 Corollary, p. 305 | `corollary_9_10`, `corollary_9_10_faces` | The vertices correspond to the regular triangulations, with the formula for the vertex; the nonempty faces correspond to the regular subdivisions. |
| Bracketings and triangulations, p. 305 | `page_305_bracketings`, `page_305_count` | The complete bracketings of `m + 1` letters are in bijection with the triangulations of the `(m + 2)`-gon; their number is a Catalan number (addition). |
| 9.11 Example, the associahedron, p. 306 | `example_9_11`, `example_9_11_polygon`, `example_9_11_vertices` | The secondary polytope of a convex polygon is combinatorially an associahedron; the points `(i, i²)` are the vertices of a convex polygon; the vertices of the secondary polytope belong to all triangulations. |
| 9.11 Example, coordinates, pp. 306–307 | `example_9_11_secondary`, `example_9_11_area`, `example_9_11_coordinates`, `example_9_11_volume`, `example_9_11_barycenter`, `page_307_point` | The secondary polytope of the polygon with the vertices `(i, i²)`; the areas of the triangles, the coordinates of the vertices, and the area and barycenter of the polygon. |
| 9.11 Example, equations and inequalities, pp. 308–309 | `example_9_11_equations`, `example_9_11_functional`, `example_9_11_minimum`, `example_9_11_inequalities`, `example_9_11_facets`, `example_9_11_associahedron` | The polytope is given by two equations and one inequality for each diagonal; these are its facets, and its faces are ordered as those of the associahedron. |
| 9.11 Example, the pentagon, pp. 309–310 | `page_309_system`, `page_310_pentagon` | The system for `n = 4`, and its five vertices. |
| 9.12 Proposition, p. 311 | `proposition_9_12`, `proposition_9_12_projection`, `proposition_9_12_transformation`, `proposition_9_12_vertices`, `proposition_9_12_equations`, `proposition_9_12_facets`, `proposition_9_12_minimum`, `proposition_9_12_associahedron` | An associahedron in other coordinates, with integral vertices, two equations, and the inequalities of its facets. |
| 9.12 Proposition, the sphere, p. 311 | `proposition_9_12_sphere` | All vertices have the same norm, with the printed value. |
| 9.13 Definition, p. 312 | `definition_9_13_elements`, `definition_9_13_order`, `definition_9_13_top` | Ordered partitions with pairs of brackets; the order is generated by the removal of one pair of brackets, and the partition with one block is the greatest element. |
| The poset of 9.13, p. 312 | `page_312_lattice`, `page_312_graded`, `page_312_coatoms`, `page_312_atoms`, `page_312_atoms_ncard`, `page_312_edges`, `page_312_twelve_gon` | It is a graded, atomic and coatomic lattice; the atoms are the completely bracketed permutations, of which there are `n!` times a Catalan number; the two kinds of edges, and the case `n = 3`. |
| Decreasing coordinates, p. 316 | `page_316_decreasing`, `page_316_simplex` | On the associahedron of 9.12 the coordinates are positive and strictly decreasing; it lies in a multiple of a simplex. |
| Permutations of the associahedron, p. 316 | `page_316_convexHull` | The permuto-associahedron is the hull of the `n!` images of the associahedron of 9.12 under permutations of the coordinates. |
| 9.15 Theorem, p. 317 | `theorem_9_15`, `theorem_9_15_vertices`, `theorem_9_15_vertices_ncard`, `theorem_9_15_integral` | The face lattice of the permuto-associahedron is the poset of 9.13; its vertices are given by a permutation and a triangulation, and also by integrals of piecewise linear maps. |
| 9.15 Theorem, hyperplane and sphere, pp. 317–318 | `theorem_9_15_hyperplane`, `theorem_9_15_sphere` | It has dimension `n - 1` and lies in the hyperplane `∑ x_i = (n⁴ - n²) / 4`; its vertices are integral and have the same norm. |
| 9.15 Theorem, inequalities, p. 318 | `theorem_9_15_functionals`, `theorem_9_15_minimum`, `theorem_9_15_facets`, `theorem_9_15_inequalities`, `theorem_9_15_edges`, `page_318_two_coatoms` | One inequality for each ordered partition with at least two blocks; these are the facets and give the polytope. The edges of the polytope. |
| 9.16 Definition, mapping polytopes, p. 319 | `definition_9_16` | The affine maps from `P` to `Q` form a polytope of dimension `(dim P + 1) dim Q`. |
| 9.17 Examples, pp. 319–320 | `example_9_17_i_point`, `example_9_17_i`, `example_9_17_ii_matrix`, `example_9_17_ii`, `example_9_17_iii` | Maps from a point and from a simplex; maps between simplices are the matrices with nonnegative entries and row sums 1; the maps that preserve the barycenter form the Birkhoff polytope. |
| Exercise 9.3, p. 322 | `exercise_9_3` | Every functional gives an induced refinement, and for a dense set of functionals it is tight. |

**Not formalized:** the problem of Baues on the poset of all induced subdivisions (p. 296); the volume and
the barycenter of cyclic polytopes in general (Exercise 9.7); the theorem of Kapranov that the poset of 9.13 is
the face poset of a cellular ball (p. 313); the folding map of the cube (9.14, p. 315); the example of a chain on p. 312, and the generalizations for other
reflection groups.

## Differences from the book

**Polytopes and faces.** A polytope is the convex hull of a finite set, `Convex.IsPolytope`. The empty set is a
polytope, and `Convex.affineDim` gives it the dimension 0, where the book has -1; so statements on dimensions
are for nonempty polytopes or use the rank `dim F + 1` of the face lattice. A face is an exposed subset
(`Convex.IsFace`); `∅` and `P` are faces. Points are elements of a real vector space of finite dimension and
row vectors are linear functionals. Indices start at 0. This concerns all lectures.

**p. 3 and 0.4 (reading).** The affine subspaces are not empty. The affine hull is that of Mathlib; in the sum
on p. 3 the coefficients of all points, with `λ_0`, add up to 1. The description of the crosspolytope as a
convex hull is for `d ≥ 1`. "Generic" stands for the hypotheses in `page_8_general_position` and
`page_8_generic_inequalities`.

**0.5 (reading).** `ℝ^d × ℝ` and `ℝ^(d + 1)` are identified by the last coordinate. For bipyramids only the
combinatorial type does not depend on the choice of the apexes. The polar of the product of two triangles is any
polytope with the opposite face lattice.

**0.6–0.8 (reading).** The cyclic polytope has `n = N + 1` vertices with the parameters `t 0 < ⋯ < t N`.
The isomorphism in `example_0_6_type` keeps the numbering of the vertices. The facets of `C_4(8)` are computed from
Gale's evenness condition, and the 20 inequalities are for the parameters `0, …, 7`.

**0.9 (reading).** The polytopes are not empty. In `example_0_9_zonotope` a zonotope is a translate of a sum of
segments `[0, v_i]`, and the cubes are `[0, 1]^n`, which are affinely isomorphic to those of 0.4.

**0.10 (reading).** `permutahedron d` has the coordinates `1, …, d` as in the book. The polytope
`TopComb.Polytopes.permutohedron d` of the library has the coordinates `0, …, d - 1` and is a translate.
Bracketings are given by triangulations of a convex polygon, and the associahedron `K_(n-2)` is `associahedron
m` with `m = n - 1`. A diagonal flip of a triangulation stands for one application of the associative law;
`page_305_bracketings` in Lecture 9 gives the bijection of bracketings and triangulations.

**0.12 (difference).** `P(d)` has `d²` facets for `d ≥ 3`; `P(2)` is a segment with two facets.

**1.4 (corrected).** The hyperplane `x_k = 0` is one of `ℝ^d`, not of `ℝ^k`.

**The number of rows, p. 39 (corrected).** The bound `⌊m² / 4⌋` holds for `m ≥ 4` or if the column has no zero
entry; for `m ≤ 3` a step can leave `m` rows.

**p. 43, 1.12 and 1.14 (restriction).** The polyhedron `P(A, z)` and the set `V` are not empty. In
`page_31_slice_generators` the height is the last coordinate.

**1.13 (corrected).** The homogenization is the union, not the Minkowski sum, of the cone over the slice of
height 1 and of the recession cone at height 0.

**Facets, pp. 51–58 (restriction).** A facet is a nonempty face, so the statements on facets are for polytopes of
dimension at least 1: the coatom of the face lattice of a point is the empty face.

**2.11 (more general).** The polar is a subset of the dual space; the double polar is `doublePolar`. Part (vi)
holds without a condition on the origin.

**2.11 (vii) and 2.12 (restriction).** There is at least one row: in dimension 0 without rows the hull is empty and
the polar is a point.

**Section 2.6 (reading).** The face lattice of the cone consists of its nonempty faces; `{0}` corresponds to `∅`. In
these statements the height is the last coordinate. Images of affine subspaces are taken in the open half-space where
the denominator is positive.

**2.4 and 2.16 (reading).** The vertex corresponds to the empty face of the vertex figure. An iterated vertex figure has
at least one step. The statement on facets and vertex figures on p. 64 is for dimension at least 1.

**Exercise 2.9 (reading).** The polytope `P/F` is any polytope that is combinatorially polar to `F^◇`, and the
face `F` is not empty.

**Page 58 (reading).** A map between polytopes is piecewise linear if finitely many polyhedra on which it is
affine cover the polytope, and a piecewise linear homeomorphism has a piecewise linear inverse. It identifies
the facets if a subset is a facet exactly if its image is one.

**2.15 (reading).** In (1) and (5) the polytope is not empty, and the skeleton consists of the faces of dimension at
most `d`. In (7) the number of facets is assumed to be finite.

**Lecture 3 (reading).** Points beyond a face are defined for nonempty proper faces. "For small `λ > 0`" means
for all `λ` in an interval `(0, T)`. `Δ(d, n)` is the maximum over the polytopes in `ℝ^d`, and the formula for
polygons is for `n ≥ 3`. For pointed polyhedra only the bounded edges belong to the graph. A functional is in
general position for a polytope if it is injective on the vertices, and for an unbounded polyhedron if in
addition it is not constant on an unbounded edge. In the bounds of Kalai only the active facets are counted, and
a step along an unbounded edge counts as a step; in the recursion the active inequalities of a system are
counted. An acyclic orientation is a relation without cycles that orients each edge in exactly one direction.

**Lecture 6 (reading).** Configurations are finite families, so repeated points are allowed. The oriented
matroid of a family of points `x i` is that of the vectors `(1, x i)`. Circuits and cocircuits are the minimal
elements in the conformal order; `definition_6_2_cocircuits` shows that this is the same as minimal support. 6.9
and 6.10 hold for all oriented matroids on finite sets, not only for realizable ones. The statement on cofacets
on p. 154 is for dimension at least 1, since a facet is a nonempty face.

**6.17–6.20 (reading).** A family is a Gale diagram if some positive multiples of its vectors form a Gale transform;
in Theorem 6.19 the rows are determined only up to positive factors. A polytope with `n` vertices is a family of `n`
points in convex position. In Corollary 6.20 there are at least `d + 3` vertices, and the points that are not special
span the space; for `d + 2` vertices the condition is at least two positive and at least two negative points.

**6.21 (reading).** Coordinates with the root of 5 are chosen for the picture. "Not rational" is a statement on
all combinatorially equivalent polytopes in all dimensions.

**6.22 (reading).** For the octahedron on pp. 174–175 the labels of the vertices matter: the vertices 6 and 7
have to be the two apices of the bipyramid (`example_6_22_vertex_figure_gale`). `example_6_22_vertex_figure` is
for all labels and uses an octahedron in which no four vertices lie in a plane. The statement on the cube is
proved directly, by the lines of four of its edges.

**6.23 (reading).** The shape cannot be prescribed even up to projective transformations. The polytope is given
by coordinates, and the proof uses Pascal's theorem and its converse in every equivalent polytope, in place of
the Gale diagrams of the polar polytope.

**6.24 (reading).** The vertices are labelled, as in Definition 4.10: the two classes of realizations consist of
the same polytopes with different labels. The realization space is the space of the equivalent labelled
configurations in which the vertices of an affine basis are fixed. The paths are also allowed to end in an
affine image, with either orientation. Coordinates are given for the points in the figure.

**6.26 (corrected).** The book asks that the configuration has no coloops. The condition that is needed is that
it has no zero vectors, and `theorem_6_26` shows that this condition is also necessary; coloops are allowed. In
6.27 the oriented matroid is the one of the Lawrence polytope.

**Combinatorial equivalence in Lecture 6 (reading).** It respects the labels of the points; `page_179_labels`
relates it to isomorphisms of the face lattices.

**7.13 (reading).** `centeredZonotope v z` is the zonotope of the book, with coefficients between -1 and 1. The
library also has sums of segments `[0, v]`; `image_zonotope_eq` compares them.

**7.1–7.12 (reading).** Cones are finitely generated, and linear functions on `ℝ^d` form its dual space. Fans
need not be complete; completeness is a hypothesis where it is needed. The normal fan of the empty polytope has
no cones. The example of 7.5 is given by coordinates, with 7 rays and 10 maximal cones.

**7.18 (reading).** The polar of a zonotope is a polytope only if the vectors span the space, so this is a
hypothesis.

**7.14–7.19 (reading).** The number of zones of a zonotope is the number of vectors in a configuration without
zero vectors and without parallel pairs. That the zones cover the boundary is stated for dimension at least 2.
In 7.17 the correspondence with rays needs vectors that span the space.

**7.20 (corrected).** The book counts simple vertices that are disjoint from a given zone. In a prism over a
hexagon every vertex lies on a face of each of the zones, so vertices that lie on no edge of the zone are
counted. For the number `2(n - d)` it is also needed that the vector of the zone lies in the span of the other
vectors: for the zone of the prism that contains the vertical edges, every vertex lies on an edge of the zone.
In Shannon's theorem on arrangements the corresponding condition is that the other hyperplanes have only the
origin in common. The bounds `2n` and `2d` hold without this condition.

**The topological representation theorem, pp. 215–216 (reading).** Arrangements of pseudohyperplanes are read as
arrangements of pseudospheres in the unit sphere. They are topological, not necessarily piecewise linear. The
rank is `n + 1` if the pseudospheres have no common point. The representation is for oriented matroids without
loops and parallel elements.

**7.28 and 7.35(i) (reading).** The examples are given by explicit lists and vectors. They are of the kind that
is described in the book, but need not be the ones in its figures and references.

**7.30 and 7.32 (reading).** A tiling is given with the sign vectors of its tiles, and the additional element of
a lift is not a loop. Lemma 7.30 is stated for the oriented matroid of the lift; the pseudolines that are drawn
into a tiling are not constructed.

**7.34 (corrected).** In the printed form `n - d` simple vertices are in the interior of the zonotope. The
tiling of a parallelogram by parallel strips has no vertex in the interior; the statement holds for vertices of
the tiling that are not vertices of the zonotope. It also needs that the zonotope is not itself a tile: a
hexagon with one tile is a regular tiling with `d = 3` and `n = 4`, and all its vertices are vertices of the
hexagon. The number of zones is `n - 1`, for nonzero vectors `v_i` such that no two of the vectors `(v_i, h_i)`
are parallel.

**8.6 and 8.15 (proof).** The book gives the partial shelling of 8.6 by a figure. Here the 324 cubes and the
order of 226 of them are given by a list. In the proof of 8.15 for `(7,7,3)` the partial shelling starts with
the upper facet, which the book adds at the end: the other five facets with which the book begins do not form a
partial shelling in any order, because each side facet meets the others in polygons without a common edge. The
set of facets and the conclusion are those of the book.

**8.41 (reading).** The formula for the f-vector is for `d ≥ 2`; for `d = 1` vertices and facets coincide. The
connected sums are taken at any facet and any vertex. "Large enough" means every `d ≥ 8` and all `n` from a
bound on that depends on `d`. The number of vertices below 1500 in the last remark on p. 275 belongs to the
example of dimension 9.

**8.8 (proof).** The book proves 8.8 by Example 8.9, a triangulation of the cube. Here the ball of Rudin is
realized with integral coordinates, in a tetrahedron and in convex position. That no tetrahedron can be removed
is an addition to the printed text; it is stated for combinatorial balls.

**7.27 (more general).** Pseudolines correspond to centrally symmetric pseudocircles of the sphere; the symmetry
is not assumed, and the statements are for all dimensions. Both forms of stretchability are given, by
combinatorial equivalence and by a homeomorphism of the sphere that maps the arrangement to great spheres.

**5.1–5.3 (reading).** The complexes of the library do not contain the empty set; it is added in the statements.
They are finite where the book needs it, and all cells are bounded. `ℝ^(d + 1)` is `ℝ^d × ℝ`. Lower faces are not
empty, and the polytope can be a lower face of itself if its dimension is less than `d + 1`. "Linear" on the cells
means affine. The vertices of a polygon are given in counterclockwise order.

**5.3, by labels (reading).** In `definition_5_3` the subdivisions are those of a finite family of points `a_i`. A
cell is a nonempty set of labels, and its polytope is the convex hull of the points with these labels.

**5.4 (reading).** The index runs over `1 ≤ i ≤ d`. "Convex" means strictly convex at the integers, that is, `2 f(k
+ 1) < f(k) + f(k + 2)`. This is needed only for `k ≥ 0`, and `example_5_4_strictConvexOn` is for strictly convex
functions on `ℝ`. For the example on p. 132, which the book gives as a figure, coordinates are chosen. The inner and
the outer triangle are homothetic, as in the figure; the argument uses this.

**5.5–5.9 (reading).** The polytope can have any dimension, and the point of projection lies in its affine hull.
A complex in `ℝ^d` is a Schlegel diagram if its copy in `ℝ^d × {0}` is the Schlegel diagram of a polytope in
`ℝ^d × ℝ`. The statements on simple diagrams are for polytopes of dimension at least 2. For the last statement
of 5.9 a 2-diagram of a square with two vertices in the interior is used; the diagram that is printed in
Exercise 5.7 has four. Exercise 5.2 is stated with convex functions in place of a linear program.

**The lifted pile, p. 137 (corrected).** The number `z_1 z_2 z_3 + 7` of facets is for piles in which at least
two of the `z_i` are at least 2. For `z = (k, 1, 1)` with `k ≥ 2` there are `k + 5` facets, and for
`z = (1, 1, 1)` the points lie in a hyperplane. The text writes `P̃₂(z_i, z_j)` for the side facets; with the
index of Example 5.4 they are piles of dimension 3.

**5.10–5.12 (reading).** Integral coordinates are chosen for the pictures. The statements are about all diagrams
and polytopes of the given combinatorial type. The topological diagram of 5.12 is given by its face poset. On p.
144 the diagram of the polar of `C_4(n)` has `n - 1` cells of dimension 3, since one facet is the base.

**Lecture 4 (reading).** The graphs are simple. Parallel edges that arise in a transformation are identified,
and series reductions belong to the transformation. A graph is ΔY-reducible if such steps lead to a graph with
at most one vertex. In 4.4 the condition that a triangle bounds a face is replaced by the condition that all
graphs of the reduction are minors of finite planar graphs, or belong to a given class that is closed under
minors. In `minor_iff` the graph is connected, as on p. 104. In 4.6 the corners are removed by series reductions
before the transformations to `K₄` start. The condition on p. 106 that the triangles do not separate the graph
is part of 4.7. In 4.1 finiteness is part of the condition on the graph, and a planar graph is one that has a
drawing with continuous arcs. The dual graph is the graph of the facets of the polytope. In 4.3 both kinds of
transformations are treated directly. Whitney's theorem is proved for polytopes, not for arbitrary drawings of
their graphs. In 4.9 the regions are those of a drawing in the plane, and all bounded regions are interiors of
convex polygons.

**4.2, 4.6 and 4.7 (reading).** The dual form of 4.2 is for every triangle of a 3-connected graph other than `K₄`;
planarity and duality are not used. In 4.6 and 4.7 the reduction to `K₄` is through 3-connected graphs; in 4.6 the
four corners of the grid are first removed by series reductions. "A triangle that bounds a face" is read as a
triangle that does not separate the graph, as on p. 106.

**8.1 (more general).** The definition is for complexes that need not be pure, given as partially ordered sets
of cells with an empty cell.

**8.2, 8.20 and 8.22 (reading).** The planar complexes and the octahedron are given by the vertex sets of their
faces. In (i) there is at least one edge, in the criterion for orders there are no isolated vertices, and purity
is stated separately, since the shellings of the library are not restricted to pure complexes.

**8.12 (more general).** The point need not be in general position.

**8.13 (difference).** The two facets are different. The direction of the line is as close as wanted to that of the
line through given points of their relative interiors.

**Partitionable complexes (reading).** The empty face is included, as in the book; a complex without faces is
excluded in `page_247_shellable`.

**8.16–8.26 (reading).** The library writes the h-polynomial with the coefficients in the opposite order; the form
of the book is written out in `page_249_polynomials`. "Neighborly" without a number means `⌊d/2⌋`-neighborly. The
binomial coefficients in (8.25) and 8.28 are written so that they vanish where the book intends it. In 8.24 and 8.28
the empty face, `k = 0`, is left out. Theorem 8.23 is for `d ≥ 2`; Theorem 8.21, Lemma 8.26, Theorem 8.35 and the
entries of the h-vector on p. 250 are for `d ≥ 1`.

**8.24 (reading).** The lemma states that there are suitable perturbations; not every small perturbation has the property.

**8.26 (difference).** The case of equality is for polytopes with at least `d + 2` vertices. For a simplex equality holds
for all `k ≤ d`, by `lemma_8_26_simplex`.

**Pages 261–267 (reading).** The reverse lexicographic order is the colexicographic order of Mathlib. The first sets
are counted from 1: `colexSegment k m` has `m` elements, and the numbers `∂_k(n + 1)` belong to the sets number `0,
…, n`. The binomial expansion has `k ≥ 1` terms, of which some can be zero; for `k = 0` only `n = 0` has one.
Multisets are functions of multiplicities in `theorem_8_34_i_iii`, and multisets of natural numbers, starting with
0, in the statements on pp. 264–267 and in `theorem_8_34`.

**8.29–8.31 (reading).** Equality in 8.29 and 8.30 means that all sets of `k + 1`, respectively `k`, vertices are
faces. The binomial coefficient in 8.30 is `binom(n - d + k - 1, k)` in natural numbers. In 8.31 there is the
condition `n > d ≥ 2`, for which `C_d(n)` is defined; `n > d` follows from the other conditions for a complex of
dimension `d - 1`.

**8.32 and 8.34 (reading).** The conditions `f_(-1) = 1` and `h_0 = 1` are part of the statements, and only the values
for `k ≤ d` occur. In 8.34 the dimension `d` is at least 1.

**8.34(v) (difference).** Elements and vertices are numbered from 0; then the composition described on p. 266 is as
printed. The set displayed there is that for elements from 0 and vertices from 1. With numbers from 1 the set is
`{1, …, d - k} ∪ {b_i + d - k + i}`.

**8.35 (reading).** The g-vector is continued by 0 to a sequence.

**8.36–8.40 (reading).** The form of 8.36 with the number of vertices is for `d ≥ 2`, and so is 8.38. The matrix
`M_7` has 4 rows and 8 columns. For `d = 9` the inequalities of 8.39 do not determine the steps between `f_4`,
`f_5` and `f_6`; they follow from the matrix `M_9`. The existence of the polytopes in 8.40 uses that every
M-sequence is a g-vector.

**Page 271 (difference).** Each row of `M_d` has a largest entry in the column of an `f_p` with
`⌊d/2⌋ ≤ p ≤ ⌊3(d - 1)/4⌋`, as in 8.39 and Exercise 8.30. The columns are numbered from 0, so this is the column
`p + 1`. For `d = 5` the last row is `(0, 0, 1, 4, 5, 2)`, with its maximum in column 4, while the printed bound
`⌊(3d - 1)/4⌋` is 3.

**Lecture 9 (reading).** `P` is the convex hull of a finite family of points, and the projection `Q` has full
dimension. The projection is a linear map; an affine one differs from it by a translation of `Q`. A subdivision
is given by sets of labels of these points. Averages are taken with respect to a Haar measure. For secondary
polytopes the simplex is the hull of the unit vectors of `ℝ^(n + 1)`; the book uses the affinely equivalent
simplex in `ℝ^n` with the vertex 0 in place of one of them. The points of the configuration need not be vertices
of `Q`. A bracketing is given by a binary tree, and a triangulation of the polygon by its chords. The empty face
is not a member of an induced subdivision. A path is coherent if a linear functional has its unique minimum on
every fiber at the point of the path. In 9.11 and 9.12 `n` is at least 2, and the vertices are given by the
triangulations of the polygon, or by the binary trees.

**9.13 and 9.15 (reading).** The partition with one block is added to the poset of 9.13 as the greatest element,
as in the figure on p. 312. In the function on p. 317 the unit vectors are those of the first `i` letters of the
permutation, as on p. 315. On p. 318 the elements that lie below exactly two coatoms have rank `n - 2`. In 9.15
`n` is at least 2, and at least 3 for the edges. In 9.7 the functional is not constant on `P`. For the pentagon
on p. 293, which the book gives as a figure, and for 9.3 coordinates are chosen.

## Remarks on later results

- **3.8 and 3.9** (pp. 83–86). The conjecture of Hirsch and its strict monotone form were disproved by F. Santos
  (*A counterexample to the Hirsch conjecture*, Ann. of Math. 176 (2012), 383–412): there is a polytope of
  dimension 43 with 86 facets whose graph has a diameter greater than 43. The monotone form implies the other
  one. Neither conjecture is a goal or a hypothesis of a statement here.

## Checking

```
scripts/verify.sh
```

builds the package, checks the axioms of all statements and replays the package's modules through Lean's
kernel.

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI coding agents
under the direction of Florian Frick. Its correctness is checked by machine (build, axiom audit, kernel
replay); the correspondence of the Lean statements with the book is described above.
