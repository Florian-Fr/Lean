# Topological methods

> A. Björner, *Topological methods*, Chapter 34 of the *Handbook of Combinatorics* (R. L. Graham,
> M. Grötschel, L. Lovász, eds.), Volume 2, Elsevier, 1995, pp. 1819–1872, ISBN 978-0-444-82351-9.

The source is a chapter of a handbook, a survey in two parts: applications of topology in combinatorics
(Sections 2–8) and the tools (Sections 9–13). Its statements are given here in its form and named by its
numbering: `theorem_10_6_i` is part (i) of Theorem 10.6, `item_9_16` is the paragraph 9.16, `formula_9_5` is
the display (9.5). A statement without a number has the number of its section and a short name. The proofs are
in the shared library.

Every result is proved without `sorry` and without literature hypotheses, and depends only on the axioms
`propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in `TopologicalMethods`.
[`formalization.yaml`](formalization.yaml) records the same information in machine-readable form.

## Results

The chapter cites most of its results from other papers. A result is listed below only if it is proved in
Lean. Definitions, open problems and remarks on the literature are not counted as statements; for some
definitions there is a statement that the notion of the library is the printed one.

There is one table for each section of the chapter. A row begins with the number in the chapter. Statements
without a number have a short name, and words in parentheses such as "after 10.6" give their place. The
results that are not covered are listed at the end of the section to which they belong.

### Section 2: evasive graph properties

The theorem on graphs with a prime power number of vertices and its proof, the case of six vertices, and the
theorem of Yao on bipartite graphs.

| Item | Lean | Statement |
| --- | --- | --- |
| Monotone graph properties, deletion of an edge, p. 1822 | `section_2_monotone` | A set of graphs is a lower set if and only if it is preserved under the deletion of an edge. |
| 2.1 Theorem, monotone properties for prime power numbers of vertices, p. 1823 | `theorem_2_1` | On a set whose number of elements is a prime power, every nontrivial monotone graph property is evasive. |
| Two notions of evasiveness (before 2.2), p. 1823 | `section_2_nonevasive_iff` | A nonempty monotone property is not evasive if and only if its complex is nonevasive in the recursive sense. |
| 2.2 Paragraph, contractible complexes of nonevasive properties, p. 1823 | `item_2_2` | If a nonempty monotone property is not evasive, then its complex is contractible. |
| 2.3 Paragraph, a group action that is transitive on the edges, p. 1823 | `item_2_3` | For a prime power number of vertices a group of simplicial automorphisms is transitive on the edges and has a normal `p`-subgroup with cyclic quotient. |
| Oliver's fixed point theorem, p. 1823 | `section_2_oliver` | A group with a normal `p`-subgroup with cyclic quotient that acts simplicially on a finite complex that is acyclic modulo `p` has a fixed point. |
| The theorem of Kahn, Saks and Sturtevant for six vertices, p. 1823 | `section_2_six_vertices` | Every nontrivial monotone property of graphs with six vertices is evasive. |
| Graphs with at most nine vertices, p. 1823 | `section_2_at_most_nine_vertices` | Every nontrivial monotone property of graphs with at most nine vertices is evasive. |
| Monotone properties of bipartite graphs, p. 1823 | `section_2_bipartite_property`, `section_2_bipartite_monotone` | Properties of bipartite graphs with given classes are the sets that are invariant under pairs of permutations of the classes; such a set is a lower set if and only if it is preserved under the deletion of an edge. |
| Yao's theorem on bipartite graphs, p. 1823 | `section_2_yao` | Every nontrivial monotone property of bipartite graphs with given finite classes is evasive. |

### Section 3: fixed points in posets

Fixed point theorems for lattices and for acyclic posets, with the Möbius numbers of the sets of fixed points.

| Item | Lean | Statement |
| --- | --- | --- |
| The theorem of Davis and Tarski, complete lattices, p. 1824 | `section_3_davis_tarski` | A lattice has the fixed point property if and only if it is complete. |
| Finite lattices and the fixed point property, p. 1824 | `section_3_finite_lattice` | A finite lattice has the fixed point property. |
| 3.1 Theorem, a finite lattice without the complements of an element, p. 1824 | `theorem_3_1`, `theorem_3_1_noncomplemented` | The proper part of a finite lattice without the complements of an element `z` has the fixed point property; so has the proper part of a noncomplemented finite lattice. |
| The topological fixed point property (after 3.1), p. 1824 | `section_3_contractible`, `section_3_topological_fixed_point_property` | The order complex of `L̄ - Co(z)` is contractible and has the topological fixed point property. |
| Boolean lattices, automorphisms without fixed points, p. 1824 | `section_3_boolean_automorphisms`, `section_3_boolean_remove_element` | The proper part of a Boolean lattice of order `n` has `(n - 1)!` automorphisms without fixed points; without any one element it has the fixed point property. |
| Acyclic posets, sets of fixed points, p. 1824 | `section_3_acyclic`, `section_3_mobius_fixed_points`, `section_3_incomparable_points` | A finite `ℚ`-acyclic poset has the fixed point property; the poset of the fixed points of an order-preserving map has Möbius number 0; two or more incomparable points are not a fixed point set. |
| Order-reversing maps of acyclic posets, p. 1824 | `section_3_mobius_order_reversing`, `section_3_unique_fixed_point` | `μ(P_g) = 0`; if no `x` satisfies `x = g(g(x)) < g(x)`, then `g` has a unique fixed point. |

**Not formalized:**

- **p. 1824**: finite posets with the fixed point property that have fixed point sets of two or more
  incomparable points.

### Section 4: the conjecture of Kneser

The theorem of Lovász and its proof by the neighborhood complex, the functor of Walker, and the theorems of
Schrijver and of Alon, Frankl and Lovász. The theorem of Sarkaria is covered in part.

| Item | Lean | Statement |
| --- | --- | --- |
| 4.1 Theorem, the Kneser conjecture, proved by Lovász, p. 1825 | `theorem_4_1` | If the `n`-subsets of a `(2n+k)`-set are partitioned into `k+1` classes, then some class contains two disjoint sets. |
| Kneser's partition into `k + 2` classes (before 4.1), p. 1825 | `section_4_upper_bound` | There is such a partition into `k+2` classes without disjoint sets in a class. |
| Theorem 4.1 for graphs, colorings of the Kneser graph, p. 1825 | `section_4_kneser_graph` | The graph `KG_{n,k}` is not `(k+1)`-colorable. |
| Gale's theorem on points in open hemispheres, p. 1825 | `section_4_gale` | There are `2n+k` points on `S^k` such that every open hemisphere contains at least `n` of them. |
| 4.2 Theorem, neighborhood complexes and colorings, p. 1825 | `theorem_4_2` | If the neighborhood complex of a graph is `(k-1)`-connected, then the graph is not `(k+1)`-colorable. |
| Connectivity of the neighborhood complexes of Kneser graphs, p. 1825 | `section_4_neighborhood_kneser` | The neighborhood complex of `KG_{n,k}` is `(k-1)`-connected. |
| The map `ν` of common neighbors, p. 1826 | `section_4_nu` | Common neighbors: `ν` reverses inclusions, and `ν²(A) ⊇ A`. |
| The deformation retract of the neighborhood complex, p. 1826 | `section_4_retract` | The complex of the chains of fixed points of `ν²` is a strong deformation retract of the neighborhood complex. |
| The antipodality of the retract, p. 1826 | `section_4_antipodality` | `ν` induces an involution without fixed points on this complex. |
| Graph maps induce equivariant maps, p. 1826 | `section_4_graph_maps` | A graph map induces a continuous equivariant map of these complexes. |
| Walker's functor from graphs to antipodality spaces, pp. 1826–1827 | `section_4_induced_maps`, `section_4_walker_functor` | A graph map induces an equivariant map up to homotopy, compatible with identities and composition: a functor from finite graphs to antipodality spaces and homotopy classes of equivariant maps. |
| The antipodality space of a complete graph, p. 1827 | `section_4_complete_graph`, `section_4_complete_graph_sphere` | The complex of `K_{k+1}` consists of the proper nonempty subsets of the vertices with the complement as involution; it is `Sᵏ⁻¹` with the antipodal map. |
| Colorings and equivariant maps to spheres, p. 1827 | `section_4_coloring_map` | A coloring with `k + 1` colors gives an equivariant map to `Sᵏ⁻¹`. |
| Schrijver's theorem on subsets without consecutive elements, p. 1827 | `section_4_schrijver` | Theorem 4.1 holds for the `n`-subsets without consecutive elements of a circularly ordered set. |
| Schrijver's theorem on minimality, p. 1827 | `section_4_schrijver_minimal` | If one of these subsets is omitted, then `k+1` classes suffice. |
| 4.3 Theorem, partitions with `t` disjoint sets in a class, p. 1827 | `theorem_4_3` | If the `n`-subsets of a set with `tn+(t-1)k` elements are partitioned into `k+1` classes, then some class contains `t` pairwise disjoint sets. |
| Theorem 4.3 for products `t₁t₂`, p. 1827 | `section_4_products` | If 4.3 holds for `t₁` and `t₂`, then it holds for `t₁t₂`. |
| Sarkaria's theorem on `j`-wise disjoint sets, in part, p. 1827 | `section_4_sarkaria`, `section_4_sarkaria_prime_factor`, `section_4_sarkaria_two_pow` | The form of 4.3 for `t` sets of one class of which every `j` have no common element, for `j - 1 ≤ 2^{α₀} ∏ (pᵢ - 1)^{αᵢ}` where `t = 2^{α₀} ∏ pᵢ^{αᵢ}`; in particular if `t` has a prime factor `p ≥ j`, or if `t ≥ j` is a power of two. |
| Colorings of uniform hypergraphs, p. 1827 | `section_4_hypergraphs` | If the box complex of a `t`-uniform hypergraph is `((k+1)(t-1)-1)`-connected, `t` a prime power, then the hypergraph is not `(k+1)`-colorable. |

**Not formalized:**

- **p. 1827**: the form of Theorem 4.3 of Sarkaria for the pairs `(j, t)` with
  `j - 1 > 2^{α₀} ∏ (pᵢ - 1)^{αᵢ}`, where `t = 2^{α₀} ∏ pᵢ^{αᵢ}`; the first one is `(6, 6)`.

### Section 5: discrete applications of the theorem of Borsuk

Disjoint simplices, necklaces, and theorems of the type of Radon and Tverberg, also in their topological and
colored forms.

| Item | Lean | Statement |
| --- | --- | --- |
| Matchings of red and blue points in the plane, p. 1828 | `section_5_matching` | `n` red and `n` blue points in the plane, no three on a line, can be connected in pairs by disjoint segments. |
| 5.1 Theorem, disjoint simplices with vertices in given sets, p. 1828 | `theorem_5_1` | `d` sets of `n` points in `ℝ^d` with at most `d` points on any hyperplane: there are `n` pairwise disjoint simplices with one vertex in each set. |
| 5.2 Theorem, the necklace theorem, p. 1828 | `theorem_5_2` | Necklace theorem: `t(k-1)` cuts suffice for `t` colors and `k` piles. |
| Necklaces that need `t(k - 1)` cuts, p. 1828 | `section_5_cuts` | If the beads of each color are contiguous, then `t(k-1)` cuts are needed. |
| Radon's theorem, p. 1829 | `section_5_radon` | `d+2` points in `ℝ^d` have two disjoint blocks whose convex hulls meet. |
| Tverberg's theorem, p. 1829 | `section_5_tverberg` | `(p-1)(d+1)+1` points in `ℝ^d` have a partition into `p` blocks whose convex hulls have a common point. |
| The map of Bajmóczy and Bárány, p. 1829 | `section_5_bajmoczy_barany` | A map `S^d → Δ^{d+1}` such that antipodal points have images with disjoint supports. |
| The topological theorem of Radon, p. 1829 | `section_5_topological_radon` | A continuous map `Δ^{d+1} → ℝ^d` identifies two points with disjoint supports. |
| The topological Tverberg theorem, p. 1829 | `section_5_topological_tverberg`, `section_5_topological_tverberg_prime_pow` | A continuous map `Δ^{(p-1)(d+1)} → ℝ^d`, `p` a prime or a prime power, has `p` disjoint faces whose images have a common point. |
| 5.3 Theorem, the colored Tverberg theorem, p. 1829 | `theorem_5_3` | `d+1` sets of `4n-1` points in `ℝ^d` have `n` disjoint rainbow simplices with a common point. |
| The Bárány–Larman conjecture, three cases, p. 1829 | `section_5_barany_larman_two`, `section_5_barany_larman_succ_prime`, `section_5_barany_larman_line` | `n` points in each set are sufficient for `n = 2`, for `n+1` prime, and for `d = 1`. |
| The Bárány–Larman conjecture in the plane, p. 1829 | `section_5_barany_larman_plane` | In the plane `n` points in each of the three sets are sufficient, for every `n`. |

### Section 6: matroids and greedoids

Connected partitions of graphs, greedoids and their basis complexes, the homotopy theorem of Maurer for
matroids and that of Tutte for the lattices of flats of matroids.

| Item | Lean | Statement |
| --- | --- | --- |
| 6.1 Theorem, connected partitions of `k`-connected graphs, p. 1830 | `theorem_6_1` | The theorem of Győri and Lovász: a `k`-connected graph has a partition into `k` connected parts of given sizes that contain given vertices. All `k`. |
| Greedoids, the axioms (G1)–(G4) and the rank, p. 1830 | `section_6_greedoid_axioms`, `section_6_isInterval_iff`, `section_6_card_bases` | The axioms (G1)–(G4); all bases have the same cardinality. |
| Matroids and branching greedoids are interval greedoids, p. 1830 | `section_6_matroid`, `section_6_branching` | Matroids and branching greedoids of rooted graphs are interval greedoids. |
| Greedoids with feasible sets closed under subsets (before 6.2), p. 1831 | `section_6_matroid_iff` | The feasible sets are closed under subsets only for matroids. |
| Connected greedoids and connected rooted graphs (before 6.2), p. 1831 | `section_6_isKConnected_iff`, `section_6_matroid_connected`, `section_6_branching_connected`, `section_6_branching_connected'` | Matroids are `r`-connected, and the branching greedoid of a `k`-connected rooted graph is `k`-connected. |
| 6.2 Proposition, connectivity of the poset of feasible sets, p. 1831 | `proposition_6_2`, `proposition_6_2_min` | The poset of the nonempty feasible sets of a `k`-connected interval greedoid of rank at least `k` is `(k-2)`-connected; for arbitrary rank `r ≥ 1` it is `(min(k,r)-2)`-connected. |
| 6.2 Proposition, an example for the condition on the rank, p. 1831 | `proposition_6_2_example` | The condition on the rank cannot be omitted. |
| The crosscut of minimal feasible sets (after 6.2), p. 1831 | `section_6_crosscut` | The minimal nonempty feasible sets are a crosscut, whose crosscut complex is a matroid complex of rank at least `k`. |
| The basis graph (before 6.3), p. 1831 | `section_6_basisGraph_adj` | Two bases of a greedoid are adjacent if their intersection is a feasible set with one element less. |
| 6.3 Paragraph, triangles of the first kind, p. 1831 | `item_6_3` | Three different bases `A ∪ x`, `A ∪ y`, `A ∪ z` are pairwise adjacent. |
| 6.3 Paragraph, with 6.4 and 6.5, triangles of both kinds and squares, p. 1831 | `section_6_triangles_squares` | The conditions for triangles of the first and of the second kind and for squares. |
| Triangles and squares in the basis graph of a matroid (6.3–6.5), p. 1831 | `section_6_triangles_matroid`, `section_6_squares_matroid` | Every triangle in the basis graph of a matroid is of the first or second kind, and the circuits of length four without diagonals are the squares. |
| A greedoid with a triangle of neither kind (6.3–6.5), p. 1831 | `section_6_triangles_example` | A 3-connected interval greedoid whose basis graph has a triangle of neither kind. |
| Triangles in the basis graphs of branching greedoids (after 6.5), p. 1831 | `section_6_branching_no_secondKind` | Branching greedoids have no triangles of the second kind. |
| The basis complex as a regular cell complex (after 6.5), p. 1831 | `section_6_basisComplex_regular` | The basis complex is a regular cell complex. |
| Greedoids of rank at most two (after 6.5), p. 1831 | `section_6_rank_le_two` | The basis complex of a 2-connected greedoid of rank at most two is 1-connected. |
| 6.6 Theorem, basis complexes of 3-connected interval greedoids, p. 1831 | `theorem_6_6` | The basis complex of a 3-connected interval greedoid is 1-connected. |
| 6.7 Theorem, Maurer's homotopy theorem for matroids, p. 1832 | `theorem_6_7`, `theorem_6_7_cells` | Maurer's theorem: two paths with the same ends in the basis graph of a matroid are connected by elementary homotopies. |
| Theorem 6.6 in terms of paths (after 6.7), p. 1832 | `section_6_reformulation`, `section_6_walkHomotopic_iff` | The combinatorial reformulation of 6.6. |
| Connected basis graphs, p. 1832 | `section_6_basisGraph_connected` | The basis graph of a 2-connected greedoid is connected. |
| Connectivity of the higher basis complexes (proof of 6.1), p. 1833 | `section_6_higherBasisComplex`, `section_6_higherBasisComplex_mem` | A higher basis complex of a `k`-connected interval greedoid is `(k-2)`-connected; its definition (a reading). |
| Higher basis complexes for `k = 3` (proof of 6.1), p. 1833 | `section_6_higherBasisComplex_three` | For `k = 3` the cells of dimension at most two are the bases, edges, triangles and squares of the basis complex. |
| A simplicial version of the higher basis complex (proof of 6.1), p. 1833 | `section_6_simplicialBasisComplex` | A simplicial version of the higher basis complex is `(k-2)`-connected. |
| The rank and the Tutte graph (before 6.8), p. 1833 | `section_6_rank`, `section_6_tutteGraph_adj` | The rank, and the Tutte graph of `L` and `a`: two copoints off `a` are adjacent if they intersect in a coline and some point different from `a` lies in neither. |
| 6.8 Paragraph, triangles of the Tutte complex, p. 1833 | `item_6_8` | The triangles `X Y Z X` of copoints with `rk (X ⊓ Y ⊓ Z) ≥ r - 3`. |
| 6.9 Paragraph, squares of the Tutte complex, p. 1833 | `item_6_9` | The squares `X Y Z T X` of copoints such that `P = X ⊓ Y ⊓ Z ⊓ T` has rank `r - 3` and `[P, 1̂]` satisfies one of two conditions; in the second it is the lattice of the Fano matroid without a point. |
| The Fano matroid (before 6.9), p. 1833 | `section_6_fano` | The independent sets of the Fano matroid. |
| Lattices without a minor `F₇*`, the 2-cells (after 6.9), p. 1833 | `section_6_no_fano_dual_minor` | If `L` has no minor isomorphic to the dual of the Fano matroid, 6.8 and 6.9 describe all 2-cells. |
| The need for squares of the corank 4 kind (after 6.9), p. 1833 | `section_6_corank_four_needed` | For the dual of the Fano matroid, the cells of 6.8 and 6.9 are not enough. |
| The squares of the corank 4 kind (after 6.9), p. 1834 | `section_6_squares_corank_four`, `section_6_corank_four` | The squares of the corank 4 kind: definition, and `rk (X ⊓ Y ⊓ Z ⊓ T) = r - 4`. |
| The Tutte complex as a regular cell complex (after 6.9), p. 1833 | `section_6_tutteComplex_regular` | The Tutte complex is a regular cell complex. |
| 6.10 Theorem, Tutte's homotopy theorem, p. 1834 | `theorem_6_10`, `theorem_6_10_condition` | Tutte's homotopy theorem: the Tutte complex is 1-connected if the points different from `a` have no separation. |
| 6.10 Theorem, without a condition on the lattice, p. 1834 | `theorem_6_10_iff`, `theorem_6_10_example` | Without a condition on `L`: the Tutte complex is 1-connected if and only if the Tutte graph is connected. For three points of rank two it is not. |
| 6.10 Theorem, lattices without a minor `F₇*`, p. 1834 | `theorem_6_10_no_fano_dual_minor`, `theorem_6_10_matroid` | The complex with the cells of 6.8 and 6.9 only is 1-connected; for lattices and for finite matroids. |
| Tutte's homotopy theorem in terms of paths (after 6.10), p. 1834 | `section_6_tutteGraph_connected`, `section_6_tutte_homotopies`, `section_6_tutte_homotopies_no_fano_dual_minor` | The combinatorial meaning: paths in the Tutte graph and elementary homotopies. |
| The special case of 6.10 without large pairs of copoints, p. 1834 | `section_6_special_case` | The special case in which no two copoints off `a` that intersect in a coline contain all points different from `a`. |

**Not formalized:**

- **p. 1833**: the characterizations of regular matroids and of the matroids that are representable over
  `GF(3)` by forbidden minors, which the chapter cites.
- **p. 1834**: in the special case after 6.10, the 1-connectivity of the poset of the top three levels of
  `L - [a, 1]`; the use of 6.10 for regular matroids, which the chapter sketches.

### Section 7: oriented matroids

The topological representation theorem, lines with exactly two points in orientable matroids of rank three,
and the sign functions on ordered bases.

| Item | Lean | Statement |
| --- | --- | --- |
| The axioms (OM1)–(OM3) and the underlying matroid, p. 1835 | `section_7_underlying_matroid` | The sets `C̄` are the circuits of a unique matroid on the pairs `{x, x*}`. The axioms are the fields of `InvolutionOrientedMatroid`. |
| Orientable matroids, p. 1835 | `section_7_orientable` | A matroid is orientable if and only if it is isomorphic to the underlying matroid of an oriented matroid `(E, *, 𝒞)`. |
| Mandel's theorem on redundant axioms (before 7.1), p. 1836 | `section_7_mandel` | Redundant axioms (Mandel): intersections of closed sides are empty, spheres or balls. |
| 7.1 Theorem (i), the oriented matroid of an arrangement of pseudospheres, p. 1836 | `theorem_7_1_i` | The closed sides of an arrangement of pseudospheres in `S^{d-1}` form an oriented matroid whose circuits are the minimal covers of the sphere; if the arrangement is essential, the rank is `d`. |
| 7.1 Theorem (ii), the topological representation of oriented matroids, p. 1836 | `theorem_7_1_ii` | Every simple oriented matroid of rank `d` comes from an essential arrangement of pseudospheres in `S^{d-1}`. |
| 7.1 Theorem (ii), oriented matroids that need not be simple, p. 1836 | `theorem_7_1_ii_case` | An oriented matroid of rank `d`, simple or not, comes from closed sets `H x ⊆ S^{d-1}` whose intersections are spheres and balls; the circuits are the minimal covers. |
| 7.1 Theorem (iii), arrangements and oriented matroids up to equivalence, p. 1836 | `theorem_7_1_iii`, `theorem_7_1_iii_labeled` | Arrangements in `S^{d-1}` up to homeomorphisms of the sphere correspond to oriented matroids of rank `d` up to isomorphism; also with labels and sides. |
| The sphere of the cells is shellable (after 7.1), p. 1837 | `section_7_shellable` | The complex of the cells is a sphere; it is shellable and constructible. |
| 7.2 Theorem (i), lines with exactly two points, p. 1837 | `theorem_7_2_i`, `theorem_7_2_i_three` | A simple orientable matroid of rank 3 has a line with exactly two points; there are at least three such lines. |
| 7.2 Theorem (ii), monochromatic lines, p. 1837 | `theorem_7_2_ii` | If the points of a simple orientable matroid of rank 3 have two colours, then some line is monochromatic. |
| The Sylvester–Gallai theorem, p. 1837 | `section_7_sylvester_gallai` | Finitely many points of the real plane, not all on a line, have a line through exactly two of them. |
| Monochromatic lines in the real plane, p. 1837 | `section_7_monochromatic_line` | The same points with two colours have a monochromatic line. |
| The theorem of Csima and Sawyer (after 7.2), p. 1837 | `section_7_csima_sawyer` | A simple orientable matroid of rank 3 with `n ≠ 7` points has at least `6 n / 13` lines with exactly two points. |
| The theorem of Csima and Sawyer in the real plane (after 7.2), p. 1837 | `section_7_csima_sawyer_plane` | The same for `n ≠ 7` points of the real plane, not all on a line. |
| The theorem of Kelly and Moser (after 7.2), p. 1837 | `section_7_kelly_moser`, `section_7_kelly_moser_plane` | For all `n` there are at least `3 n / 7` such lines, for matroids and for points of the real plane. |
| Seven points with three two-point lines (after 7.2), p. 1837 | `section_7_seven_points`, `section_7_seven_points_plane` | There are seven points with only three such lines, as a matroid and in the real plane. |
| 7.3 Lemma (i), a vertex of degree at most five, p. 1838 | `lemma_7_3_i` | A planarly embedded simple graph has a vertex of degree at most five. |
| 7.3 Lemma (ii), edges with two colors around a vertex, p. 1838 | `lemma_7_3_ii` | If the edges have two colours, then around some vertex the edges of each colour are consecutive in the cyclic order. |
| 7.5′ Paragraph, the circuits of two adjacent ordered bases, p. 1838 | `section_7_exchange_circuits` | The pair `{C, C*}` of circuits of two adjacent ordered bases exists and is unique. |
| 7.6 Theorem, the sign function on ordered bases, p. 1838 | `theorem_7_6` | There is exactly one sign function on the ordered bases with the value `1` at `β₀` and the rules 7.4 and 7.5′. |

### Section 8: applications of the hard Lefschetz theorem

The poset `M(n)` with the conjecture of Erdős and Moser, and the numbers of faces of simplicial polytopes. The
statements on toric varieties and on centrally symmetric polytopes are covered in special cases.

| Item | Lean | Statement |
| --- | --- | --- |
| The poset `M(n)`, its order and its rank, p. 1840 | `section_8_order`, `section_8_rank` | The order and the rank of the poset `M(n)` of the subsets of `{1, …, n}`. |
| Linear mappings of the poset `M(n)`, p. 1840 | `section_8_linear_mappings` | A linear mapping that raises the rank by one and goes up in `M(n)`, whose powers are bijections of opposite ranks. |
| The Sperner property of the poset `M(n)`, p. 1840 | `section_8_poset` | `M(n)` is rank-symmetric, rank-unimodal and has the strong Sperner property. |
| The conjecture of Erdős and Moser, proved by Stanley, p. 1840 | `section_8_erdos_moser` | Among `2l+1` real numbers at most as many subsets have a given sum as there are subsets of `{-l, …, l}` with the sum 0. |
| Other forms of the Erdős–Moser conjecture, p. 1840 | `section_8_erdos_moser_any_size`, `section_8_erdos_moser_positive` | The analogues for sets of any size and for sets of positive numbers. |
| Necessary conditions on the numbers of faces, p. 1841 | `section_8_necessity` | The `h`-numbers of a simplicial polytope are symmetric, and `(h_0, h_1-h_0, …)` is an O-sequence. |
| The characterization of the `f`-vectors of simplicial polytopes, p. 1841 | `section_8_characterization` | The characterization of the `f`-vectors of simplicial polytopes. |
| The cohomology of quasitoric manifolds, a case of (i) and (ii), p. 1841 | `section_8_quasitoric_case` | The real cohomology of quasitoric manifolds: zero in odd degrees, `dim H^{2i} = h_i`, generated in degree 2. |
| The generic Lefschetz property, a case of (iii), p. 1841 | `section_8_generic_lefschetz_case` | The Lefschetz property for generic quotients of the face ring of a simplicial sphere. |
| Stanley's bounds for centrally symmetric polytopes, a case, p. 1841 | `section_8_symmetric_lower_bounds_case`, `section_8_symmetric_spheres_case` | `h_i - h_{i-1} ≥ binom d i - binom d (i-1)` for `1 ≤ i ≤ d/2`, for centrally symmetric simplicial polytopes without a vertex that is joined to two opposite vertices; the same for spheres with such an involution. |

**Not formalized:**

- **8.1**: the hard Lefschetz theorem for smooth projective varieties; its application to Bruhat orders; the
  cohomology of the toric varieties of simplicial polytopes.
- **p. 1841**: the lower bounds for centrally symmetric simplicial polytopes with a vertex that is joined to
  two opposite vertices.

### Section 9: combinatorial topology

All paragraphs 9.1–9.20: simplicial complexes, posets, constructions of spaces, homotopy, homology and the
relations between them.

| Item | Lean | Statement |
| --- | --- | --- |
| 9.1 Paragraph, simplicial complexes and skeleta, pp. 1842–1843 | `item_9_1_complex`, `item_9_1_skeleton` | Abstract simplicial complexes, skeleta. |
| 9.1 Paragraph, rectilinear realization in Euclidean space, p. 1843 | `item_9_1_realization` | A finite complex of dimension at most `d` has a rectilinear realization in `ℝ^{2d+1}`. |
| 9.1 Paragraph, the space of a complex, p. 1843 | `item_9_1_space`, `item_9_1_unique`, `item_9_1_simplicial_map` | The space `‖Δ‖`, its uniqueness; simplicial maps induce continuous maps. |
| 9.1 Paragraph, the van Kampen–Flores theorem, p. 1843 | `item_9_1_van_kampen_flores`, `item_9_1_best_possible` | van Kampen–Flores: the `d`-skeleton of the simplex of dimension `2d+2` does not embed in `ℝ^{2d}`; so `2d+1` is best possible. |
| 9.2 Paragraph, rank functions of pure posets, p. 1844 | `item_9_2_rank_function` | The rank function of a pure poset maps every maximal chain bijectively onto `{0, …, r}`. |
| 9.3 Paragraph, face posets, p. 1844 | `item_9_3_face_lattice`, `item_9_3_pure`, `item_9_3_rank` | Face posets: the face lattice; pure complexes; the rank is the dimension. |
| 9.3 Paragraph, order complexes and barycentric subdivision, p. 1844 | `item_9_3_order_complex`, `item_9_3_poset_map`, `item_9_3_subdivision` | Order complexes; maps of posets are simplicial; a complex is homeomorphic to its barycentric subdivision. |
| 9.3 Paragraph, the ideal topology of a poset, p. 1844 | `item_9_3_ideal_topology` | The ideal topology: continuous means order-preserving. |
| 9.3 Paragraph, the theorems of Stong and McCord, p. 1844 | `item_9_3_stong`, `item_9_3_mccord` | Theorems of Stong and of McCord for finite posets with the ideal topology. |
| 9.3 Paragraph, the poset of figure 2, p. 1844 | `item_9_3_figure_2` | The poset on the right of figure 2: ten ideals, and the order complex is a 2-sphere. |
| 9.4 Paragraph, cones and suspensions, p. 1844 | `item_9_4_cone`, `item_9_4_suspension` | Cones and suspensions as quotients of `T × [0, 1]`. |
| 9.4 Paragraph, a ball modulo its boundary, p. 1844 | `item_9_4_ball` | The ball modulo its boundary sphere is a sphere. |
| 9.4 Paragraph, wedges and joins, p. 1845 | `item_9_4_wedge`, `item_9_4_join` | Wedges and joins as quotient spaces. |
| 9.5 Paragraph, joins of complexes and their spaces, with (9.5), p. 1845 | `item_9_5_join`, `formula_9_5`, `section_9_locally_finite` | The join of complexes; `‖Δ₁ * Δ₂‖ ≅ ‖Δ₁‖ * ‖Δ₂‖`; locally finite complexes. |
| 9.5 Paragraph, cones and suspensions of complexes, p. 1845 | `item_9_5_cone`, `item_9_5_suspension` | Cones and suspensions of complexes. |
| 9.5 Paragraph, the join by segments, p. 1845 | `item_9_5_segments`, `item_9_5_segments_exist` | The join of realizations by segments. |
| 9.5 Paragraph, deleted joins and ordinal sums, p. 1845 | `item_9_5_deleted_join`, `item_9_5_ordinal_sum`, `item_9_5_order_complex` | The `p`-fold deleted join; ordinal sums of posets and their order complexes. |
| (9.6), the space of a product of posets, p. 1845 | `formula_9_6` | `‖P × Q‖ ≅ ‖P‖ × ‖Q‖`. |
| (9.7), upper intervals in a product of posets, p. 1845 | `formula_9_7`, `formula_9_7_complexes` | `‖(P × Q)_{> (x, y)}‖ ≅ ‖P_{> x}‖ * ‖Q_{> y}‖`. |
| (9.8), open intervals in a product of posets, p. 1845 | `formula_9_8`, `formula_9_8_complexes` | `‖((x, y), (x', y'))‖ ≅ susp(‖(x, x')‖ * ‖(y, y')‖)`. |
| 9.9 Paragraph, deletion, star and link, p. 1845 | `item_9_9_definitions`, `item_9_9_deletion_inf_star`, `item_9_9_star`, `item_9_9_vertex`, `item_9_9_empty` | Deletion, star and link, and the relations between them. |
| 9.10 Paragraph, homotopy and contractible spaces, p. 1846 | `item_9_10_homotopic`, `item_9_10_homotopy_equivalent`, `item_9_10_contractible` | Homotopic maps, homotopy equivalent and contractible spaces. |
| 9.10 Paragraph, spheres and balls, p. 1846 | `item_9_10_low_dimensions`, `item_9_10_join_spheres`, `item_9_10_join_balls` | Spheres and balls of low dimension; joins of spheres and balls. |
| 9.10 Paragraph, `k`-connected spaces, p. 1846 | `item_9_10_connected`, `item_9_10_connected_low`, `item_9_10_zero_connected`, `item_9_10_invariance` | `k`-connected spaces: extension of maps from spheres to balls, small `k`, homotopy invariance. |
| 9.10 Paragraph, the connectivity of spheres, p. 1846 | `item_9_10_sphere`, `item_9_10_ball` | `S^d` is `(d-1)`-connected and not `d`-connected; `B^d` is contractible. |
| 9.10 Paragraph, contractible and `k`-connected complexes, p. 1846 | `item_9_10_contractible_complex`, `item_9_10_contractible_dim`, `item_9_10_skeleton` | A complex is contractible iff it is `k`-connected for all `k`, and iff it is `dim Δ`-connected; `k`-connectivity depends on the `(k+1)`-skeleton. |
| 9.10 Paragraph, homotopy groups, p. 1846 | `item_9_10_homotopy_group`, `item_9_10_pi_zero`, `item_9_10_abelian`, `item_9_10_homotopy_groups`, `item_9_10_one_connected` | Homotopy groups, and `k`-connected spaces in terms of them. |
| 9.11 Paragraph, homology and reduced homology, p. 1846 | `item_9_11_chains`, `item_9_11_reduced_chains`, `item_9_11_empty`, `item_9_11_degrees` | The chain complexes of homology and of reduced homology; the empty complex; the degrees with nonzero homology. |
| 9.11 Paragraph, homology in degree zero, p. 1846 | `item_9_11_zero`, `item_9_11_unreduced`, `item_9_11_unreduced_zero` | `H̃₀(Δ) ≅ ℤ^{c-1}`; reduced and unreduced homology. |
| (9.12), the homology of a join, p. 1847 | `formula_9_12`, `formula_9_12_field` | The homology of a join, over `ℤ` and over a field. |
| 9.13 Paragraph, Betti numbers and the Euler–Poincaré formula (9.13), p. 1847 | `item_9_13_betti`, `formula_9_13`, `formula_9_13_field`, `item_9_13_euler_characteristic` | Betti numbers and the Euler–Poincaré formula, over `ℤ` and over every field; the Euler characteristic. |
| 9.13 Paragraph, Betti numbers depend on the field, p. 1847 | `item_9_13_dependence` | The Betti numbers may depend on the field. |
| 9.13 Paragraph, face numbers and Betti numbers, p. 1847 | `item_9_13_bjorner_kalai` | Björner and Kalai: the pairs of face numbers and Betti numbers. |
| (9.14), Hall's theorem on the Möbius function, p. 1847 | `formula_9_14` | P. Hall: `μ(x, y)` is the reduced Euler characteristic of the open interval. |
| 9.15 Paragraph, homotopy invariance of homology, p. 1847 | `item_9_15_invariance` | Homotopy invariance of homology. |
| 9.15 Paragraph, acyclic complexes, p. 1847 | `IsKAcyclic`, `IsAcyclic`, `item_9_15_isAcyclicBelow`, `item_9_15_neg_one`, `item_9_15_zero`, `item_9_15_acyclic` | `k`-acyclic complexes; `(-1)`-acyclic and `0`-acyclic complexes; acyclic complexes. |
| 9.16 Paragraph, connected and acyclic complexes, p. 1847 | `item_9_16` | For `k ≥ 1`: `k`-connected iff `k`-acyclic and simply connected. |
| 9.17 Paragraph, contractible and acyclic complexes, p. 1848 | `item_9_17` | Contractible iff `ℤ`-acyclic and simply connected. |
| 9.18 Paragraph, simply connected complexes with homology in one degree, p. 1848 | `item_9_18` | Simply connected with homology `ℤ^k` in one degree `d > 1`: a wedge of `k` spheres `S^d`. |
| 9.19 Paragraph, wedges of spheres of top dimension, p. 1848 | `item_9_19` | For `dim Δ = d`: `(d-1)`-connected iff homotopy equivalent to a wedge of `d`-spheres. |
| Spaces that cannot be triangulated (after 9.19), p. 1848 | `section_9_remark` | The analogues of 9.17–9.19 may fail for spaces that cannot be triangulated. |
| 9.20 Paragraph, acyclicity and connectivity of joins, p. 1848 | `item_9_20_acyclic`, `item_9_20_connected` | The join of a `k₁`-acyclic and a `k₂`-acyclic complex is `(k₁+k₂+2)`-acyclic; the same for connected complexes. |

### Section 10: combinatorial homotopy theorems

All numbered statements 10.1–10.15: the carrier lemma, the gluing lemmas, the fiber, nerve, crosscut, relation
and complementation theorems, and the remarks that follow them.

| Item | Lean | Statement |
| --- | --- | --- |
| Maps carried by a carrier (before 10.1), p. 1848 | `section_10_carries_iff` | A map is carried by a carrier if and only if it maps every closed simplex `σ` into the value at `σ`. |
| 10.1 Lemma (i), carrier lemma, homotopy of carried maps, p. 1848 | `lemma_10_1_i` | Carrier lemma: for `min(k, dim σ)`-connected values, two carried maps on the `k`-skeleton are homotopic. |
| 10.1 Lemma (ii), carrier lemma, existence of carried maps, p. 1848 | `lemma_10_1_ii` | For `min(k, dim σ)`-connected values there is a carried map on the `(k+1)`-skeleton. |
| 10.1 Lemma, carrier lemma for `k = ∞`, p. 1848 | `lemma_10_1_i_infinity`, `lemma_10_1_ii_infinity`, `lemma_10_1_i_contractible`, `lemma_10_1_ii_contractible` | Both parts on the whole complex, for `dim σ`-connected values and for contractible values. |
| 10.2 Lemma, contractible subcomplex lemma, p. 1848 | `lemma_10_2` | Collapsing a contractible subcomplex to a point is a homotopy equivalence. |
| 10.3 Lemma (i), gluing lemma, homotopy equivalence, p. 1848 | `lemma_10_3_i` | If `Δ₁` and `Δ₁ ∩ Δ₂` are contractible, then the inclusion of `Δ₂` into `Δ₁ ∪ Δ₂` is a homotopy equivalence. |
| 10.3 Lemma (ii), gluing lemma, connectivity of a union, p. 1848 | `lemma_10_3_ii_integers`, `lemma_10_3_ii` | If `Δ₁`, `Δ₂` are `k`-connected and `Δ₁ ∩ Δ₂` is `(k-1)`-connected, then `Δ₁ ∪ Δ₂` is `k`-connected; for all integers `k` and all universes. |
| 10.3 Lemma (iii), gluing lemma, connectivity of the parts, p. 1848 | `lemma_10_3_iii` | If `Δ₁ ∪ Δ₂` and `Δ₁ ∩ Δ₂` are `k`-connected, then so are `Δ₁` and `Δ₂`. |
| 10.4 Lemma (i), replacing contractible subcomplexes by cones, p. 1849 | `lemma_10_4_i`, `lemma_10_4_mem_raiseCones` | Contractible pieces that meet only in `Δ₀` may be replaced by independent cones over their intersections with `Δ₀`. |
| 10.4 Lemma (ii), a union as a wedge of suspensions, p. 1849 | `lemma_10_4_ii` | If `Δ₀` is contractible too, then the union is a wedge of suspensions. |
| Maps of posets are simplicial (after 10.4), p. 1849 | `section_10_image_mem_orderComplex` | Order-preserving and order-reversing maps of posets are simplicial. |
| 10.5 Theorem (i), fiber theorem, contractible fibers, p. 1849 | `theorem_10_5_i`, `theorem_10_5_i_posets` | Fiber theorem: a simplicial map `Δ → P` with contractible fibers `f⁻¹(P_{≥ x})` is a homotopy equivalence; also for maps of posets. |
| 10.5 Theorem (ii), fiber theorem, connected fibers, p. 1849 | `theorem_10_5_ii`, `theorem_10_5_ii_order_preserving`, `theorem_10_5_ii_posets` | Fiber theorem: if all fibers `f⁻¹(P_{≥ x})` of a simplicial map `Δ → P` are `k`-connected, then `Δ` is `k`-connected if and only if `P` is; also for maps of posets. |
| The faces of the nerve (before 10.6), p. 1849 | `section_10_mem_nerve` | The faces of the nerve. |
| 10.6 Theorem (i), nerve theorem, contractible intersections, p. 1850 | `theorem_10_6_i`, `theorem_10_6_i_cell_complexes` | Nerve theorem for simplicial complexes and for cell complexes with contractible intersections. |
| 10.6 Theorem (ii), nerve theorem, connected intersections, p. 1850 | `theorem_10_6_ii`, `theorem_10_6_ii_cell_complexes`, `theorem_10_6_ii_finite` | Nerve theorem with `(k-t+1)`-connected `t`-fold intersections, for simplicial complexes and for regular cell complexes: the complex is `k`-connected if and only if the nerve is. |
| Homotopy groups in the fiber theorem (after 10.6), p. 1850 | `section_10_fiber_homotopy_groups` | In 10.5 with `k`-connected fibers the map induces isomorphisms of the homotopy groups `π_j` for `j ≤ k`. |
| Homotopy groups in the nerve theorem (after 10.6), p. 1850 | `section_10_nerve_homotopy_groups`, `section_10_nerve_homotopy_groups_cell_complexes` | In 10.6 there is a map to the nerve that induces isomorphisms of the homotopy groups `π_j` for `j ≤ k`. |
| 10.7 Theorem, nerve theorem for open covers, p. 1850 | `theorem_10_7_open` | Nerve theorem for open covers of triangulable spaces. |
| 10.7 Theorem, nerve theorem for finite closed covers, p. 1850 | `theorem_10_7_closed` | Nerve theorem for finite closed covers of triangulable spaces: if every nonempty intersection is contractible, the space is homotopy equivalent to the nerve. |
| 10.7 Theorem, closed covers of other spaces, p. 1850 | `theorem_10_7_closed_cofibrations`, `theorem_10_7_closed_convex` | Finite closed covers whose intersections have the homotopy extension property; finite families of closed convex sets. |
| A closed cover of the circle by infinitely many arcs (after 10.7), p. 1850 | `section_10_circle_example` | The cover of the circle by the arcs `{exp (2πit) \| 1/(i+1) ≤ t ≤ 1/i}`: every point lies in finitely many arcs, the intersections are contractible, and the circle is not homotopy equivalent to the nerve. |
| A closed cover by two combs (after 10.7), p. 1850 | `section_10_comb_example` | The union of two combs with one common point: compact, not contractible, and not homotopy equivalent to the nerve of the cover by the two combs. |
| Connectivity in the nerve theorem for open covers (after 10.7), p. 1850 | `section_10_open_covers_connectivity` | Connectivity version of 10.7 for open covers: if the nonempty `t`-fold intersections are `(k-t+1)`-connected, the space is `k`-connected if and only if the nerve is. |
| Homotopy groups in the nerve theorem for open covers (after 10.7), p. 1850 | `section_10_open_covers_homotopy_groups` | Under the same condition there is a map to the nerve that induces isomorphisms of the homotopy groups `π_j` for `j ≤ k`. |
| Crosscuts and crosscut complexes (before 10.8), pp. 1850–1851 | `section_10_isCrosscut_iff`, `section_10_mem_boundedSubsets`, `section_10_isCrosscut_atoms_lattice`, `section_10_isCrosscut_atoms` | The definition of a crosscut and of the crosscut complex; the atoms are a crosscut of `L` and of `L̄`. |
| 10.8 Theorem, crosscut theorem, p. 1851 | `theorem_10_8` | Crosscut theorem: the crosscut complex and the poset are homotopy equivalent. |
| 10.9 Theorem, bipartite relation theorem of Dowker, p. 1851 | `theorem_10_9` | Bipartite relation theorem (Dowker): the two complexes of a bipartite graph are homotopy equivalent. |
| 10.10 Theorem, ideal relation theorem, p. 1851 | `theorem_10_10` | Ideal relation theorem. |
| 10.10 Theorem, connectivity version, p. 1851 | `theorem_10_10_connectivity` | Ideal relation theorem for `k`-connected sets `R_x`, `R_y`: `P` is `k`-connected if and only if `Q` is. |
| 10.11 Theorem, order homotopy theorem, p. 1851 | `theorem_10_11` | Order homotopy theorem: simplicial maps `f ≤ g` into a poset are homotopic. |
| 10.12 Corollary, maps above the identity and closure operators, p. 1852 | `corollary_10_12`, `corollary_10_12_closure` | An order-preserving map `f ≥ id` is a homotopy equivalence `P → f(P)`; for a closure operator `f(P)` is a strong deformation retract. |
| Order-preserving maps with comparable values (after 10.12), p. 1852 | `section_10_comparable_maps`, `section_10_comparable_identity`, `section_10_comparable_retraction` | It is enough that the values are comparable, for order-preserving maps. |
| Simplicial maps with comparable values, an example (after 10.12), p. 1852 | `section_10_comparable_simplicial_maps` | Two simplicial maps of a cycle with four vertices with comparable values that are not homotopic. |
| 10.13 Corollary, join-contractible posets, p. 1852 | `corollary_10_13`, `corollary_10_13_meet` | Join-contractible and meet-contractible posets are contractible. |
| 10.14 Corollary, the poset of the joins of atoms, p. 1852 | `corollary_10_14` | `L̄` is homotopy equivalent to its subposet of the joins of atoms. |
| 10.15 Theorem (i), a lattice without the complements of an element, p. 1852 | `theorem_10_15_i`, `theorem_10_15_i_noncomplemented` | `L̄` without the complements of `z` is contractible; `L̄` is contractible if `L` is not complemented. |
| 10.15 Theorem (ii), homotopy complementation theorem, p. 1852 | `theorem_10_15_ii` | Homotopy complementation theorem: if the complements of `z` form an antichain, then `L̄` is a wedge of suspensions of joins. |
| Existence of complements (after 10.15), p. 1853 | `section_10_exists_isCompl` | If `L̄` is not contractible, then every element has a complement. |
| Complementing chains of Lovász and Schrijver (after 10.15), p. 1853 | `section_10_complementing_chain` | Lovász and Schrijver: if `L̄` is not contractible, then every chain `x₀ < ⋯ < x_k` in `L̄` has a complementing chain `y₀ ≥ ⋯ ≥ y_k`. |
| Complementing chains of joins of atoms (after 10.15), p. 1853 | `section_10_complementing_chain_atoms`, `section_10_isAtomic_of_finite_length`, `section_10_complementing_chain_one_atom` | If atoms exist, for example in lattices of finite length, then the `y_i` can be chosen as joins of atoms. |
| Complementation without the antichain condition (after 10.15), p. 1853 | `section_10_general_complementation`, `section_10_general_complementation_summand`, `section_10_general_complementation_antichain`, `section_10_general_complementation_antichain_summand`, `section_10_general_complementation_poset`, `section_10_general_complementation_poset_summand` | Without the antichain condition `L̄` is a quotient space of a wedge that is indexed by the pairs `x ≤ y` of complements of `z`. |

**Not formalized:**

- **p. 1853**: the comparison of the formula without the antichain condition with its form in Björner (1994b),
  to which the chapter refers.

### Section 11: complexes with special structure

Collapsible, shellable, constructible and Cohen–Macaulay complexes with their implications, examples from
combinatorics, and theorems on induced subcomplexes. The examples in 11.10 (ii) and (vi) are covered in part.

| Item | Lean | Statement |
| --- | --- | --- |
| 11.1 Paragraph, elementary collapses and collapsible complexes, p. 1853 | `item_11_1_elementaryCollapse`, `item_11_1_elementaryCollapse_homotopyEquiv`, `item_11_1_collapsible` | Elementary collapses and collapsible complexes; an elementary collapse keeps the homotopy type. |
| 11.1 Paragraph, nonevasive complexes and decision trees, p. 1853 | `item_11_1_nonevasive`, `item_11_1_nonevasive_induction`, `item_11_1_nonevasive_iff_decisionTree` | Nonevasive complexes: the recursion, the least class, and the description by decision trees. |
| 11.1 Paragraph, cones, nonevasive, collapsible and contractible complexes, p. 1853 | `item_11_1_cone_nonevasive`, `item_11_1_nonevasive_collapsible`, `item_11_1_collapsible_contractible`, `item_11_1_contractible_acyclic` | Cones are nonevasive, nonevasive complexes are collapsible, collapsible complexes are contractible, contractible complexes are `ℤ`-acyclic. |
| 11.1 Paragraph, acyclic complexes and the reduced Euler characteristic, p. 1853 | `item_11_1_acyclic_of_int`, `item_11_1_acyclic_rat_of_field`, `item_11_1_reducedEulerChar` | `ℤ`-acyclic complexes are `k`-acyclic, `k`-acyclic complexes are `ℚ`-acyclic, and these have reduced Euler characteristic `0`. |
| 11.1 Paragraph, acyclicity over the integers and over prime fields, p. 1853 | `item_11_1_acyclic_int_iff` | A complex is `ℤ`-acyclic if and only if it is `ℤ_p`-acyclic for all primes `p`. |
| 11.1 Paragraph, strictness: path, dunce hat and projective plane, p. 1853 | `item_11_1_nonevasive_not_cone`, `item_11_1_contractible_not_collapsible`, `item_11_1_acyclic_projectivePlane` | A path is nonevasive and not a cone; the dunce hat is contractible and not collapsible; the projective plane is `k`-acyclic if and only if `char k ≠ 2`. |
| 11.1 Paragraph, strictness: not nonevasive, not contractible, p. 1853 | `item_11_1_collapsible_not_nonevasive`, `item_11_1_acyclic_not_contractible` | A complex with 6 vertices and 10 triangles is collapsible and not nonevasive; a complex with 10 vertices and 30 triangles is `ℤ`-acyclic and not contractible. |
| 11.1 Paragraph, collapses keep the homotopy type, p. 1853 | `item_11_1_whitehead_homotopyEquiv` | Complexes related by collapses and anticollapses are homotopy equivalent. |
| 11.1 Paragraph, Whitehead's theorem on collapses and anticollapses, p. 1853 | `item_11_1_whitehead`, `item_11_1_whitehead_sameSimpleHomotopyType` | Whitehead's theorem: two simply connected finite complexes are homotopy equivalent if and only if they are related by a sequence of elementary collapses and anticollapses. |
| 11.1 Paragraph, contractible complexes and collapses to a point, p. 1853 | `item_11_1_contractible_iff` | The finite contractible complexes are those that can be transformed into a point by elementary collapses and anticollapses. |
| 11.1 Paragraph, dismantlable posets, p. 1854 | `item_11_1_irreducible`, `item_11_1_dismantlable`, `item_11_1_dismantlable_nonevasive` | Irreducible elements and dismantlable posets; finite dismantlable posets are nonevasive. |
| 11.1 Paragraph, directed posets, p. 1854 | `item_11_1_directed_contractible` | Directed posets are contractible. |
| 11.2 Paragraph, `(k, d)`-collapses and shellable complexes, p. 1854 | `item_11_2_facetCollapse`, `item_11_2_facetCollapse_homotopyEquiv`, `item_11_2_shellable` | `(k, d)`-collapses; they keep the homotopy type for `k < d`; shellable complexes are those that reduce to a `d`-simplex. |
| 11.2 Paragraph, shellings as orders of the facets, p. 1854 | `item_11_2_shelling`, `item_11_2_shelling_iff` | The two descriptions of shellings by an order of the facets. |
| 11.2 Paragraph, vertex-decomposable complexes, p. 1854 | `item_11_2_vertexDecomposable`, `item_11_2_vertexDecomposable_induction`, `item_11_2_simplex_vertexDecomposable`, `item_11_2_simplexBoundary_vertexDecomposable` | Vertex-decomposable complexes: the recursion and the least class; simplices and their boundaries belong to it. |
| 11.2 Paragraph, constructible complexes, p. 1854 | `item_11_2_constructible`, `item_11_2_constructible_dimension` | Constructible complexes: the least class of the definition, and the dimension. |
| 11.2 Paragraph, vertex-decomposable, shellable, constructible, connected, p. 1854 | `item_11_2_vertexDecomposable_shellable`, `item_11_2_shellable_constructible`, `item_11_2_constructible_connected` | Vertex-decomposable ⇒ shellable ⇒ constructible ⇒ `(d-1)`-connected. |
| 11.2 Paragraph, strictness of the implications, p. 1854 | `item_11_2_shellable_not_vertexDecomposable`, `item_11_2_constructible_not_shellable`, `item_11_2_connected_not_constructible` | None of the three implications can be reversed. |
| 11.2 Paragraph, links of shellable and constructible complexes, p. 1854 | `item_11_2_link_shellable`, `item_11_2_link_constructible` | Links of shellable and of constructible complexes have the same property. |
| 11.3 Paragraph, simplicial PL spheres and balls, p. 1855 | `item_11_3`, `item_11_3_combinatorial` | Whether a geometric complex is a PL sphere or a PL ball depends only on the abstract complex. |
| 11.4 Theorem (i), constructible complexes that are PL spheres, p. 1855 | `theorem_11_4_i` | A constructible `d`-complex in which every `(d-1)`-face lies in exactly two `d`-faces is a PL sphere. |
| 11.4 Theorem (ii), constructible complexes that are PL balls, p. 1855 | `theorem_11_4_ii` | If every `(d-1)`-face lies in one or two `d`-faces, and one occurs, it is a PL ball. |
| 11.4 Theorem, the realizations of these complexes, p. 1855 | `theorem_11_4_realization` | Under the conditions of (i) or (ii) the standard realization of the complex is a PL sphere or a PL ball. |
| Links in triangulated spheres and manifolds, homology (after 11.4), p. 1855 | `section_11_link_sphere_homology`, `section_11_link_manifold_homology`, `section_11_link_PLSphere` | Links in triangulated spheres and closed manifolds have the homology of spheres; links in PL spheres are PL spheres. |
| Links of vertices, homotopy type (after 11.4), p. 1855 | `section_11_vertex_link_sphere`, `section_11_vertex_link_manifold` | The links of the vertices in a triangulation of the `d`-sphere or of a closed `d`-manifold are homotopy equivalent to the sphere of dimension `d - 1`. |
| 11.5 Paragraph, Cohen–Macaulay and homotopy-Cohen–Macaulay complexes, p. 1855 | `item_11_5_cohenMacaulay`, `item_11_5_homotopyCohenMacaulay` | The definitions of CM and homotopy-CM complexes. |
| 11.5 Paragraph, the implications between these properties, p. 1855 | `item_11_5_constructible_homotopyCM`, `item_11_5_shellable_homotopyCM`, `item_11_5_homotopyCM_int`, `item_11_5_int_field`, `item_11_5_field_rat` | Constructible (in particular shellable) ⇒ homotopy-CM ⇒ CM/`ℤ` ⇒ CM/`k` ⇒ CM/`ℚ`. |
| 11.5 Paragraph, the property over the integers and prime fields, p. 1855 | `item_11_5_int_iff` | CM/`ℤ` is equivalent to CM/`ℤ_p` for all primes `p`. |
| 11.5 Paragraph, strictness: the projective plane, p. 1855 | `item_11_5_strict` | The last two implications cannot be reversed: the projective plane with six vertices. |
| 11.5 Paragraph, strictness: dunce hat and acyclic complex, p. 1855 | `item_11_5_homotopyCM_not_constructible`, `item_11_5_int_not_homotopyCM` | The dunce hat is homotopy-CM and not constructible; the `ℤ`-acyclic complex with 10 vertices is CM/`ℤ` and not homotopy-CM. |
| 11.5 Paragraph, the face ring and Reisner's theorem, p. 1855 | `item_11_5_faceRing`, `item_11_5_reisner` | The face ring, and Reisner's theorem: a finite complex is CM/`k` if and only if its face ring is Cohen–Macaulay. |
| 11.5 Paragraph, Stanley's upper bounds for spheres, p. 1856 | `item_11_5_upperBound` | Stanley's upper bounds for the face numbers of triangulated spheres. |
| 11.6 Paragraph, strongly connected complexes, p. 1856 | `StronglyConnected` | The definition of strongly connected complexes. |
| 11.7 Proposition, Cohen–Macaulay complexes are strongly connected, p. 1856 | `proposition_11_7` | CM complexes are pure and strongly connected. |
| Complexes with connected links (after 11.7), p. 1856 | `section_11_connectedLinks` | The same if all links of dimension at least one are connected. |
| 11.8 Theorem, Munkres' theorem on topological invariance, p. 1856 | `theorem_11_8`, `section_11_invariance` | Munkres' theorem: the CM property in terms of the reduced and local homology of the space; topological invariance. |
| Triangulations of manifolds (after 11.8), p. 1856 | `section_11_manifold`, `section_11_manifold_boundary` | Triangulations of manifolds, with or without boundary, whose homology vanishes below the dimension are CM. |
| Triangulations of spheres, balls and projective spaces (after 11.8), p. 1856 | `section_11_sphere`, `section_11_ball`, `section_11_projectiveSpace` | Triangulations of spheres and balls are CM/`ℤ`; those of projective `d`-space are CM/`k` if and only if `char k ≠ 2`. |
| 11.9 Paragraph, Cohen–Macaulay posets, p. 1856 | `item_11_9_link`, `item_11_9_cohenMacaulay`, `item_11_9_homotopyCohenMacaulay` | Links in order complexes; CM and homotopy-CM posets in terms of open intervals. |
| 11.10 Paragraph (i), simplicial polytopes, p. 1857 | `item_11_10_i` | The boundary complex of a simplicial polytope is shellable. |
| 11.10 Paragraph (i), Rudin's nonshellable ball, p. 1857 | `item_11_10_i_nonshellable_ball` | Rudin's triangulation of the 3-ball with 14 vertices and 41 tetrahedra is not shellable. |
| 11.10 Paragraph (i), Pachner's theorem on shellable balls, p. 1857 | `item_11_10_i_pachner`, `item_11_10_i_pachner_iff`, `item_11_10_i_pachner_realization` | Pachner's theorem: every simplicial PL sphere is the boundary of a shellable ball; the converse; the same for polyhedra. |
| 11.10 Paragraph (ii), constructible spheres and PL spheres, p. 1857 | `item_11_10_ii_constructible_PL`, `item_11_10_ii_PL_homotopyCM` | For triangulated spheres: constructible ⇒ PL ⇒ homotopy-CM. |
| 11.10 Paragraph (ii), triangulations of the 3-sphere, in part, p. 1857 | `item_11_10_ii_threeSphere_links`, `item_11_10_ii_threeSphere_homotopyCM` | Every triangulation of the 3-sphere is a combinatorial manifold in which the links of the nonempty faces are PL spheres, and it is homotopy-CM. |
| 11.10 Paragraph (ii), spheres of dimension at most two, p. 1857 | `item_11_10_ii_PL_of_le_two` | Every triangulation of the sphere of dimension `d ≤ 2` is a PL sphere. |
| 11.10 Paragraph (ii), complex polytopes of dimension at most two, p. 1857 | `item_11_10_ii_isComplexPolytope_iff`, `item_11_10_ii_isRegularComplexPolytope_iff`, `item_11_10_ii_dimension_two` | Regular complex polytopes: the definition; the order complex of the proper faces is homotopy-CM for polytopes of dimension at most two. |
| 11.10 Paragraph (ii), generalized cubes and cross polytopes, p. 1857 | `item_11_10_ii_generalizedCube_regular`, `item_11_10_ii_generalizedCube`, `item_11_10_ii_generalizedCrossPolytope_regular`, `item_11_10_ii_generalizedCrossPolytope` | The generalized cubes and the generalized cross polytopes are regular complex polytopes, and their face lattices are homotopy-CM. |
| 11.10 Paragraph (ii), real polytopes as complex polytopes, p. 1857 | `item_11_10_ii_realPolytope_regular`, `item_11_10_ii_realPolytope_faceLattice`, `item_11_10_ii_realPolytope` | The regular convex polytopes give regular complex polytopes with the same face lattices, which are homotopy-CM. |
| 11.10 Paragraph (ii), the great dodecahedron, p. 1857 | `item_11_10_ii_greatDodecahedron_regular`, `item_11_10_ii_greatDodecahedron`, `item_11_10_ii_greatDodecahedron_not_lattice` | The great dodecahedron is a regular complex polytope whose face poset is not CM and not a lattice. |
| 11.10 Paragraph (iii), independent sets of a matroid, p. 1857 | `item_11_10_iii_constructible`, `item_11_10_iii_vertexDecomposable` | The complex of the independent sets of a matroid is constructible and vertex-decomposable. |
| 11.10 Paragraph (iii), complements of the bases of a greedoid, p. 1857 | `item_11_10_iii_basisComplements`, `item_11_10_iii_dual` | The complex generated by the basis complements of a greedoid is vertex-decomposable; for a matroid it is the complex of the dual matroid. |
| 11.10 Paragraph (iv), semimodular lattices, p. 1857 | `item_11_10_iv_shellable`, `item_11_10_iv_cohenMacaulay` | Finite semimodular lattices are shellable and CM. |
| 11.10 Paragraph (iv), geometric lattices without an upper interval, p. 1857 | `item_11_10_iv_filter`, `item_11_10_iv_filter_proper` | For an element `x ≠ 0̂` of a finite geometric lattice `L`, the poset `L ∖ [x, 1̂]` is shellable. |
| 11.10 Paragraph (v), buildings, p. 1857 | `item_11_10_v_shellable`, `item_11_10_v_cohenMacaulay` | Buildings with finitely many chambers are shellable and CM. |
| 11.10 Paragraph (vi), Quillen's theorem on elementary abelian subgroups, p. 1857 | `item_11_10_vi` | Quillen's theorem on the poset of elementary abelian `p`-subgroups of a solvable group. |
| 11.10 Paragraph (vi), shellable subgroup lattices, p. 1857 | `item_11_10_vi_shellable`, `item_11_10_vi_shellable_proper`, `item_11_10_vi_dimension` | The lattice of all subgroups of a finite group `G` is shellable if and only if `G` is supersolvable. |
| 11.10 Paragraph (vi), Cohen–Macaulay subgroup lattices, p. 1857 | `item_11_10_vi_cohenMacaulay`, `item_11_10_vi_cohenMacaulay_proper`, `item_11_10_vi_homotopyCM` | The lattice of all subgroups of a finite group `G` is CM if and only if `G` is supersolvable. |
| 11.10 Paragraph (vi), Iwasawa's theorem on supersolvable groups, p. 1857 | `item_11_10_vi_iwasawa` | Iwasawa's theorem: a finite group is supersolvable if and only if all maximal chains of subgroups have the same length. |
| 11.11 Lemma, connectivity of an induced subcomplex, p. 1857 | `lemma_11_11`, `lemma_11_11_inclusion` | If the links of all nonempty faces without vertices in `A` are `k`-connected, then `Δ_A` is `k`-connected if and only if `Δ` is; the inclusion is a `(k+1)`-connected map. |
| 11.12 Lemma, connectivity of a subset of a poset, p. 1858 | `lemma_11_12`, `lemma_11_12_inclusion` | If `P_{> x}` is `k`-connected for all `x ∈ P ∖ A`, then `A` is `k`-connected if and only if `P` is; the inclusion is a `(k+1)`-connected map. |
| Homology versions of 11.11 and 11.12 (after 11.12), p. 1858 | `lemma_11_11_homology`, `lemma_11_12_homology` | The homology versions of 11.11 and 11.12. |
| Contractible links and upper sets in 11.11 and 11.12 (after 11.12), p. 1858 | `lemma_11_11_contractible`, `lemma_11_12_contractible` | The versions with contractible links and upper sets, with homotopy equivalences. |
| 11.11 Lemma, a case with an elementary condition, p. 1857 | `lemma_11_11_case`, `lemma_11_11_case_homology` | If no face has two vertices outside of `A` and their links and `Δ` are `k`-connected (`k`-acyclic), then so is `Δ_A`. |
| 11.13 Theorem, shellable complexes, p. 1858 | `theorem_11_13_shellable` | If every facet has `m` vertices in `A`, then `Δ_A` is shellable. |
| 11.13 Theorem, Cohen–Macaulay and homotopy-Cohen–Macaulay complexes, p. 1858 | `theorem_11_13_cohenMacaulay`, `theorem_11_13_homotopyCohenMacaulay` | If every facet has `m` vertices in `A`, then `Δ_A` is CM, or homotopy-CM, if `Δ` is; for all `m`. |
| 11.13 Theorem, the case `m = d`, p. 1858 | `theorem_11_13_cohenMacaulay_case`, `theorem_11_13_homotopyCohenMacaulay_case` | The same for CM and homotopy-CM complexes and `m = d`. |
| Completely balanced complexes and type selection (before 11.14), p. 1858 | `CompletelyBalanced`, `section_11_poset_balanced`, `section_11_typeSelected`, `section_11_typeSelected_homotopy` | Completely balanced complexes; order complexes of pure posets; type-selected subcomplexes of CM complexes are CM. |
| Type selection in homotopy-Cohen–Macaulay complexes (after 11.13), p. 1858 | `section_11_typeSelected_homotopyCohenMacaulay` | Type-selected subcomplexes of homotopy-CM complexes are homotopy-CM, for infinite complexes. |
| 11.14 Theorem, completely balanced complexes, homology version, p. 1858 | `completelyBalanced_iff`, `theorem_11_14` | A completely balanced complex `Δ` is CM if and only if `Δ_(J)` is `(card J - 2)`-acyclic for all `J`. |
| 11.14 Theorem, homotopy version, p. 1858 | `theorem_11_14_homotopy`, `theorem_11_14_homotopy_of_le_two` | A completely balanced complex `Δ` is homotopy-CM if and only if `Δ_(J)` is `(card J - 2)`-connected for all nonempty `J` and the links of dimension at least two of nonempty faces are simply connected; for `dim Δ ≤ 2` there is no condition on the links. |
| 11.14 Theorem, an example for the condition on the links, p. 1858 | `theorem_11_14_homotopy_example` | The condition on the links cannot be omitted for `dim Δ = 3`. |
| 11.14 Theorem, one direction, p. 1858 | `theorem_11_14_acyclic`, `theorem_11_14_connected` | For a completely balanced CM complex `Δ_(J)` is `(card J - 2)`-acyclic; homotopy version. |

**Not formalized:**

- **11.8**: triangulations of `ℝ^d` and other infinite complexes; the example that homotopy-CM is not a
  topological invariant.
- **11.10 (ii)**: every triangulation of the 3-sphere is a PL sphere. It remains to show that a combinatorial
  manifold homeomorphic to the 3-sphere is a PL sphere, which is a theorem of Moise.
- **11.10 (ii)**: the triangulations of Edwards, Mandel and Lickorish.
- **11.10 (ii)**: the face lattices of all regular complex polytopes that are not star polytopes, a theorem of
  Orlik. It remains to treat the Hessian polyhedron, the two polyhedra related to it and the Witting polytope,
  and to prove the classification, or to give a proof without it.

### Section 12: cell complexes

Polyhedral complexes, PL balls and spheres, regular cell complexes and their face posets.

| Item | Lean | Statement |
| --- | --- | --- |
| 12.1 Paragraph, convex hulls and bounded solution sets, p. 1859 | `item_12_1`, `item_12_1_halfspaces` | A set is the convex hull of a finite set if and only if it is the bounded solution set of finitely many linear equations and inequalities. |
| 12.2 Paragraph, subdivisions of simplicial complexes, p. 1859 | `item_12_2_subdivision_simplicial` | Order complexes subdivide geometric simplicial complexes, with new vertices in the relative interiors of the simplices. |
| 12.2 Paragraph, triangulations of polytopes, p. 1859 | `item_12_2_triangulation_polytope` | Every polytope has a triangulation without new vertices. |
| 12.2 Paragraph, subdivisions of polyhedral complexes, p. 1859 | `item_12_2_subdivision_iff`, `item_12_2_subdivision` | A polyhedral complex is subdivided by the order complex of its cells, with new vertices in the relative interiors of the cells. |
| 12.2 Paragraph, triangulations without new vertices, p. 1859 | `item_12_2_triangulation` | Every polyhedral complex has a simplicial subdivision without new vertices. |
| 12.2 Paragraph, boundary complexes of polytopes, p. 1860 | `item_12_2_boundary`, `item_12_2_boundary_simplicial` | The boundary complex of a polytope is a PL sphere. |
| 12.2 Paragraph (1), Newman's theorem on complements, p. 1860 | `item_12_2_complement` | Newman's theorem: the closed complement of a PL ball in a PL sphere is a PL ball. |
| 12.2 Paragraph (2), unions of PL balls, p. 1860 | `item_12_2_union` | The union of two PL `d`-balls that meet in a PL `(d-1)`-ball in both boundaries is a PL `d`-ball. |
| 12.2 Paragraph (3), links in PL spheres, p. 1860 | `item_12_2_link` | Links in PL spheres are PL spheres. |
| 12.4 Paragraph (i), closed cells and their boundaries, p. 1861 | `item_12_4_i`, `item_12_4_i_closed`, `item_12_4_i_homeomorph` | In a regular cell complex the boundary of a cell is a union of cells, and closed cells are balls bounded by spheres. |
| 12.4 Paragraph (ii), the order complex of the face poset, p. 1861 | `item_12_4_ii` | A regular cell complex is homeomorphic to the order complex of its face poset. |
| 12.4 Paragraph, regular cell complexes in Euclidean space, p. 1861 | `item_12_4_euclidean` | A regular cell complex of dimension `d` is homeomorphic to a simplicial complex in `ℝ^{2d+1}` in which every closed cell is a triangulated ball, a cone over a sphere. |
| 12.4 Paragraph, ball complexes, p. 1861 | `item_12_4_interior`, `item_12_4_ball_complexes` | Ball complexes: a finite family of balls in a Hausdorff space is the family of the closed cells of a regular cell complex if and only if the interiors partition the space and the boundary of each ball is a union of members of the family. |
| 12.5 Paragraph, posets that are face posets, p. 1862 | `item_12_5` | A finite poset is the face poset of a regular cell complex if and only if all `Δ(P_{< x})` are spheres. |
| 12.6 Theorem (i), thin posets and wedges of spheres, p. 1862 | `theorem_12_6_i` | A thin poset with a constructible order complex is the face poset of a regular cell complex that is a wedge of spheres. |
| 12.6 Theorem (ii), thin posets and spheres, p. 1862 | `theorem_12_6_ii` | If the poset is thin with a new minimum and a new maximum, the regular cell complex is a sphere. |

**Not formalized:**

- **12.2**: the failure of (1)–(3) without "PL".

### Section 13: fixed-point and antipodality theorems

The theorems of Brouwer, Lefschetz and Borsuk with the results that the section derives from them or compares
with them.

| Item | Lean | Statement |
| --- | --- | --- |
| 13.1 Theorem, Brouwer's theorem in four forms, p. 1862 | `theorem_13_1_i`, `theorem_13_1_ii`, `theorem_13_1_iii`, `theorem_13_1_iv` | Brouwer's theorem in four forms: fixed points, retractions, connectivity and contractibility. |
| Sperner's lemma, p. 1862 | `section_13_sperner` | A triangulation of `Sᵈ⁻¹` with `d` colors does not have exactly one face with all colors. |
| Lovász's matroid form of Sperner's lemma, pp. 1862–1863 | `section_13_lovasz`, `section_13_lovasz_sphere`, `section_13_lovasz_point` | If the vertices of a triangulated `(d - 1)`-manifold are labeled by the elements of a matroid of rank `d` without loops, then not exactly one facet is labeled by a basis; `d ≥ 2`, and `d ≥ 1` for spheres. |
| The game of Hex and Brouwer's theorem, p. 1863 | `section_13_hex`, `section_13_hex_iff_brouwer` | The game of Hex for `d` players has no draw; this is equivalent to Brouwer's theorem for the ball of dimension `d`. |
| Lefschetz numbers and homotopy, p. 1863 | `section_13_lefschetz_number_homotopic`, `section_13_lefschetz_number_nullhomotopic`, `section_13_lefschetz_number_acyclic` | Homotopy invariance; `Λ(f) = 0` for null-homotopic maps and for `ℚ`-acyclic spaces. |
| (13.2), the Hopf trace formula, p. 1863 | `formula_13_2`, `formula_13_2_sign`, `section_13_euler_poincare`, `section_13_no_fixed_face` | The Hopf trace formula with the numbers of fixed faces; the case of the identity; `Λ(f) = -1` without fixed faces. |
| 13.3 Theorem, Lefschetz's fixed point theorem, p. 1863 | `theorem_13_3` | Lefschetz's theorem: if `Λ(f) ≠ -1`, then `f` has a fixed point. |
| 13.4 Corollary, fixed points in compact triangulable spaces, p. 1863 | `corollary_13_4_a`, `corollary_13_4_b` | Null-homotopic self-maps of compact triangulable spaces and all self-maps of `ℚ`-acyclic ones have fixed points. |
| (13.5), the fixed subcomplex of a simplicial map, p. 1864 | `formula_13_5`, `section_13_fixed_subcomplex`, `section_13_lefschetz_number_poset` | `Λ(f)` is the reduced Euler characteristic of the fixed subcomplex; `Λ(f) = μ(P^f)` for posets. |
| 13.6 Theorem, Borsuk's theorem in five forms, p. 1864 | `theorem_13_6_i`, `theorem_13_6_ii`, `theorem_13_6_iii`, `theorem_13_6_iv`, `theorem_13_6_v` | Borsuk's theorem in five forms. |
| Tucker's lemma, p. 1864 | `section_13_tucker` | Tucker's lemma. |
| Walker's form of Theorem 13.6 (v), p. 1864 | `section_13_walker` | In 13.6 (v) it suffices that the space is `d`-acyclic over `ℤ₂`. |
| Yang's theorem on orthogonal diameters, pp. 1864–1865 | `section_13_yang` | For every map `S^{dn} → ℝ^d` there are `n` mutually orthogonal diameters whose `2n` endpoints are mapped to the same point. |
| The theorem of Kakutani, Yamabe and Yujobô, p. 1865 | `section_13_kakutani_yamabe_yujobo` | For every map `S^n → ℝ` there are `n + 1` mutually orthogonal radii whose endpoints are mapped to the same point. |
| Circumscribed cubes, p. 1865 | `section_13_circumscribed_cube`, `section_13_circumscribed_cube_coordinates` | A compact convex body in `ℝ^{n+1}` lies in an `(n + 1)`-cube such that every maximal face of the cube touches the body; the facets in coordinates. |
| 13.7 Corollary, the ham sandwich theorem, p. 1865 | `corollary_13_7` | The ham sandwich theorem. |
| The theorem of Živaljević and Vrećica on center transversals, p. 1865 | `section_13_center_transversal`, `section_13_center_transversal_sets`, `section_13_center_transversal_one` | For `k` probability measures on `ℝᵈ`, `1 ≤ k ≤ d`, there is a `(k - 1)`-dimensional affine subspace such that every closed halfspace that contains it has measure at least `1/(d - k + 2)`; the case of `k` sets of finite measure; the case `k = 1`. |
| The ham sandwich theorem for measures, p. 1865 | `section_13_ham_sandwich_measures` | The case `k = d`: a hyperplane such that both closed halfspaces have measure at least `1/2` for each of `d` probability measures. |
| Rado's theorem on center points, p. 1865 | `section_13_rado` | A point for which every halfspace that contains it has at least the fraction `1/(d + 1)` of a set. |
| The space of `p` balls with a common boundary, p. 1865 | `section_13_ball_space` | `p` balls of dimension `n(p - 1)` with a common boundary; coordinates `(y, r, q)`; the space is `(n(p - 1) - 1)`-connected. |
| The map `ν` of the space of `p` balls, p. 1865 | `section_13_boundary_map`, `section_13_extended_map`, `section_13_two_balls` | For a prime `p` the boundary sphere has a map `ν` without fixed points with `νᵖ = id`; its extension `(y, r, q) ↦ (ν(y), r, q + 1)`; for `p = 2` the space is `Sⁿ` with the antipodal map. |
| 13.8 Theorem, orbits of a map of prime order, p. 1865 | `theorem_13_8` | A map `X_{n,p} → ℝⁿ` is constant on some orbit of `ν`. |
| 13.8 Theorem, highly connected spaces, p. 1865 | `theorem_13_8_connected` | The case of `(n(p - 1) - 1)`-connected spaces: a map to `ℝⁿ` is constant on some orbit. |

## Differences from the book

The class of each difference is given in parentheses: reading (an implicit convention or hypothesis made
explicit), restricted, more general, encoding, addition, correction. A label that begins with a number stands
for all statements with this number.

### Section 2

**2.1–2.3 (encoding).** A graph property is a set of simple graphs on a fixed vertex set. Its complex has the
nonempty edge sets as faces; the graph without edges is no face.

**2.2 (more general).** The property need not be invariant under isomorphisms.

**Graphs with at most nine vertices, p. 1823 (addition).** The chapter says that the conjecture is open for
all `n ≥ 10` that are not powers of primes; the statement for `n ≤ 9` combines Theorem 2.1 and the case of six
vertices. This concerns `section_2_at_most_nine_vertices`.

**Properties of bipartite graphs, p. 1823 (reading).** The chapter does not define properties of bipartite
graphs. The two classes are given, all edges join the two classes, isomorphisms preserve each class, and the
questions are about the pairs with one vertex in each class. A property that is also invariant under
isomorphisms that exchange the classes is a special case. This concerns `section_2_bipartite_property`.

**Properties of bipartite graphs, p. 1823 (encoding).** The graphs are the subgraphs of the complete bipartite
graph on `A ⊕ B`. This concerns `section_2_bipartite_property`.

### Section 3

**Finite lattices, p. 1824 (reading).** The lattice is nonempty. This concerns `section_3_finite_lattice`.

**Acyclic posets, p. 1824 (encoding).** Acyclic means that the reduced simplicial homology of the order
complex with coefficients in `ℚ` vanishes. This concerns `section_3_acyclic`.

**Order-reversing maps, p. 1824 (reading).** `P_g` is the set of the elements `x` with `x = g(g(x)) ≤ g(x)`.
This concerns `section_3_mobius_order_reversing`.

### Section 4

**4.1, 4.3 (encoding).** A partition into `k + 1` classes is a map to a set with `k + 1` elements; classes may
be empty.

**4.2 (encoding).** The vertices form a type in the universe `Type`, and `ConnGE X k` is `k`-connectedness for
an integer `k`.

**The neighborhood complex of `KG_{n,k}`, p. 1825 (encoding).** The ground set is `{0, …, 2n+k-1}`. This
concerns `section_4_neighborhood_kneser`.

**Graph maps, pp. 1826–1827 (encoding).** The functor uses the complex of the closed sets of vertices with its
free involution, for finite graphs on which equality and adjacency are decidable. This concerns
`section_4_induced_maps`.

**The complex of `K_{k+1}`, p. 1827 (more general).** `k = 0` is admitted; then the complex and the sphere are
empty. This concerns `section_4_complete_graph`.

**Sarkaria's theorem, p. 1827 (reading).** The chapter states no numbers. The condition is
`(j - 1)|X| ≥ t n + (t - 1) k`, and the `t` sets need not be different: two points have only two subsets with
one element, but for `n = 1`, `k = 0`, `t = j = 3` the condition holds. This concerns `section_4_sarkaria`.

**Sarkaria's theorem, p. 1827 (restricted).** `j - 1 ≤ 2^{α₀} ∏ (pᵢ - 1)^{αᵢ}`; this includes all primes
`t ≥ j`. This concerns `section_4_sarkaria`.

**Uniform hypergraphs, p. 1827 (reading).** The chapter does not define its complex `𝒞(H)`; the box complex
takes its part, with the connectivity `(k+1)(t-1)-1` that belongs to it. This concerns
`section_4_hypergraphs`.

**Uniform hypergraphs, p. 1827 (more general).** `t` may be a power of a prime. This concerns
`section_4_hypergraphs`.

### Section 5

**5.1 (reading).** For `n = 1` the condition on the hyperplanes does not imply that the simplex has dimension
`d - 1`: any `d` points satisfy it. The dimension is stated for `n ≥ 2`.

**Radon's theorem, p. 1829 (encoding).** The points are given as a family; equal points are allowed. This
concerns `section_5_radon`.

**The topological Tverberg theorem, p. 1829 (addition).** The theorem for prime powers. For other `p` there
are counterexamples (F. Frick, 2015, with the work of I. Mabillard and U. Wagner), so that the assumption that
`p` is a prime power is essential. This concerns `section_5_topological_tverberg`.

**5.3 (more general).** The sets have at least `4n - 1` points.

**The Bárány–Larman conjecture, p. 1829 (addition).** The case that `n + 1` is prime, and the case `d = 1`.
The chapter mentions `n = 2` and `d = 2`. This concerns `section_5_barany_larman_two`.

**The Bárány–Larman conjecture for `d = 2`, p. 1829 (addition).** The chapter refers to the paper of Bárány
and Larman; the proof here is elementary: an extremal choice and an exchange of points between two or three
triangles. This concerns `section_5_barany_larman_plane`.

### Section 6

**Section 6 (encoding).** A greedoid is given by the predicate "feasible" on the finite subsets of a type; the
ground set is the whole type and is finite where bases or the rank occur. Branching greedoids are those of
graphs without loops and multiple edges; their ground set consists of all unordered pairs of vertices.

**6.1 (encoding).** The partition is a family `U 1, …, U k` of pairwise disjoint sets that cover the vertices.
`k`-connected graphs have more than `k` vertices; the library theorem needs only that no two vertices can be
separated by fewer than `k` others.

**6.1, proof (addition).** The chapter outlines the case `k = 3`; the proof here is for all `k`. It uses the
higher basis complexes, the theorem of Knaster, Kuratowski and Mazurkiewicz instead of the theorem of Brouwer,
and Hall's theorem to find a spanning tree over an integral point, instead of a subdivision of the cells.

**6.2 (correction).** The rank of the greedoid is assumed to be at least `k`. Without this condition the poset
is `(min(k, r) - 2)`-connected; the uniform matroid of rank one on two elements shows that the condition is
needed.

**6.2 (more general).** `k = 1` is allowed.

**Triangles and squares of basis graphs, p. 1831 (reading).** It is part of the condition on a triangle of the
second kind and on a square that consecutive bases are adjacent in the basis graph. This concerns 6.4 and 6.5,
`section_6_triangles_squares`.

**6.3–6.5 (reading).** The description of the shortest circuits is stated for matroids. For interval greedoids
there can be triangles of neither kind; the 2-cells are attached along the triangles and squares of 6.3–6.5
only.

**The basis complex, p. 1831 (encoding).** The basis complex is the realization of the order complex of the
poset of its closed cells; `section_6_basisComplex_regular` gives the regular CW structure.

**6.7 (encoding).** Paths are walks, which may repeat bases.

**6.7 (addition).** The circuits around the triangles and squares of 6.3–6.5 are enough as elementary
homotopies.

**Basis complexes in terms of paths, p. 1832 (more general).** The equivalence holds for every greedoid. This
concerns `section_6_reformulation`.

**Higher basis complexes, p. 1833 (reading).** The chapter does not define the higher-dimensional basis
complex. Here the cells are the sets of bases that are the bases of a matroid, all contain a set `A` with at
least `r-(k-1)` elements, and the independent sets that contain `A` are feasible; the complex is the order
complex of the poset of the cells, ordered by inclusion. There is no bound on the dimension of the cells. For
`k = 3` the basis complex of 6.3–6.5 is the part of dimension at most two; 6.6 has its own proof. No claim is
made that this is the definition of Björner, Korte and Lovász (1985). This concerns
`section_6_higherBasisComplex`.

**Higher basis complexes, p. 1833 (more general).** `k ≥ 1` is allowed, and no condition on the rank is
needed. This concerns `section_6_higherBasisComplex`.

**6.9 (reading).** The opposite vertices of a square are different.

**Minors, pp. 1833–1834 (encoding).** `HasFanoDualMinor L` says that above some flat of `L` there are seven
points whose rank function is that of the dual of the Fano matroid. For the lattice of flats of a finite
matroid this implies a minor in the usual sense, and `theorem_6_10_matroid` is stated with such minors. This
concerns `section_6_no_fano_dual_minor`.

**Necessity of the corank 4 kind, p. 1833 (reading).** The sentence that these squares are necessary in
general is stated as an example: for the dual of the Fano matroid two paths are not homotopic with respect to
6.8 and 6.9. This concerns `section_6_corank_four_needed`.

**Squares of the corank 4 kind, p. 1834 (addition).** The chapter does not describe them. The definition
follows M. Baker, T. Jin and O. Lorscheid, *A modern perspective on Tutte's homotopy theorem*,
arXiv:2601.02582, Section 2.4: the flats above `P` contain a copy of the lattice of flats of the cycle matroid
of `K_{2,3}`. This concerns `section_6_squares_corank_four`.

**The Tutte complex, p. 1833 (encoding).** The complex is the realization of the order complex of the poset of
its closed cells; `section_6_tutteComplex_regular` gives the regular CW structure. Paths are walks, which may
repeat copoints.

**6.10 (correction).** It is assumed that the points different from `a` have no separation. Without this
condition the Tutte graph can be disconnected, as for three points of rank two (`theorem_6_10_example`).

**6.10, proof (addition).** The chapter cites Tutte (1958) for the proof. The proof here uses parts of
Appendix B of the paper of Baker, Jin and Lorscheid. Its authors also have a Lean formalization, which is not
used here.

**The homotopy theorem in terms of paths, p. 1834 (more general).** Two paths with the same ends differ by
elementary homotopies for every `L`; the condition is used only for the existence of paths. This concerns
`section_6_tutteGraph_connected`.

**A special case of the homotopy theorem, p. 1834 (addition).** The cells of 6.8 and 6.9 are enough in this
case. The proof does not use the poset of the top three levels or the fiber theorem. This concerns
`section_6_special_case`.

### Section 7

**Section 7 (more general).** Oriented matroids are not assumed to be simple, except in 7.1 (ii), (iii).

**Redundant axioms, p. 1836 (reading).** The chapter does not list the additional assumptions of Folkman and
Lawrence. The statement is for the condition that nonempty intersections of closed sides are spheres or balls.
This concerns `section_7_mandel`.

**7.1 (reading).** The rank and the dimension satisfy `d ≥ 1`; there is no sphere `S^{-1}` in the sense of the
definition.

**7.1 (encoding).** An arrangement is a family of distinct pseudospheres `S_i` with a finite index set `I`,
together with the choice of the sides `S_i^+`, `S_i^-`. The ground set of the oriented matroid is
`I × {1, -1}` instead of the set of the closed sides; `theorem_7_1_i` contains that the closed sides are
different from each other.

**Representation of oriented matroids, p. 1836 (reading).** `𝒪 = 𝒪(𝒜)` means an isomorphism of `(E, *, 𝒞)`.
The assumption that no circuit has fewer than three elements is stated as a hypothesis. This concerns 7.1
(ii), `theorem_7_1_ii`.

**Oriented matroids that need not be simple, p. 1836 (addition).** The subsets `H x` of the standard sphere
are closed, and their intersections are spheres and balls of the right dimensions. That a subsphere lies in
the larger sphere as an equator is not part of this statement. Two subspheres may be equal, and a sphere of
the arrangement may be the whole sphere. This concerns 7.1 (ii), `theorem_7_1_ii_case`.

**Equivalence of arrangements, p. 1836 (reading).** The natural equivalence relations are homeomorphisms of
the sphere that carry pseudospheres to pseudospheres, and isomorphisms of `(E, *, 𝒞)`. The correspondence is
stated as an equivalence of the two relations together with the existence of an arrangement. This concerns 7.1
(iii), `theorem_7_1_iii`.

**Equivalence of arrangements, p. 1836 (more general).** The equivalence of the two relations holds also for
arrangements that are not essential. This concerns 7.1 (iii), `theorem_7_1_iii`.

**7.2 (reading).** As on p. 1835, matroids are simple; this is the hypothesis that every circuit has at least
three elements. With parallel elements the points have to be counted, and coloured, as parallel classes; the
library has this form.

**Lines with exactly two points, p. 1837 (addition).** There are at least three lines with exactly two points
(`theorem_7_2_i_three`). This concerns 7.2 (i).

**7.2 (encoding).** A matroid is orientable if it is the underlying matroid of an oriented matroid given by
covectors; `section_7_orientable` gives the equivalence with the definition by `(E, *, 𝒞)`.

**The Sylvester–Gallai theorem and monochromatic lines, p. 1837 (more general).** The library has both for
affine spaces over an ordered field. This concerns `section_7_sylvester_gallai` and
`section_7_monochromatic_line`.

**The theorem of Csima and Sawyer, p. 1837 (correction).** The statement has the condition that the number of
points is not 7. It is needed: the configuration of Kelly and Moser has 7 points and only three lines with
exactly two points (`section_7_seven_points`). This concerns `section_7_csima_sawyer` and
`section_7_csima_sawyer_plane`.

**The theorem of Csima and Sawyer, p. 1837 (reading).** As on p. 1835, matroids are simple. This concerns
`section_7_csima_sawyer`.

**The theorem of Csima and Sawyer in the plane, p. 1837 (more general).** The library has the statement for
finite sets of points in a plane over an ordered field, and for arrangements of pseudolines. This concerns
`section_7_csima_sawyer_plane`.

**The theorem of Kelly and Moser, p. 1837 (addition).** The bound `3 n / 7` holds for all `n`, and includes
the case of 7 points. This concerns `section_7_kelly_moser`.

**7.3 (reading).** The graph is finite and has at least one vertex. It need not be connected.

**7.3 (encoding).** An embedding is a drawing in the plane whose edges are arbitrary continuous arcs.

**Edges with two colors around a vertex, p. 1838 (encoding).** The cyclic order at a vertex `v` is that of the
points at which the edges leave the disc of radius `r` about `v` for the last time. The statement holds for
all sufficiently small `r > 0`; "consecutive" means that a connected subset of the circle contains the points
of the edges of one colour and no other of these points. For straight edges the order is that of the
directions (`TopComb.GraphDrawing.isExitPoint_iff_of_straight`). This concerns 7.3 (ii), `lemma_7_3_ii`.

**7.5′ (correction).** The circuit `C` satisfies `C̄ ⊆ {x̄₁, …, x̄_{r-1}, ȳ, z̄}`; the text has `x̄_r` as the
last of the `x̄_i`.

### Section 8

**Section 8 (more general).** The polytopes have arbitrary real vertices.

**The poset `M(n)` and the conjecture of Erdős and Moser, p. 1840 (reading).** The chapter refers to Chapter
32 of the Handbook for the definition and the statement. `M(n)` is the set of the subsets of `{1, …, n}` with
the comparison of the decreasing sequences, and the conjecture is stated for sets of `2l + 1` real numbers.
This concerns `section_8_order` and `section_8_erdos_moser`.

**The poset `M(n)`, proof, p. 1840 (addition).** The proof uses a representation of `sl₂` (R. A. Proctor,
1982) in place of the hard Lefschetz theorem. This concerns `section_8_linear_mappings` and `section_8_poset`.

**The conjecture of Erdős and Moser, p. 1840 (addition).** The forms for sets of any size and for sets of
positive numbers. This concerns `section_8_erdos_moser_any_size`.

**O-sequences, p. 1841 (encoding).** The numbers count the monomials of each degree in an order ideal of
monomials (`IsMSequence`). This concerns `section_8_necessity` and `section_8_characterization`.

**Toric varieties and the hyperplane section, p. 1841 (restricted).** Quasitoric manifolds of simplicial
spheres take the place of toric varieties in (i) and (ii); generic linear forms in quotients of the face ring
take the place of the hyperplane section in (iii). This concerns `section_8_quasitoric_case` and
`section_8_generic_lefschetz_case`.

**Symmetric polytopes, p. 1841 (reading).** The chapter does not state the bounds; they are those of R. P.
Stanley (1987). This concerns `section_8_symmetric_lower_bounds_case`.

**Symmetric polytopes, p. 1841 (restricted).** It is assumed that no vertex is joined to two opposite
vertices. This excludes, for example, the cross-polytopes. The proof uses the face ring of the quotient of the
boundary complex in characteristic two. This concerns `section_8_symmetric_lower_bounds_case`.

**Symmetric polytopes, p. 1841 (addition).** The statement for triangulated spheres with an involution. This
concerns `section_8_symmetric_lower_bounds_case`.

### Section 9

**Section 9 (encoding).** A complex is an `AbstractSimplicialComplex`, whose vertices are all elements of its
vertex set, or a `PreAbstractSimplicialComplex`, where this is not assumed. The empty set is not listed as a
face; the complex `{∅}` of the chapter is the complex without faces. A complex of dimension at most `d` is one
whose faces have at most `d + 1` elements.

**Section 9 (restricted).** In the statements on homology the vertex sets are in the universe `Type`, and the
coefficients are a commutative ring instead of an Abelian group.

**9.1 (reading).** The realization, its space and its uniqueness are stated for finite complexes, as in the
chapter; the space of an arbitrary complex is the realization of the library with the weak topology.

**9.4 (reading).** The statement on the ball needs `d ≥ 1`: the ball `B^0` modulo the empty sphere is a point,
and `S^0` has two points. The wedge is that of a nonempty family.

**9.4, 9.5 (reading).** The join of a space with the empty space is empty, if it is read as a quotient of
`T₁ × T₂ × [0, 1]`. So (9.5), (9.7), (9.8) and the statements on cones and suspensions of complexes are for
nonempty factors. The versions with the join of complexes, `formula_9_7_complexes` and
`formula_9_8_complexes`, hold without this condition.

**(9.5)–(9.8) (more general).** Instead of locally finite complexes the space of one of the two factors is
locally compact; `section_9_locally_finite` shows that locally finite complexes have this property. The
statements for cones, suspensions and joins of complexes need no such condition.

**9.5 (reading).** The join of two complexes with disjoint vertex sets is a complex on the disjoint union
`V ⊕ W`. The construction by segments is stated for finite complexes, with the condition that no inner point
of a segment lies on another segment; `item_9_5_segments_exist` (addition) shows that there are always such
realizations.

**9.9 (encoding).** The deletion `dl(σ)` is the subcomplex of the faces with vertices in the complement of
`σ`.

**9.10 (reading).** A `k`-connected space with `k ≥ -1` is nonempty. The condition on extensions for
`0 ≤ i ≤ k` alone is also satisfied by the empty space. Simply connected spaces are arcwise connected.

**9.10 (encoding).** The homotopy groups are those of Mathlib, defined with maps of cubes;
`item_9_10_homotopy_group` is the comparison with maps of spheres.

**Contractible complexes of finite dimension, p. 1846 (restricted).** The vertex sets are in the universe
`Type`. This concerns 9.10, `item_9_10_contractible_dim`.

**9.11 (encoding).** The reduced group `H̃_i(Δ; R)` is `ReducedHomology R Δ (i + 1)`, for `i ≥ -1`; the index
is the number of vertices of the faces in the chains. The groups in lower degrees are not represented.

**(9.12) (more general).** The complexes may be infinite.

**9.13 (addition).** `item_9_13_dependence` gives an example for the dependence on the field, the projective
plane with six vertices, and `item_9_13_bjorner_kalai` states the relations of Björner and Kalai (1988) to
which the chapter refers.

**9.18, 9.19 (reading).** The wedge of the empty family of spheres is a point.

**9.19 (more general).** The dimension is at most `d`.

**Spaces that cannot be triangulated, p. 1848 (addition).** The example is a finite topological space. This
concerns `section_9_remark`.

**9.20 (more general).** The complexes may be infinite or empty, and `k₁`, `k₂` are arbitrary integers.

### Section 10

**Section 10 (encoding).** `IsConnBelow m` is `(m-1)`-connectedness, `IsNConnected n` is `n`-connectedness,
and `ConnGE X k` is `k`-connectedness for an integer `k`; `(-1)`-connected means nonempty, and there is no
condition for `k ≤ -2`.

**10.1–10.15 (more general).** Complexes, posets, lattices and families may be infinite and need not be
locally finite, except where a finiteness assumption is named below.

**10.2 (encoding).** The quotient `‖Δ‖/‖Δ₀‖` is given by a quotient map that identifies two different points
if and only if both lie in `‖Δ₀‖`.

**The gluing lemma for `Δ₁` and `Δ₂`, p. 1848 (encoding).** The vertices form a type in the universe `Type`.
This concerns 10.3 (iii), `lemma_10_3_iii`.

**10.4 (more general).** The number of subcomplexes may be infinite.

**10.6, 10.7 (encoding).** The members of the family are nonempty; empty members are no vertices of the nerve.

**The nerve theorem for cell complexes, p. 1850 (more general).** For cell complexes, all CW complexes are
allowed, regular or not; the space and the index set are in the same universe. This concerns 10.6 (i),
`theorem_10_6_i`.

**Homotopy groups in the fiber and nerve theorems, p. 1850 (reading).** `k ≥ 0`; the isomorphisms are induced
by one map, at all base points, and for `j = 0` they are bijections of the sets of path components. This
concerns `section_10_fiber_homotopy_groups` and `section_10_nerve_homotopy_groups`.

**Homotopy groups in the nerve theorem, p. 1850 (more general).** Instead of `k`-connected intersections it is
enough that the `t`-fold intersections are `(k-t+1)`-connected. This concerns
`section_10_nerve_homotopy_groups`.

**10.7 (more general).** Open covers need not be locally finite.

**Closed covers of other spaces, p. 1850 (addition).** There are two further versions for spaces that need not
be triangulable: for finite closed covers whose intersections have the homotopy extension property, and for
finite families of closed convex sets. This concerns 10.7, `theorem_10_7_closed_cofibrations`.

**The cover of the circle by arcs, p. 1850 (encoding).** The arcs are numbered from `0`: the `n`-th arc has
the parameters `1/(n+2) ≤ t ≤ 1/(n+1)`. This concerns `section_10_circle_example`.

**The two combs, p. 1850 (reading).** The comb consists of the segment from `(0,-1)` to `(1,-1)` and of the
vertical segments of length `1` over `0` and over `1/n`, `n ≥ 1`. The common point of the two combs is the
upper end of the segment over `0`, and the second comb is the image of the first under `p ↦ -p`. This concerns
`section_10_comb_example`.

**Connectivity in the nerve theorem for open covers, p. 1850 (reading).** The chapter refers to Wu (1962) for
a `k`-connectivity version and does not state it. The statements here are the counterparts of 10.6 (ii) and of
the remark on homotopy groups, for open covers; the families may be infinite and need not be locally finite.
This concerns `section_10_open_covers_connectivity` and `section_10_open_covers_homotopy_groups`.

**10.8 (reading).** Condition (2) of the definition of a crosscut concerns nonempty finite chains, condition
(3) nonempty finite subsets.

**10.8, 10.14 (more general).** Instead of finite length it is assumed that every element different from `0`
lies above an atom. For the statement that the atoms form a crosscut of `L`, the lattice has at least two
elements.

**Maps with comparable values, p. 1852 (correction).** In Theorem 10.11 "comparable" may replace "≤" for
order-preserving maps `f` and `g`. For simplicial maps `Δ → P` this does not hold:
`section_10_comparable_simplicial_maps` has two maps of a cycle with four vertices with comparable values that
are not homotopic. This concerns `section_10_comparable_maps`.

**10.15 (reading).** The element `z` is different from `0` and `1`.

**Joins of atoms, p. 1853 (reading).** "Atoms exist" is read as: every element different from `0` lies above
an atom. This holds for lattices of finite length. The existence of one atom is not sufficient:
`section_10_complementing_chain_one_atom` has a lattice with an atom `a` whose proper part is not
contractible, such that no complement of `a` is a join of atoms.

**Joins of atoms, p. 1853 (addition).** Finitely many atoms suffice for each `y_i`, also in infinite lattices.
This concerns `section_10_complementing_chain_atoms`.

**The formula of Björner (1994b), p. 1853 (reading).** The chapter does not define the summands and the
identifications, and the statement here was not compared with the article. Here the summand of `x ≤ y` is the
order complex of the interval `[x, y]` and of the elements of `L̄` that are smaller than `x` or greater than
`y` and no complements of `z`, with all points that belong to noncomplements identified to a base point. It is
homotopy equivalent to the suspension of the join of the order complexes of `(0, x)` and `(y, 1)` without the
complements of `z`. Points of different summands that are the same point of the order complex of `L̄` are
identified. For an antichain this is 10.15 (ii). This concerns `section_10_general_complementation`.

**The formula of Björner (1994b) for posets, p. 1853 (reading).** The chapter does not define complements in a
poset. The version for posets is stated for a set `U` of elements of a poset `P` such that `P \ U` is
contractible. This concerns `section_10_general_complementation`.

### Section 11

**11.1, 11.2 (encoding).** Faces are nonempty; the empty complex is `⊥`, of dimension `-1`. The empty set is
counted as a face in the statement on decision trees, in the intersections of 11.2 and in links.

**11.1, 11.5 (reading).** The comparisons of coefficients that start from fields are for finite complexes.

**Acyclicity and the coefficients, p. 1853 (addition).** The projective plane with six vertices shows how the
acyclicity depends on the field. This concerns 11.1, `item_11_1_nonevasive_not_cone`.

**Examples given by lists of facets, pp. 1853, 1854, 1855, 1857 (addition).** The complexes are given by lists
of facets. The list for Rudin's ball is that of Benedetti and Lutz, arXiv:1303.2070. This concerns 11.1, 11.5
and 11.10 (i), `item_11_1_nonevasive_not_cone`, `item_11_1_collapsible_not_nonevasive`,
`item_11_2_shellable_not_vertexDecomposable`, `item_11_5_homotopyCM_not_constructible` and
`item_11_10_i_nonshellable_ball`.

**Whitehead's theorem, p. 1853 (encoding).** In Whitehead's theorem the vertices of the two complexes are
elements of one infinite set, so that there are enough new vertices for the anticollapses. For complexes with
other vertex sets the collapses and anticollapses join copies of the complexes with vertices in `ℕ`. This
concerns 11.1, `item_11_1_whitehead`.

**Whitehead's theorem, p. 1853 (addition).** In the library simple connectivity is assumed for one of the two
complexes only, and every homotopy equivalence between them is homotopic to one given by collapses and
anticollapses. This concerns 11.1, `item_11_1_whitehead`.

**11.2 (reading).** In a `(k, d)`-collapse the complex is pure of dimension `d`. The empty complex counts as
shellable; it is excluded where the reduction to a simplex or constructibility is concerned.

**Links of shellable and constructible complexes, p. 1854 (more general).** The link of every finite set is
considered; it is empty if the set is not a face. This concerns 11.2, `item_11_2_link_shellable`.

**11.4 (reading).** For `d = 0` the empty face is the only `(d-1)`-face.

**Links in triangulated spheres and manifolds, p. 1855 (encoding).** The homology of the links is taken over
fields; the top homology is given by the cycles. This concerns `section_11_link_sphere_homology`.

**Triangulated manifolds, pp. 1855–1856 (restricted).** The complexes are finite, so triangulated manifolds
are compact. This concerns `section_11_link_sphere_homology`, `section_11_vertex_link_sphere` and
`section_11_manifold`.

**Links of vertices, p. 1855 (reading).** The homotopy type is that of the links of vertices; the sphere of
dimension `-1` is empty. This concerns `section_11_vertex_link_sphere`.

**11.5, 11.7, 11.8 (more general).** The coefficients are any commutative ring, nontrivial in 11.7.

**Strictness for Cohen–Macaulay complexes, p. 1855 (reading).** For the last implication, CM/`k` ⇒ CM/`ℚ`,
strictness means that it cannot be reversed for some field `k`; `item_11_5_strict` shows this for `k` of
characteristic `2`. For `k = ℚ` there is nothing to show. This concerns 11.5.

**Manifolds with boundary, p. 1856 (reading).** Manifolds with boundary have dimension at least one. This
concerns `section_11_manifold`.

**Triangulations of projective spaces, p. 1856 (reading).** The statement on projective `d`-space is for
`d ≥ 2`; the projective line is a circle. This concerns `section_11_sphere`.

**11.9 (encoding).** The open intervals of `P̂` are listed as `P`, `P_{<x}`, `P_{>x}` and `(x, y)`. The
homotopy version is for finite posets.

**Pachner's theorem, p. 1857 (encoding).** In Pachner's theorem the ball has the vertices of the sphere and
finitely many new ones, which are not in the boundary. The boundary is the given complex; it consists of the
nonempty subsets of the `d`-faces that lie in exactly one `(d+1)`-face. This concerns 11.10 (i),
`item_11_10_i_pachner`.

**Pachner's theorem, p. 1857 (addition).** The ball in Pachner's theorem is a PL ball, and the converse holds:
the boundary of a shellable PL ball is a PL sphere. The proof here uses the theorem that PL spheres are
related to the boundary of a simplex by bistellar moves. This concerns 11.10 (i), `item_11_10_i_pachner`.

**Triangulations of the 3-sphere, p. 1857 (restricted).** For triangulations of the 3-sphere the statement is
that the links of the nonempty faces are PL spheres, not that the complex itself is a PL sphere. This concerns
11.10 (ii), `item_11_10_ii_threeSphere_links`.

**Triangulations of the 3-sphere and of smaller spheres, p. 1857 (addition).** Triangulated 3-spheres are
homotopy-CM, and triangulated spheres of dimension at most two are PL spheres. This concerns 11.10 (ii),
`item_11_10_ii_threeSphere_links` and `item_11_10_ii_PL_of_le_two`.

**Regular complex polytopes, p. 1857 (reading).** The chapter does not define regular complex polytopes. They
are finite families of affine subspaces of a complex inner product space with the empty set and the whole
space, such that the open intervals of length at least three are connected and those of length at least two
contain two faces of each dimension in between. Regular means that the unitary affine maps that permute the
faces are transitive on the flags. This is the definition in Section 9 of A. R. Miller, *Reflection
arrangements and ribbon representations*, arXiv:1108.1429. This concerns 11.10 (ii),
`item_11_10_ii_isComplexPolytope_iff`.

**Regular complex polytopes, p. 1857 (correction).** With this definition the statement on regular complex
polytopes needs the assumption that the polytope is not a star polytope. The great dodecahedron is a regular
complex polytope, and its face poset is not CM over any nontrivial commutative ring. This concerns 11.10 (ii),
`item_11_10_ii_greatDodecahedron_regular` and `item_11_10_ii_isComplexPolytope_iff`.

**Regular complex polytopes, p. 1857 (restricted).** For regular complex polytopes the statement is proved for
dimension at most two, for the generalized cubes and cross polytopes, and for the real convex polytopes. This
concerns 11.10 (ii), `item_11_10_ii_isComplexPolytope_iff`, `item_11_10_ii_generalizedCube_regular` and
`item_11_10_ii_realPolytope_regular`.

**Regular complex polytopes, p. 1857 (addition).** In the cases that are proved the face lattices are
homotopy-CM. Regularity is not needed in dimension at most two and for the real convex polytopes. This
concerns 11.10 (ii), `item_11_10_ii_isComplexPolytope_iff`, `item_11_10_ii_generalizedCube_regular` and
`item_11_10_ii_realPolytope_regular`.

**The complexes of a matroid and of a greedoid, p. 1857 (encoding).** Elements that are in no basis are cone
points of the complex. This concerns 11.10 (iii), `item_11_10_iii_constructible` and
`item_11_10_iii_basisComplements`.

**Semimodular lattices, p. 1857 (encoding).** The statement is for the proper part of the lattice, whose rank
is `d + 2`. This concerns 11.10 (iv), `item_11_10_iv_shellable`.

**Semimodular lattices, p. 1857 (restricted).** The lattice is finite. This concerns 11.10 (iv),
`item_11_10_iv_shellable`.

**Geometric lattices without an upper interval, p. 1857 (restricted).** The geometric lattice `L` in the
statement on `L ∖ [x, 1̂]` is finite. This concerns 11.10 (iv), `item_11_10_iv_filter`.

**Geometric lattices without an upper interval, p. 1857 (encoding).** Geometric lattices are the atomistic
semimodular lattices. The rank of `L` is `d + 1`, and the poset `L ∖ [x, 1̂]`, which contains `0̂`, is
shellable of dimension `d`. This concerns 11.10 (iv), `item_11_10_iv_filter`.

**Geometric lattices without an upper interval, p. 1857 (addition).** The poset `L ∖ [x, 1̂]` without `0̂` is
also shellable. This concerns 11.10 (iv), `item_11_10_iv_filter`.

**Buildings, p. 1857 (restricted).** The building has finitely many chambers. This concerns 11.10 (v),
`item_11_10_v_shellable`.

**Quillen's theorem, p. 1857 (reading).** The case is that of a solvable group `G` with a normal subgroup `N`
of order prime to `p` such that `G/N` is elementary abelian and nontrivial. This concerns 11.10 (vi),
`item_11_10_vi`.

**Subgroup lattices, p. 1857 (addition).** The same equivalences hold for the poset of the subgroups different
from `1` and `G`. The dimension for the lattice of all subgroups is the number of the prime factors of the
order of `G`, counted with multiplicity. This concerns 11.10 (vi), `item_11_10_vi_shellable` and
`item_11_10_vi_cohenMacaulay`.

**Subgroup lattices, p. 1857 (more general).** For the direction from CM to supersolvable, the CM property
over one nontrivial commutative ring suffices. This concerns 11.10 (vi), `item_11_10_vi_cohenMacaulay`.

**Iwasawa's theorem, p. 1857 (addition).** Iwasawa's theorem, which is used for the converse direction, is
proved. This concerns 11.10 (vi), `item_11_10_vi_iwasawa`.

**11.11, 11.12 (encoding).** `IsConnBelow n X` says that `X` is `(n-1)`-connected, `IsAcyclicBelow R K n` that
`K` is `(n-2)`-acyclic over `R`; the values for which there is no condition are allowed.

**11.11, 11.12 (more general).** In the library only the faces, or the chains, outside of `A` need a bounded
number of elements. In the direction from `Δ_A` to `Δ`, or from `A` to `P`, one more degree is obtained.

**11.13 (more general).** `m` is arbitrary, and `Δ` may have infinitely many vertices.

**11.14 (correction).** The homotopy version does not hold as stated in dimension three. For homotopy-CM
complexes, the condition that the links of dimension at least two of nonempty faces are simply connected is
added; it is vacuous for `dim Δ ≤ 2`, and `theorem_11_14_homotopy_example` shows that it is needed.

**11.14 (reading).** `Δ` has at least one face; in the homotopy version `J` is nonempty.

**11.14 (restricted).** In the homotopy version the vertices are the elements of a type in the lowest
universe; there is no condition on their number.

### Section 12

**12.1 (more general).** Finite-dimensional real normed spaces in place of `ℝ^d`; the empty set is a polytope.

**12.2 (more general).** Polyhedral complexes may be infinite; the subdivision is finite if the complex is.

**12.2 (encoding).** A simplicial PL sphere is a complex that finitely many stellar subdivisions and their
inverses change, up to a renaming of the vertices, to the boundary of a simplex. In (1) and (2) PL balls and
spheres are subsets of a finite-dimensional normed space that are PL homeomorphic to a cube or to the boundary
of a cube.

**The complement of a PL ball, p. 1860 (addition).** The two balls have the same boundary and meet in it. This
concerns 12.2 (1), `item_12_2_complement`.

**Unions of PL balls, p. 1860 (restricted).** The statement is for `d ≥ 2`. This concerns 12.2 (2),
`item_12_2_union`.

**Links in PL spheres, p. 1860 (reading).** The link of a facet has no faces; it is the sphere of dimension
`-1`. This concerns 12.2 (3), `item_12_2_link`.

**12.4 (more general).** (i) and (ii) hold for infinite regular CW complexes.

**12.5 (reading).** The sphere may be empty; this is the case of the minimal elements.

**12.6 (encoding).** `P` with a new minimum, or with a new minimum and a new maximum, carries a grading; "pure
of rank `d`" is part of the notion of a constructible complex of dimension `d`.

### Section 13

**13.1 (more general).** `d = 0` is admitted; then the sphere is empty.

**Sperner's lemma, p. 1862 (addition).** The number of faces with all colors is even. This concerns
`section_13_sperner`.

**Lovász's theorem, pp. 1862–1863 (correction).** For manifolds `d ≥ 2`: a point is a manifold of dimension 0
with exactly one facet, and its label is a basis of a matroid of rank 1 without loops
(`section_13_lovasz_point`). For spheres the statement holds for all `d ≥ 1`.

**Lovász's theorem, pp. 1862–1863 (reading).** The manifolds are compact without boundary, and the matroids
have no loops. This concerns `section_13_lovasz`.

**Lovász's theorem, pp. 1862–1863 (restricted).** For manifolds the spaces and vertex sets are in the universe
`Type`. This concerns `section_13_lovasz`.

**Hex, p. 1863 (reading).** The chapter refers to the literature for the rules; the board is the one of Gale.
This concerns `section_13_hex`.

**Hex, p. 1863 (more general).** All `d ≥ 0` are admitted. This concerns `section_13_hex`.

**Lefschetz numbers, p. 1863 (encoding).** `Λ(f)` is defined with reduced singular homology. The statements
are for any space, not only for complexes. This concerns `section_13_lefschetz_number_homotopic`.

**Universes in Section 13, pp. 1863–1864 (restricted).** The spaces and vertex sets are in the universe
`Type`. Every finite complex is isomorphic to one with vertices in `Type`. 13.4 (a) is stated in all
universes. This concerns `section_13_lefschetz_number_homotopic`, `formula_13_2`, `theorem_13_3`,
`corollary_13_4_a`, `formula_13_5` and `section_13_walker`.

**(13.2), (13.5) (reading).** The complexes are finite and nonempty.

**13.3 (reading).** The complex is finite; a translation of the line has `Λ(f) = 0` and no fixed point.

**13.4 (b) (reading).** The space is nonempty.

**13.6 (v), 13.8 and Walker's form (more general).** The map `ν` may have fixed points.

**Tucker's lemma, p. 1864 (addition).** The chapter refers to the literature for the statement. This concerns
`section_13_tucker`.

**Yang's theorem, pp. 1864–1865 (reading).** `d ≥ 1`; for `d = 0` the sphere `S⁰` has only one diameter. This
concerns `section_13_yang`.

**Circumscribed cubes, p. 1865 (more general).** The body need not be convex; it is compact with nonempty
interior. In the form with coordinates it is compact and not empty. This concerns
`section_13_circumscribed_cube`.

**Circumscribed cubes, p. 1865 (encoding).** A cube is given by an orthonormal basis, the lower coordinates
and the side; its maximal faces are the maximal proper nonempty exposed faces. This concerns
`section_13_circumscribed_cube`.

**13.7 (reading).** `d ≥ 1`.

**The ham sandwich theorem and Rado's theorem, p. 1865 (more general).** The sets need not be measurable; the
volume is the outer Lebesgue measure. This concerns `corollary_13_7` and `section_13_rado`.

**The theorem of Živaljević and Vrećica, p. 1865 (encoding).** A closed halfspace is a set `{y | a ≤ ⟨u, y⟩}`
with `u ≠ 0`; the affine subspace is not empty, and its dimension is the dimension of its direction. This
concerns `section_13_center_transversal`.

**The theorem of Živaljević and Vrećica, p. 1865 (more general).** In the form for sets, the sets have finite
measure and need be neither bounded nor measurable; the volume is the outer Lebesgue measure. This concerns
`section_13_center_transversal`.

**Rado's theorem, p. 1865 (reading).** The set has finite measure, and the halfspaces are closed. An open
halfspace that contains `x` contains a closed one that contains `x`. This concerns `section_13_rado`.

**The space `X_{n,p}`, p. 1865 (reading).** `n ≥ 1`; for `p = 2` the map of `Sⁿ⁻¹` is the antipodal map. This
concerns `section_13_ball_space` and `section_13_boundary_map`.

**13.8 (more general).** The map of the boundary sphere may have fixed points.

## Remarks on later results

- **9.1** (p. 1843). The chapter mentions the question whether every triangulated torus has a rectilinear
  embedding in `ℝ³`. It has since been answered positively (D. Archdeacon, C. P. Bonnington, J. A.
  Ellis-Monaghan, *How to exhibit toroidal maps in space*, Discrete Comput. Geom., 2007).

## Checking

```
scripts/verify.sh
```

builds the package, checks the axioms of all statements and replays the package's modules through Lean's
kernel.

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI coding agents
under the direction of Florian Frick. Its correctness is checked by machine (build, axiom audit, kernel
replay); the correspondence of the Lean statements with the chapter is described above.
