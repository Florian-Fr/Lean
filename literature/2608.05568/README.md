# Sharp Bounds on the Independence Number of Simplicial Spheres

Jesús A. De Loera, Ethan X. Fang, Junwei Lu, Tingzhou Wei, Hailun Zheng, *Sharp Bounds on the
Independence Number of Simplicial Spheres*, preprint (2026).

Source: arXiv:2608.05568 — https://arxiv.org/abs/2608.05568

Formalized in this collection; the authors of the paper were not involved.

How many vertices of a triangulated sphere can be chosen so that no two of them are joined by an
edge? The paper shows that for spheres of dimension d − 1 ≥ 3 with n vertices the largest such sets
have n − Θ(n^(1/⌊d/2⌋)) elements, that for flag spheres of dimensions three and four they have n −
Θ(√n) elements, and that in a Bier sphere with n ≥ 3 vertices at most half of the vertices can be
chosen. All three main theorems are formalized, with explicit constants. Theorems 1.2, 1.3 and 1.4,
Lemmas 3.2 and 3.3, Theorem 3.4, Corollary 3.5, Lemma 4.2 for cycles of equal length, Theorem 4.3,
Lemmas 4.5 and 4.6, Theorem 4.7, and Section 5 on Bier spheres: Definition 5.1, Propositions 5.2 and
5.3 and Corollary 5.6.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.4, upper bound | `TopComb.BierIndependence.upper` | proved | In a Bier sphere with n ≥ 3 vertices a set of pairwise nonadjacent vertices has at most ⌊n/2⌋ elements. |
| Theorem 1.4, sharpness | `TopComb.BierIndependence.sharp` | proved | For every n ≥ 3 there is a Bier sphere with n vertices and ⌊n/2⌋ pairwise nonadjacent vertices. |
| Proof of Theorem 1.4 | `TopComb.BierIndependence.Free.full_dual` | proved | If one factor of the join has three pairwise nonadjacent vertices, then all labels are vertices of the other factor. |
| Proof of Theorem 1.4, examples | `TopComb.BierIndependence.points_lower_bound` | proved | The complexes with the empty face and single points on at least three labels give Bier spheres with the required independent sets. |
| Section 5, vertices | `TopComb.BierIndependence.active_bier` | proved | The vertices of the Bier sphere are the vertices of the complex and the vertices of its Alexander dual. |
| Proposition 5.2, part 3 and part 4 | `TopComb.BierIndependence.mixed_pair` | proved | Two vertices from different factors are adjacent exactly if their labels are different. |
| Proposition 5.3, independent sets | `TopComb.BierIndependence.free_bier` | proved | An independent set of the Bier sphere consists of an independent set in each factor, and labels from different factors agree. |
| Proposition 5.3 | `TopComb.BierIndependence.formula` | proved | The independence number is the maximum of the independence numbers of the two factors and of 2, if some label occurs in both factors. Labels that are not vertices are allowed. |
| Corollary 5.6, bound | `TopComb.BierIndependence.full_bound` | proved | If all 2m labels are vertices, the independence number is at most m. |
| Corollary 5.6, attainment | `TopComb.BierIndependence.full_sharp` | proved | For m ≥ 3 the complex of m points has a Bier sphere with 2m vertices and independence number m. |
| Theorems 1.2 and 3.4 | `TopComb.SphereIndependence.general_theta` | proved | For every fixed d ≥ 4, n − β(d, n) = Θ(n^(1/⌊d/2⌋)) as n tends to infinity, where β(d, n) is the largest independence number of a triangulated (d − 1)-sphere with n vertices. |
| Lemma 3.2 | `TopComb.SphereIndependence.maximum_lower` | proved | For d ≥ 4 and n ≥ 1, n − β(d, n) ≤ (5⌊d/2⌋ + 2) n^(1/⌊d/2⌋). |
| Lemma 3.2, construction | `TopComb.SphereIndependence.supports_facets` | proved | A join of ⌊d/2⌋ cycles of length t ≥ 4, suspended once for odd d, is a combinatorial (d − 1)-sphere with t^⌊d/2⌋ facets that can be subdivided with pairwise nonadjacent new vertices. |
| Lemma 3.2, intermediate sizes | `TopComb.SphereIndependence.Supports.realize` | proved | Subdividing only some of these faces gives every number of vertices between the base count and the count with all new vertices. |
| Lemma 3.3 | `TopComb.SphereIndependence.Independent.card_le_pow` | proved | If I is independent in a triangulated k-sphere, k ≥ 1, and s vertices lie outside I, then \|I\| ≤ 2 (k + 2)^(k − m) s^m with m = ⌊(k + 1)/2⌋. |
| Corollary 3.5 | `TopComb.SphereIndependence.maximum_upper` | proved | For d ≥ 4, n^(1/⌊d/2⌋) is at most a constant depending on d times n minus the largest independence number, for all spheres and for flag spheres. |
| Lemma 4.2, cycles of equal length | `TopComb.SphereIndependence.supports_cross_edges` | proved | For t ≥ 4 the join of two cycles of length 2t, suspended d − 4 times, is a flag combinatorial (d − 1)-sphere with t² edges, no two of them in a common face. |
| Lemma 4.2, edge subdivisions | `TopComb.SphereIndependence.Separated.subdivide` | proved | Subdividing any number of such edges keeps a flag combinatorial sphere, and the new vertices are pairwise nonadjacent. |
| Theorems 1.3 and 4.3 | `TopComb.SphereIndependence.flag_lower` | proved | For d ≥ 4 and every n, the largest independence number α(d, n) of a flag (d − 1)-sphere with n vertices is at least n − 4√n − 2d. |
| Theorems 1.3 and 4.7 | `TopComb.SphereIndependence.flag_upper` | proved | For d = 4 and d = 5, α(d, n) ≤ n − √(12n) + 7. |
| Theorem 1.3, order | `TopComb.SphereIndependence.flag_theta` | proved | For d = 4 and d = 5, n − α(d, n) = Θ(√n). |
| Lemma 4.5 | `TopComb.SphereIndependence.flag_triangle_bound` | proved | Every finite flag complex satisfies 4 f₁² ≤ f₀ (f₀ f₁ + 3 f₂). |
| Lemma 4.6, d = 4 | `TopComb.SphereIndependence.Independent.edges_outside_four` | proved | For an independent set I in a flag 3-sphere, the complex A outside I satisfies 4 f₁(A) ≤ (f₀(A) + 6) f₀(A). |
| Lemma 4.6, d = 5 | `TopComb.SphereIndependence.edges_outside_five` | proved | In a flag 4-sphere, the complex A outside any set satisfies 4 f₁(A) ≤ (f₀(A) + 12) f₀(A). |
| Theorem 4.7, d = 4 | `TopComb.SphereIndependence.Independent.flag_upper_four` | proved | For an independent set I in a flag 3-sphere with n vertices, 12n + 49 ≤ (n − \|I\| + 7)². |
| Theorem 4.7, d = 5 | `TopComb.SphereIndependence.Independent.flag_upper_five` | proved | For an independent set I in a flag 4-sphere with n vertices, 12n + 12 ≤ (n − \|I\| + 6)². |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.BierIndependence.upper` | [Lean file](../../lib/TopComb/BierIndependence/Bound.lean) | [Audit](../../lib/Audit/BierIndependence.lean) |
| `TopComb.BierIndependence.sharp` | [Lean file](../../lib/TopComb/BierIndependence/Sharp.lean) | [Audit](../../lib/Audit/BierIndependence.lean) |
| `TopComb.BierIndependence.Free.full_dual` | [Lean file](../../lib/TopComb/BierIndependence/Bound.lean) | [Audit](../../lib/Audit/BierIndependence.lean) |
| `TopComb.BierIndependence.points_lower_bound` | [Lean file](../../lib/TopComb/BierIndependence/Sharp.lean) | [Audit](../../lib/Audit/BierIndependence.lean) |
| `TopComb.BierIndependence.active_bier` | [Lean file](../../lib/TopComb/BierIndependence/Shore.lean) | [Audit](../../lib/Audit/BierIndependence.lean) |
| `TopComb.BierIndependence.mixed_pair` | [Lean file](../../lib/TopComb/BierIndependence/Shore.lean) | [Audit](../../lib/Audit/BierIndependence.lean) |
| `TopComb.BierIndependence.free_bier` | [Lean file](../../lib/TopComb/BierIndependence/Shore.lean) | [Audit](../../lib/Audit/BierIndependence.lean) |
| `TopComb.BierIndependence.formula` | [Lean file](../../lib/TopComb/BierIndependence/Formula.lean) | [Audit](../../lib/Audit/BierIndependence.lean) |
| `TopComb.BierIndependence.full_bound` | [Lean file](../../lib/TopComb/BierIndependence/Formula.lean) | [Audit](../../lib/Audit/BierIndependence.lean) |
| `TopComb.BierIndependence.full_sharp` | [Lean file](../../lib/TopComb/BierIndependence/Formula.lean) | [Audit](../../lib/Audit/BierIndependence.lean) |
| `TopComb.SphereIndependence.general_theta` | [Lean file](../../lib/TopComb/SphereIndependence/Bounds.lean) | [Audit](../../lib/Audit/SphereIndependence.lean) |
| `TopComb.SphereIndependence.maximum_lower` | [Lean file](../../lib/TopComb/SphereIndependence/Bounds.lean) | [Audit](../../lib/Audit/SphereIndependence.lean) |
| `TopComb.SphereIndependence.supports_facets` | [Lean file](../../lib/TopComb/SphereIndependence/Cycles.lean) | [Audit](../../lib/Audit/SphereIndependence.lean) |
| `TopComb.SphereIndependence.Supports.realize` | [Lean file](../../lib/TopComb/SphereIndependence/Cycles.lean) | [Audit](../../lib/Audit/SphereIndependence.lean) |
| `TopComb.SphereIndependence.Independent.card_le_pow` | [Lean file](../../lib/TopComb/SphereIndependence/Upper.lean) | [Audit](../../lib/Audit/SphereIndependence.lean) |
| `TopComb.SphereIndependence.maximum_upper` | [Lean file](../../lib/TopComb/SphereIndependence/Bounds.lean) | [Audit](../../lib/Audit/SphereIndependence.lean) |
| `TopComb.SphereIndependence.supports_cross_edges` | [Lean file](../../lib/TopComb/SphereIndependence/Cycles.lean) | [Audit](../../lib/Audit/SphereIndependence.lean) |
| `TopComb.SphereIndependence.Separated.subdivide` | [Lean file](../../lib/TopComb/SphereIndependence/Subdivision.lean) | [Audit](../../lib/Audit/SphereIndependence.lean) |
| `TopComb.SphereIndependence.flag_lower` | [Lean file](../../lib/TopComb/SphereIndependence/Bounds.lean) | [Audit](../../lib/Audit/SphereIndependence.lean) |
| `TopComb.SphereIndependence.flag_upper` | [Lean file](../../lib/TopComb/SphereIndependence/Bounds.lean) | [Audit](../../lib/Audit/SphereIndependence.lean) |
| `TopComb.SphereIndependence.flag_theta` | [Lean file](../../lib/TopComb/SphereIndependence/Bounds.lean) | [Audit](../../lib/Audit/SphereIndependence.lean) |
| `TopComb.SphereIndependence.flag_triangle_bound` | [Lean file](../../lib/TopComb/SphereIndependence/FlagUpper.lean) | [Audit](../../lib/Audit/SphereIndependence.lean) |
| `TopComb.SphereIndependence.Independent.edges_outside_four` | [Lean file](../../lib/TopComb/SphereIndependence/FlagUpper.lean) | [Audit](../../lib/Audit/SphereIndependence.lean) |
| `TopComb.SphereIndependence.edges_outside_five` | [Lean file](../../lib/TopComb/SphereIndependence/FlagUpper.lean) | [Audit](../../lib/Audit/SphereIndependence.lean) |
| `TopComb.SphereIndependence.Independent.flag_upper_four` | [Lean file](../../lib/TopComb/SphereIndependence/FlagUpper.lean) | [Audit](../../lib/Audit/SphereIndependence.lean) |
| `TopComb.SphereIndependence.Independent.flag_upper_five` | [Lean file](../../lib/TopComb/SphereIndependence/FlagUpper.lean) | [Audit](../../lib/Audit/SphereIndependence.lean) |

## Differences from the paper

Theorems 1.2, 1.3 and 1.4 are presented as new in the paper.

A triangulation is a finite complex whose polyhedron is homeomorphic to the unit sphere. Independent
sets consist of vertices, no two of which form an edge. The maxima α(d, n) and β(d, n) are defined
as 0 if there is no sphere of the required kind with n vertices; the asymptotic statements are not
affected.

The constants O(1) of Theorem 1.3 are explicit: −2d in the lower bound and +7 in the upper bound.
The last line of Theorem 1.3 is read separately for d = 4 and d = 5.

For Lemma 3.2 a join of ⌊d/2⌋ cycles, suspended once for odd d, takes the place of a cyclic polytope
with all facets subdivided. Partial subdivisions give spheres for every number of vertices. For
Theorem 4.3 the construction with two cycles of length 2t is as in the paper.

The formal proof of Lemma 3.3 chooses one facet through each independent vertex and bounds the face
numbers of the complex outside the independent set; it does not use the h-numbers of Lemma 2.1. The
flag upper bound uses the triangle bound of Lemma 4.5 and the Dehn–Sommerville relations, as in the
paper. Lemma 4.5 is proved for every finite flag complex. Lemma 4.6 for d = 5 holds for every set of
deleted vertices.

For independent sets with at least three elements in a Bier sphere the formal proof follows the
paper: all labels occur in the opposite factor. For n = 3 the paper uses that the sphere is a
triangle; the formal proof shows by counting that three vertices cannot be divided into one vertex
of one factor and two of the other.

The examples with an odd number n ≥ 5 of vertices in Theorem 1.4 are those of the paper with the two
factors exchanged. For n = 4 the example is a point on three labels, in place of a path with two
edges.

The Bier sphere is the deleted join of a complex with its Alexander dual on a finite set of labels,
as in Definition 5.1. That it is a sphere is a theorem of Bier, which the statements do not use.
Only labels that are vertices are counted, as in the paper.


## Not formalized

- Proposition 4.4 on the exact independence number of the flag construction, and Lemma 4.2 for
  cycles of unequal lengths.
- The results on face numbers in Section 2 as separate statements: Lemma 2.1, the cited Theorem 2.2,
  Lemma 2.3 and Lemma 2.4.
- Example 5.4 and Remark 5.5 as separate statements, the conjecture of Section 6 and the flag sphere
  with 21 vertices in Appendix A.

## Sources consulted

- arXiv:2608.05568v1 (full text)
