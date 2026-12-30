# Many neighborly spheres

Isabella Novik, Hailun Zheng, *Many neighborly spheres*, arXiv (2021).

Source: arXiv:2104.04476 — https://arxiv.org/abs/2104.04476

Formalized in this collection; the authors of the paper were not involved.

For every d ≥ 5 there are 2^Ω(n^⌊(d−1)/2⌋) distinct ⌊d/2⌋-neighborly simplicial (d − 1)-spheres with
n labeled vertices. The earlier bound of Padrol was 2^Ω(n log n). The construction uses relative
squeezed balls, differences of two squeezed balls of Kalai, which are neighborly and stacked balls
in the boundary of a cyclic polytope. Theorems 1.2, 3.1 and 4.2, Remark 4.3, Lemmas 3.11, 3.13, 3.14
and 4.1, and Theorem 2.4 on squeezed balls.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.2 | `TopComb.ManyNeighborly.labeled` | proved | For d ≥ 5 and N ≥ 2d + 4 there are at least 2^⌊N^⌊(d−1)/2⌋/c⌋ distinct ⌊d/2⌋-neighborly combinatorial (d − 1)-spheres with the vertex set {0, …, N − 1}, where c = 5^k k! (k + 1) and k = ⌊(d + 1)/2⌋. |
| Theorem 1.2, both parities | `TopComb.ManyNeighborly.AtWeight.families` | proved | A set E of switches of a common weight gives 2^\|E\| distinct k-neighborly combinatorial (2k − 1)-spheres, and their links of the last vertex give 2^\|E\| distinct (k − 1)-neighborly combinatorial (2k − 2)-spheres. |
| Theorem 4.2 | `TopComb.ManyNeighborly.many_balls` | proved | For k ≥ 2 and N ≥ 4k + 1 there are at least 2^⌊N^(k−1)/c⌋ distinct (k − 1)-neighborly and (k − 1)-stacked combinatorial (2k − 1)-balls in the boundary of the cyclic 2k-polytope with N vertices, with c = 5^k k! (k + 1), and their boundaries are pairwise distinct. |
| Theorem 4.2, the balls | `TopComb.ManyNeighborly.Stage.ball` | proved | The complement of the antistar of the last vertex of a constructed sphere in the boundary of the cyclic polytope is such a ball, and its boundary is the link of the last vertex. |
| Remark 4.3 | `TopComb.SphereCounts.neighborly` | proved | For d ≥ 5 and all large N, the family of Theorem 1.2 contains at least 2^⌊N^⌊(d−1)/2⌋/(2c)⌋ combinatorial types. |
| Theorem 2.4 | `TopComb.RelativeSqueezed.ordinary` | proved | Every squeezed ball B(S) of a nonempty antichain S is a shellable and k-stacked combinatorial (2k − 1)-ball. |
| Theorem 2.4, neighborliness | `TopComb.RelativeSqueezed.ordinary_neighbor` | proved | If S contains [n − 2k + 1, n], then B(S) is k-neighborly with respect to [n]. |
| Theorem 3.1 (1) | `TopComb.RelativeSqueezed.stacked` | proved | For k ≥ 1, n ≥ 2k and every nonempty antichain S, the relative squeezed ball B_S is a (k − 1)-stacked combinatorial (2k − 1)-ball. |
| Theorem 3.1 (1) and Lemma 3.14, neighborliness | `TopComb.RelativeSqueezed.neighborly` | proved | If S contains [1, 2] ∪ [n − 2k + 3, n], then B_S is (k − 1)-neighborly with respect to [n]. |
| Theorem 3.1 (1), vertices | `TopComb.RelativeSqueezed.vertices` | proved | If S contains [1, 2] ∪ [n − 2k + 3, n] and k ≥ 2, then the vertex set of B_S is [n]. |
| Theorem 3.1 (1), the case k = 1 | `TopComb.RelativeSqueezed.edge_example` | proved | For k = 1, n = 3 and S = {[1, 2]} the relative squeezed ball is the edge {1, 2} and does not contain the vertex 3. |
| Theorem 3.1 (2) | `TopComb.RelativeSqueezed.determined` | proved | Two relative squeezed balls of nonempty antichains with the same boundary are equal. |
| Definition 3.2 | `TopComb.RelativeSqueezed.boundary_sphere` | proved | The boundary of a relative squeezed ball is a combinatorial (2k − 2)-sphere. |
| Lemma 3.11 | `TopComb.RelativeSqueezed.separated_interval` | proved | For antichains T ≺ S the complex B(S, a + 1) ∖ B(T, a + 1) is a k-stacked combinatorial (2k − 1)-ball if B(S, a + 1) is not void. |
| Lemma 3.11, unit translate | `TopComb.RelativeSqueezed.translated_interval` | proved | For T = S − 1 this ball is (k − 1)-stacked. |
| Lemma 3.13 | `TopComb.RelativeSqueezed.count` | proved | If S contains [1, 2] ∪ [n − 2k + 3, n], then B_S has C(n − k − 1, k − 1) facets. |
| Lemma 4.1 | `TopComb.RelativeSqueezed.sewing` | proved | For d ≥ 2, replacing a (⌊d/2⌋ − 1)-neighborly and (⌊d/2⌋ − 1)-stacked combinatorial (d − 1)-ball B in a ⌊d/2⌋-neighborly combinatorial (d − 1)-sphere by the cone over the boundary of B with a new vertex gives a ⌊d/2⌋-neighborly combinatorial (d − 1)-sphere with one more vertex. |
| Proof of Theorem 4.2, distinct balls | `TopComb.RelativeSqueezed.ball_injective` | proved | Distinct antichains give distinct relative squeezed balls. |
| Proof of Theorem 1.2, distinct spheres | `TopComb.RelativeSqueezed.sphere_injective` | proved | Distinct nonempty antichains give distinct relative squeezed spheres. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.ManyNeighborly.labeled` | [Lean file](../../lib/TopComb/ManyNeighborly/Counting.lean) | [Audit](../../lib/Audit/ManyNeighborly.lean) |
| `TopComb.ManyNeighborly.AtWeight.families` | [Lean file](../../lib/TopComb/ManyNeighborly/Counting.lean) | [Audit](../../lib/Audit/ManyNeighborly.lean) |
| `TopComb.ManyNeighborly.many_balls` | [Lean file](../../lib/TopComb/ManyNeighborly/Balls.lean) | [Audit](../../lib/Audit/ManyNeighborly.lean) |
| `TopComb.ManyNeighborly.Stage.ball` | [Lean file](../../lib/TopComb/ManyNeighborly/Balls.lean) | [Audit](../../lib/Audit/ManyNeighborly.lean) |
| `TopComb.SphereCounts.neighborly` | [Lean file](../../lib/TopComb/SphereCounts/Neighborly.lean) | [Audit](../../lib/Audit/SphereCounts.lean) |
| `TopComb.RelativeSqueezed.ordinary` | [Lean file](../../lib/TopComb/RelativeSqueezed/Ordinary.lean) | [Audit](../../lib/Audit/RelativeSqueezed.lean) |
| `TopComb.RelativeSqueezed.ordinary_neighbor` | [Lean file](../../lib/TopComb/RelativeSqueezed/Ordinary.lean) | [Audit](../../lib/Audit/RelativeSqueezed.lean) |
| `TopComb.RelativeSqueezed.stacked` | [Lean file](../../lib/TopComb/RelativeSqueezed/Main.lean) | [Audit](../../lib/Audit/RelativeSqueezed.lean) |
| `TopComb.RelativeSqueezed.neighborly` | [Lean file](../../lib/TopComb/RelativeSqueezed/Main.lean) | [Audit](../../lib/Audit/RelativeSqueezed.lean) |
| `TopComb.RelativeSqueezed.vertices` | [Lean file](../../lib/TopComb/RelativeSqueezed/Main.lean) | [Audit](../../lib/Audit/RelativeSqueezed.lean) |
| `TopComb.RelativeSqueezed.edge_example` | [Lean file](../../lib/TopComb/RelativeSqueezed/Edge.lean) | [Audit](../../lib/Audit/RelativeSqueezed.lean) |
| `TopComb.RelativeSqueezed.determined` | [Lean file](../../lib/TopComb/RelativeSqueezed/Main.lean) | [Audit](../../lib/Audit/RelativeSqueezed.lean) |
| `TopComb.RelativeSqueezed.boundary_sphere` | [Lean file](../../lib/TopComb/RelativeSqueezed/Main.lean) | [Audit](../../lib/Audit/RelativeSqueezed.lean) |
| `TopComb.RelativeSqueezed.separated_interval` | [Lean file](../../lib/TopComb/RelativeSqueezed/General.lean) | [Audit](../../lib/Audit/RelativeSqueezed.lean) |
| `TopComb.RelativeSqueezed.translated_interval` | [Lean file](../../lib/TopComb/RelativeSqueezed/General.lean) | [Audit](../../lib/Audit/RelativeSqueezed.lean) |
| `TopComb.RelativeSqueezed.count` | [Lean file](../../lib/TopComb/RelativeSqueezed/Count.lean) | [Audit](../../lib/Audit/RelativeSqueezed.lean) |
| `TopComb.RelativeSqueezed.sewing` | [Lean file](../../lib/TopComb/RelativeSqueezed/Sewing.lean) | [Audit](../../lib/Audit/RelativeSqueezed.lean) |
| `TopComb.RelativeSqueezed.ball_injective` | [Lean file](../../lib/TopComb/RelativeSqueezed/Distinct.lean) | [Audit](../../lib/Audit/RelativeSqueezed.lean) |
| `TopComb.RelativeSqueezed.sphere_injective` | [Lean file](../../lib/TopComb/RelativeSqueezed/Distinct.lean) | [Audit](../../lib/Audit/RelativeSqueezed.lean) |

## Differences from the paper

Theorems 1.2 and 4.2 are proved with another family of spheres and balls. Starting from the boundary
of a cyclic polytope with an additional last vertex, pairs of bistellar moves are applied for chosen
sets of k nonconsecutive positions, in the order of increasing sum, and the faces of the last vertex
record the choices. The balls of Theorem 4.2 are the complements of the antistars of the last vertex
in the boundary of the cyclic polytope. The relative squeezed balls of Theorem 3.1, the sewing Lemma
4.1 and the injectivity used in the proof of Theorem 4.2 are formalized separately. The count of
antichains of Kalai (Theorem 2.5) is not used.

The bounds in Theorems 1.2 and 4.2 have explicit constants: 2^⌊N^⌊(d−1)/2⌋/c⌋ for N ≥ 2d + 4 and
2^⌊N^(k−1)/c⌋ for N ≥ 4k + 1, with c = 5^k k! (k + 1). The vertex set is {0, …, N − 1}. The spheres
and balls are combinatorial, that is, PL.

The vertex count in Theorem 3.1 (1) needs k ≥ 2. For k = 1 the element [1, 2] ∪ [n − 2k + 3, n] is
the edge {1, 2}, and B_S is this edge, which misses the vertices 3, …, n. The other parts of Theorem
3.1 hold for all k ≥ 1 and n ≥ 2k.

Theorem 3.1 is proved with bistellar moves in the boundary of a cyclic polytope with two extra
vertices, in place of the decompositions of Lemmas 3.6 to 3.10. Lemma 3.14 follows from the links of
the cone point, without the h-vector argument.

Theorem 4.2 also states that the boundaries of the balls are pairwise distinct. Remark 4.3 counts
orbits under the permutations of the N vertices.


## Not formalized

- Lemmas 3.5 to 3.10 and the constructibility in Remark 3.12.
- Theorem 2.5 of Kalai on the number of squeezed balls, and the proof of Theorems 1.2 and 4.2 from
  it.
- Theorem 2.3 on h-vectors, Conjecture 1.1, the examples and the problem on the shellability of
  relative squeezed balls.

## Sources consulted

- arXiv:2104.04476v3 (full text)
