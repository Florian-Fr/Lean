# Some combinatorial properties of flag simplicial pseudomanifolds and spheres

Christos A. Athanasiadis, *Some combinatorial properties of flag simplicial pseudomanifolds and
spheres*, arXiv (2008).

Source: arXiv:0807.4369 — https://arxiv.org/abs/0807.4369

Formalized in this collection; the authors of the paper were not involved.

A simplicial complex is flag if every set of vertices that are pairwise joined by edges is a face.
The paper shows that the graph of a flag pseudomanifold of dimension d − 1 is (2d − 2)-connected and
contains a subdivision of the graph of the d-dimensional cross-polytope. The entries of the h-vector
of a doubly Cohen–Macaulay flag complex, for instance of a flag homology sphere, are at least the
binomial coefficients. The boundary of the cross-polytope attains these values. Theorems 1.1, 1.2,
1.3 and 5.1 and Proposition 2.2. The case of equality for the boundary of the cross-polytope is
included. Corollary 3.1 is not formalized.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorems 1.1 and 1.2, Proposition 2.2 | `TopComb.FlagPseudomanifolds.pseudomanifold` | proved | Let K be a flag pseudomanifold of dimension n. Its graph is 2n-connected and contains a subdivision of the graph of the cross-polytope of dimension n + 1, and for i ≤ n + 1 the complex K has at least as many faces with i vertices as the boundary of this cross-polytope. |
| Theorem 1.1 | `TopComb.FlagPseudomanifolds.connected` | proved | The graph of a flag pseudomanifold of dimension n ≥ 1 is 2n-connected. |
| Theorem 1.2 | `TopComb.FlagPseudomanifolds.subdivision` | proved | Let K be a flag complex in which every face lies in a face with d vertices and every face with d − 1 vertices lies in exactly two of them. Then the graph of K contains a subdivision of the graph of the d-dimensional cross-polytope. Strong connectivity is not needed. |
| Proposition 2.2 | `TopComb.FlagPseudomanifolds.face_count` | proved | A complex as in the previous entry has at least 2ⁱ·C(d, i) faces with i vertices for 0 ≤ i ≤ d, where C(d, i) is the binomial coefficient. |
| Theorem 1.3 | `TopComb.FlagPseudomanifolds.lower` | proved | For a doubly Cohen–Macaulay flag complex of dimension n over a field, the entry hᵢ of the h-vector is at least the binomial coefficient C(n + 1, i). |
| Theorem 1.3, comparison with the cross-polytope | `TopComb.FlagPseudomanifolds.h_numbers` | proved | For a doubly Cohen–Macaulay flag complex of dimension n over a field, every entry of the h-vector is at least the corresponding entry for the boundary of the cross-polytope of dimension n + 1. |
| Theorem 1.3, homology spheres | `TopComb.FlagPseudomanifolds.sphere_lower` | proved | For a flag homology sphere of dimension n over a field, hᵢ is at least C(n + 1, i). |
| Abstract, homology spheres | `TopComb.FlagPseudomanifolds.sphere_numbers` | proved | For a flag homology sphere of dimension n over a field, every entry of the h-vector is at least the corresponding entry for the boundary of the cross-polytope of dimension n + 1. |
| Section 2, homology spheres | `TopComb.FlagPseudomanifolds.doubly_sphere` | proved | A homology sphere over a field is doubly Cohen–Macaulay over this field. |
| Section 2, cross-polytope, flag | `TopComb.FlagPseudomanifolds.cross_flag` | proved | The boundary complex of the d-dimensional cross-polytope is a flag complex. |
| Section 2, cross-polytope, sphere | `TopComb.FlagPseudomanifolds.cross_sphere` | proved | The boundary complex of the cross-polytope of dimension n + 1 is a homology sphere of dimension n over every field. |
| Abstract, cross-polytope, h-vector | `TopComb.FlagPseudomanifolds.cross_number` | proved | The entry hᵢ of the h-vector of the boundary complex of the d-dimensional cross-polytope is the binomial coefficient C(d, i). |
| Section 4, monotonicity of h-vectors | `TopComb.FlagPseudomanifolds.h_mono` | proved | If K and a subcomplex L are Cohen–Macaulay over a field and have the same dimension, then every entry of the h-vector of L is at most the corresponding entry for K. This is a theorem of Stanley, which the paper cites. |
| Lemma 4.1, first case | `TopComb.FlagPseudomanifolds.h_delete` | proved | For a vertex v, the h-polynomial of K is the h-polynomial of the complex of the faces without v plus x times the h-polynomial of the link of v, if the first two are formed with the same dimension. |
| Theorem 5.1 | `TopComb.FlagPseudomanifolds.skeleton` | proved | Let K be a connected flag homology manifold of dimension n over a field, and let k < n. The graph on the faces of dimension k, joined if a face of dimension k + 1 contains both, is 2(k + 1)(n − k)-connected. |
| Theorem 5.1, normal pseudomanifolds | `TopComb.FlagPseudomanifolds.normal_connected` | proved | The same bound holds for flag pseudomanifolds in which the links of all faces of codimension at least two are connected. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.FlagPseudomanifolds.pseudomanifold` | [Lean file](../../lib/TopComb/FlagPseudomanifolds/Main.lean) | [Audit](../../lib/Audit/FlagPseudomanifolds.lean) |
| `TopComb.FlagPseudomanifolds.connected` | [Lean file](../../lib/TopComb/FlagPseudomanifolds/Connectivity.lean) | [Audit](../../lib/Audit/FlagPseudomanifolds.lean) |
| `TopComb.FlagPseudomanifolds.subdivision` | [Lean file](../../lib/TopComb/FlagPseudomanifolds/Subdivision.lean) | [Audit](../../lib/Audit/FlagPseudomanifolds.lean) |
| `TopComb.FlagPseudomanifolds.face_count` | [Lean file](../../lib/TopComb/FlagPseudomanifolds/Counts.lean) | [Audit](../../lib/Audit/FlagPseudomanifolds.lean) |
| `TopComb.FlagPseudomanifolds.lower` | [Lean file](../../lib/TopComb/FlagPseudomanifolds/Lower.lean) | [Audit](../../lib/Audit/FlagPseudomanifolds.lean) |
| `TopComb.FlagPseudomanifolds.h_numbers` | [Lean file](../../lib/TopComb/FlagPseudomanifolds/Main.lean) | [Audit](../../lib/Audit/FlagPseudomanifolds.lean) |
| `TopComb.FlagPseudomanifolds.sphere_lower` | [Lean file](../../lib/TopComb/FlagPseudomanifolds/Lower.lean) | [Audit](../../lib/Audit/FlagPseudomanifolds.lean) |
| `TopComb.FlagPseudomanifolds.sphere_numbers` | [Lean file](../../lib/TopComb/FlagPseudomanifolds/Main.lean) | [Audit](../../lib/Audit/FlagPseudomanifolds.lean) |
| `TopComb.FlagPseudomanifolds.doubly_sphere` | [Lean file](../../lib/TopComb/FlagPseudomanifolds/Spheres.lean) | [Audit](../../lib/Audit/FlagPseudomanifolds.lean) |
| `TopComb.FlagPseudomanifolds.cross_flag` | [Lean file](../../lib/TopComb/FlagPseudomanifolds/Attainment.lean) | [Audit](../../lib/Audit/FlagPseudomanifolds.lean) |
| `TopComb.FlagPseudomanifolds.cross_sphere` | [Lean file](../../lib/TopComb/FlagPseudomanifolds/Attainment.lean) | [Audit](../../lib/Audit/FlagPseudomanifolds.lean) |
| `TopComb.FlagPseudomanifolds.cross_number` | [Lean file](../../lib/TopComb/FlagPseudomanifolds/Cross.lean) | [Audit](../../lib/Audit/FlagPseudomanifolds.lean) |
| `TopComb.FlagPseudomanifolds.h_mono` | [Lean file](../../lib/TopComb/FlagPseudomanifolds/Monotone.lean) | [Audit](../../lib/Audit/FlagPseudomanifolds.lean) |
| `TopComb.FlagPseudomanifolds.h_delete` | [Lean file](../../lib/TopComb/FlagPseudomanifolds/Monotone.lean) | [Audit](../../lib/Audit/FlagPseudomanifolds.lean) |
| `TopComb.FlagPseudomanifolds.skeleton` | [Lean file](../../lib/TopComb/FlagPseudomanifolds/Faces.lean) | [Audit](../../lib/Audit/FlagPseudomanifolds.lean) |
| `TopComb.FlagPseudomanifolds.normal_connected` | [Lean file](../../lib/TopComb/FlagPseudomanifolds/Faces.lean) | [Audit](../../lib/Audit/FlagPseudomanifolds.lean) |

## Differences from the paper

The parameter n of the formal statements is the dimension of the complex, d − 1 in the paper.

Theorem 1.1 is deduced from a theorem of the library on graphs of pseudomanifolds, which is proved
with minimal cycles modulo two. The paper uses induction over the links of the vertices along strong
walks.

Theorem 1.2 has the same branch vertices and the same links as in the paper. The paths in the links
are found by counting edges modulo two.

Proposition 2.2 is proved by double counting over the faces that contain a given face. The paper
uses the links of two vertices that are not joined by an edge.

The proof of Theorem 1.3 follows the paper. The monotonicity of h-vectors, which the paper cites, is
proved as well.

The paper omits the proof of Theorem 5.1. The formal proof uses induction over links, a small set of
vertices that meets every edge across a cut, and Theorem 1.1. It covers normal flag pseudomanifolds,
a larger class than connected flag homology manifolds.


## Not formalized

- Corollary 3.1: after the removal of fewer than 2d − 2 vertices, the remaining vertices are still
  joined by strong walks.
- Lemma 2.1 and Proposition 2.3 on strongly connected antistars and strong walks, which are steps of
  the printed proof of Theorem 1.1, and the second case of Lemma 4.1.
- The remark after Theorem 5.1 that the cross-polytope shows that the value cannot be improved.
- The theorem of Novik in Remark 3.2, which the paper cites, and the conjecture on the case of
  equality in Theorem 1.3.

## Sources consulted

- arXiv:0807.4369v3 (full text)
