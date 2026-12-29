# On Vietoris–Rips complexes of hypercube graphs

Michał Adamaszek, Henry Adams, *On Vietoris–Rips complexes of hypercube graphs*, arXiv (2021).

Source: arXiv:2103.01040 — https://arxiv.org/abs/2103.01040

Formalized in this collection; the authors of the paper were not involved.

The Vietoris–Rips complex of the hypercube graph at scale r has the binary strings of length n as
vertices, and its simplices are the sets of strings in which any two differ in at most r positions.
At scale two this complex is homotopy equivalent to a wedge of three-dimensional spheres. The paper
gives a formula for the number of spheres. Theorem 1, Theorem 8 and Lemma 7, and the homotopy types
at scales zero and one.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.CubeRips.two_homotopyEquiv` | proved | For every n the Vietoris–Rips complex of the hypercube graph on binary strings of length n at scale two is homotopy equivalent to a wedge of c_n spheres of dimension three. Here c_n is the sum of (j + 1)(2^(n−2) − 2^(i−1)) over all 0 ≤ j < i < n. |
| Theorem 8 | `TopComb.CubeRips.initial_homotopyEquiv` | proved | For 1 ≤ m ≤ 2^n the Vietoris–Rips complex at scale two on the numbers 0, …, m − 1 in binary notation is homotopy equivalent to a wedge of α(0) + … + α(m − 1) spheres of dimension three. |
| Lemma 7 | `TopComb.CubeRips.earlierLink_homotopyEquiv` | proved | For a number x > 0 the link of x in the complex at scale two on the numbers 0, …, x is homotopy equivalent to a wedge of α(x) spheres of dimension two. |
| Proof of Theorem 1, number of spheres | `TopComb.CubeRips.sum_alpha` | proved | The sum of α(k) over all numbers k < 2^n is c_n. |
| Section 3, scale one | `TopComb.CubeRips.one_homotopyEquiv` | proved | The complex at scale one is homotopy equivalent to a wedge of n 2^(n−1) + 1 − 2^n circles. |
| Section 3, scale zero | `TopComb.CubeRips.zero_homotopyEquiv` | proved | The complex at scale zero is homotopy equivalent to a wedge of 2^n − 1 spheres of dimension zero. |
| Section 3, faces at scale zero | `TopComb.CubeRips.zero_faces` | proved | The faces of the complex at scale zero are the single vertices. |
| Proof of Lemma 7, star clusters | `TopComb.CubeRips.cluster` | proved | Let any two vertices of R that extend a face of K extend it together. Then there is an acyclic matching that leaves one vertex of R and the faces that no vertex of R extends. |
| Proof of Lemma 7, matching | `TopComb.CubeRips.Labels.matching` | proved | A complex of intersecting pairs of positions, in which the larger position of each pair is marked, has an acyclic matching with one critical vertex and critical faces of dimension two in the number given by α. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.CubeRips.two_homotopyEquiv` | [Lean file](../../lib/TopComb/CubeRips/Two.lean) | [Audit](../../lib/Audit/CubeRips.lean) |
| `TopComb.CubeRips.initial_homotopyEquiv` | [Lean file](../../lib/TopComb/CubeRips/Induction.lean) | [Audit](../../lib/Audit/CubeRips.lean) |
| `TopComb.CubeRips.earlierLink_homotopyEquiv` | [Lean file](../../lib/TopComb/CubeRips/Induction.lean) | [Audit](../../lib/Audit/CubeRips.lean) |
| `TopComb.CubeRips.sum_alpha` | [Lean file](../../lib/TopComb/CubeRips/Two.lean) | [Audit](../../lib/Audit/CubeRips.lean) |
| `TopComb.CubeRips.one_homotopyEquiv` | [Lean file](../../lib/TopComb/CubeRips/One.lean) | [Audit](../../lib/Audit/CubeRips.lean) |
| `TopComb.CubeRips.zero_homotopyEquiv` | [Lean file](../../lib/TopComb/CubeRips/Points.lean) | [Audit](../../lib/Audit/CubeRips.lean) |
| `TopComb.CubeRips.zero_faces` | [Lean file](../../lib/TopComb/CubeRips/Points.lean) | [Audit](../../lib/Audit/CubeRips.lean) |
| `TopComb.CubeRips.cluster` | [Lean file](../../lib/TopComb/CubeRips/Cluster.lean) | [Audit](../../lib/Audit/CubeRips.lean) |
| `TopComb.CubeRips.Labels.matching` | [Lean file](../../lib/TopComb/CubeRips/Matching.lean) | [Audit](../../lib/Audit/CubeRips.lean) |

## Differences from the paper

Lemma 7 is stated for m ≥ 2. For m = 1 the link has no vertices, and the wedge of zero spheres is a
point. The proof of Theorem 8 uses only m ≥ 2.

Theorem 1 is proved for all n, with a wedge of zero spheres for n ≤ 2.

The proof uses acyclic matchings on the links and the deletions, which combine to one matching with
critical faces of dimension three. The paper shows that the inclusion of the link is null-homotopic
and splits off its suspension (Lemma 5).

In Lemma 7 the vertices with one or two changed digits are treated together, with 0 as the second
position for a single change. The paper adds the vertices with one changed digit one after the
other.

The number of circles at scale one is n 2^(n−1) + 1 − 2^n, which is (n − 2) 2^(n−1) + 1 for n ≥ 2.


## Not formalized

- Lemma 5 on splitting off the suspension of a link with null-homotopic inclusion.
- The remarks on scales r ≥ n − 1, where the complex is a sphere for r = n − 1 and a simplex for r ≥
  n.
- The computed homology groups at scale three and the open questions.

## Sources consulted

- arXiv:2103.01040v3 (full text)
