# Large cliques in hypergraphs with forbidden substructures

Andreas F. Holmsen, *Large cliques in hypergraphs with forbidden substructures*, arXiv (2019).

Source: arXiv:1903.00245 — https://arxiv.org/abs/1903.00245

Formalized in this collection; the authors of the paper were not involved.

A graph with many edges and without an induced four-cycle has a large clique; the constant is larger
than in the theorem of Gyárfás, Hubenko and Solymosi. A similar theorem for uniform hypergraphs
shows that the fractional Helly theorem follows from the colorful Helly theorem. Theorems 1.1 and
1.2 and the applications to fractional Helly theorems in Section 4.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `TopComb.le_cliqueNum_of_not_isIndContained` | proved | A graph on n vertices with at least α C(n, 2) edges and without an induced K_{2,2} has a clique with at least (1 - √(1 - α))² n vertices. |
| Theorem of Gyárfás, Hubenko and Solymosi | `TopComb.sq_div_four_mul_le_cliqueNum_of_not_isIndContained` | proved | The bound (α²/4) n as a consequence. |
| Theorem 1.2 | `TopComb.exists_isUniformClique_card_ge_of_one_lt` | proved | For all k ≥ 2, m and α > 0 there is β > 0 such that a k-uniform hypergraph on n vertices with at least α C(n, m) cliques of size m and without a complete m-tuple of missing edges has a clique with at least β n vertices. |
| Section 4, the colorful condition | `TopComb.Leray.exists_large_face_of_colorful` | proved | The fractional Helly property follows from the colorful Helly property, for families of finite sets. |
| Section 4, topological fractional Helly | `TopComb.Leray.exists_large_face_of_isLeray` | proved | A d-Leray complex with a positive share of all d-dimensional faces has a face with a positive share of the vertices. |
| Section 4, fractional Helly | `TopComb.Leray.fractional_helly_of_convex` | proved | The fractional Helly theorem for convex sets with the best possible constant. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.le_cliqueNum_of_not_isIndContained` | [Lean file](../../lib/TopComb/Combinatorics/CliquesWithoutInducedFourCycle.lean) | [Audit](../../lib/Audit/CliquesWithoutInducedFourCycle.lean) |
| `TopComb.sq_div_four_mul_le_cliqueNum_of_not_isIndContained` | [Lean file](../../lib/TopComb/Combinatorics/CliquesWithoutInducedFourCycle.lean) | [Audit](../../lib/Audit/CliquesWithoutInducedFourCycle.lean) |
| `TopComb.exists_isUniformClique_card_ge_of_one_lt` | [Lean file](../../lib/TopComb/Combinatorics/CompleteMissingTuples.lean) | [Audit](../../lib/Audit/CliquesWithoutInducedFourCycle.lean) |
| `TopComb.Leray.exists_large_face_of_colorful` | [Lean file](../../lib/TopComb/Leray/LargeFaces.lean) | [Audit](../../lib/Audit/CliquesWithoutInducedFourCycle.lean) |
| `TopComb.Leray.exists_large_face_of_isLeray` | [Lean file](../../lib/TopComb/Leray/LargeFaces.lean) | [Audit](../../lib/Audit/CliquesWithoutInducedFourCycle.lean) |
| `TopComb.Leray.fractional_helly_of_convex` | [Lean file](../../lib/TopComb/Leray/FractionalHelly.lean) | [Audit](../../lib/Audit/CliquesWithoutInducedFourCycle.lean) |

## Differences from the paper

The constant 1/4 in the bound of Gyárfás, Hubenko and Solymosi follows from Theorem 1.1; the quoted
constant is 1/10.

The fractional Helly theorem for convex sets is proved with the best possible constant, from the
collapsibility of nerves.

The d-Leray property can be taken over any field.

The applications in Section 4 use a form of the counting argument for sequences of vertices, not
Theorem 1.2 itself.


## Not formalized

- The remarks on chordal graphs, which are quoted.

## Sources consulted

- arXiv:1903.00245v4 (full text)
