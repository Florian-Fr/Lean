# Eigenvalues and homology of flag complexes and vector representations of graphs

Ron Aharoni, Eli Berger, Roy Meshulam, *Eigenvalues and homology of flag complexes and vector
representations of graphs*, arXiv preprint (2003).

Source: arXiv:math/0312482 — https://arxiv.org/abs/math/0312482

Formalized in this collection; the authors of the paper were not involved.

A bound for the eigenvalues of the higher Laplacians of a flag complex, with applications to
independence complexes and to disjoint representatives of hypergraphs. All numbered theorems of the
paper: the inequality for the eigenvalues, the vanishing of the homology, the bound by vector
domination, and the Hall type theorems.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `TopComb.Laplacian.HasSpectralBound.succ` | proved | A lower bound for the eigenvalues in degree k in terms of a lower bound in degree k − 1, for complexes whose missing faces have at most d + 1 vertices. Flag complexes are the case d = 1. |
| Theorem 1.2 | `TopComb.Laplacian.hZero_cliqueFaces_of_lapGap` | proved | If the second eigenvalue of a graph on n vertices is larger than kn/(k + 1), the reduced real homology of the clique complex vanishes in degree k. |
| Theorem 1.3 | `TopComb.Laplacian.acyc_indep_of_domination` | proved | The reduced homology of the independence complex vanishes in degree m − 1 for every integer m below the value of a vector representation of the graph. |
| Theorem 1.3, dual form | `TopComb.Laplacian.acyc_indep_of_packing` | proved | The same bound with the value of the dual linear program. |
| Theorem 4.1 | `TopComb.Laplacian.acyc_indep_of_eigenvalue` | proved | The bound for the independence complex in terms of an upper bound for the eigenvalues of the graph. |
| Theorem 5.2 | `TopComb.Laplacian.exists_colorful_independent` | proved | A graph with colored vertices has an independent set with exactly one vertex of each color if the value for every nonempty set I of colors is larger than \|I\| − 1. |
| Theorem 1.5 | `TopComb.Laplacian.exists_disjoint_representatives` | proved | Hypergraphs F_1, …, F_m have a system of disjoint representatives if the fractional width of the union over I is larger than \|I\| − 1 for every nonempty I. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Laplacian.HasSpectralBound.succ` | [Lean file](../../lib/TopComb/Laplacian/MissingFaces.lean) | [Audit](../../lib/Audit/CombinatorialLaplacian.lean) |
| `TopComb.Laplacian.hZero_cliqueFaces_of_lapGap` | [Lean file](../../lib/TopComb/Laplacian/FlagComplex.lean) | [Audit](../../lib/Audit/CombinatorialLaplacian.lean) |
| `TopComb.Laplacian.acyc_indep_of_domination` | [Lean file](../../lib/TopComb/Laplacian/FlagComplex.lean) | [Audit](../../lib/Audit/CombinatorialLaplacian.lean) |
| `TopComb.Laplacian.acyc_indep_of_packing` | [Lean file](../../lib/TopComb/Laplacian/FlagComplex.lean) | [Audit](../../lib/Audit/CombinatorialLaplacian.lean) |
| `TopComb.Laplacian.acyc_indep_of_eigenvalue` | [Lean file](../../lib/TopComb/Laplacian/FlagComplex.lean) | [Audit](../../lib/Audit/CombinatorialLaplacian.lean) |
| `TopComb.Laplacian.exists_colorful_independent` | [Lean file](../../lib/TopComb/Laplacian/FlagComplex.lean) | [Audit](../../lib/Audit/CombinatorialLaplacian.lean) |
| `TopComb.Laplacian.exists_disjoint_representatives` | [Lean file](../../lib/TopComb/Laplacian/FractionalWidth.lean) | [Audit](../../lib/Audit/CombinatorialLaplacian.lean) |

## Differences from the paper

The parameter Γ(G) and the connectivity η are not defined in Lean. The theorems are stated for each
vector representation and each lower bound of its value, and for each degree in which the homology
vanishes.

A lower bound for the smallest eigenvalue is a statement on all eigenvalues.


## Not formalized

- The remark on the Turán graphs, for which the bounds of Theorems 1.1 and 1.2 are attained.
- The examples for cycles in Section 4.

## Sources consulted

- https://arxiv.org/abs/math/0312482v1 (full text; Theorems 1.1, 1.2, 1.3, 1.5, 4.1 and 5.2)
