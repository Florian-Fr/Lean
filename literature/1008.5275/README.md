# A geometric proof of the colored Tverberg theorem

Jiří Matoušek, Martin Tancer, Uli Wagner, *A geometric proof of the colored Tverberg theorem*,
Discrete & Computational Geometry 47, 245–265 (2011).

Source: arXiv:1008.5275 — https://arxiv.org/abs/1008.5275

Formalized in this collection; the authors of the paper were not involved.

A geometric proof, by degree and continuous motion, of the Blagojević–Matschke–Ziegler colored
Tverberg theorem. Theorem 2 (the Blagojević–Matschke–Ziegler theorem as stated in the paper).

Formalization: Paper package 1401.0690 (TverbergConstraints) with the TopComb colored Tverberg
theorem; the statement is credited to the paper, the proof is topological.

**Review status:** Statement-level comparison; the differences listed here are confirmed by the
maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 2 | `TverbergConstraints.labeled_bmz` | proved | For r prime and labeled points in ℝ^d with d+1 color classes of size r−1 and one singleton class, there is a rainbow r-partition of all the labels with intersecting convex hulls; positions may coincide. |
| Theorem 2 (point sets) | `TverbergConstraints.bmz_point_sets` | proved | The literal form for a BMZ-collection of pairwise disjoint point sets C₁, …, C_{d+2} ⊂ ℝ^d. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TverbergConstraints.labeled_bmz` | [Lean file](../../papers/1401.0690/TverbergConstraints/LabeledBMZ.lean) | [Audit](../../papers/1401.0690/Audit.lean) |
| `TverbergConstraints.bmz_point_sets` | [Lean file](../../papers/1401.0690/TverbergConstraints/LabeledBMZ.lean) | [Audit](../../papers/1401.0690/Audit.lean) |

## Differences from the paper

Stronger than printed: the Lean partition covers all labels (a maximal rainbow partition), whereas
the paper's rainbow partitions need not cover C; d = 0 and coincident positions are allowed.

The proof extends the topological theorem (optimal_colored_tverberg_simplex) by a combinatorial
completion lemma; it does not reproduce the paper's geometric proof, which is the paper's
contribution. The statement is credited.


## Not formalized

- The geometric proof itself (degree of the moving configuration) and Theorem 1 (colored Tverberg
  theorem of Živaljević–Vrećica, recalled) are not formalized as such.

## Sources consulted

- https://arxiv.org/abs/1008.5275 (TeX e-print: Theorem 2, the Blagojević–Matschke–Ziegler theorem,
  and the definitions of BMZ-collections and rainbow partitions; read on 2026-12-21)
- Bibliography of arXiv:0910.4987 (journal reference; it gives the year 2011)
