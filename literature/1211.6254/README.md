# Recognition of collapsible complexes is NP-complete

Martin Tancer, *Recognition of collapsible complexes is NP-complete*, Discrete & Computational
Geometry 55, 21–38 (2016).

Source: arXiv:1211.6254 — https://arxiv.org/abs/1211.6254

Formalized in this collection; the authors of the paper were not involved.

Deciding whether a three-dimensional simplicial complex is collapsible is NP-complete, and so is
deciding whether it admits a perfect Morse matching. Theorems 1 and 2, for complexes of dimension at
most three given by a table of their faces.

Formalization: Paper package 1803.11516 (NeuralCodes).

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `NeuralCodes.collapseThree_complete` | proved | Collapsibility of simplicial complexes of dimension at most three, given by the incidence table of all nonempty faces, is in NP, and every language in NP reduces to it in polynomial time by a reduction that produces valid tables. |
| Theorem 1, in every dimension | `NeuralCodes.lemma_5_17` | proved | The same for complexes of arbitrary dimension. |
| Theorem 2 | `NeuralCodes.perfectMorseThree_complete` | proved | It is NP-complete to decide whether a complex of dimension at most three, given by the table of its nonempty faces, has a perfect Morse matching. |
| Collapsibility and perfect Morse matchings | `NeuralCodes.paperCollapsible_iff_hasPerfectMorseMatching` | proved | A complex on a finite vertex set is collapsible if and only if its face poset, with the empty face, has an acyclic matching without critical faces. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `NeuralCodes.collapseThree_complete` | [Lean file](../../papers/1803.11516/NeuralCodes/BoundedCollapse.lean) | [Audit](../../papers/1803.11516/Audit.lean) |
| `NeuralCodes.lemma_5_17` | [Lean file](../../papers/1803.11516/NeuralCodes/TableHardness.lean) | [Audit](../../papers/1803.11516/Audit.lean) |
| `NeuralCodes.perfectMorseThree_complete` | [Lean file](../../papers/1803.11516/NeuralCodes/PerfectMatching.lean) | [Audit](../../papers/1803.11516/Audit.lean) |
| `NeuralCodes.paperCollapsible_iff_hasPerfectMorseMatching` | [Lean file](../../papers/1803.11516/NeuralCodes/PerfectMatching.lean) | [Audit](../../papers/1803.11516/Audit.lean) |

## Differences from the paper

The input in Lean is a complex of dimension at most three; the paper says 3-dimensional.

A Morse matching is perfect in Lean if it is an acyclic matching of the faces, the empty face
included, without critical faces; equivalently, an acyclic matching of the nonempty faces whose only
critical face is a vertex (NeuralCodes.hasPerfectMorseMatching_iff).

The input is encoded as a table with a row for every nonempty face over a three-letter alphabet; a
word that is not such a table is a no-instance. Membership in NP is stated with a verifier and
polynomial-time reductions with Turing machines in the sense of Mathlib's Turing.TM2.

The hardness proof in Lean uses its own construction and does not follow the paper, which works with
gadgets of Bing-house type.


## Not formalized

- The gadgets of the paper.

## Sources consulted

- https://arxiv.org/abs/1211.6254 (TeX e-print: Theorems 1 and 2 and the introduction)
