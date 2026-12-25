# A Note on Vertex List Colouring

P. E. Haxell, *A Note on Vertex List Colouring*, Combinatorics, Probability and Computing 10(4),
345–347 (2001).

Source: doi:10.1017/S0963548301004758 — https://doi.org/10.1017/S0963548301004758

Formalized in this collection; the authors of the paper were not involved.

Sufficient list-coloring condition via independent transversals and bounds on conflicts. Theorems 2
and 3 and Corollary 4.

Formalization: papers/1809.03268; library TopComb.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 2 | `FairSplittings.theorem_5_4` | proved | For a graph on a finite type with each nonempty part of size ≥2Δ(G), produces independent set meeting every part; choosing one vertex of the set per part produces an independent transversal. Current main file and guard checked. |
| Theorem 2 | `TopComb.exists_independentTransversal_of_degree_le` | proved | A graph of maximal degree at most k, k ≥ 1, with vertex classes of at least 2k elements has an independent transversal, given as a choice of one vertex per class. |
| Theorem 3 | `TopComb.exists_independentTransversal_of_not_dominated` | proved | If for every nonempty set I of classes no set of at most 2(\|I\| − 1) vertices of these classes dominates their union by edges between different classes, there is an independent transversal. |
| Corollary 4 | `TopComb.exists_listColoring_of_colorDegree_le` | proved | Lists of at least 2k colors suffice if every color of the list of v is in the lists of at most k neighbors of v, k ≥ 1. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `FairSplittings.theorem_5_4` | [Lean file](../../papers/1809.03268/FairSplittings/Haxell.lean) | [Audit](../../papers/1809.03268/Audit.lean) |
| `TopComb.exists_independentTransversal_of_degree_le` | [Lean file](../../lib/TopComb/Combinatorics/IndependentTransversal.lean) | [Audit](../../lib/Audit/HaxellMatching.lean) |
| `TopComb.exists_independentTransversal_of_not_dominated` | [Lean file](../../lib/TopComb/Combinatorics/IndependentTransversal.lean) | [Audit](../../lib/Audit/HaxellMatching.lean) |
| `TopComb.exists_listColoring_of_colorDegree_le` | [Lean file](../../lib/TopComb/Combinatorics/IndependentTransversal.lean) | [Audit](../../lib/Audit/HaxellMatching.lean) |

## Differences from the paper

Lean states existence of an independent set meeting all parts rather than exactly one per part;
trimming gives the usual form. Nonempty parts are explicit, including when Δ=0.

The graph is a simple graph on a finite vertex type and the partition V₁ ⊔ ⋯ ⊔ V_m is given by a map
c : V → Fin m with V_j = c⁻¹(j). The statement compared is the restatement in Theorem 5.4 of
arXiv:1809.03268, where it is proved from the topological Hall theorem
(TopComb.TopologicalHall.exists_image_eq_univ) and the connectivity of the independence complex.

In Theorem 2 and Corollary 4 the Lean statements assume k ≥ 1. The domination in Theorem 3 only uses
edges between different classes.


## Not formalized

No omissions identified among the main results compared.

## Sources consulted

- https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/abs/note-on-vertex-list-colouring/2F2F2C4BC14A83D33FF68097D6F8F16A
  (abstract and metadata)
- https://naos-be.zcu.cz/server/api/core/bitstreams/abb4b6a1-d4d7-4533-aa5e-5f85df60900e/content#page=2
  (Groenland et al., Theorem 1 explicitly cites Haxell Theorem 2)
- https://es.scribd.com/document/319343745/s-0963548301004758-A (paper transcription, Theorems 2–3
  and Corollary 4)
- https://arxiv.org/abs/1809.03268 (Theorem 5.4, restatement attributed to the paper; reference list
  for the venue)
