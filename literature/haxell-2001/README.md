# A Note on Vertex List Colouring

P. E. Haxell, *A Note on Vertex List Colouring*, Combinatorics, Probability and Computing 10(4),
345–347 (2001).

Source: doi:10.1017/S0963548301004758 — https://doi.org/10.1017/S0963548301004758

Formalized in this collection; the authors of the paper were not involved.

Sufficient list-coloring condition via independent transversals and bounds on conflicts. Theorem 2,
independent transversal bound; paper gives a stronger domination criterion (Theorem 3) and
list-coloring consequence (Corollary 4).

Formalization: papers/1809.03268; library TopComb.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 2 | `FairSplittings.theorem_5_4` | proved | For a graph on a finite type with each nonempty part of size ≥2Δ(G), produces independent set meeting every part; choosing one vertex of the set per part produces an independent transversal. Current main file and guard checked. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `FairSplittings.theorem_5_4` | [Lean file](../../papers/1809.03268/FairSplittings/Haxell.lean) | [Audit](../../papers/1809.03268/Audit.lean) |

## Differences from the paper

Lean states existence of an independent set meeting all parts rather than exactly one per part;
trimming gives the usual form. Nonempty parts are explicit, including when Δ=0.

The graph is a simple graph on a finite vertex type and the partition V₁ ⊔ ⋯ ⊔ V_m is given by a map
c : V → Fin m with V_j = c⁻¹(j). The statement compared is the restatement in Theorem 5.4 of
arXiv:1809.03268, where it is proved from the topological Hall theorem
(TopComb.TopologicalHall.exists_image_eq_univ) and the connectivity of the independence complex.


## Not formalized

- Corollary 4 is the list-coloring theorem in the abstract: build a graph on vertex-color pairs with
  edges joining equal colors at adjacent vertices; the degree bound k and parts of size 2k yield the
  result via Theorem 2. No separately guarded wrapper was identified.
- Theorem 3 has a total-domination condition on each union of parts, not merely the maximum-degree
  bound. Check whether a guarded version exists.

## Sources consulted

- https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/abs/note-on-vertex-list-colouring/2F2F2C4BC14A83D33FF68097D6F8F16A
  (abstract and metadata)
- https://naos-be.zcu.cz/server/api/core/bitstreams/abb4b6a1-d4d7-4533-aa5e-5f85df60900e/content#page=2
  (Groenland et al., Theorem 1 explicitly cites Haxell Theorem 2)
- https://es.scribd.com/document/319343745/s-0963548301004758-A (paper transcription, Theorems 2–3
  and Corollary 4)
- https://arxiv.org/abs/1809.03268 (Theorem 5.4, restatement attributed to the paper; reference list
  for the venue)
