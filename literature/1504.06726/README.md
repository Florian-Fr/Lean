# Planar digraphs without large acyclic sets

Kolja Knauer, Petru Valicov, Paul S. Wenger, *Planar digraphs without large acyclic sets*, arXiv
(2015).

Source: arXiv:1504.06726 — https://arxiv.org/abs/1504.06726

Formalized in this collection; the authors of the paper were not involved.

An acyclic set of a directed graph is a set of vertices that contains no directed cycle. For all
integers n ≥ g ≥ 3 there is an oriented planar graph with n vertices and shortest directed cycle of
length g in which the maximum acyclic set has n - ⌊(n - 1)/(g - 1)⌋ vertices. For g = 3 this
disproves a conjecture of Harutyunyan and shows that the constant 1/2 in a question of Albertson is
best possible. Theorem 1, the statements of the abstract for digirth 3, and the negation of
Conjecture 1.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.exists_isOrientedPlanar_digirth_acyclicSet` | proved | For all integers n ≥ g ≥ 3 there is an oriented planar graph with n vertices and digirth g in which the maximum acyclic set has n - ⌊(n - 1)/(g - 1)⌋ = ⌈(n(g - 2) + 1)/(g - 1)⌉ vertices. |
| Theorem 1, the two forms of the number | `TopComb.sub_div_eq_ceil` | proved | For g ≥ 2 and n ≥ 1 one has n - ⌊(n - 1)/(g - 1)⌋ = ⌈(n(g - 2) + 1)/(g - 1)⌉. |
| Theorem 1 for g = 3 | `TopComb.exists_isOrientedPlanar_digirth_three_acyclicSet` | proved | For every n ≥ 3 there is an oriented planar graph with n vertices and digirth 3 in which the maximum acyclic set has ⌈(n + 1)/2⌉ vertices. |
| Conjecture 1 (Harutyunyan), disproved | `TopComb.not_forall_three_mul_div_five_le_card_acyclicSet` | proved | Not every oriented planar graph with n vertices has an acyclic set with at least 3n/5 vertices. |
| Conjecture 1, seven vertices | `TopComb.exists_isOrientedPlanar_card_acyclicSet_le_four` | proved | There is an oriented planar graph with 7 vertices and digirth 3 whose acyclic sets have at most 4 vertices. |
| Abstract, the question of Albertson | `TopComb.not_forall_mul_le_card_acyclicSet` | proved | For every real number c > 1/2, not every oriented planar graph with n vertices has an acyclic set with at least cn vertices. |
| Proof of Theorem 1, one step | `TopComb.exists_isBasedDrawing_of_height` | proved | A double fan, that is, a path all of whose vertices may be joined to two further vertices, has a drawing with straight edges in the plane, with the path on one side of the line through these two vertices. |
| Proof of Theorem 1, planarity | `TopComb.isPlanarGraph_induce_iteratedFan` | proved | The graphs that arise from an edge by adding paths, all vertices of which are joined to the first two vertices of the path before, are planar. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.exists_isOrientedPlanar_digirth_acyclicSet` | [Lean file](../../lib/TopComb/Planar/AcyclicSets.lean) | [Audit](../../lib/Audit/PlanarAcyclicSets.lean) |
| `TopComb.sub_div_eq_ceil` | [Lean file](../../lib/TopComb/Planar/AcyclicSets.lean) | [Audit](../../lib/Audit/PlanarAcyclicSets.lean) |
| `TopComb.exists_isOrientedPlanar_digirth_three_acyclicSet` | [Lean file](../../lib/TopComb/Planar/AcyclicSets.lean) | [Audit](../../lib/Audit/PlanarAcyclicSets.lean) |
| `TopComb.not_forall_three_mul_div_five_le_card_acyclicSet` | [Lean file](../../lib/TopComb/Planar/AcyclicSets.lean) | [Audit](../../lib/Audit/PlanarAcyclicSets.lean) |
| `TopComb.exists_isOrientedPlanar_card_acyclicSet_le_four` | [Lean file](../../lib/TopComb/Planar/AcyclicSets.lean) | [Audit](../../lib/Audit/PlanarAcyclicSets.lean) |
| `TopComb.not_forall_mul_le_card_acyclicSet` | [Lean file](../../lib/TopComb/Planar/AcyclicSets.lean) | [Audit](../../lib/Audit/PlanarAcyclicSets.lean) |
| `TopComb.exists_isBasedDrawing_of_height` | [Lean file](../../lib/TopComb/Planar/IteratedFans.lean) | [Audit](../../lib/Audit/PlanarAcyclicSets.lean) |
| `TopComb.isPlanarGraph_induce_iteratedFan` | [Lean file](../../lib/TopComb/Planar/IteratedFans.lean) | [Audit](../../lib/Audit/PlanarAcyclicSets.lean) |

## Differences from the paper

An oriented planar graph has no loops and no two opposite arcs, and its underlying simple graph has
a drawing in the plane with continuous arcs as edges.

The digirth of a digraph without directed cycles is infinite.

The digraphs for all n are initial parts of one infinite digraph. If g - 1 does not divide n - 1,
then the last vertices form an incomplete path, where the paper adds isolated vertices.

The paper leaves open which two vertices of the last path are marked; here they are the first two.
The construction starts with a single vertex.

The paper names no number of vertices for which Conjecture 1 does not hold. The number 7 is the
smallest one that Theorem 1 gives.


## Not formalized

- The computer check of planar triangulations with at most ten vertices, which is a remark after the
  theorem.
- Problem 1 and Conjectures 2 and 3, which the paper states as open, and the lower bounds of other
  authors that the introduction quotes.

## Sources consulted

- arXiv:1504.06726v2 (full text)
