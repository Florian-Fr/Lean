# Configuration spaces and braid groups on graphs in robotics

Robert Ghrist, *Configuration spaces and braid groups on graphs in robotics*, arXiv preprint (1999).

Source: arXiv:math/9905023 — https://arxiv.org/abs/math/9905023

Formalized in this collection; the authors of the paper were not involved.

Configuration spaces of distinct labeled points on a graph are aspherical, and their dimension up to
homotopy is bounded by the number of essential vertices. Asphericity (Theorem 3.1), torsion-freeness
of the pure braid groups (Corollary 3.2), the homological form of the dimension bound (Theorem 3.3),
and the case of a star (Proposition 4.1).

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 3.1 and Corollary 2.4 | `TopComb.Multigraph.subsingleton_homotopyGroup_configuration` | proved | The homotopy groups of the space of n ordered points on a finite graph vanish in all degrees above one, at every base point. |
| Theorem 3.1, unordered points | `TopComb.Multigraph.subsingleton_homotopyGroup_unordered` | proved | The same for the space of n unordered points. |
| Corollary 3.2 and Theorem 2.5 | `TopComb.Multigraph.pureBraid_eq_one_of_isOfFinOrder` | proved | The pure braid groups of a finite graph are torsion-free. |
| Corollary 3.2, braid groups | `TopComb.Multigraph.BraidGroup.eq_one_of_isOfFinOrder` | proved | The braid groups of a finite graph are torsion-free. |
| Theorem 3.3 (compare), homology | `TopComb.Multigraph.isZero_singularHomology_configuration_of_degree` | proved-weaker | For a connected graph with V ≥ 1 essential vertices the homology of the space of n ordered points vanishes in all degrees above V and above n, with arbitrary coefficients. The paper gives a deformation retraction to a subcomplex of dimension V. |
| Theorem 3.3 (compare), group homology | `TopComb.Multigraph.isZero_groupHomology_pureBraidGroup` | proved-weaker | The homology of the pure braid group vanishes in the same degrees. |
| Theorem 3.3, one essential vertex | `TopComb.Multigraph.exists_homotopyEquiv_sphereBouquet_ordered` | proved-weaker | For V = 1 the space is homotopy equivalent to a wedge of circles. |
| Proposition 4.1 | `TopComb.Multigraph.nonempty_homotopyEquiv_configuration_star_of_le` | proved | The space of n ≥ 2 ordered points on a star with K ≥ 3 edges is homotopy equivalent to a wedge of 1 + (nK − 2n − K + 1)(n + K − 2)!/(K − 1)! circles. |
| Proposition 4.1, free groups | `TopComb.Multigraph.exists_pureBraidGroup_mulEquiv_freeGroup` | proved | The pure braid group of a graph with one essential vertex is free. Its rank is one minus the Euler characteristic of the configuration space. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Multigraph.subsingleton_homotopyGroup_configuration` | [Lean file](../../lib/TopComb/GraphBraid/ConfigurationAspherical.lean) | [Audit](../../lib/Audit/GraphBraid.lean) |
| `TopComb.Multigraph.subsingleton_homotopyGroup_unordered` | [Lean file](../../lib/TopComb/GraphBraid/ConfigurationAspherical.lean) | [Audit](../../lib/Audit/GraphBraid.lean) |
| `TopComb.Multigraph.pureBraid_eq_one_of_isOfFinOrder` | [Lean file](../../lib/TopComb/GraphBraid/ConfigurationAspherical.lean) | [Audit](../../lib/Audit/GraphBraid.lean) |
| `TopComb.Multigraph.BraidGroup.eq_one_of_isOfFinOrder` | [Lean file](../../lib/TopComb/GraphBraid/BraidGroup.lean) | [Audit](../../lib/Audit/GraphBraid.lean) |
| `TopComb.Multigraph.isZero_singularHomology_configuration_of_degree` | [Lean file](../../lib/TopComb/GraphBraid/DegreeTwo.lean) | [Audit](../../lib/Audit/GraphBraid.lean) |
| `TopComb.Multigraph.isZero_groupHomology_pureBraidGroup` | [Lean file](../../lib/TopComb/GraphBraid/UnorderedLeaves.lean) | [Audit](../../lib/Audit/GraphBraid.lean) |
| `TopComb.Multigraph.exists_homotopyEquiv_sphereBouquet_ordered` | [Lean file](../../lib/TopComb/GraphBraid/OneVertex.lean) | [Audit](../../lib/Audit/GraphBraid.lean) |
| `TopComb.Multigraph.nonempty_homotopyEquiv_configuration_star_of_le` | [Lean file](../../lib/TopComb/GraphConfiguration/Star.lean) | [Audit](../../lib/Audit/GraphConfiguration.lean) |
| `TopComb.Multigraph.exists_pureBraidGroup_mulEquiv_freeGroup` | [Lean file](../../lib/TopComb/GraphBraid/OneVertex.lean) | [Audit](../../lib/Audit/GraphBraid.lean) |

## Differences from the paper

An essential vertex is a vertex of degree at least three. Graphs may have loops and multiple edges.

The paper is an announcement with sketches of proofs that cut the graph open to a tree. Lean uses a
cubical model in which the links are flag complexes. The bound for the homology goes back to J.
Świątkowski.


## Not formalized

- Theorems 2.6 and 3.3 as deformation retractions to a subcomplex of dimension V.
- Theorem 2.3 on the subsets of the configuration space of a tree.
- Conjecture 3.4 on presentations of the braid groups of trees by commutators.

## Sources consulted

- https://arxiv.org/abs/math/9905023v1 (full text; Theorems 2.3, 2.5, 2.6, 3.1 and 3.3, Corollaries
  2.4 and 3.2, Conjecture 3.4, Proposition 4.1)
