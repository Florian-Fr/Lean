# Rigidity and the lower bound theorem for doubly Cohen–Macaulay complexes

Eran Nevo, *Rigidity and the lower bound theorem for doubly Cohen–Macaulay complexes*, Discrete and
Computational Geometry 39 (2008), no. 1–3, 411–418 (2005).

Source: arXiv:math/0505334 — https://arxiv.org/abs/math/0505334

Formalized in this collection; the authors of the paper were not involved.

A complex is doubly Cohen–Macaulay if it is Cohen–Macaulay and remains so, in the same dimension,
after the removal of any vertex. The paper proves that the graphs of these complexes are generically
rigid. Hence the lower bound inequalities that Barnette proved for polytopes hold for all doubly
Cohen–Macaulay complexes. The proof decomposes the complex into minimal cycles in the sense of
Fogelsanger. Theorems 1.2, 1.3, 2.1, 2.2 and 3.4, Corollaries 1.4, 3.5 and 3.6 and Lemma 3.3.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.2 | `TopComb.DoublyCohenMacaulay.IsDoublyCohenMacaulay.exists_isMSequence` | proved | The numbers g_0, g_1, g_2 of a finite doubly Cohen–Macaulay complex of dimension at least two form an M-sequence. |
| Theorem 1.3 | `TopComb.DoublyCohenMacaulay.IsDoublyCohenMacaulay.genericallyRigid` | proved | The graph of a finite doubly Cohen–Macaulay complex of dimension d − 1 is generically d-rigid for d ≥ 3. |
| Corollary 1.4, faces below the top dimension | `TopComb.DoublyCohenMacaulay.IsDoublyCohenMacaulay.choose_mul_faceCount_zero_le` | proved | A doubly Cohen–Macaulay complex of dimension d − 1 with n vertices has at least C(d, i) n − C(d + 1, i + 1) i faces of dimension i for 1 ≤ i ≤ d − 2. |
| Corollary 1.4, facets | `TopComb.DoublyCohenMacaulay.IsDoublyCohenMacaulay.mul_faceCount_zero_le_facets` | proved | It has at least (d − 1) n − (d + 1)(d − 2) facets. |
| Theorem 2.1 | `TopComb.DoublyCohenMacaulay.IsDoublyCohenMacaulay.eventually_injOn_mul` | proved | In the face ring of a doubly Cohen–Macaulay complex modulo d generic linear forms, the multiplication by the sum of the variables is injective from degree one to degree two. |
| Theorem 2.1, rigidity and the face ring | `TopComb.DoublyCohenMacaulay.injOn_mul_of_isRigidOn` | proved | The multiplication is injective whenever the coefficients of the linear forms give an infinitesimally rigid framework of the graph. |
| Theorem 2.2, Fogelsanger | `TopComb.DoublyCohenMacaulay.IsSpannedBy.genericallyRigid` | proved | For d ≥ 3 the graph of a minimal cycle complex of dimension d − 1 with coefficients in a commutative ring is generically d-rigid. |
| Theorem 2.2 for chains | `TopComb.Rigidity.IsMinimalCycleChain.genericallyRigid` | proved | The graph of a minimal cycle on sets with d ≥ 3 elements is generically d-rigid. |
| Theorem 2.3, Asimov and Roth | `TopComb.Rigidity.GenericallyRigid.union` | proved | Two generically d-rigid graphs with at least d common vertices have a generically d-rigid union. |
| Section 3, links | `TopComb.DoublyCohenMacaulay.IsDoublyCohenMacaulay.link_singleton` | proved | The links of the vertices of a doubly Cohen–Macaulay complex are doubly Cohen–Macaulay. |
| Section 3, example | `TopComb.DoublyCohenMacaulay.isDoublyCohenMacaulay_simplexBoundary` | proved | Boundaries of simplices are doubly Cohen–Macaulay. |
| Lemma 3.3 | `TopComb.DoublyCohenMacaulay.isMinimalCycleChain_sub_cone` | proved | If s is a minimal cycle, c a minimal chain with boundary s and v a vertex outside c, then c − v ∗ s is a minimal cycle. |
| Theorem 3.4 | `TopComb.DoublyCohenMacaulay.IsDoublyCohenMacaulay.exists_decomposition` | proved | A doubly Cohen–Macaulay complex is a union of minimal cycle complexes such that each one after the first has a facet in common with an earlier one, and any of them can be taken to be the first. |
| Corollary 3.5 | `TopComb.DoublyCohenMacaulay.IsDoublyCohenMacaulay.exists_minimalCycle_mvPolynomial` | proved | A doubly Cohen–Macaulay complex is spanned by one minimal cycle whose coefficients are linear forms in variables. |
| Corollary 3.6 | `TopComb.DoublyCohenMacaulay.IsDoublyCohenMacaulay.exists_nowhere_zero_flow` | proved | A complex that is doubly Cohen–Macaulay over the rational numbers has an integral cycle with a nonzero coefficient at each facet. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.DoublyCohenMacaulay.IsDoublyCohenMacaulay.exists_isMSequence` | [Lean file](../../lib/TopComb/DoublyCohenMacaulay/LowerBound.lean) | [Audit](../../lib/Audit/DoublyCohenMacaulay.lean) |
| `TopComb.DoublyCohenMacaulay.IsDoublyCohenMacaulay.genericallyRigid` | [Lean file](../../lib/TopComb/DoublyCohenMacaulay/Decomposition.lean) | [Audit](../../lib/Audit/DoublyCohenMacaulay.lean) |
| `TopComb.DoublyCohenMacaulay.IsDoublyCohenMacaulay.choose_mul_faceCount_zero_le` | [Lean file](../../lib/TopComb/DoublyCohenMacaulay/LowerBound.lean) | [Audit](../../lib/Audit/DoublyCohenMacaulay.lean) |
| `TopComb.DoublyCohenMacaulay.IsDoublyCohenMacaulay.mul_faceCount_zero_le_facets` | [Lean file](../../lib/TopComb/DoublyCohenMacaulay/LowerBound.lean) | [Audit](../../lib/Audit/DoublyCohenMacaulay.lean) |
| `TopComb.DoublyCohenMacaulay.IsDoublyCohenMacaulay.eventually_injOn_mul` | [Lean file](../../lib/TopComb/DoublyCohenMacaulay/LowerBound.lean) | [Audit](../../lib/Audit/DoublyCohenMacaulay.lean) |
| `TopComb.DoublyCohenMacaulay.injOn_mul_of_isRigidOn` | [Lean file](../../lib/TopComb/DoublyCohenMacaulay/LowerBound.lean) | [Audit](../../lib/Audit/DoublyCohenMacaulay.lean) |
| `TopComb.DoublyCohenMacaulay.IsSpannedBy.genericallyRigid` | [Lean file](../../lib/TopComb/DoublyCohenMacaulay/Decomposition.lean) | [Audit](../../lib/Audit/DoublyCohenMacaulay.lean) |
| `TopComb.Rigidity.IsMinimalCycleChain.genericallyRigid` | [Lean file](../../lib/TopComb/Rigidity/MinimalCyclesCoefficients.lean) | [Audit](../../lib/Audit/DoublyCohenMacaulay.lean) |
| `TopComb.Rigidity.GenericallyRigid.union` | [Lean file](../../lib/TopComb/Rigidity/Generically.lean) | [Audit](../../lib/Audit/DoublyCohenMacaulay.lean) |
| `TopComb.DoublyCohenMacaulay.IsDoublyCohenMacaulay.link_singleton` | [Lean file](../../lib/TopComb/DoublyCohenMacaulay/Basic.lean) | [Audit](../../lib/Audit/DoublyCohenMacaulay.lean) |
| `TopComb.DoublyCohenMacaulay.isDoublyCohenMacaulay_simplexBoundary` | [Lean file](../../lib/TopComb/DoublyCohenMacaulay/Basic.lean) | [Audit](../../lib/Audit/DoublyCohenMacaulay.lean) |
| `TopComb.DoublyCohenMacaulay.isMinimalCycleChain_sub_cone` | [Lean file](../../lib/TopComb/DoublyCohenMacaulay/Basic.lean) | [Audit](../../lib/Audit/DoublyCohenMacaulay.lean) |
| `TopComb.DoublyCohenMacaulay.IsDoublyCohenMacaulay.exists_decomposition` | [Lean file](../../lib/TopComb/DoublyCohenMacaulay/Decomposition.lean) | [Audit](../../lib/Audit/DoublyCohenMacaulay.lean) |
| `TopComb.DoublyCohenMacaulay.IsDoublyCohenMacaulay.exists_minimalCycle_mvPolynomial` | [Lean file](../../lib/TopComb/DoublyCohenMacaulay/Decomposition.lean) | [Audit](../../lib/Audit/DoublyCohenMacaulay.lean) |
| `TopComb.DoublyCohenMacaulay.IsDoublyCohenMacaulay.exists_nowhere_zero_flow` | [Lean file](../../lib/TopComb/DoublyCohenMacaulay/Decomposition.lean) | [Audit](../../lib/Audit/DoublyCohenMacaulay.lean) |

## Differences from the paper

The coefficients of the homology may be any nontrivial commutative ring in place of a field.

Theorem 1.2 is proved for dimension at least two and Theorem 3.4 for all dimensions.

Theorem 3.4 is proved with minimal cycles through pairs of neighboring facets, and Theorem 1.3 is
derived from Corollary 3.5 and Theorem 2.2.

Theorem 1.2 is proved with the count of the edges and the characterization of the M-sequences of
length two.

The rigidity holds over every infinite field, in particular over the real numbers.


## Not formalized

- Lemma 3.2 on ear decompositions of graphs, which is replaced by a direct argument.
- The remark on hyperconnectivity after Theorem 2.3, and the last lemma on unions of weak Lefschetz
  complexes, which is quoted from unpublished work.

## Sources consulted

- arXiv:math/0505334v2 (full text)
