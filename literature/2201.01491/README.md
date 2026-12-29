# A Conjecture of Kozlov from the 1998 Proceedings of the American Mathematical Society: Non-Evasive Order Complexes and Generalizations of Non-Complemented Lattices

Jonathan David Farley, *A Conjecture of Kozlov from the 1998 Proceedings of the American
Mathematical Society: Non-Evasive Order Complexes and Generalizations of Non-Complemented Lattices*,
Preprint (2022).

Source: arXiv:2201.01491 — https://arxiv.org/abs/2201.01491

Formalized in this collection; the authors of the paper were not involved.

Let P be a finite poset with an element s such that every element has a join or a meet with s. A
further condition on joins with meets, conjectured to suffice by Kozlov, implies that the order
complex of P is non-evasive. Corollary 15 (the conjecture), Theorems 8 and 14, Lemmas 12 and 13, and
Theorem 3 for order complexes.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Corollary 15 | `TopComb.Nerve.isNonevasive_orderComplex_of_isLUB_or_isGLB` | proved | Let P be a finite poset with an element s such that s ∨ x or s ∧ x exists for all x, and such that (s ∧ y) ∨ x exists for all x < y for which s ∧ y exists and s ∧ x does not. Then the order complex of P is non-evasive. |
| Theorem 14 | `TopComb.Nerve.isNonevasive_orderComplex_of_isLUB_or_isGLB'` | proved | The dual form of Corollary 15. |
| Theorem 8 | `TopComb.Nerve.isNonevasive_orderComplex_of_isGLB_isLUB` | proved | The conclusion also holds if y ∧ (x ∨ s) exists for all x < y for which s ∧ y exists and s ∧ x does not. |
| Theorem 3 for order complexes | `TopComb.Nerve.isNonevasive_fullSub_of_forall_chain` | proved | The order complex of a finite poset is non-evasive if, for a set W and every chain σ in W, the elements outside W that are comparable to all of σ have a non-evasive order complex. |
| Lemma 12 | `TopComb.Nerve.HasJoinOrMeet.diff_singleton` | proved | The conditions remain valid after the removal of a minimal element among those not comparable to s. |
| Lemma 13 | `TopComb.Nerve.HasJoinOrMeet.comparable` | proved | The elements comparable to and different from r satisfy the conditions with r ∨ s in place of s. |
| Consequence of Corollary 15 | `TopComb.Nerve.collapsible_orderComplex_of_isLUB_or_isGLB` | proved | Under the conditions of Corollary 15 the order complex is collapsible. |
| Case of lattices | `TopComb.Nerve.isLUB_or_isGLB_not_isCompl` | proved | The conditions hold for the proper part of a lattice without the complements of an element. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Nerve.isNonevasive_orderComplex_of_isLUB_or_isGLB` | [Lean file](../../lib/TopComb/Evasive/PartialLattice.lean) | [Audit](../../lib/Audit/PartialLattice.lean) |
| `TopComb.Nerve.isNonevasive_orderComplex_of_isLUB_or_isGLB'` | [Lean file](../../lib/TopComb/Evasive/PartialLattice.lean) | [Audit](../../lib/Audit/PartialLattice.lean) |
| `TopComb.Nerve.isNonevasive_orderComplex_of_isGLB_isLUB` | [Lean file](../../lib/TopComb/Evasive/PartialLattice.lean) | [Audit](../../lib/Audit/PartialLattice.lean) |
| `TopComb.Nerve.isNonevasive_fullSub_of_forall_chain` | [Lean file](../../lib/TopComb/Evasive/PartialLattice.lean) | [Audit](../../lib/Audit/PartialLattice.lean) |
| `TopComb.Nerve.HasJoinOrMeet.diff_singleton` | [Lean file](../../lib/TopComb/Evasive/PartialLattice.lean) | [Audit](../../lib/Audit/PartialLattice.lean) |
| `TopComb.Nerve.HasJoinOrMeet.comparable` | [Lean file](../../lib/TopComb/Evasive/PartialLattice.lean) | [Audit](../../lib/Audit/PartialLattice.lean) |
| `TopComb.Nerve.collapsible_orderComplex_of_isLUB_or_isGLB` | [Lean file](../../lib/TopComb/Evasive/PartialLattice.lean) | [Audit](../../lib/Audit/PartialLattice.lean) |
| `TopComb.Nerve.isLUB_or_isGLB_not_isCompl` | [Lean file](../../lib/TopComb/Evasive/PartialLattice.lean) | [Audit](../../lib/Audit/PartialLattice.lean) |

## Differences from the paper

In the induction for Theorem 14 the distinction is whether r ∧ s exists; the paper distinguishes
whether r has a unique lower cover.

Theorem 3, a theorem of K. Baclawski for simplicial complexes, is proved for order complexes, the
case that Theorem 8 needs.

Dismantlability by irreducibles is replaced by the reduction along decreasing maps that is available
in the library.


## Not formalized

No omissions identified among the main results compared.

## Sources consulted

- arXiv:2201.01491v1 (full text)
