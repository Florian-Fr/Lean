# Order complexes of noncomplemented lattices are nonevasive

Dmitry N. Kozlov, *Order complexes of noncomplemented lattices are nonevasive*, MSRI preprint
1997-040.

Source: arXiv:math/9704225 — https://arxiv.org/abs/math/9704225

Formalized in this collection; the authors of the paper were not involved.

If some element of a finite lattice has no complement, the order complex of the lattice without its
least and greatest elements is nonevasive, and in particular collapsible. More generally this holds
for a lattice without the complements of one element. Theorem 2.4 with its algorithmic form, and the
statements of the abstract.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 2.4 | `TopComb.Nerve.isNonevasive_orderComplex_not_isCompl` | proved | For an element x of a finite lattice, different from 0 and 1, the order complex of the proper elements that are not complements of x is nonevasive. |
| Theorem 2.4, last clause | `TopComb.Nerve.collapsible_orderComplex_not_isCompl` | proved | This order complex is collapsible. |
| Note after Theorem 2.4 | `TopComb.Nerve.decidedWithin_isChain_not_isCompl` | proved | A strategy that asks about fewer elements than there are decides whether an unknown set of such elements is a chain. |
| Abstract, nonevasive | `TopComb.Nerve.isNonevasive_orderComplex_of_forall_not_isCompl` | proved | The proper part of a noncomplemented finite lattice has a nonevasive order complex. |
| Abstract, collapsible | `TopComb.Nerve.collapsible_orderComplex_of_forall_not_isCompl` | proved | The proper part of a noncomplemented finite lattice has a collapsible order complex. |
| Section 1, contractible | `TopComb.Nerve.contractibleSpace_orderComplex_of_forall_not_isCompl` | proved | The theorem of A. Björner that this order complex is contractible. |
| Section 1, Möbius function | `TopComb.mu_bot_top_eq_zero_of_forall_not_isCompl` | proved | The Möbius number of a noncomplemented finite lattice is 0. |
| Theorem 2.4, larger sets | `TopComb.Nerve.isNonevasive_fullSub_of_sup_eq_top` | proved | The complements of x can be removed together with any further elements whose join with x is 1. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Nerve.isNonevasive_orderComplex_not_isCompl` | [Lean file](../../lib/TopComb/Evasive/NoncomplementedLattice.lean) | [Audit](../../lib/Audit/NoncomplementedLattice.lean) |
| `TopComb.Nerve.collapsible_orderComplex_not_isCompl` | [Lean file](../../lib/TopComb/Evasive/NoncomplementedLattice.lean) | [Audit](../../lib/Audit/NoncomplementedLattice.lean) |
| `TopComb.Nerve.decidedWithin_isChain_not_isCompl` | [Lean file](../../lib/TopComb/Evasive/NoncomplementedLattice.lean) | [Audit](../../lib/Audit/NoncomplementedLattice.lean) |
| `TopComb.Nerve.isNonevasive_orderComplex_of_forall_not_isCompl` | [Lean file](../../lib/TopComb/Evasive/NoncomplementedLattice.lean) | [Audit](../../lib/Audit/NoncomplementedLattice.lean) |
| `TopComb.Nerve.collapsible_orderComplex_of_forall_not_isCompl` | [Lean file](../../lib/TopComb/Evasive/NoncomplementedLattice.lean) | [Audit](../../lib/Audit/NoncomplementedLattice.lean) |
| `TopComb.Nerve.contractibleSpace_orderComplex_of_forall_not_isCompl` | [Lean file](../../lib/TopComb/Evasive/NoncomplementedLattice.lean) | [Audit](../../lib/Audit/NoncomplementedLattice.lean) |
| `TopComb.mu_bot_top_eq_zero_of_forall_not_isCompl` | [Lean file](../../lib/TopComb/PosetHomology/CrapoComplementation.lean) | [Audit](../../lib/Audit/NoncomplementedLattice.lean) |
| `TopComb.Nerve.isNonevasive_fullSub_of_sup_eq_top` | [Lean file](../../lib/TopComb/Evasive/Lattice.lean) | [Audit](../../lib/Audit/NoncomplementedLattice.lean) |

## Differences from the paper

The proof removes the elements in one explicit order, in place of an induction over lattices.


## Not formalized

- The homotopy complementation formula, which is quoted in the introduction.

## Sources consulted

- arXiv:math/9704225v1 (full text)
