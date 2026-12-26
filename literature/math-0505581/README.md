# A short proof of Reisner’s theorem on Cohen–Macaulay simplicial complexes

Silvano Baggio, *A short proof of Reisner’s theorem on Cohen–Macaulay simplicial complexes*, arXiv
preprint (2005).

Source: arXiv:math/0505581 — https://arxiv.org/abs/math/0505581

Formalized in this collection; the authors of the paper were not involved.

A proof of Reisner’s criterion with sheaves on the partially ordered set of faces. Reisner’s
criterion (Proposition 1.3).

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Proposition 1.3 (G. A. Reisner) | `TopComb.FaceRing.ringIsCohenMacaulay_stanleyReisnerRing_iff` | proved | The face ring of a complex on a finite vertex set over a field is a Cohen–Macaulay ring if and only if the reduced homology of the link of every face vanishes below its dimension. The empty face is included. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.FaceRing.ringIsCohenMacaulay_stanleyReisnerRing_iff` | [Lean file](../../lib/TopComb/FaceRing/CohenMacaulayRing.lean) | [Audit](../../lib/Audit/FaceRing.lean) |

## Differences from the paper

The paper uses sheaves on the partially ordered set of faces and hypercohomology. The proof in Lean
is a different one, with regular sequences and Koszul complexes.

The paper states the condition with cohomology, Lean with homology. Over a field they are
equivalent.


## Not formalized

- Proposition 2.1: for a pure complex whose proper links satisfy the condition, the modules Tor of
  the face ring in terms of the reduced cohomology of the complex.

## Sources consulted

- https://arxiv.org/abs/math/0505581v1 (full text; Propositions 1.3 and 2.1)
