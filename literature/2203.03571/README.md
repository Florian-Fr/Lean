# A Unified View on the Functorial Nerve Theorem and its Variations

Ulrich Bauer, Michael Kerber, Fabian Roll, Alexander Rolle, *A Unified View on the Functorial Nerve
Theorem and its Variations*, Expositiones Mathematicae (2023).

Source: arXiv:2203.03571 — https://arxiv.org/abs/2203.03571

Formalized in this collection; the authors of the paper were not involved.

A unified functorial nerve theorem for open and closed covers, with weak, homotopy and homological
variants. The functorial consequence of Theorem 5.9(1a, 2a) for good open covers of paracompact
spaces.

Formalization: TopComb library (lib/TopComb/Nerve/CoverMorphism.lean), with the homotopy colimit of
lib/TopComb/Nerve.

**Review status:** Statement-level comparison; the differences listed here are confirmed by the
maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 5.9(1a, 2a), functorial consequence | `TopComb.Nerve.CoverMorphism.onNerve_homotopyEquiv_iff` | proved-weaker | For a map of good open covers (nonempty members, contractible nonempty finite intersections) of paracompact normal spaces, the induced map of nerves is a homotopy equivalence iff the underlying map is. |
| Independence of the index map | `TopComb.Nerve.CoverMorphism.onNerve_homotopic` | proved | Two cover morphisms with the same underlying map induce homotopic maps of nerves (the contiguity remark before Definition 1.1). |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Nerve.CoverMorphism.onNerve_homotopyEquiv_iff` | [Lean file](../../lib/TopComb/Nerve/CoverMorphism.lean) | [Audit](../../lib/Audit/Literature.lean) |
| `TopComb.Nerve.CoverMorphism.onNerve_homotopic` | [Lean file](../../lib/TopComb/Nerve/CoverMorphism.lean) | [Audit](../../lib/Audit/Literature.lean) |

## Differences from the paper

The printed theorem is about the maps from the blowup complex; Lean uses the repository's Hatcher
homotopy colimit, and the equivalence follows from naturality and 2-out-of-3. The statement is a
functorial consequence of Theorem 5.9(1a, 2a), not the printed statement itself.

Paracompact and normal spaces replace paracompact Hausdorff spaces (at least as general); members
are nonempty, and each index type lies in the universe of its space. Cover morphisms are pairs (f,
φ) with f carried by φ, as in Definitions 1.1–1.2.


## Not formalized

- The weak-equivalence halves of 1(a) and 2(a), the closed covers of 1(b), the homological version
  2(b) and the identification with the blowup model are not formalized.

## Sources consulted

- https://arxiv.org/abs/2203.03571 (TeX e-print: Definitions 1.1–1.2, §2.2 and Theorem 5.9 (the
  Unified Nerve Theorem); read on 2026-12-21)
- Bibliography of arXiv:2309.16648 (journal reference)
