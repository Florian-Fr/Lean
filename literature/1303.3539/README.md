# A short proof of Kneser's addition theorem for abelian groups

Matt DeVos, *A short proof of Kneser's addition theorem for abelian groups*, arXiv (2013).

Source: arXiv:1303.3539 — https://arxiv.org/abs/1303.3539

Formalized in this collection; the authors of the paper were not involved.

For finite nonempty subsets A and B of an abelian group the sumset A + B has at least |A + K| + |B +
K| - |K| elements, where K is the stabilizer of A + B. The proof is based on an argument with
intersections and unions. Theorem 1, the only theorem of the paper.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.kneser_addition_theorem` | proved | For finite nonempty subsets A and B of an abelian group and K = {g : g + A + B = A + B}, the sumset A + B has at least \|A + K\| + \|B + K\| - \|K\| elements. |
| Theorem 1, the stabilizer as a subgroup | `TopComb.ncard_add_stabilizer_add_ncard_add_stabilizer_le` | proved | The same inequality with the stabilizer subgroup of the action by translations. |
| Theorem 1, a consequence | `TopComb.ncard_add_ncard_le_ncard_add_add_card_stabilizer` | proved | \|A\| + \|B\| ≤ \|A + B\| + \|K\|. |
| Finiteness of the stabilizer | `TopComb.finite_stabilizer_add` | proved | The stabilizer of the sum of two finite nonempty sets is finite. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.kneser_addition_theorem` | [Lean file](../../lib/TopComb/AdditiveCombinatorics/KneserAdditionTheorem.lean) | [Audit](../../lib/Audit/KneserAdditionTheorem.lean) |
| `TopComb.ncard_add_stabilizer_add_ncard_add_stabilizer_le` | [Lean file](../../lib/TopComb/AdditiveCombinatorics/KneserAdditionTheorem.lean) | [Audit](../../lib/Audit/KneserAdditionTheorem.lean) |
| `TopComb.ncard_add_ncard_le_ncard_add_add_card_stabilizer` | [Lean file](../../lib/TopComb/AdditiveCombinatorics/KneserAdditionTheorem.lean) | [Audit](../../lib/Audit/KneserAdditionTheorem.lean) |
| `TopComb.finite_stabilizer_add` | [Lean file](../../lib/TopComb/AdditiveCombinatorics/KneserAdditionTheorem.lean) | [Audit](../../lib/Audit/KneserAdditionTheorem.lean) |

## Differences from the paper

The sets A + K and B + K replace the passage to the quotient by K, so that the proof stays in one
group.

The induction is on |A + B|, then on 2|A + B| - |A| - |B|, then on |A|.


## Not formalized

No omissions identified among the main results compared.

## Sources consulted

- arXiv:1303.3539v1 (full text)
