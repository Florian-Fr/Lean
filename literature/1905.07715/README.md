# Plus minus analogues for affine Tverberg type results

Pavle V. M. Blagojević, Günter M. Ziegler, *Plus minus analogues for affine Tverberg type results*,
arXiv (2019).

Source: arXiv:1905.07715 — https://arxiv.org/abs/1905.07715

Formalized in this collection; the authors of the paper were not involved.

In the Tverberg plus minus theorem, a few chosen points get coefficients of the opposite sign in the
affine combinations that represent the common point. A projective transformation deduces this
theorem, and similar versions of further theorems on affine maps of simplices, from the usual ones.
Theorems 1.1 and 1.2, Corollary 1.3, the method of Section 2 and the further analogues named in the
introduction.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `TopComb.tverberg_plus_minus` | proved | The Tverberg plus minus theorem for every r ≥ 2, without an assumption of general position. |
| Theorem 1.2 | `TopComb.optimal_colored_tverberg_plus_minus` | proved | For a prime r and color classes of at most r - 1 vertices, the r faces have at most one vertex of each color. |
| Corollary 1.3 | `TopComb.tverberg_plus_minus_card_inter_le_one` | proved | For a prime r, each of the r faces has at most one vertex in the distinguished face and at most one vertex with nonpositive coefficient. |
| Section 2, the method | `TopComb.exists_isPlusMinusPartition` | proved | Every theorem that gives disjoint faces with some property and with intersecting images for all affine maps has a plus minus version. |
| Section 2, properties of the coefficients | `TopComb.exists_isPlusMinusPartition_of_weights` | proved | The same for properties of the faces and of the coefficients. |
| Introduction, generalized van Kampen–Flores theorem | `TopComb.van_kampen_flores_plus_minus` | proved | The plus minus version for prime powers r with bounded dimensions of the faces. |
| Introduction, weak colored Tverberg theorem | `TopComb.weak_colored_tverberg_plus_minus` | proved | The plus minus version for prime powers r and color classes of at most 2r - 1 vertices. |
| Introduction, balanced theorem | `TopComb.balanced_plus_minus` | proved | The plus minus version of the admissible-prescribable balanced theorem for prime powers r. |
| Introduction, equal barycentric coordinates | `TopComb.equal_barycentric_plus_minus` | proved | The plus minus version of a theorem of Soberón: after multiplication by a separating affine function, the coefficients depend only on the color. |
| Remark after Theorem 1.1, signs | `TopComb.IsPlusMinusPartition.exists_mem_and_sign_of_strongGenPos` | proved | For points in strong general position all coefficients are nonzero and have the expected signs. |
| Remark after Theorem 1.1, uniqueness | `TopComb.IsPlusMinusPartition.eq_of_strongGenPos` | proved | For points in strong general position the affine hulls of the images of the faces have only one common point. |
| The balanced theorem for continuous maps | `TopComb.topPrescribableAt_of_balanced` | proved | The theorem of Jojić, Vrećica and Živaljević for prime powers, on which the plus minus version rests. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.tverberg_plus_minus` | [Lean file](../../lib/TopComb/Tverberg/PlusMinus/Main.lean) | [Audit](../../lib/Audit/TverbergPlusMinus.lean) |
| `TopComb.optimal_colored_tverberg_plus_minus` | [Lean file](../../lib/TopComb/Tverberg/PlusMinus/Main.lean) | [Audit](../../lib/Audit/TverbergPlusMinus.lean) |
| `TopComb.tverberg_plus_minus_card_inter_le_one` | [Lean file](../../lib/TopComb/Tverberg/PlusMinus/Main.lean) | [Audit](../../lib/Audit/TverbergPlusMinus.lean) |
| `TopComb.exists_isPlusMinusPartition` | [Lean file](../../lib/TopComb/Tverberg/PlusMinus/Transfer.lean) | [Audit](../../lib/Audit/TverbergPlusMinus.lean) |
| `TopComb.exists_isPlusMinusPartition_of_weights` | [Lean file](../../lib/TopComb/Tverberg/PlusMinus/Transfer.lean) | [Audit](../../lib/Audit/TverbergPlusMinus.lean) |
| `TopComb.van_kampen_flores_plus_minus` | [Lean file](../../lib/TopComb/Tverberg/PlusMinus/Analogues.lean) | [Audit](../../lib/Audit/TverbergPlusMinus.lean) |
| `TopComb.weak_colored_tverberg_plus_minus` | [Lean file](../../lib/TopComb/Tverberg/PlusMinus/Analogues.lean) | [Audit](../../lib/Audit/TverbergPlusMinus.lean) |
| `TopComb.balanced_plus_minus` | [Lean file](../../lib/TopComb/Tverberg/PlusMinus/Analogues.lean) | [Audit](../../lib/Audit/TverbergPlusMinus.lean) |
| `TopComb.equal_barycentric_plus_minus` | [Lean file](../../lib/TopComb/Tverberg/PlusMinus/Analogues.lean) | [Audit](../../lib/Audit/TverbergPlusMinus.lean) |
| `TopComb.IsPlusMinusPartition.exists_mem_and_sign_of_strongGenPos` | [Lean file](../../lib/TopComb/Tverberg/PlusMinus/GeneralPosition.lean) | [Audit](../../lib/Audit/TverbergPlusMinus.lean) |
| `TopComb.IsPlusMinusPartition.eq_of_strongGenPos` | [Lean file](../../lib/TopComb/Tverberg/PlusMinus/GeneralPosition.lean) | [Audit](../../lib/Audit/TverbergPlusMinus.lean) |
| `TopComb.topPrescribableAt_of_balanced` | [Lean file](../../lib/TopComb/Prescribable/BalancedPrimePower.lean) | [Audit](../../lib/Audit/TverbergPlusMinus.lean) |

## Differences from the paper

The paper names the further analogues without a statement; the formal statements are those that the
method of Section 2 gives.

In Corollary 1.3 the faces are chosen such that all coefficients are nonzero.

The remark on strict signs assumes algebraically independent coordinates; the formal statements
assume strong general position, the property that the proof uses.

The dimension d = 0 and an empty distinguished face are included.


## Not formalized

- The implication from algebraically independent coordinates to strong general position.

## Sources consulted

- arXiv:1905.07715v2 (full text)
