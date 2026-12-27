# A Tverberg type theorem for matroids

Imre Bárány, Gil Kalai, Roy Meshulam, *A Tverberg type theorem for matroids*, A Journey Through
Discrete Mathematics: A Tribute to Jiří Matoušek, Springer (2017).

Source: arXiv:1607.01599 — https://arxiv.org/abs/1607.01599

Formalized in this collection; the authors of the paper were not involved.

If a matroid of rank d + 1 has many disjoint bases, every continuous map of its complex of
independent sets to ℝ^d has many disjoint independent sets whose images have a common point. Theorem
1, Claim 2 and Corollary 3.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.sqrt_disjointBaseNumber_div_four_le` | proved | The topological Tverberg number of a matroid of rank d + 1 with b disjoint bases is at least √b/4. |
| Theorem 1, a larger constant | `TopComb.sqrt_disjointBaseNumber_div_two_le` | proved | The same with √b/2. |
| Proof of Theorem 1, prime powers | `TopComb.exists_disjoint_indep_images_meet` | proved | For a prime power q and q² disjoint bases there are q disjoint independent sets whose images have a common point. |
| Claim 2 | `TopComb.connGE_matroidDeletedJoin` | proved | The connectivity of the deleted join of matroids on the same set. |
| Corollary 3 | `TopComb.connGE_matroidDeletedJoin_of_disjoint_isBase` | proved | The connectivity of the deleted join of k copies of a matroid with b disjoint bases. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.sqrt_disjointBaseNumber_div_four_le` | [Lean file](../../lib/TopComb/Tverberg/MatroidTverberg.lean) | [Audit](../../lib/Audit/MatroidTverberg.lean) |
| `TopComb.sqrt_disjointBaseNumber_div_two_le` | [Lean file](../../lib/TopComb/Tverberg/MatroidTverberg.lean) | [Audit](../../lib/Audit/MatroidTverberg.lean) |
| `TopComb.exists_disjoint_indep_images_meet` | [Lean file](../../lib/TopComb/Tverberg/MatroidTverberg.lean) | [Audit](../../lib/Audit/MatroidTverberg.lean) |
| `TopComb.connGE_matroidDeletedJoin` | [Lean file](../../lib/TopComb/CohenMacaulay/MatroidDeletedJoin.lean) | [Audit](../../lib/Audit/MatroidTverberg.lean) |
| `TopComb.connGE_matroidDeletedJoin_of_disjoint_isBase` | [Lean file](../../lib/TopComb/CohenMacaulay/MatroidDeletedJoin.lean) | [Audit](../../lib/Audit/MatroidTverberg.lean) |

## Differences from the paper

The proof uses a theorem of Volovikov in place of the theorem of Dold, so that all prime powers are
allowed.

The constant 1/2 replaces 1/4 in Theorem 1; the printed form is a consequence.


## Not formalized

- Conjecture 4 and the remarks on chessboard complexes.

## Sources consulted

- arXiv:1607.01599v2 (full text)
