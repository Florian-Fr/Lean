# Some examples of non-tidy spaces

Takahiro Matsushita, *Some examples of non-tidy spaces*, Mathematical Journal of Okayama University
59, 21–25 (2017).

Source: arXiv:1404.5848 — https://arxiv.org/abs/1404.5848

Formalized in this collection; the authors of the paper were not involved.

For every n ≥ 1 there is a free ℤ/2-space of Stiefel–Whitney height n and coindex 1. Theorems 1.1,
1.2 and 2.3.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `TopComb.Z2.exists_ht_eq_coind_eq_one` | proved | For every n ≥ 1 there is a compact Hausdorff free ℤ/2-space with height n and coindex 1. |
| Theorem 1.2 | `TopComb.Z2.ht_twistProd_sphere` | proved | ht (X ×_{ℤ/2} Sⁿ_b) = ht X + n for every Hausdorff free ℤ/2-space X. |
| Theorem 2.3 | `TopComb.Z2.coindexGE_two_iff` | proved | For a path-connected free ℤ/2-space, there is an equivariant map S² → X if and only if the fundamental group of the quotient has an element α with α² = 1 that does not come from X. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Z2.exists_ht_eq_coind_eq_one` | [Lean file](../../lib/TopComb/Index/NonTidySpaces.lean) | [Audit](../../lib/Audit/NonTidySpaces.lean) |
| `TopComb.Z2.ht_twistProd_sphere` | [Lean file](../../lib/TopComb/Index/TwistedProducts.lean) | [Audit](../../lib/Audit/NonTidySpaces.lean) |
| `TopComb.Z2.coindexGE_two_iff` | [Lean file](../../lib/TopComb/Index/NonTidySpaces.lean) | [Audit](../../lib/Audit/NonTidySpaces.lean) |

## Differences from the paper

The spaces are Hausdorff with a free continuous involution. The space Xₙ is shown to be compact and
Hausdorff; that it is a manifold is not stated.

In place of Lemma 2.2 (no torsion in the fundamental group of the quotient) the proof uses affine
models of the universal cover; Proposition 2.1 has no separate statement.


## Not formalized

- Proposition 2.1 and Lemma 2.2 as separate statements.

## Sources consulted

- https://arxiv.org/abs/1404.5848 (TeX source, Theorems 1.1, 1.2 and 2.3, Proposition 2.1, Lemma
  2.2)
