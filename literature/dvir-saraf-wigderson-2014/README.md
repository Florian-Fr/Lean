# Improved rank bounds for design matrices and a new proof of Kelly's theorem

Z. Dvir, S. Saraf, A. Wigderson, *Improved rank bounds for design matrices and a new proof of
Kelly's theorem*, Forum of Mathematics, Sigma 2, e4 (2014).

Source: arXiv:1211.0330 — https://arxiv.org/abs/1211.0330

Formalized in this collection; the authors of the paper were not involved.

Lower bounds for the rank of matrices whose columns have supports with small pairwise intersections,
with applications to configurations with many collinear triples. The rank bounds, the theorems of
Sylvester–Gallai type for lines and flats, the variation on Freiman's lemma, and monotone rigidity.

Formalization: lib/TopComb/Configuration; the embedding of finitely generated fields into the
complex numbers and matrix scaling are from the vendored library and TauCeti.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.3 | `TopComb.Configuration.IsDesign.div_le_rank` | proved | The printed bound, over every field of characteristic zero. |
| Theorem 1.3, second bound | `TopComb.Configuration.IsDesign.sub_le_rank` | proved | The printed bound. |
| Corollary 1.4 | `TopComb.Configuration.IsDesign.div_le_rank'` | proved | Stated with (q-1)t/k in place of q(q-1)t/k, which is stronger. |
| Theorem 1.5 | `TopComb.Configuration.IsDesign.sub_le_rank_of_columns` | proved | The printed bound n - 6mn²t³/k⁴ for k ≤ nt. |
| Corollary 1.6 | `TopComb.Configuration.IsDesign.sub_le_rank_of_columns'` | proved | Stated as n - 2n²t²/k², which is stronger for k ≤ nt. |
| Theorem 1.9 | `TopComb.Configuration.finrank_vectorSpan_add_one_lt` | proved | The affine dimension of a δ-SG configuration is less than 4/δ - 1; the paper has 12/δ. |
| Kelly's theorem | `TopComb.Configuration.coplanar_of_forall_exists_collinear` | proved | A finite set in which every line through two points contains a third point is coplanar. |
| Corollary 1.11 | `TopComb.Configuration.exists_subset_finrank_vectorSpan_lt` | proved | If δn² pairs are on special lines, at least δn of the points have an affine span of dimension less than 8/δ. |
| Theorem 1.14 (1) | `TopComb.Configuration.finrank_vectorSpan_le_of_ordinary` | proved | The bound O(k/δ) is given as k - 2 + 4k/δ. |
| Theorem 1.14 (2) | `TopComb.Configuration.finrank_vectorSpan_le_of_elementary` | proved | The bound C^k/δ is given as 5^(k-1) - 2 + 4·5^(k-1)/δ; the Lean statement has k + 1 points in place of k. |
| Theorem 1.16 | `TopComb.Configuration.finrank_vectorSpan_lt_of_collinear` | proved | The bound O(K²) is given as 26(K+1)² for the affine dimension. |
| Theorem 4.1 | `TopComb.Configuration.IsDesign.le_rank_of_card_le` | proved | The rank is at least k²/(t+1)², and this is at least k⁴/(n(t+1)³). |
| Corollary 4.4 | `TopComb.Configuration.IsDesign.isMonotonicallyRigid` | proved | Explicit constants; the entries need not be nonnegative. |
| Corollary 6.3 | `TopComb.Configuration.finrank_vectorSpan_lt_of_directions` | proved | A set with at most K\|A\| directions has affine dimension less than 26(K+1)². |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Configuration.IsDesign.div_le_rank` | [Lean file](../../lib/TopComb/Configuration/DesignMatrix.lean) | [Audit](../../lib/Audit/DesignMatrixConfigurations.lean) |
| `TopComb.Configuration.IsDesign.sub_le_rank` | [Lean file](../../lib/TopComb/Configuration/DesignMatrix.lean) | [Audit](../../lib/Audit/DesignMatrixConfigurations.lean) |
| `TopComb.Configuration.IsDesign.div_le_rank'` | [Lean file](../../lib/TopComb/Configuration/DesignMatrix.lean) | [Audit](../../lib/Audit/DesignMatrixConfigurations.lean) |
| `TopComb.Configuration.IsDesign.sub_le_rank_of_columns` | [Lean file](../../lib/TopComb/Configuration/DesignMatrix.lean) | [Audit](../../lib/Audit/DesignMatrixConfigurations.lean) |
| `TopComb.Configuration.IsDesign.sub_le_rank_of_columns'` | [Lean file](../../lib/TopComb/Configuration/DesignMatrix.lean) | [Audit](../../lib/Audit/DesignMatrixConfigurations.lean) |
| `TopComb.Configuration.finrank_vectorSpan_add_one_lt` | [Lean file](../../lib/TopComb/Configuration/SylvesterGallai.lean) | [Audit](../../lib/Audit/DesignMatrixConfigurations.lean) |
| `TopComb.Configuration.coplanar_of_forall_exists_collinear` | [Lean file](../../lib/TopComb/Configuration/SylvesterGallai.lean) | [Audit](../../lib/Audit/DesignMatrixConfigurations.lean) |
| `TopComb.Configuration.exists_subset_finrank_vectorSpan_lt` | [Lean file](../../lib/TopComb/Configuration/SylvesterGallai.lean) | [Audit](../../lib/Audit/DesignMatrixConfigurations.lean) |
| `TopComb.Configuration.finrank_vectorSpan_le_of_ordinary` | [Lean file](../../lib/TopComb/Configuration/Flats.lean) | [Audit](../../lib/Audit/DesignMatrixConfigurations.lean) |
| `TopComb.Configuration.finrank_vectorSpan_le_of_elementary` | [Lean file](../../lib/TopComb/Configuration/Flats.lean) | [Audit](../../lib/Audit/DesignMatrixConfigurations.lean) |
| `TopComb.Configuration.finrank_vectorSpan_lt_of_collinear` | [Lean file](../../lib/TopComb/Configuration/FreimanDimension.lean) | [Audit](../../lib/Audit/DesignMatrixConfigurations.lean) |
| `TopComb.Configuration.IsDesign.le_rank_of_card_le` | [Lean file](../../lib/TopComb/Configuration/DesignMatrix.lean) | [Audit](../../lib/Audit/DesignMatrixConfigurations.lean) |
| `TopComb.Configuration.IsDesign.isMonotonicallyRigid` | [Lean file](../../lib/TopComb/Configuration/DesignMatrix.lean) | [Audit](../../lib/Audit/DesignMatrixConfigurations.lean) |
| `TopComb.Configuration.finrank_vectorSpan_lt_of_directions` | [Lean file](../../lib/TopComb/Configuration/FreimanDimension.lean) | [Audit](../../lib/Audit/DesignMatrixConfigurations.lean) |

## Differences from the paper

All collinear triples with weights replace a system of triples from Latin squares.

The unspecified constants are explicit; several are smaller than in the paper.

Theorem 1.5 is proved with other weights, which give the constant 4 in place of 6.

In Corollary 4.4 the parameters of rigidity are in the order of Definition 4.3, the rank first.


## Not formalized

No omissions identified among the main results compared.

## Sources consulted

- https://arxiv.org/abs/1211.0330
