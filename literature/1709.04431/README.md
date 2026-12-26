# Local spectral expansion approach to high dimensional expanders part I: Descent of spectral gaps

Izhar Oppenheim, *Local spectral expansion approach to high dimensional expanders part I: Descent of
spectral gaps*, arXiv preprint (2017).

Source: arXiv:1709.04431 — https://arxiv.org/abs/1709.04431

Formalized in this collection; the authors of the paper were not involved.

Spectral gaps of the one-dimensional links of a simplicial complex give spectral gaps of all links
and of the higher Laplacians. The lower bound for the spectral gaps of the links (Theorem 1.4) and
its consequence for the real cohomology.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Lemma 4.1 (compare), one step for graphs | `TopComb.Laplacian.WeightedGraph.hasGap_of_local` | proved | If a connected weighted graph is a sum of weighted graphs indexed by its vertices that have gap at least μ, it has gap at least 2 − 1/μ. |
| Lemma 4.1, lower bound | `TopComb.Laplacian.hasGap_linkWeight_of_insert` | proved | One step from the links of the faces σ ∪ {v} to the link of σ. |
| Theorem 1.4 and Corollary 4.2, lower bound | `TopComb.Laplacian.hasGap_linkWeight_of_codim` | proved-weaker | If the links of dimension one have gap at least λ, the link of a face of dimension k has gap at least ((l + 1)λ − l)/(lλ − (l − 1)) with l = n − k − 2. |
| Corollary 6.1 (compare), step from the links to the Laplacian | `TopComb.Laplacian.hasSpectralBound_of_linkGap` | proved-weaker | A gap μ ≤ 1 of the links of the faces with k vertices gives the lower bound (k + 1)μ − k for the eigenvalues of the Laplacian in degree k. |
| Consequence for cohomology | `TopComb.Laplacian.hZero_of_codimTwo_gap` | proved | If the links of dimension one have gap larger than (n − 1)/n and all links of larger dimension are connected, the reduced real cohomology vanishes in all degrees below n. This combines the theorem with Garland’s method. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Laplacian.WeightedGraph.hasGap_of_local` | [Lean file](../../lib/TopComb/Laplacian/TricklingDown.lean) | [Audit](../../lib/Audit/CombinatorialLaplacian.lean) |
| `TopComb.Laplacian.hasGap_linkWeight_of_insert` | [Lean file](../../lib/TopComb/Laplacian/TricklingDown.lean) | [Audit](../../lib/Audit/CombinatorialLaplacian.lean) |
| `TopComb.Laplacian.hasGap_linkWeight_of_codim` | [Lean file](../../lib/TopComb/Laplacian/TricklingDown.lean) | [Audit](../../lib/Audit/CombinatorialLaplacian.lean) |
| `TopComb.Laplacian.hasSpectralBound_of_linkGap` | [Lean file](../../lib/TopComb/Laplacian/Garland.lean) | [Audit](../../lib/Audit/CombinatorialLaplacian.lean) |
| `TopComb.Laplacian.hZero_of_codimTwo_gap` | [Lean file](../../lib/TopComb/Laplacian/TricklingDown.lean) | [Audit](../../lib/Audit/CombinatorialLaplacian.lean) |

## Differences from the paper

The weight of the faces is balanced: the weight of a face is the sum of the weights of the faces one
dimension larger that contain it. This agrees with the weights of the paper up to factors that
depend only on the dimension.

The spectral gap of a graph is defined by the inequality for functions with mean zero.


## Not formalized

- The upper bound for the largest eigenvalue in Theorem 1.4.
- Theorem 1.5 on partite complexes.
- Corollary 6.1 with upper bounds, and Corollaries 6.3 and 6.4.

## Sources consulted

- https://arxiv.org/abs/1709.04431v1 (full text; Definition 1.2, Theorems 1.4 and 1.5, Lemma 4.1,
  Corollaries 4.2, 6.1, 6.3 and 6.4)
