# Spectral gaps of simplicial complexes without large missing faces

Alan Lew, *Spectral gaps of simplicial complexes without large missing faces*, Int. Math. Res. Not.
IMRN (2018), rny115 (2017).

Source: arXiv:1706.00358; doi:10.1093/imrn/rny115 — https://arxiv.org/abs/1706.00358

Formalized in this collection; the authors of the paper were not involved.

The eigenvalue bound of R. Aharoni, E. Berger and R. Meshulam for flag complexes extends to
complexes without large missing faces. The inequality between the spectral gaps in successive
degrees (Theorem 1.2) and the vanishing theorem (Theorem 1.3).

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.2 | `TopComb.Laplacian.HasSpectralBound.succ` | proved | (k − d + 1) μ_k ≥ (k + 1) μ_{k−1} − dn for a complex on n vertices whose missing faces have dimension at most d. |
| Theorem 1.2, iterated | `TopComb.Laplacian.HasSpectralBound.choose` | proved | The resulting lower bound for μ_k in terms of μ_{d−1}. |
| Theorem 1.3 | `TopComb.Laplacian.hZero_of_spectralBound` | proved | If μ_{d−1} > (1 − 1/C(k + 1, d)) n, the reduced real cohomology vanishes in the degrees d − 1, …, k. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Laplacian.HasSpectralBound.succ` | [Lean file](../../lib/TopComb/Laplacian/MissingFaces.lean) | [Audit](../../lib/Audit/CombinatorialLaplacian.lean) |
| `TopComb.Laplacian.HasSpectralBound.choose` | [Lean file](../../lib/TopComb/Laplacian/MissingFaces.lean) | [Audit](../../lib/Audit/CombinatorialLaplacian.lean) |
| `TopComb.Laplacian.hZero_of_spectralBound` | [Lean file](../../lib/TopComb/Laplacian/MissingFaces.lean) | [Audit](../../lib/Audit/CombinatorialLaplacian.lean) |

## Differences from the paper

The Lean statements allow weights on the vertices. The number of vertices is replaced by the sum of
the weights.


## Not formalized

- Theorem 1.6: a bound for the connectivity by a domination parameter of the complex, and
  Proposition 1.5 on this parameter.
- Theorem 1.7: a Hall type condition for colorful simplices.
- Theorems 1.9 and 1.10: colorful sets in general position in a matroid.

## Sources consulted

- https://arxiv.org/abs/1706.00358v1 (full text; Theorems 1.2, 1.3, 1.6, 1.7, 1.9 and 1.10,
  Proposition 1.5)
