# Spectral gaps, missing faces and minimal degrees

Alan Lew, *Spectral gaps, missing faces and minimal degrees*, J. Combin. Theory Ser. A 169 (2020),
105127 (2018).

Source: arXiv:1807.01551; doi:10.1016/j.jcta.2019.105127 — https://arxiv.org/abs/1807.01551

Formalized in this collection; the authors of the paper were not involved.

A lower bound for the eigenvalues of the higher Laplacians in terms of the smallest degree of a
face. The lower bound for the spectral gaps (Theorem 1.1).

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `TopComb.Laplacian.hasSpectralBound_of_degree` | proved | If the missing faces have dimension at most d and every face of dimension k lies in at least δ faces of dimension k + 1, all eigenvalues in degree k are at least (d + 1)(δ + k + 1) − dn. |
| Theorem 1.2 (compare), a family of examples | `TopComb.Laplacian.hZero_of_degree_le_one` | proved-weaker | The independence complex of a graph on more than 2k + 2 vertices with all degrees at most one has no reduced homology in degree k. It is an application of Theorem 1.1. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Laplacian.hasSpectralBound_of_degree` | [Lean file](../../lib/TopComb/Laplacian/MissingFaces.lean) | [Audit](../../lib/Audit/CombinatorialLaplacian.lean) |
| `TopComb.Laplacian.hZero_of_degree_le_one` | [Lean file](../../lib/TopComb/Laplacian/Overview.lean) | [Audit](../../lib/Audit/CombinatorialLaplacian.lean) |

## Differences from the paper

δ is any lower bound for the degrees.


## Not formalized

- Theorem 1.2: the reduced homology vanishes in all degrees k > dn/(d + 1) − 1. It is the case δ = 0
  of Theorem 1.1, combined with the Hodge theorem, and is not a separate statement in Lean.
- Proposition 1.5: a family of complexes for which the bound is attained in all dimensions.
- Proposition 1.6: the flag complexes with equality in the top dimension.

## Sources consulted

- https://arxiv.org/abs/1807.01551v1 (full text; Theorems 1.1 and 1.2, Lemma 1.4, Propositions 1.5
  and 1.6)
