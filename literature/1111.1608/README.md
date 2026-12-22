# Computational topology of equipartitions by hyperplanes

Rade T. Živaljević, *Computational topology of equipartitions by hyperplanes*, Topological Methods
in Nonlinear Analysis 45(1), 63–90 (2015).

Source: arXiv:1111.1608 — https://arxiv.org/abs/1111.1608

Formalized in this collection; the authors of the paper were not involved.

Computes the equipartition dimension Δ(4·2ᵏ+1, 2) = 6·2ᵏ+2 for two hyperplanes and the underlying
nonexistence of a 𝔻₈-equivariant map. Theorem 2.1, the value (2.2) and the nonexistence part of
Theorem 2.3.

Formalization: TopComb library (lib/TopComb/MassPartition/DihedralPowers.lean), from the degree
theorem of the package 1502.02975; the conclusions are credited to the paper, the proof is by
another route.

**Review status:** Statement-level comparison; the differences listed here are confirmed by the
maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 2.1 | `TopComb.MassPartition.massEquipart_four_pow_add_one` | proved | Any 4·2ᵏ+1 masses in ℝ^{6·2ᵏ+2} admit an equipartition by two hyperplanes. |
| (2.2) | `TopComb.MassPartition.massDelta_four_pow_add_one` | proved | Δ(4·2ᵏ+1, 2) = 6·2ᵏ+2, with Δ taken over masses (finite hyperplane-null Borel measures). |
| Theorem 2.3 (nonexistence of the equivariant map) | `TopComb.Dihedral.not_exists_orthant_sphere_map` | proved | There is no continuous map (S^d)² → S(W^{⊕j}), d = 6·2ᵏ+2, j = 4·2ᵏ+1, equivariant for the printed generators α(x,y) = (−x,y), β(x,y) = (x,−y), γ(x,y) = (y,x) of 𝔻₈, where W is the reduced permutation representation on the four orthants. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.MassPartition.massEquipart_four_pow_add_one` | [Lean file](../../lib/TopComb/MassPartition/DihedralPowers.lean) | [Audit](../../lib/Audit/Literature.lean) |
| `TopComb.MassPartition.massDelta_four_pow_add_one` | [Lean file](../../lib/TopComb/MassPartition/DihedralPowers.lean) | [Audit](../../lib/Audit/Literature.lean) |
| `TopComb.Dihedral.not_exists_orthant_sphere_map` | [Lean file](../../lib/TopComb/MassPartition/DihedralPowers.lean) | [Audit](../../lib/Audit/Literature.lean) |

## Differences from the paper

W = U ⊕ λ is identified with the reduced permutation representation of S₄ restricted to 𝔻₈, using
the paper's own isomorphism (§4.2); with orthants 0 = 00, 1 = 10, 2 = 11, 3 = 01 the generators act
as (01)(23), (03)(12) and (13). The target is the unit sphere of the zero-sum vectors for the
standard (𝔻₈-invariant) inner product.

Δ and the equipartition property range over masses (IsMass) rather than the paper's absolutely
continuous measures; massEquipartPropK_iff_equipartPropK relates the two classes.

The proof is the 𝔻₄ degree argument of arXiv:2210.15423 and arXiv:1509.02959, not the paper's ℤ/4
obstruction; the conclusions are credited to the paper.


## Not formalized

- The value 2X ∈ ℤ/4 of the obstruction in Theorem 2.3 and the other computations of the paper are
  not formalized.

## Sources consulted

- https://arxiv.org/abs/1111.1608v3 (TeX and PDF of v3, 28 February 2014: Theorem 2.1, (2.2) and
  Theorem 2.3, p. 3; §4.2 and Definition 1.1; read on 2026-12-21)
- Bibliography of arXiv:2210.15423 (journal reference)
