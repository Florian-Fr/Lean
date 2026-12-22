# Hyperplane mass equipartition problem and the shielding functions of Ramos

Siniša T. Vrećica, Rade T. Živaljević, *Hyperplane mass equipartition problem and the shielding
functions of Ramos*, arXiv preprint (v2, 9 March 2016; v1 was titled “A proof of an equipartition
result of Ramos”) (2015).

Source: arXiv:1508.01552 — https://arxiv.org/abs/1508.01552

Formalized in this collection; the authors of the paper were not involved.

Two masses in ℝ⁵ admit an equipartition by three hyperplanes one of which also bisects a third
prescribed mass. Theorem 2 for finite hyperplane-null measures.

Formalization: TopComb library (lib/TopComb/MassPartition/ThirdBisector.lean); the conclusion of
Theorem 2 is credited to the paper, the proof is by another route.

**Review status:** Statement-level comparison; the differences listed here are confirmed by the
maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 2 | `TopComb.MassPartition.equipart_two_bisect_third` | proved | For masses μ₁, μ₂, ν on ℝ⁵ (finite Borel measures vanishing on affine hyperplanes) there are three affine hyperplanes with nonzero normals forming an equipartition of μ₁ and μ₂ (equal measure in all eight open orthants), one of which bisects ν (equal measure of the two open half-spaces). |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.MassPartition.equipart_two_bisect_third` | [Lean file](../../lib/TopComb/MassPartition/ThirdBisector.lean) | [Audit](../../lib/Audit/Literature.lean) |

## Differences from the paper

“Continuous measure” is read as a finite Borel measure vanishing on hyperplanes (IsMass), which is
at least as general as the printed absolutely continuous measures.

Open half-spaces and orthants replace the printed closed ones; for masses this is equivalent.

μ₁ = μ₂ = 0 is allowed; then three equal hyperplanes are returned, the trivial case of the paper's
Remark 3.

The proof is not the paper's: it uses the degree argument of arXiv:1509.02959 (a zero on a slice of
the configuration space) with an odd bisector and a Gaussian perturbation. The conclusion is
credited to the paper.


## Not formalized

- The other statements of the paper (on the shielding functions of Ramos and the parity count) are
  not formalized.

## Sources consulted

- https://arxiv.org/abs/1508.01552v2 (TeX and PDF: Theorem 2, p. 5; Remark 3; read on 2026-12-21)
