# Gromov–Hausdorff Geometry of Metric Trees

A. O. Ivanov, I. N. Mikhailov, A. A. Tuzhilin, *Gromov–Hausdorff Geometry of Metric Trees*, arXiv
preprint (2024).

Source: arXiv:2412.18888 — https://arxiv.org/abs/2412.18888

Formalized in this collection; the authors of the paper were not involved.

Gromov–Hausdorff and Hausdorff distances between metric trees and their subsets agree, giving new
geodesics in the Gromov–Hausdorff class. Theorem 9.2 and Corollary 9.3 (the line), Theorem 9.5 and
Corollary 9.6 (the integer lattice in sup norm).

Formalization: Paper package 2607.18447 (NormedGH), as corollaries of its Theorem 1.1; the
statements are credited to the paper, the proof is by another route.

**Review status:** Statement-level comparison; the differences listed here are confirmed by the
maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 9.2 | `NormedGH.ivanov_mikhailov_tuzhilin_9_2` | proved | For every X ⊆ ℝ the (extended) Gromov–Hausdorff distance between X and ℝ equals the Hausdorff distance. |
| Corollary 9.3 | `NormedGH.ivanov_mikhailov_tuzhilin_9_3` | proved | For nonempty closed X ⊆ ℝ at finite distance, the closed t·D-neighbourhoods of X, t ∈ [0,1], form a curve from X to ℝ with GH distance \|s − t\|·D between its points: a constant-speed geodesic, which implies the printed “shortest curve in the cloud”. |
| Theorem 9.5 | `NormedGH.ivanov_mikhailov_tuzhilin_9_5` | proved | For ℤⁿ in ℝⁿ with the sup norm, d_GH = d_H; NormedGH.integerLattice_dist gives the value 1/2 for n > 0. |
| Corollary 9.6 | `NormedGH.ivanov_mikhailov_tuzhilin_9_6` | proved | The canonical Hausdorff geodesic from ℤⁿ to ℝⁿ (sup norm) is a constant-speed GH geodesic. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `NormedGH.ivanov_mikhailov_tuzhilin_9_2` | [Lean file](../../papers/2607.18447/NormedGH/Line.lean) | [Audit](../../papers/2607.18447/Audit.lean) |
| `NormedGH.ivanov_mikhailov_tuzhilin_9_3` | [Lean file](../../papers/2607.18447/NormedGH/Line.lean) | [Audit](../../papers/2607.18447/Audit.lean) |
| `NormedGH.ivanov_mikhailov_tuzhilin_9_5` | [Lean file](../../papers/2607.18447/NormedGH/Lattice.lean) | [Audit](../../papers/2607.18447/Audit.lean) |
| `NormedGH.ivanov_mikhailov_tuzhilin_9_6` | [Lean file](../../papers/2607.18447/NormedGH/Lattice.lean) | [Audit](../../papers/2607.18447/Audit.lean) |

## Differences from the paper

Corollaries 9.3 and 9.6 are formalized as exact constant-speed geodesics, which is stronger than the
printed “shortest curve”; clouds and curve length are not formalized.

Theorem 9.2 also covers X = ∅ (both distances infinite); Theorem 9.5 is stated for every n.

The proofs are one-line specializations of Theorem 1.1 of arXiv:2607.18447 (d_GH = d_H for subsets
of (ℝⁿ, sup norm)), not the paper's tree argument; the statements are credited to the paper.


## Not formalized

- Theorem 9.1 (the general geodesic criterion), Corollary 9.4 and the results on general metric
  trees are not formalized.

## Sources consulted

- https://arxiv.org/abs/2412.18888 (TeX e-print: §7 on Hausdorff geodesics, Theorems 9.1, 9.2 and
  9.5, Corollaries 9.3, 9.4 and 9.6; read on 2026-12-21)
