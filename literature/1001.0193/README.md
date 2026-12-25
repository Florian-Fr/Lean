# A Note on Masspartitions by Hyperplanes

Benjamin Matschke, *A Note on Masspartitions by Hyperplanes*, arXiv preprint (dated 31 December
2009) (2010).

Source: arXiv:1001.0193 — https://arxiv.org/abs/1001.0193

Formalized in this collection; the authors of the paper were not involved.

Reductions for the Grünbaum–Hadwiger–Ramos problem of equipartitions of masses by hyperplanes.
Lemmas 2.1 and 2.2, and the computation that combines them for Corollary 3.1.

Formalization: TopComb library (lib/TopComb/MassPartition/); the conclusions are credited to the
paper, the proof of Lemma 2.2 is by another route.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Lemma 2.2 | `TopComb.MassPartition.massDelta_add_one_le_succ` | proved | For j, k ≥ 1: Δ(j, k) + 1 ≤ Δ(j+1, k), with masses counted first (Matschke's Δ(h, m) is massDelta m h). |
| Lemma 2.2 (admissibility form) | `TopComb.MassPartition.MassEquipartPropK.dimension_drop` | proved | If (d+1, k, j+1) is admissible then so is (d, k, j). |
| Lemma 2.1 | `TopComb.MassPartition.massDelta_succ_le_two_mul` | proved | Δ(j, k + 1) ≤ Δ(2 j, k), masses counted first. |
| Lemma 2.1, iterated | `TopComb.MassPartition.massDelta_add_le_mul_two_pow` | proved | Δ(j, k + i) ≤ Δ(2^i j, k). |
| Reduction in the proof of Corollary 3.1 | `TopComb.MassPartition.massDelta_add_le_massDelta_two_pow` | proved | For 1 ≤ k ≤ h and r ≤ 2^q: Δ(2^q + r, h) + 2^{h−k} (2^q − r) ≤ Δ(2^{q+1+(h−k)}, k). |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.MassPartition.massDelta_add_one_le_succ` | [Lean file](../../lib/TopComb/MassPartition/DimensionDrop.lean) | [Audit](../../lib/Audit/Literature.lean) |
| `TopComb.MassPartition.MassEquipartPropK.dimension_drop` | [Lean file](../../lib/TopComb/MassPartition/DimensionDrop.lean) | [Audit](../../lib/Audit/Literature.lean) |
| `TopComb.MassPartition.massDelta_succ_le_two_mul` | [Lean file](../../lib/TopComb/MassPartition/Reductions.lean) | [Audit](../../lib/Audit/MassPartitionScheme.lean) |
| `TopComb.MassPartition.massDelta_add_le_mul_two_pow` | [Lean file](../../lib/TopComb/MassPartition/CombinedReductions.lean) | [Audit](../../lib/Audit/CombinedReductions.lean) |
| `TopComb.MassPartition.massDelta_add_le_massDelta_two_pow` | [Lean file](../../lib/TopComb/MassPartition/CombinedReductions.lean) | [Audit](../../lib/Audit/CombinedReductions.lean) |

## Differences from the paper

A mass is a finite Borel measure for which hyperplanes are null sets, as in the paper; an
equipartition uses k nonzero normals and equal measure in the 2^k open orthants.

The proof does not use the paper's ε-thickening and limit; it forces central cuts with a standard
Gaussian and uses an exact radial lift, and handles zero measures by substituting a Gaussian. The
conclusion is credited.

TopComb.MassPartition.massDelta_add_le gives the iterated bound Δ(j, k) + r ≤ Δ(j+r, k).


## Not formalized

- Corollary 3.1 itself: it inserts an upper bound of Ramos for Δ at powers of two, which is not in
  the library.

## Sources consulted

- https://arxiv.org/abs/1001.0193 (TeX e-print, complete)
