# A Note on Masspartitions by Hyperplanes

Benjamin Matschke, *A Note on Masspartitions by Hyperplanes*, arXiv preprint (dated 31 December
2009) (2010).

Source: arXiv:1001.0193 — https://arxiv.org/abs/1001.0193

Formalized in this collection; the authors of the paper were not involved.

Reductions for the Grünbaum–Hadwiger–Ramos problem of equipartitions of masses by hyperplanes. Lemma
2.2 (dimension drop).

Formalization: TopComb library (lib/TopComb/MassPartition/DimensionDrop.lean); the conclusion is
credited to the paper, the proof is by another route.

**Review status:** Statement-level comparison; the differences listed here are confirmed by the
maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Lemma 2.2 | `TopComb.MassPartition.massDelta_add_one_le_succ` | proved | For j, k ≥ 1: Δ(j, k) + 1 ≤ Δ(j+1, k), with masses counted first (Matschke's Δ(h, m) is massDelta m h). |
| Lemma 2.2 (admissibility form) | `TopComb.MassPartition.MassEquipartPropK.dimension_drop` | proved | If (d+1, k, j+1) is admissible then so is (d, k, j). |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.MassPartition.massDelta_add_one_le_succ` | [Lean file](../../lib/TopComb/MassPartition/DimensionDrop.lean) | [Audit](../../lib/Audit/Literature.lean) |
| `TopComb.MassPartition.MassEquipartPropK.dimension_drop` | [Lean file](../../lib/TopComb/MassPartition/DimensionDrop.lean) | [Audit](../../lib/Audit/Literature.lean) |

## Differences from the paper

A mass is a finite Borel measure for which hyperplanes are null sets, as in the paper; an
equipartition uses k nonzero normals and equal measure in the 2^k open orthants.

The proof does not use the paper's ε-thickening and limit; it forces central cuts with a standard
Gaussian and uses an exact radial lift, and handles zero measures by substituting a Gaussian. The
conclusion is credited.

TopComb.MassPartition.massDelta_add_le gives the iterated bound Δ(j, k) + r ≤ Δ(j+r, k).


## Not formalized

- The other lemmas and observations of the note are not formalized here.

## Sources consulted

- https://arxiv.org/abs/1001.0193 (TeX e-print: Lemma 2.2 and the definition of masses; read on
  2026-12-21)
