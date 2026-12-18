# Topology and combinatorics of partitions of masses by hyperplanes

Peter Mani-Levitska, Siniša Vrećica, Rade Živaljević, *Topology and combinatorics of partitions of
masses by hyperplanes*, Advances in Mathematics 207(1), 266–296 (2006).

Source: arXiv:math/0310377 — https://arxiv.org/abs/math/0310377

Formalized in this collection; the authors of the paper were not involved.

Upper bounds for common hyperplane equipartitions of masses, via equivariant obstructions. The
general upper bound and the five-mass case as a specialization of a general exact bound.

Formalization: TopComb.MassPartition.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 4.2 | `TopComb.MassPartition.massEquipartPropK_mlvz` | proved | For j=2^t+r, 0≤r<2^t, any j masses in dimension 2^(t+k−1)+r have equipartition by k hyperplanes, precisely (41). |
| Theorem 3.9 | `TopComb.MassPartition.massDelta_two_pow_add_one` | proved | massDelta(2^t+1, 2) = ramosBound(2^t+1, 2) for every t; at t=2 this is massDelta(5,2)=ramosBound(5,2)=8, matching the exact dimension in the printed theorem. For t ≥ 2 the Lean proof uses Theorem 1.5(iii) of arXiv:1509.02959 rather than the paper's obstruction computation, and Δ(5,2)=8 is not stated as a separate declaration. |
| Theorem 4.2 (k=2, absolutely continuous measures) | `TopComb.MassPartition.equipartProp_mlvz` | proved | The case k = 2 written with m = 2^q + r (q = ⌊log₂ m⌋): any m ≥ 1 absolutely continuous probability measures on ℝ^{m + 2^{⌊log₂ m⌋}} have a common equipartition by two affine hyperplanes. |
| Corollary 3.13 (masses) | `TopComb.MassPartition.massDelta_two_pow_sub_one` | proved | Stated with t = q + 1 ≥ 1: massDelta(2^t − 1, 2) = ⌈3(2^t − 1)/2⌉, which is Δ(2^{q+1} − 1, 2) = 3·2^q − 1. The upper bound is the case of Theorem 4.2 used in Section 4 of the paper; the lower bound is the bound of Avis and Ramos. |
| Corollary 3.13 (absolutely continuous measures) | `TopComb.MassPartition.delta2_two_pow_sub_one` | proved | delta2(2^s − 1) = 3·2^{s−1} − 1 for s ≥ 1, for absolutely continuous probability measures. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.MassPartition.massEquipartPropK_mlvz` | [Lean file](../../lib/TopComb/MassPartition/Masses.lean) | [Audit](../../lib/Audit/Masses.lean) |
| `TopComb.MassPartition.massDelta_two_pow_add_one` | [Lean file](../../lib/TopComb/MassPartition/Masses.lean) | [Audit](../../lib/Audit/Masses.lean) |
| `TopComb.MassPartition.equipartProp_mlvz` | [Lean file](../../lib/TopComb/MassPartition/TestMap.lean) | [Audit](../../lib/Audit/MassPartition.lean) |
| `TopComb.MassPartition.massDelta_two_pow_sub_one` | [Lean file](../../lib/TopComb/MassPartition/Masses.lean) | [Audit](../../lib/Audit/Masses.lean) |
| `TopComb.MassPartition.delta2_two_pow_sub_one` | [Lean file](../../lib/TopComb/MassPartition/TwoHyperplanes.lean) | [Audit](../../lib/Audit/MomentCurve.lean) |

## Differences from the paper

The five-mass result is a direct numerical instance of a more general exact bound; no separate
numeral statement is needed. Masses use a finite Borel measure with zero mass on affine hyperplanes.

In Theorem 4.2, for r < 2^q, all 2^k open orthants have the same measure for each of the 2^q + r
masses on ℝ^{2^{q+k−1}+r}. A mass is a finite Borel measure for which every affine hyperplane is
null; this contains the paper's continuous mass distributions (measures with an integrable density),
so the statement is a stronger form. The proof uses the paper's test map and an odd monomial of a
power of the Dickson polynomial, as in Section 4.

Corollary 3.13 is obtained from the case of Theorem 4.2 together with the Avis–Ramos lower bound;
the paper's own route in Section 3 (Proposition 3.12 with Proposition 2.11) is not formalized.


## Not formalized

- Detailed obstruction-theoretic calculations and results other than Theorems 3.9 and 4.2 not
  individually mapped.
- Theorem 1.4, Proposition 3.1 (Δ(2^{q+1} − 2, 2) = 3·2^q − 3), Proposition 3.12 and the
  propositions of Section 2 on the obstruction classes and signed cyclic words are not formalized.
- Theorem 4.1 in its general form (the Dickson-polynomial criterion for arbitrary (d, j, k)) is not
  formalized; the library has the case that gives Theorem 4.2. The examples (43) after Theorem 4.2
  are not stated.

## Sources consulted

- https://arxiv.org/pdf/math/0310377 (v1, Theorem 4.2 and abstract)
- https://www.sciencedirect.com/science/article/pii/S0001870805004093 (publisher record)
- https://arxiv.org/abs/math/0310377v1 (2003; numbering and statements followed: Theorems 1.4, 3.9,
  4.1, 4.2, Propositions 3.1, 3.12, Corollary 3.13; v1 carries no journal reference)
- arXiv:1502.02975 and arXiv:2210.15423 reference lists (venue, volume, issue and pages)
