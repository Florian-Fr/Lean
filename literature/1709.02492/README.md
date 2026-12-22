# Metric Thickenings of Euclidean Submanifolds

Henry Adams, Joshua Mirth, *Metric Thickenings of Euclidean Submanifolds*, Topology and its
Applications 254, 69–84 (2019).

Source: arXiv:1709.02492 — https://arxiv.org/abs/1709.02492

Formalized in this collection; the authors of the paper were not involved.

For a Euclidean subset of positive reach τ, the Vietoris–Rips and Čech metric thickenings at scales
below τ are homotopy equivalent to the subset. Lemma 3.3 and Theorem 3.4 (Vietoris–Rips, open and
closed), Theorem 4.5 (ambient and intrinsic Čech, open and closed balls).

Formalization: Paper package 1706.04876 (MetricReconstruction) with the TopComb reach library
(lib/TopComb/MetricThickening).

**Review status:** Statement-level comparison; the differences listed here are confirmed by the
maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Lemma 3.3 (strict) | `MetricReconstruction.PositiveReach.adams_mirth_lemma_3_3_lt` | proved | For 0 < r < τ, adjoining the projection of the barycenter to a simplex of the strict Rips complex gives a simplex. |
| Lemma 3.3 (closed) | `MetricReconstruction.PositiveReach.adams_mirth_lemma_3_3_le` | proved | The same for the closed Rips complex. |
| Theorem 3.4 (strict) | `MetricReconstruction.PositiveReach.adams_mirth_theorem_3_4_lt` | proved | For 0 < r < τ the strict Rips thickening is homotopy equivalent to X, by the projected mean and the Dirac map; the Dirac copy is a strong deformation retract. |
| Theorem 3.4 (closed) | `MetricReconstruction.PositiveReach.adams_mirth_theorem_3_4_le` | proved | The same for the closed Rips thickening. |
| Theorem 4.5 (ambient Čech, open balls) | `MetricReconstruction.PositiveReach.adams_mirth_theorem_4_5_ambient_lt` | proved | For 0 < r < τ (radius r, the paper's scale 2r) the ambient Čech thickening with open balls is homotopy equivalent to X, with the Dirac copy a strong deformation retract. |
| Theorem 4.5 (ambient Čech, closed balls) | `MetricReconstruction.PositiveReach.adams_mirth_theorem_4_5_ambient_le` | proved | The same with closed balls. |
| Theorem 4.5 (intrinsic Čech, open balls) | `MetricReconstruction.PositiveReach.adams_mirth_theorem_4_5_intrinsic_lt` | proved | The same with centers on X and open balls. |
| Theorem 4.5 (intrinsic Čech, closed balls) | `MetricReconstruction.PositiveReach.adams_mirth_theorem_4_5_intrinsic_le` | proved | The same with centers on X and closed balls (closures of open intrinsic balls, equal to closed balls in this range). |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `MetricReconstruction.PositiveReach.adams_mirth_lemma_3_3_lt` | [Lean file](../../papers/1706.04876/MetricReconstruction/PositiveReach.lean) | [Audit](../../papers/1706.04876/Audit.lean) |
| `MetricReconstruction.PositiveReach.adams_mirth_lemma_3_3_le` | [Lean file](../../papers/1706.04876/MetricReconstruction/PositiveReach.lean) | [Audit](../../papers/1706.04876/Audit.lean) |
| `MetricReconstruction.PositiveReach.adams_mirth_theorem_3_4_lt` | [Lean file](../../papers/1706.04876/MetricReconstruction/PositiveReach.lean) | [Audit](../../papers/1706.04876/Audit.lean) |
| `MetricReconstruction.PositiveReach.adams_mirth_theorem_3_4_le` | [Lean file](../../papers/1706.04876/MetricReconstruction/PositiveReach.lean) | [Audit](../../papers/1706.04876/Audit.lean) |
| `MetricReconstruction.PositiveReach.adams_mirth_theorem_4_5_ambient_lt` | [Lean file](../../papers/1706.04876/MetricReconstruction/PositiveReachCech.lean) | [Audit](../../papers/1706.04876/Audit.lean) |
| `MetricReconstruction.PositiveReach.adams_mirth_theorem_4_5_ambient_le` | [Lean file](../../papers/1706.04876/MetricReconstruction/PositiveReachCech.lean) | [Audit](../../papers/1706.04876/Audit.lean) |
| `MetricReconstruction.PositiveReach.adams_mirth_theorem_4_5_intrinsic_lt` | [Lean file](../../papers/1706.04876/MetricReconstruction/PositiveReachCech.lean) | [Audit](../../papers/1706.04876/Audit.lean) |
| `MetricReconstruction.PositiveReach.adams_mirth_theorem_4_5_intrinsic_le` | [Lean file](../../papers/1706.04876/MetricReconstruction/PositiveReachCech.lean) | [Audit](../../papers/1706.04876/Audit.lean) |

## Differences from the paper

Reach at least τ is encoded as existence and uniqueness of nearest points in the open
τ-neighbourhood (Federer's definition), which the paper states as a consequence of its definition
and which its proof uses; it forces X to be closed. No boundedness or compactness is assumed, as in
the paper.

The theorems state a homotopy equivalence in which the Dirac copy is a strong deformation retract;
the printed theorems state a homotopy equivalence, and the printed proofs already give the strong
deformation retraction.

r > 0 is assumed; for the strict thickening the space is empty at r ≤ 0, and the trivial closed case
r = 0 is omitted.

For Theorem 4.5 Lemmas 4.3–4.4 are replaced by a moment inequality d(y, π(m))² ≤ Σ wᵢ|xᵢ − y|² for
any center y; this is a different proof of the same step.


## Not formalized

- The remaining results of the paper (beyond Lemmas 3.3, 4.2–4.4 and Theorems 3.4, 4.5) are not
  formalized.

## Sources consulted

- https://arxiv.org/abs/1709.02492 (TeX e-print: Lemmas 3.1–3.3 and Theorem 3.4; Lemmas 4.1–4.4,
  Theorem 4.5 and Definition 2.4; read on 2026-12-21 and in the wave-3 review)
- Bibliography of arXiv:2512.23108 (journal reference)
