# The Persistent Topology of Optimal Transport Based Metric Thickenings

Henry Adams, Facundo Mémoli, Michael Moy, Qingsong Wang, *The Persistent Topology of Optimal
Transport Based Metric Thickenings*, Algebraic & Geometric Topology (2024).

Source: arXiv:2109.15061 — https://arxiv.org/abs/2109.15061

Formalized in this collection; the authors of the paper were not involved.

Vietoris–Rips and Čech metric thickenings built from p-diameters and p-radii of measures; stability
of their persistent homology under Gromov–Hausdorff perturbation. The finite-space, finite-p
Vietoris–Rips case of Theorem B, and the coupling bound for p-diameters of §3.1.

Formalization: TopComb library (lib/TopComb/MetricThickening/PowerDiameter.lean) and paper package
1706.04876 (MetricReconstruction).

**Review status:** Statement-level comparison; the differences listed here are confirmed by the
maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| §3.1 (p-diameter under couplings) | `TopComb.FiniteProbability.powerDiameter_le_of_coupling` | proved | For 1 ≤ p < ∞, if distances increase by at most δ on the support of a coupling, the p-diameter increases by at most δ. |
| Theorem B (finite spaces, Vietoris–Rips) | `MetricReconstruction.powerRips_interleaving_of_edistortion_le` | proved-weaker | For finite metric spaces and 1 ≤ p < ∞, a correspondence of distortion at most δ gives a δ-interleaving of the singular homology of the p-Vietoris–Rips thickenings (strict sublevel sets, W₁ topology). |
| Theorem B (bound by 2d_GH) | `MetricReconstruction.powerRips_interleavingDist_le_ghDist` | proved-weaker | For nonempty finite X and Y, the interleaving distance in each degree is at most 2 d_GH(X, Y). |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.FiniteProbability.powerDiameter_le_of_coupling` | [Lean file](../../lib/TopComb/MetricThickening/PowerDiameter.lean) | [Audit](../../lib/Audit/Literature.lean) |
| `MetricReconstruction.powerRips_interleaving_of_edistortion_le` | [Lean file](../../papers/1706.04876/MetricReconstruction/PowerRipsStability.lean) | [Audit](../../papers/1706.04876/Audit.lean) |
| `MetricReconstruction.powerRips_interleavingDist_le_ghDist` | [Lean file](../../papers/1706.04876/MetricReconstruction/PowerRipsStability.lean) | [Audit](../../papers/1706.04876/Audit.lean) |

## Differences from the paper

Only finite metric spaces, real 1 ≤ p < ∞ and the Vietoris–Rips (p-diameter) filtration are covered;
for finite X the paper's 𝒫_X and 𝒫^fin_X agree. The scale 0 thickening is empty, matching “r ≤ 0
gives ∅”.

Homology coefficients may be any object of a preadditive category with homology and the required
coproducts, more general than printed.

The proof is simpler than the paper's partition-of-unity argument because maps between finite spaces
are Lipschitz; the coupling lemma corresponds to the paper's pushforward lemma with q = p.


## Not formalized

- p = ∞, the Čech (p-radius) filtrations, totally bounded and infinite spaces, the
  homotopy-interleaving distance d_HT (the middle term of Theorem B), Theorem A and bottleneck or
  tameness results are not formalized.

## Sources consulted

- https://arxiv.org/abs/2109.15061v3 (TeX of v3: §3.1, Theorem A, Theorem B in §5.1; read on
  2026-12-21)
- Bibliographies of arXiv:2512.23108 and arXiv:2303.01019 (journal: Algebraic & Geometric Topology)
