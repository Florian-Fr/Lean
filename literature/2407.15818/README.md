# The connectivity of Vietoris–Rips complexes of spheres

Henry Adams, Johnathan Bush, Žiga Virk, *The connectivity of Vietoris–Rips complexes of spheres*,
Journal of Applied and Computational Topology 9 (2025), Article 15.

Source: arXiv:2407.15818 — https://arxiv.org/abs/2407.15818

Formalized in this collection; the authors of the paper were not involved.

The connectivity of the Vietoris–Rips complex of the n-sphere at scale π − δ is bounded from below
by coverings of the sphere by balls of radius δ and from above by coverings of projective space by
balls of radius δ/2; the homotopy type changes infinitely often as the scale tends to π. Theorem
1.1, Corollaries 1.2 and 1.3, Corollaries 4.4 and 4.5 and the rigidity theorem, Theorem 6.1, for the
open Vietoris–Rips complex; the two bounds also for the closed complex.

Formalization: TopComb library and catalogue.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `TopComb.Rips.coveringRadius_le_of_conn_eq` | proved | For 0 < δ < π and k ≥ 1, if conn VR(Sⁿ; π − δ) = k − 1 then cov_{Sⁿ}(2k + 2) ≤ δ < 2 · cov_{ℝPⁿ}(k), for the complex of the finite sets of diameter less than π − δ in the geodesic metric and covering radii defined with closed balls. |
| Corollary 1.2 | `TopComb.Rips.conn_vietorisRips_geoSphere_bounds` | proved | For 0 < δ < π the connectivity of VR(Sⁿ; π − δ) is an integer c with ½ C_{Sⁿ}(δ) − 2 ≤ c ≤ C_{ℝPⁿ}(δ/2) − 2, where C is the least number of closed balls that cover. |
| Corollary 1.3 | `TopComb.Rips.exists_infinite_pairwise_not_homotopyEquiv` | proved | For n ≥ 1 and ε > 0 there are infinitely many scales in (π − ε, π) at which the complexes VR(Sⁿ; r) are pairwise not homotopy equivalent. |
| Claim 4.1 | `TopComb.Rips.le_conn_vietorisRips_geoSphere` | proved | If 0 < δ < π and δ < cov_{Sⁿ}(2k + 2) then conn VR(Sⁿ; π − δ) ≥ k. |
| Claim 4.2 | `TopComb.Rips.conn_vietorisRips_geoSphere_lt` | proved | If 0 < δ < π, k ≥ 1 and 2 · cov_{ℝPⁿ}(k) ≤ δ then conn VR(Sⁿ; π − δ) < k − 1. |
| Corollary 4.4 | `TopComb.Rips.connGE_vietorisRips_of_balls` | proved | If any 2k + 2 open balls of radius r in a nonempty metric space X have a common point, then conn VR(X; r) ≥ k. |
| Corollary 4.5 | `TopComb.Rips.connGE_vietorisRips_of_measure` | proved | If every open ball of radius r has measure greater than (2k + 1)/(2k + 2) times the measure of the nonempty space X, then conn VR(X; r) ≥ k. |
| Theorem 6.1 | `TopComb.Rips.connGE_vietorisRips_of_correspondenceEGHDist_lt` | proved | If any 2k + 2 open balls of radius ρ in the nonempty space M have a common point and d_GH(X, M) < (r − ρ)/2, then VR(X; r) is k-connected; the case X = M is the first statement of the theorem. |
| Theorem 4.3 for clique complexes (quoted in the paper from an appendix by J. A. Barmak) | `TopComb.isConnBelow_cliqueCx_of_closedNbhd` | proved | If every set of at most m vertices of a graph, finite or infinite, lies in the closed neighborhood of a vertex, the clique complex is (⌊m/2⌋ − 1)-connected. |
| Theorem 1.1, lower bound (closed complex) | `TopBounds.RipsSphere.connGE` | proved-weaker | For n ≥ 1 and 0 < δ ≤ π, if no 2k + 2 closed balls of radius δ cover Sⁿ, the closed complex VR(Sⁿ; π − δ) is k-connected. |
| Corollary 1.2, lower bound (closed complex) | `TopBounds.RipsSphere.le_conn` | proved-weaker | The same bound for the numerical connectivity: conn VR(Sⁿ; π − δ) ≥ k. |
| Theorem 1.1, lower bound, for any number m of balls | `TopComb.Rips.isConnBelow_vr_sphere` | proved-weaker | If no m closed balls of radius δ cover Sⁿ, the closed complex VR(Sⁿ; π − δ) is (⌊m/2⌋ − 1)-connected. |
| Theorem 1.1, upper bound (closed complex) | `TopBounds.RipsSphere.not_connGE` | proved-weaker | For 0 < δ < π the closed complex VR(Sⁿ; π − δ) is not (C − 1)-connected, where C is the least number of open balls of radius δ/2 that cover ℝPⁿ. |
| Corollary 1.2, upper bound (closed complex) | `TopBounds.RipsSphere.conn_lt` | proved-weaker | The same bound for the numerical connectivity: conn VR(Sⁿ; π − δ) ≤ C − 2. |
| Corollary 1.3 (closed complex) | `TopBounds.RipsSphere.exists_conn_lt_conn` | proved-weaker | For n ≥ 1 and 0 < δ < π there is 0 < δ′ < δ with conn VR(Sⁿ; π − δ) < conn VR(Sⁿ; π − δ′); by iteration the homotopy type changes infinitely often on every interval (π − ε, π). |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Rips.coveringRadius_le_of_conn_eq` | [Lean file](../../lib/TopComb/Rips/OpenSphere.lean) | [Audit](../../lib/Audit/RipsOpenSphere.lean) |
| `TopComb.Rips.conn_vietorisRips_geoSphere_bounds` | [Lean file](../../lib/TopComb/Rips/OpenSphere.lean) | [Audit](../../lib/Audit/RipsOpenSphere.lean) |
| `TopComb.Rips.exists_infinite_pairwise_not_homotopyEquiv` | [Lean file](../../lib/TopComb/Rips/OpenSphere.lean) | [Audit](../../lib/Audit/RipsOpenSphere.lean) |
| `TopComb.Rips.le_conn_vietorisRips_geoSphere` | [Lean file](../../lib/TopComb/Rips/OpenSphere.lean) | [Audit](../../lib/Audit/RipsOpenSphere.lean) |
| `TopComb.Rips.conn_vietorisRips_geoSphere_lt` | [Lean file](../../lib/TopComb/Rips/OpenSphere.lean) | [Audit](../../lib/Audit/RipsOpenSphere.lean) |
| `TopComb.Rips.connGE_vietorisRips_of_balls` | [Lean file](../../lib/TopComb/Rips/BallIntersection.lean) | [Audit](../../lib/Audit/RipsBallIntersection.lean) |
| `TopComb.Rips.connGE_vietorisRips_of_measure` | [Lean file](../../lib/TopComb/Rips/BallIntersection.lean) | [Audit](../../lib/Audit/RipsBallIntersection.lean) |
| `TopComb.Rips.connGE_vietorisRips_of_correspondenceEGHDist_lt` | [Lean file](../../lib/TopComb/Rips/BallIntersection.lean) | [Audit](../../lib/Audit/RipsBallIntersection.lean) |
| `TopComb.isConnBelow_cliqueCx_of_closedNbhd` | [Lean file](../../lib/TopComb/Rips/BallIntersection.lean) | [Audit](../../lib/Audit/RipsBallIntersection.lean) |
| `TopBounds.RipsSphere.connGE` | [Lean file](../../catalogue/TopBounds/RipsSphere.lean) | [Audit](../../catalogue/Audit.lean) |
| `TopBounds.RipsSphere.le_conn` | [Lean file](../../catalogue/TopBounds/RipsSphere.lean) | [Audit](../../catalogue/Audit.lean) |
| `TopComb.Rips.isConnBelow_vr_sphere` | [Lean file](../../lib/TopComb/Rips/SphereConn.lean) | [Audit](../../lib/Audit/Index.lean) |
| `TopBounds.RipsSphere.not_connGE` | [Lean file](../../catalogue/TopBounds/RipsSphere.lean) | [Audit](../../catalogue/Audit.lean) |
| `TopBounds.RipsSphere.conn_lt` | [Lean file](../../catalogue/TopBounds/RipsSphere.lean) | [Audit](../../catalogue/Audit.lean) |
| `TopBounds.RipsSphere.exists_conn_lt_conn` | [Lean file](../../catalogue/TopBounds/RipsSphere.lean) | [Audit](../../catalogue/Audit.lean) |

## Differences from the paper

Lean assumes δ < π, as the paper implicitly does: for δ ≥ π the scale π − δ is not positive and the
open complex is empty.

The spaces X and M are assumed nonempty, as the paper implicitly does.

The Gromov–Hausdorff distance in Lean is defined with correspondences. It is at most the infimum of
the Hausdorff distances over all isometric embeddings in a common space
(TopComb.correspondenceEGHDist_le_hausdorffEDist_range), with which the paper defines the distance.

In Theorem 1.1 and Claim 4.2 the hypothesis is k ≥ 1; the paper defines covering radii for positive
k.

The catalogue statements are for the closed complex, whose simplices have diameter at most the
scale; their upper bound counts open balls of radius δ/2.


## Not formalized

- The explicit numerical bounds for spheres of dimensions 1 and 2 (Section 5).

## Sources consulted

- https://arxiv.org/abs/2407.15818 (TeX e-print: Theorem 1.1, Corollaries 1.2 and 1.3, Lemma 3.1,
  Section 4 and Theorem 6.1)
