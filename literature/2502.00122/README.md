# Homotopy connectivity of Čech complexes of spheres

Henry Adams, Ekansh Jauhari, Sucharita Mallick, *Homotopy connectivity of Čech complexes of
spheres*, Discrete & Computational Geometry 76 (2026), no. 3, 1742–1762.

Source: arXiv:2502.00122 — https://arxiv.org/abs/2502.00122

Formalized in this collection; the authors of the paper were not involved.

The connectivity of the Čech complex of all open balls of radius r in the n-sphere is bounded from
below and above by numbers of balls that cover the sphere. So the homotopy type of the complex
changes infinitely many times as r varies. Theorem 1.1, Corollaries 1.2 and 1.3, Propositions 4.1
and 5.2, Lovász's bound for infinite graphs (Lemma 5.1), and Proposition 7.1 and Corollary 7.2 for
the Čech complexes of antipodally symmetric finite sets.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `TopComb.Rips.coveringRadius_le_of_conn_cechSphere_eq` | proved | For 0 < δ < π, if the connectivity of Č(Sⁿ; π - δ) is k - 1, then cov(2k+2) ≤ δ ≤ 2 cov(k+1). |
| Theorem 1.1, the bounds given by the proof | `TopComb.Rips.coveringRadius_le_of_conn_cechSphere_eq_sharper` | proved | Under the same hypothesis cov(k+2) ≤ δ < 2 cov(k+1). |
| Corollary 1.2 | `TopComb.Rips.conn_cechSphere_bounds` | proved | The connectivity of Č(Sⁿ; π - δ) is at least C(δ)/2 - 2 and at most C(δ/2) - 2, where C(r) is the least number of closed balls of radius r that cover the sphere. |
| Corollary 1.2, the bounds given by the proof | `TopComb.Rips.conn_cechSphere_sharper_bounds` | proved | The connectivity of Č(Sⁿ; π - δ) is at least C(δ) - 3 and at most C(δ/2) - 3. |
| Corollary 1.3 | `TopComb.Rips.exists_infinite_pairwise_not_homotopyEquiv_cechSphere` | proved | For n ≥ 1 and ε > 0 there are infinitely many radii r in (π - ε, π) for which the complexes Č(Sⁿ; r) are pairwise not homotopy equivalent. |
| Proposition 4.1 | `TopComb.Rips.le_conn_cechSphere` | proved | If 0 < δ < cov(2k+2), then the connectivity of Č(Sⁿ; π - δ) is at least 2k, in particular at least k. |
| Lemma 5.1 | `TopComb.add_two_le_chromaticNumber_of_isConnBelow` | proved | If the neighborhood complex of a graph, finite or infinite, is (m-1)-connected, then the chromatic number of the graph is at least m + 2. |
| Proposition 5.2 | `TopComb.Rips.conn_cechSphere_le` | proved | If 0 < δ < π and δ ≥ 2 cov(k+1), then the connectivity of Č(Sⁿ; π - δ) is at most k - 2. |
| Neighborhood complex of the Borsuk graph | `TopComb.Rips.neighborhoodPre_geoBorsukGraph` | proved | The neighborhood complex of the Borsuk graph Bor(Sⁿ; δ) is Č(Sⁿ; π - δ). |
| Proposition 7.1 for symmetric sets | `TopComb.Rips.exists_nontrivial_homology_cech_of_neg_mem` | proved | For a finite set X = -X in the sphere with packing number P ≥ 2, the reduced homology modulo two of the Čech complex of the metric space X does not vanish in some degree at least P - 2. |
| Corollary 7.2 for symmetric sets | `TopComb.Rips.exists_nontrivial_homology_int_cech_of_neg_mem` | proved | The integral reduced homology does not vanish in some degree at least P - 3, and in some degree at least P - 2 if it is torsion-free. |
| Proposition 7.1 for neighborhood complexes | `TopComb.Rips.exists_nontrivial_homology_borsuk` | proved | For every finite set X in the sphere the same bound holds for the neighborhood complex of the Borsuk graph on X. |
| Balls of the whole sphere | `TopComb.Rips.exists_contractibleSpace_ambient_cechComplex` | proved | For n ≥ 1 and 0 < δ < π/2 there are two points of the sphere with packing number 2 such that the nerve of the open balls of radius π - δ around them is contractible. |
| Cliques and homology | `TopComb.exists_nontrivial_simplicialRedHom_neighborhoodPre` | proved | If a finite graph has a clique of m ≥ 2 vertices, the reduced homology modulo two of its neighborhood complex does not vanish in some degree at least m - 2. |
| Homology of free involutions | `TopComb.SetChain.IsTower.exists_nontrivial_redHom` | proved | A finite complex with an involution that fixes no face, and with a tower of chains of height k, has nonvanishing reduced homology modulo two in some degree at least k. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Rips.coveringRadius_le_of_conn_cechSphere_eq` | [Lean file](../../lib/TopComb/Rips/CechSphere.lean) | [Audit](../../lib/Audit/CechSphereConnectivity.lean) |
| `TopComb.Rips.coveringRadius_le_of_conn_cechSphere_eq_sharper` | [Lean file](../../lib/TopComb/Rips/CechSphere.lean) | [Audit](../../lib/Audit/CechSphereConnectivity.lean) |
| `TopComb.Rips.conn_cechSphere_bounds` | [Lean file](../../lib/TopComb/Rips/CechSphere.lean) | [Audit](../../lib/Audit/CechSphereConnectivity.lean) |
| `TopComb.Rips.conn_cechSphere_sharper_bounds` | [Lean file](../../lib/TopComb/Rips/CechSphere.lean) | [Audit](../../lib/Audit/CechSphereConnectivity.lean) |
| `TopComb.Rips.exists_infinite_pairwise_not_homotopyEquiv_cechSphere` | [Lean file](../../lib/TopComb/Rips/CechSphere.lean) | [Audit](../../lib/Audit/CechSphereConnectivity.lean) |
| `TopComb.Rips.le_conn_cechSphere` | [Lean file](../../lib/TopComb/Rips/CechSphere.lean) | [Audit](../../lib/Audit/CechSphereConnectivity.lean) |
| `TopComb.add_two_le_chromaticNumber_of_isConnBelow` | [Lean file](../../lib/TopComb/Hom/InfiniteNeighborhood.lean) | [Audit](../../lib/Audit/CechSphereConnectivity.lean) |
| `TopComb.Rips.conn_cechSphere_le` | [Lean file](../../lib/TopComb/Rips/CechSphere.lean) | [Audit](../../lib/Audit/CechSphereConnectivity.lean) |
| `TopComb.Rips.neighborhoodPre_geoBorsukGraph` | [Lean file](../../lib/TopComb/Rips/CechSphere.lean) | [Audit](../../lib/Audit/CechSphereConnectivity.lean) |
| `TopComb.Rips.exists_nontrivial_homology_cech_of_neg_mem` | [Lean file](../../lib/TopComb/Rips/CechSphereSubsets.lean) | [Audit](../../lib/Audit/CechSphereConnectivity.lean) |
| `TopComb.Rips.exists_nontrivial_homology_int_cech_of_neg_mem` | [Lean file](../../lib/TopComb/Rips/CechSphereSubsets.lean) | [Audit](../../lib/Audit/CechSphereConnectivity.lean) |
| `TopComb.Rips.exists_nontrivial_homology_borsuk` | [Lean file](../../lib/TopComb/Rips/CechSphereSubsets.lean) | [Audit](../../lib/Audit/CechSphereConnectivity.lean) |
| `TopComb.Rips.exists_contractibleSpace_ambient_cechComplex` | [Lean file](../../lib/TopComb/Rips/CechSphereSubsets.lean) | [Audit](../../lib/Audit/CechSphereConnectivity.lean) |
| `TopComb.exists_nontrivial_simplicialRedHom_neighborhoodPre` | [Lean file](../../lib/TopComb/Hom/CliqueHomology.lean) | [Audit](../../lib/Audit/CechSphereConnectivity.lean) |
| `TopComb.SetChain.IsTower.exists_nontrivial_redHom` | [Lean file](../../lib/TopComb/Simplicial/Homology/FreeInvolution.lean) | [Audit](../../lib/Audit/CechSphereConnectivity.lean) |

## Differences from the paper

The lower bound uses that every set of at most m points is a face of Č(Sⁿ; π - δ) if m closed balls
of radius δ do not cover the sphere. The complex then has the (m-1)-skeleton of a full simplex and
is (m-2)-connected. The paper uses the conicity theorem of Barmak for finite dense subsets, which
gives the bound k for m = 2k + 2.

Lovász's bound is proved for all graphs. A coloring gives an equivariant map between the posets of
complete bipartite subgraphs.

Proposition 7.1 and Corollary 7.2 are printed for the nerve of the balls of the whole sphere with
centers in X. The proof uses the neighborhood complex of the Borsuk graph on X. Its faces are the
sets with a common neighbor in X, and for X = -X it is the Čech complex of the metric space X. The
library has the statements for this complex, and an example of two points for which the printed
nerve is contractible.

The packing number in Proposition 7.1 is at least two, so that the degrees are at least zero.


## Not formalized

- Lemma 6.2 on the chromatic number of the Borsuk graphs of the circle is left out.
- The comparison with the homotopy types of the Čech complexes of the circle in Section 6 rests on
  cited results and is left out.
- The questions and conjectures of Section 8 are not treated.

## Sources consulted

- arXiv:2502.00122v2 (full text)
