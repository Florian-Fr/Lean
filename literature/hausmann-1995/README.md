# On the Vietoris–Rips complexes and a cohomology theory for metric spaces

Jean-Claude Hausmann, *On the Vietoris–Rips complexes and a cohomology theory for metric spaces*,
Prospects in Topology: Proceedings of a Conference in Honor of William Browder, Ann. of Math. Stud.
138, Princeton Univ. Press, 1995, 175–188.

Source: doi:10.1515/9781400882588-013 — https://doi.org/10.1515/9781400882588-013

Formalized in this collection; the authors of the paper were not involved.

The Vietoris–Rips complex of a compact Riemannian manifold at a small scale is homotopy equivalent
to the manifold, and the limit of the cohomology of these complexes for scales tending to zero is a
cohomology theory for metric spaces. Theorem 3.5 for scales below r(M), its consequence for compact
manifolds, and Corollary 2.3. The metric cohomology of Sections 4 and 5 is not formalized.

Formalization: Library modules TopComb.Rips.GeodesicSpaces and TopComb.Rips.Hausmann, paper package
1706.04876.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Introduction, compact Riemannian manifolds | `MetricReconstruction.exists_realization_vietorisRipsLt_scale` | proved | For a compact Riemannian manifold the complex is homotopy equivalent to the manifold at all sufficiently small scales. |
| Theorem 3.5 | `TopComb.Rips.nonempty_homotopyEquiv_vietorisRipsComplex_of_hasShortGeodesics` | proved-weaker | If the shortest geodesics of length less than R satisfy the conditions of the paper, then for 0 < r < R the realization of the Vietoris–Rips complex at scale r is homotopy equivalent to the space. The paper has 0 < ε ≤ r(M), where r(M) is the supremum of the numbers R with these conditions, and names the homotopy equivalence, the map T that sends a simplex to iterated joins by geodesics. |
| Theorem 3.5 for complete Riemannian manifolds, explicit scale | `MetricReconstruction.nonempty_homotopyEquiv_realization_vietorisRipsLt` | proved | The homotopy equivalence for a complete manifold at scales bounded by the convexity radius and by an upper bound for the sectional curvature. |
| Corollary 2.3 | `TopComb.Rips.contractibleSpace_vietorisRipsComplex_of_isCrushing` | proved | The Vietoris–Rips complex of a pseudometric space with a crushing to a point is contractible at every positive scale. The point does not have to stay fixed during the crushing. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `MetricReconstruction.exists_realization_vietorisRipsLt_scale` | [Lean file](../../papers/1706.04876/MetricReconstruction/HausmannRealization.lean) | [Audit](../../papers/1706.04876/Audit.lean) |
| `TopComb.Rips.nonempty_homotopyEquiv_vietorisRipsComplex_of_hasShortGeodesics` | [Lean file](../../lib/TopComb/Rips/GeodesicSpaces.lean) | [Audit](../../lib/Audit/RipsGeodesicSpaces.lean) |
| `MetricReconstruction.nonempty_homotopyEquiv_realization_vietorisRipsLt` | [Lean file](../../papers/1706.04876/MetricReconstruction/HausmannRealization.lean) | [Audit](../../papers/1706.04876/Audit.lean) |
| `TopComb.Rips.contractibleSpace_vietorisRipsComplex_of_isCrushing` | [Lean file](../../lib/TopComb/Rips/Hausmann.lean) | [Audit](../../lib/Audit/Hausmann.lean) |

## Differences from the paper

The conditions a), b), c) in the definition of r(M) are those of `TopComb.Rips.HasShortGeodesics`,
with less assumed: the uniqueness of the shortest geodesic between points at distance less than 2r
is not required, and condition c) is required only for shortest geodesics.

Theorem 3.5 is proved for arbitrary metric spaces with these conditions; the paper states it for
Riemannian manifolds and remarks that it holds for geodesic spaces.

The proof compares the Vietoris–Rips complex with the Čech complex at a small scale by a relation
with contractible fibers between their simplices, instead of the map T and universal coverings. The
homotopy equivalence in Lean is therefore not identified with T, and the scale ε = r(M) is not
included.

For Riemannian manifolds the range of scales is given by the convexity radius and the curvature, not
by r(M).


## Not formalized

- Theorem 4.1 with Propositions 4.2 and 4.3: the metric cohomology, the direct limit of the
  cohomology of the Vietoris–Rips complexes for scales tending to zero, satisfies the axioms of
  Eilenberg and Steenrod for pairs of pseudometric spaces and uniformly continuous maps, with
  excision for sets at positive distance from the complement, and it has a Mayer–Vietoris sequence
  for open covers with a Lebesgue number.
- Theorem 5.1: on pairs of compact metric spaces the metric cohomology is isomorphic to Čech
  cohomology; and Remark 5.2 on Alexander–Spanier cohomology.
- Propositions 2.2 and 2.4 and Corollary 2.5: the inclusion of a subspace onto which the space can
  be crushed, or of a dense subspace, induces a homotopy equivalence of the Vietoris–Rips complexes;
  and their consequences 5.3–5.5 for the metric cohomology.
- Propositions 3.3 and 3.4: the inclusions of the complexes for different scales up to r(M) and the
  comparison with singular chains are isomorphisms in homology.
- Theorem 3.5 at the scale ε = r(M) and for the map T, and the remark that r(M) > 0 for compact
  Riemannian manifolds.

## Sources consulted

- https://doi.org/10.1515/9781400882588-013 (the printed paper, all pages)
