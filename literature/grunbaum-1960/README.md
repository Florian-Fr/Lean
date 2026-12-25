# Partitions of mass-distributions and of convex bodies by hyperplanes

Branko Grünbaum, *Partitions of mass-distributions and of convex bodies by hyperplanes*, Pacific
Journal of Mathematics 10(4), 1257–1261 (1960).

Source: doi:10.2140/pjm.1960.10.1257 — https://doi.org/10.2140/pjm.1960.10.1257

Formalized in this collection; the authors of the paper were not involved.

Every mass distribution in ℝⁿ has a point of depth 1/(n + 1), and every halfspace that contains the
centroid of a convex body contains at least the part (n/(n + 1))ⁿ of its volume. Theorems 1 and 2,
and the bound 1/e of the third remark in Section 4.

Formalization: TopComb library; the Brunn–Minkowski inequality is from TauCeti.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 (centerpoint theorem for measures) | `TopComb.depthRegion_nonempty` | proved | For every finite Borel measure μ on a real vector space of dimension n there is a point such that every closed halfspace that contains it has measure at least μ(E)/(n + 1). |
| Theorem 2 (centroid of a convex body) | `TopComb.centroid_mem_depthRegion` | proved | Every closed halfspace that contains the centroid of a compact convex set K of dimension n contains at least the part (n/(n + 1))ⁿ of the volume of K. |
| Section 4, third remark | `TopComb.centroid_mem_depthRegion_exp` | proved | The bound 1/e, which does not depend on the dimension. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.depthRegion_nonempty` | [Lean file](../../lib/TopComb/Convex/HalfspaceDepth.lean) | [Audit](../../lib/Audit/HalfspaceDepth.lean) |
| `TopComb.centroid_mem_depthRegion` | [Lean file](../../lib/TopComb/Convex/HalfspaceDepth.lean) | [Audit](../../lib/Audit/HalfspaceDepth.lean) |
| `TopComb.centroid_mem_depthRegion_exp` | [Lean file](../../lib/TopComb/Convex/HalfspaceDepth.lean) | [Audit](../../lib/Audit/HalfspaceDepth.lean) |

## Differences from the paper

Theorem 1 is stated for all finite Borel measures.

The proof of Theorem 2 uses the Brunn–Minkowski inequality and Jensen’s inequality; the paper uses
symmetrization.


## Not formalized

- The remarks on the sharpness of the bounds, and the questions at the end of the paper.

## Sources consulted

- https://msp.org/pjm/1960/10-4/ (the printed paper: Theorems 1 and 2, p. 1257; proofs, pp.
  1258–1259; remarks, p. 1260)
