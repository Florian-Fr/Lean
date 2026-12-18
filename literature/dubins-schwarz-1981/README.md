# Equidiscontinuity of Borsuk-Ulam functions

Lester E. Dubins, Gideon Schwarz, *Equidiscontinuity of Borsuk-Ulam functions*, Pacific Journal of
Mathematics 95(1), 51–60 (1981).

Source: https://msp.org/pjm/1981/95-1/pjm-v95-n1-p05-s.pdf — https://msp.org/pjm/1981/95-1/pjm-v95-n1-p05-s.pdf

Formalized in this collection; the authors of the paper were not involved.

Sharp quantitative bounds on how discontinuous a function from a ball to its boundary must be under
antipodality conditions. The consequence for odd functions between consecutive-dimensional spheres,
including sharpness.

Formalization: papers/2511.07636 and TopComb.Rips.Critical.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 (sphere-domain consequence) | `QuantifyingDiscontinuity.dubins_schwarz_bound` | proved | For arbitrary odd f:S^(n+1)→S^n, modulus ≥ geodesic regular-simplex angle. Original Theorem 1 gives chordal threshold sqrt(2+2/(n+1)) for functions B^(n+1)→S^n odd on boundary. Restrict the sphere function to a hemisphere and use monotone conversion between chordal and angular distances. |
| Theorem 1 (sharpness in sphere version) | `QuantifyingDiscontinuity.dubins_schwarz_attained` | proved | Some odd function S^(n+1)→S^n has modulus of discontinuity exactly the angular threshold r_n; restriction to a hemisphere yields ball sharpness. |
| Corollary 2 (dimension generalized) | `QuantifyingDiscontinuity.dubins_schwarz_bound` | proved | At n=1 this is S²→S¹, with threshold angular 2π/3 corresponding to chordal sqrt(3). |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `QuantifyingDiscontinuity.dubins_schwarz_bound` | [Lean file](../../papers/2511.07636/QuantifyingDiscontinuity/Background.lean) | [Audit](../../papers/2511.07636/Audit.lean) |
| `QuantifyingDiscontinuity.dubins_schwarz_attained` | [Lean file](../../papers/2511.07636/QuantifyingDiscontinuity/Background.lean) | [Audit](../../papers/2511.07636/Audit.lean) |

## Differences from the paper

The lower-bound statement is specialized from ball-domain functions that are odd only on the
boundary to functions on consecutive spheres that are odd everywhere. Lean uses spherical geodesic
distance; paper uses chordal Euclidean distance. The two thresholds correspond by the chord-length
transformation 2 sin(θ/2).

In Lean the spheres carry the geodesic metric (GeoSphere), f is any function with f(−x) = −f(x) (no
continuity assumption), and the modulus of discontinuity modDisc f is the infimum of the δ such that
every point has a neighbourhood whose image has diameter at most δ, a value in [0, ∞]. The threshold
is r_n = arccos(−1/(n+1)), the geodesic diameter of the vertex set of a regular (n+1)-simplex
inscribed in Sⁿ. The proof goes through the critical scale c_{n,n+1} of arXiv:2511.07636 and the
inequality r_n ≤ c_{n,n+1}.


## Not formalized

- Full ball-domain lower bound not directly stated; general manifold versions, Propositions 1–2 and
  subsequent corollaries not mapped.

## Sources consulted

- https://msp.org/pjm/1981/95-1/pjm-v95-n1-p05-s.pdf (Theorem 1, Lemma 1, Corollary 2)
- https://arxiv.org/abs/2511.07636 (Section 2, restatement with the geodesic metric and the constant
  r_n)
