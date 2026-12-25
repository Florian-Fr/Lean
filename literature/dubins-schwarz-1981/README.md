# Equidiscontinuity of Borsuk-Ulam functions

Lester E. Dubins, Gideon Schwarz, *Equidiscontinuity of Borsuk-Ulam functions*, Pacific Journal of
Mathematics 95(1), 51–60 (1981).

Source: https://msp.org/pjm/1981/95-1/pjm-v95-n1-p05-s.pdf — https://msp.org/pjm/1981/95-1/pjm-v95-n1-p05-s.pdf

Formalized in this collection; the authors of the paper were not involved.

Sharp lower bounds for the modulus of discontinuity of functions from a ball to its boundary, and
between spheres, that preserve antipodality. Lemma 1, Theorem 1, Scholium 1, Corollaries 2, 3 and 7,
and the topological part of Corollary 4.

Formalization: TopComb library; papers/2511.07636.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Lemma 1 | `TopComb.zero_notMem_convexHull_image_sphere` | proved | Points of Sⁿ at mutual distances less than the edge length of the inscribed regular (n+1)-simplex do not have the origin in their convex hull. |
| Theorem 1 (lower bound) | `TopComb.simplexChord_le_modDisc_ball` | proved | A function from the closed unit ball of ℝⁿ⁺¹ to Sⁿ that maps antipodal boundary points to antipodal points has modulus of discontinuity at least the edge length √(2 + 2/(n+1)) of the inscribed regular simplex. |
| Theorem 1 (attainment), Scholium 1 | `TopComb.exists_ball_fixing_boundary_modDisc_eq` | proved | Some function from the ball to Sⁿ that is the identity on Sⁿ has exactly this modulus. |
| Corollaries 2 and 3 | `TopComb.simplexChord_le_modDisc_sphere` | proved | The same lower bound for functions Sⁿ⁺¹ → Sⁿ that preserve antipodality; √3 for n = 1. |
| Scholium 1 for Corollaries 2 and 3 | `TopComb.exists_odd_sphere_modDisc_eq` | proved | Some odd function Sⁿ⁺¹ → Sⁿ has exactly this modulus. |
| Corollary 7 (lower bound) | `TopComb.simplexChord_le_modDisc_of_not_extendable` | proved | If a continuous map from a closed subset A of a compact metric space X to Sⁿ has no continuous extension, every extension to a function has modulus at least the simplex edge length. |
| Corollary 7 (attainment) | `TopComb.exists_extension_modDisc_le` | proved | Every continuous map from a closed subset of a normal space to Sⁿ extends to a function with modulus at most the simplex edge length. |
| Corollary 4 (topological part) | `TopComb.exists_pos_le_modDisc_of_fixing` | proved-weaker | If some continuous map A → Sⁿ does not extend to X, the functions X → A that fix A have moduli bounded below by a positive constant. |
| Theorem 1 (sphere-domain consequence) | `QuantifyingDiscontinuity.dubins_schwarz_bound` | proved | For arbitrary odd f:S^(n+1)→S^n, modulus ≥ geodesic regular-simplex angle. Original Theorem 1 gives chordal threshold sqrt(2+2/(n+1)) for functions B^(n+1)→S^n odd on boundary. Restrict the sphere function to a hemisphere and use monotone conversion between chordal and angular distances. |
| Theorem 1 (sharpness in sphere version) | `QuantifyingDiscontinuity.dubins_schwarz_attained` | proved | Some odd function S^(n+1)→S^n has modulus of discontinuity exactly the angular threshold r_n; restriction to a hemisphere yields ball sharpness. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.zero_notMem_convexHull_image_sphere` | [Lean file](../../lib/TopComb/Discontinuity/DubinsSchwarz.lean) | [Audit](../../lib/Audit/DubinsSchwarz.lean) |
| `TopComb.simplexChord_le_modDisc_ball` | [Lean file](../../lib/TopComb/Discontinuity/DubinsSchwarz.lean) | [Audit](../../lib/Audit/DubinsSchwarz.lean) |
| `TopComb.exists_ball_fixing_boundary_modDisc_eq` | [Lean file](../../lib/TopComb/Discontinuity/DubinsSchwarz.lean) | [Audit](../../lib/Audit/DubinsSchwarz.lean) |
| `TopComb.simplexChord_le_modDisc_sphere` | [Lean file](../../lib/TopComb/Discontinuity/DubinsSchwarz.lean) | [Audit](../../lib/Audit/DubinsSchwarz.lean) |
| `TopComb.exists_odd_sphere_modDisc_eq` | [Lean file](../../lib/TopComb/Discontinuity/DubinsSchwarz.lean) | [Audit](../../lib/Audit/DubinsSchwarz.lean) |
| `TopComb.simplexChord_le_modDisc_of_not_extendable` | [Lean file](../../lib/TopComb/Discontinuity/DubinsSchwarz.lean) | [Audit](../../lib/Audit/DubinsSchwarz.lean) |
| `TopComb.exists_extension_modDisc_le` | [Lean file](../../lib/TopComb/Discontinuity/DubinsSchwarz.lean) | [Audit](../../lib/Audit/DubinsSchwarz.lean) |
| `TopComb.exists_pos_le_modDisc_of_fixing` | [Lean file](../../lib/TopComb/Discontinuity/DubinsSchwarz.lean) | [Audit](../../lib/Audit/DubinsSchwarz.lean) |
| `QuantifyingDiscontinuity.dubins_schwarz_bound` | [Lean file](../../papers/2511.07636/QuantifyingDiscontinuity/Background.lean) | [Audit](../../papers/2511.07636/Audit.lean) |
| `QuantifyingDiscontinuity.dubins_schwarz_attained` | [Lean file](../../papers/2511.07636/QuantifyingDiscontinuity/Background.lean) | [Audit](../../papers/2511.07636/Audit.lean) |

## Differences from the paper

Corollary 7 is stated for a compact metric space X (a normal space for the attainment) and a closed
subset A; the paper has a polyhedron and a subpolyhedron.

The modulus of discontinuity modDisc f is the infimum of the δ such that every point has a
neighbourhood whose image has diameter at most δ, a value in [0, ∞]; distances are chordal, as in
the paper. The versions of the package 2511.07636 use the geodesic distance.


## Not formalized

- Corollaries 1, 4, 5 and 6 for triangulable manifolds with boundary: that the boundary map does not
  extend is a hypothesis in Lean, not derived from the triangulation.

## Sources consulted

- https://msp.org/pjm/1981/95-1/pjm-v95-n1-p05-s.pdf (printed paper, read throughout)
- https://arxiv.org/abs/2511.07636 (Section 2, restatement with the geodesic metric and the constant
  r_n)
