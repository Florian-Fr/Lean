# The Jung theorem for spherical and hyperbolic spaces

Boris V. Dekster, *The Jung theorem for spherical and hyperbolic spaces*, Acta Mathematica Hungarica
67 (4), 315–331 (1995).

Formalized in this collection; the authors of the paper were not involved.

Jung's theorem with sharp constants on spheres and in hyperbolic spaces, and a simplex with long
edges in compact sets of small diameter. Theorem 2 with the equality case, and the sharpness of its
bounds for circumradius at most π/2 on the sphere.

Formalization: TopComb, Jung library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 2 (i), sphere | `TopComb.Jung.two_mul_arcsin_le_diam` | proved | A compact set of circumradius R in the unit sphere Sⁿ has diameter at least 2 arcsin(√((n+1)/(2n)) sin R). |
| Theorem 2 (i), hyperbolic space | `TopComb.Jung.two_mul_arsinh_le_diam` | proved | The same with 2 arsinh(√((n+1)/(2n)) sinh R). |
| Theorem 2 (ii), sphere | `TopComb.Jung.exists_simplex_of_diam_lt_arcsin` | proved | If the diameter is less than 2 arcsin(√(n/(2(n−1))) sin R), there are n+1 points at distance R from the center, in no closed hemisphere of directions, with the printed bounds for their distances. |
| Theorem 2 (ii), hyperbolic space | `TopComb.Jung.exists_simplex_of_diam_lt_arsinh` | proved | The same statement in hyperbolic space. |
| Formula (1.10), sphere | `TopComb.Jung.exists_equidistant_of_diam_eq_arcsin` | proved | In the case of equality the set contains n+1 points with all distances equal to the diameter. |
| Formula (1.9), hyperbolic space | `TopComb.Jung.exists_equidistant_of_diam_eq_arsinh` | proved | The equality case in hyperbolic space. |
| Remarks 1 and 2, sphere | `TopComb.Jung.exists_sphere_circumradius_eq_diam_eq` | proved | For 0 < R ≤ π/2 and every diameter in the range of (ii) there is a set with this circumradius and diameter for which the lower bound for the distances is attained. |
| Remarks 1 and 2, hyperbolic space | `TopComb.Jung.exists_hyperbolic_circumradius_eq_diam_eq` | proved | The same for every R > 0. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Jung.two_mul_arcsin_le_diam` | [Lean file](../../lib/TopComb/Convex/JungSpherical.lean) | [Audit](../../lib/Audit/JungConstantCurvature.lean) |
| `TopComb.Jung.two_mul_arsinh_le_diam` | [Lean file](../../lib/TopComb/Convex/JungHyperbolic.lean) | [Audit](../../lib/Audit/JungConstantCurvature.lean) |
| `TopComb.Jung.exists_simplex_of_diam_lt_arcsin` | [Lean file](../../lib/TopComb/Convex/JungSpherical.lean) | [Audit](../../lib/Audit/JungConstantCurvature.lean) |
| `TopComb.Jung.exists_simplex_of_diam_lt_arsinh` | [Lean file](../../lib/TopComb/Convex/JungHyperbolic.lean) | [Audit](../../lib/Audit/JungConstantCurvature.lean) |
| `TopComb.Jung.exists_equidistant_of_diam_eq_arcsin` | [Lean file](../../lib/TopComb/Convex/JungSpherical.lean) | [Audit](../../lib/Audit/JungConstantCurvature.lean) |
| `TopComb.Jung.exists_equidistant_of_diam_eq_arsinh` | [Lean file](../../lib/TopComb/Convex/JungHyperbolic.lean) | [Audit](../../lib/Audit/JungConstantCurvature.lean) |
| `TopComb.Jung.exists_sphere_circumradius_eq_diam_eq` | [Lean file](../../lib/TopComb/Convex/JungSpherical.lean) | [Audit](../../lib/Audit/JungConstantCurvature.lean) |
| `TopComb.Jung.exists_hyperbolic_circumradius_eq_diam_eq` | [Lean file](../../lib/TopComb/Convex/JungHyperbolic.lean) | [Audit](../../lib/Audit/JungConstantCurvature.lean) |

## Differences from the paper

Part (i) is proved for n ≥ 1; the paper has n ≥ 2.

In Remarks 1 and 2 all other distances of the set are equal to the diameter. The Lean statements
give the diameter and the one distance that attains the bound.

The condition that no closed hemisphere of directions contains the directions to the vertices is
stated with a tangent vector at the center.

Hyperbolic space is the hyperboloid in ℝ × E for a Euclidean space E;
TopComb.HyperbolicSpace.cosh_dist relates its metric to the Lorentz form.


## Not formalized

- The limits (1.11) and (1.12).
- Equality in (1.4) on the sphere for circumradius larger than π/2.
- The description of all pairs of circumradius and diameter in Sections 1B and 3.

## Sources consulted

- https://real-j.mtak.hu/7465/ (journal volume, pp. 315–331)
