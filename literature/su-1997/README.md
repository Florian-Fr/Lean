# Borsuk–Ulam implies Brouwer: a direct construction

Francis Edward Su, *Borsuk–Ulam implies Brouwer: a direct construction*, American Mathematical
Monthly 104(9), 855–859 (1997).

Formalized in this collection; the authors of the paper were not involved.

An elementary derivation of Brouwer’s fixed point theorem from the Borsuk–Ulam theorem by an
explicit map. The explicit map of the paper with its three lemmas, and the implication from the
Borsuk–Ulam theorem to Brouwer’s fixed point theorem by this map. A second Lean proof uses the later
construction of A. Yu. Volovikov.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| The implication for the ball, with the map of the paper | `TopComb.BorsukUlam.fixedPoint_of_borsukUlam` | proved | If every continuous map from the round sphere Sⁿ to ℝⁿ takes the same value at two antipodal points, every continuous map of the closed unit ball of a normed space of dimension n to itself has a fixed point. |
| The implication for the cube, with the map of the paper | `TopComb.BorsukUlam.fixedPoint_of_borsukUlam_cube` | proved | The same for the cube [−1, 1]ⁿ. |
| The Borsuk–Ulam theorem implies Brouwer’s theorem | `TopComb.BorsukUlam.exists_fixedPoint_of_antipodal_coincidence` | proved | For a normed space E: if every continuous map from the unit sphere of E × ℝ to E identifies two antipodal points, then every continuous map of the closed unit ball of E to itself has a fixed point. The proof uses the map of Volovikov; with the map of the paper the implication is `TopComb.BorsukUlam.fixedPoint_of_borsukUlam`. |
| Brouwer’s fixed point theorem for the cube | `TopComb.BorsukUlam.exists_fixedPoint_cube` | proved | Every continuous map of the cube to itself has a fixed point; proved by the implication and the Borsuk–Ulam theorem. |
| Brouwer’s fixed point theorem for balls | `TopComb.BorsukUlam.exists_fixedPoint_closedBall` | proved | The same for the closed unit ball of every finite-dimensional real normed space. |
| Construction of Volovikov (2008), not in the paper | `TopComb.BorsukUlam.abs_eq_one_and_fixed_of_volovikovMap_eq` | proved-weaker | The map (x, t) ↦ (1 + t)(t f(x) − x) on the boundary of the cube has an antipodal coincidence only at t = ±1 with t x a fixed point of f. The paper uses a different map. |
| Section 4, the construction | `TopComb.BorsukUlam.exists_odd_map_of_selfMap` | proved | A continuous map f of the closed unit ball of a normed space E to itself gives a continuous odd map g from the unit sphere of E × ℝ to E with g(x, 1) = x − f(x), such that every zero (x, t) of g has \|t\| = 1 and f(tx) = tx. For the maximum norm this is the boundary of the cube. |
| Section 4, a map without fixed points | `TopComb.BorsukUlam.exists_odd_map_without_zeros` | proved | If f has no fixed point, the odd map g has no zeros. |
| Section 4, the map g | `TopComb.BorsukUlam.interpolationMap` | proved | The map is x − f(x) for t = 1, x + f(−x) for t = −1, the sum of x and the average of these two values for t = 0, and linear in t in between. |
| Section 4, g is antipode-preserving | `TopComb.BorsukUlam.interpolationMap_neg` | proved | g(−x, −t) = −g(x, t). |
| Lemma 1 | `TopComb.BorsukUlam.coord_mul_interpolationMap_top_nonneg` | proved | If \|x_k\| = 1, the coordinate k of g at (x, 1) and (x, −1) is 0 or has the sign of x_k. |
| Lemma 2 | `TopComb.BorsukUlam.coord_mul_interpolationMap_equator_pos` | proved | If \|x_k\| = 1, the coordinate k of g at (x, 0) is not 0 and has the sign of x_k. |
| Lemma 3 | `TopComb.BorsukUlam.interpolationMap_ne_zero` | proved | g has no zeros at the points (x, t) of the sphere with \|t\| < 1. Lean has this for every norm; the coordinate x_k is replaced by a functional of norm 1 with value 1 at x. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.BorsukUlam.fixedPoint_of_borsukUlam` | [Lean file](../../lib/TopComb/BorsukUlamBrouwerInterpolation.lean) | [Audit](../../lib/Audit/BorsukUlamBrouwerInterpolation.lean) |
| `TopComb.BorsukUlam.fixedPoint_of_borsukUlam_cube` | [Lean file](../../lib/TopComb/BorsukUlamBrouwerInterpolation.lean) | [Audit](../../lib/Audit/BorsukUlamBrouwerInterpolation.lean) |
| `TopComb.BorsukUlam.exists_fixedPoint_of_antipodal_coincidence` | [Lean file](../../lib/TopComb/BorsukUlamBrouwer.lean) | [Audit](../../lib/Audit/BorsukUlamBrouwer.lean) |
| `TopComb.BorsukUlam.exists_fixedPoint_cube` | [Lean file](../../lib/TopComb/BorsukUlamBrouwer.lean) | [Audit](../../lib/Audit/BorsukUlamBrouwer.lean) |
| `TopComb.BorsukUlam.exists_fixedPoint_closedBall` | [Lean file](../../lib/TopComb/BorsukUlamBrouwer.lean) | [Audit](../../lib/Audit/BorsukUlamBrouwer.lean) |
| `TopComb.BorsukUlam.abs_eq_one_and_fixed_of_volovikovMap_eq` | [Lean file](../../lib/TopComb/BorsukUlamBrouwer.lean) | [Audit](../../lib/Audit/BorsukUlamBrouwer.lean) |
| `TopComb.BorsukUlam.exists_odd_map_of_selfMap` | [Lean file](../../lib/TopComb/BorsukUlamBrouwerInterpolation.lean) | [Audit](../../lib/Audit/BorsukUlamBrouwerInterpolation.lean) |
| `TopComb.BorsukUlam.exists_odd_map_without_zeros` | [Lean file](../../lib/TopComb/BorsukUlamBrouwerInterpolation.lean) | [Audit](../../lib/Audit/BorsukUlamBrouwerInterpolation.lean) |
| `TopComb.BorsukUlam.interpolationMap` | [Lean file](../../lib/TopComb/BorsukUlamBrouwerInterpolation.lean) | [Audit](../../lib/Audit/BorsukUlamBrouwerInterpolation.lean) |
| `TopComb.BorsukUlam.interpolationMap_neg` | [Lean file](../../lib/TopComb/BorsukUlamBrouwerInterpolation.lean) | [Audit](../../lib/Audit/BorsukUlamBrouwerInterpolation.lean) |
| `TopComb.BorsukUlam.coord_mul_interpolationMap_top_nonneg` | [Lean file](../../lib/TopComb/BorsukUlamBrouwerInterpolation.lean) | [Audit](../../lib/Audit/BorsukUlamBrouwerInterpolation.lean) |
| `TopComb.BorsukUlam.coord_mul_interpolationMap_equator_pos` | [Lean file](../../lib/TopComb/BorsukUlamBrouwerInterpolation.lean) | [Audit](../../lib/Audit/BorsukUlamBrouwerInterpolation.lean) |
| `TopComb.BorsukUlam.interpolationMap_ne_zero` | [Lean file](../../lib/TopComb/BorsukUlamBrouwerInterpolation.lean) | [Audit](../../lib/Audit/BorsukUlamBrouwerInterpolation.lean) |

## Differences from the paper

The paper works with the cube and the boundary of the cube of one dimension more, the ball and the
sphere of the maximum norm. Lean has the construction for the unit ball of every real normed space E
and the unit sphere of E × ℝ with the maximum of the two norms.

The Borsuk–Ulam theorem enters in both as the existence of two antipodal points with the same value;
Lean states it for the round sphere.

The first two results follow the paper. The implication for normed spaces and Brouwer’s theorem for
the cube and for balls are proved in Lean with the construction of Volovikov.


## Not formalized

No omissions identified among the main results compared.

## Sources consulted

- Author’s manuscript of the article in Amer. Math. Monthly 104 (1997), 855–859
