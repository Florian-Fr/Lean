# Chapter 4. A winding number of equivariant vector fields in infinite dimensional Banach spaces

## Results

| Pages | Statements | Lean |
| --- | --- | --- |
| 75–76 | Lemma 4.1: average of an almost equivariant map, reduction to equivariant maps, comparison of degrees | [AlmostEquivariant](AlmostEquivariant.lean), `exists_equivariant_of_almost_equivariant`, `lemma_4_1`, `lemma_4_1_orbit_types` |
| 76 | Lemma 4.2: large finite-dimensional subspaces, invariant under one action and almost invariant under the other | [Auxiliary](Auxiliary.lean), `lemma_4_2` |
| 77–78 | Lemma 4.3: an isometry between nearby subspaces of the same dimension | [Auxiliary](Auxiliary.lean), `lemma_4_3` |
| 79 | Lemma 4.4: powers of the operator `f V` | [Auxiliary](Auxiliary.lean), `lemma_4_4` |
| 79–80 | Lemma 4.5: orthogonal operators near an operator of finite order | [Auxiliary](Auxiliary.lean), `lemma_4_5`, `exists_pow_eq_one_opNorm_sub_le` |
| 77, 80 | Proposition 4.1 | [Auxiliary](Auxiliary.lean), `proposition_4_1` |
| 81 | M-manifolds, the example of a sphere, isometries that fix an open part of the boundary | [MManifold](MManifold.lean), `IsMManifoldBoundary`, `isMManifoldBoundary_ball`, `IsMManifoldBoundary.eq_one_of_fixed` |
| 81–82 | Theorem 4.1: comparison of winding numbers under a finite cyclic group | [Winding](Winding.lean), `theorem_4_1` |
| 83 | Corollaries 4.1 and 4.2 | [Winding](Winding.lean), `corollary_4_1`, `windingNumber_eq_of_unbounded_orders`, `corollary_4_2` |
| 83–84 | Free actions in the situation of Theorem 4.2(a), (b) and of Remark 4.1 | [Winding](Winding.lean), `theorem_4_2_free`, `remark_4_1_free` |
| 83–84 | Theorem 4.2 for compact Lie groups, Remark 4.1 for finite groups | [WindingOrbitTypes](WindingOrbitTypes.lean), `theorem_4_2_a`, `theorem_4_2_b`, `theorem_4_2_c`, `theorem_4_2_d`, `theorem_4_2_d_finite`, `remark_4_1_formula`, `remark_4_1`, `remark_4_1_of_isPGroup` |
| 84 | Remark 4.1 for compact Lie groups: Theorem 3.2, Corollaries 3.3 and 3.5 | [WindingCompact](WindingCompact.lean), `remark_4_1_theorem_3_2_a`, `remark_4_1_theorem_3_2_a_zero`, `remark_4_1_theorem_3_2_b`, `remark_4_1_theorem_3_2_c`, `remark_4_1_corollary_3_3`, `remark_4_1_corollary_3_5`, `remark_4_1_corollary_3_5_unique` |

## Definitions

A compact vector field `Φ` on a set is a map for which `x - Φ x` is continuous with values in a
compact set (`TopComb.LeraySchauder.IsCompactField`). Its winding number on the boundary of a
bounded open set `Ω` is `TopComb.LeraySchauder.windingNumber Φ Ω`, defined through approximations
with values in finite-dimensional subspaces. The library modules
[LeraySchauder](../../../../lib/TopComb/LeraySchauder/) prove independence of the approximation,
homotopy invariance, additivity, normalization, the reduction to a subspace and agreement with the
Brouwer degree in finite dimension.

`TopComb.LeraySchauder.IsCloseTo K L δ` states that `K` is `δ`-close to `L`. An action by linear
isometries is a homomorphism from the group to the linear isometries of the space.
`EquivariantlyHomotopicOnPair` is the equivariant homotopy on a pair of p. 74.

## Differences from the book

* Lemma 4.1 refers to the relative variants of Theorems 3.1 and 3.2. The reduction to equivariant
  maps is proved for every compact group. The comparison of degrees is stated with the hypotheses of
  Corollary 2.4 (free complement, all compact Lie groups) and of Theorem 2.1 (finite groups and
  several orbit types).
* Lemma 4.4 concerns the operator `V` and the subspace `K` of Proposition 4.1. The strict inequality
  is stated for nonzero `x`.
* In Lemma 4.5 the distance `‖V - V₀‖` is bounded by `‖V ^ p - I‖` itself. The strict inequality
  with `2 δ` holds for all `δ` and all `p ≥ 1`.
* In Lemma 4.2, Theorem 4.1 and the corollaries the space is an inner product space that need not be
  complete. In Proposition 4.1 the ambient space may have infinite dimension.
* A smooth submanifold is given near each of its points by a linear subspace in a smooth chart of
  the ambient space (`TopComb.IsSmoothSubmanifold`).
* The definition of an M-manifold does not ask for an orientation, and counts the empty set as
  connected. Corollaries 4.1 and 4.2 need no hypothesis on the boundary of `Ω`.
* In Theorem 4.1 the subgroup `H` acts trivially under the first action, because the boundary of `Ω`
  is an M-manifold. If `H` acts nontrivially under the second action, both winding numbers are zero.
  Otherwise the quotient by `H` acts, and the free case applies.
* In Corollary 4.2 the group is algebraically isomorphic to an infinite compact Lie group, as in
  Lemma 2.3. `windingNumber_eq_of_unbounded_orders` asks only for elements of arbitrarily large
  finite order.
* Theorem 4.2 needs no hypothesis on the boundary of `Ω`. In (d) the number `|N(H, K)|` can depend
  on the representative `K ≥ H` of the orbit type. All isotropy groups `K ≥ H` are used, or, for
  finite groups, the number of points of `G/K` fixed by `H`.
* Remark 4.1 is included for finite groups and for compact Lie groups, with a condition on the
  dimensions of the fixed spaces. For `dim Vᵀ ≠ dim Wᵀ` the winding number is zero.
