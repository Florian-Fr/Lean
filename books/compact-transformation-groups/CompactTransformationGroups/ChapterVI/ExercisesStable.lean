module

public import CompactTransformationGroups.Basic
public import TopComb.TransformationGroups.FixedPointRepresentationsSemifree

/-!
# Exercises for Chapter VI: representations at the fixed points on products of spheres

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), Exercises for Chapter VI (p. 367).

Encodings.

* The representation `Θ_x` of `G` on the tangent space at a fixed point `x` of a smooth action is
  `TopComb.EquivariantVectorBundle.tangentRep J I hx`, a `G`-vector bundle over a point. Two
  representations are equivalent if these bundles are isomorphic.
* The space of the fixed tangent vectors at `x` is `TauCeti.fixedTangentSubspace I G x`. Its
  dimension is the dimension of the component of the fixed point set which contains `x`
  (`TopComb.exists_chart_fixedPoints`).
* The product `S^{n_1} × ⋯ × S^{n_k}` is `TopComb.SphereFamily n` for a finite family `n`.
* An action is semifree if every point which is fixed by an element `g ≠ 1` is fixed by `G`.

Results.

* Exercise VI.9: `exercise_VI_9`.
* Exercise VI.13, the first statement: `exercise_VI_13_part1`.
-/

@[expose] public section

open Function Metric Module TopComb TopComb.EquivariantVectorBundle
open scoped Manifold ContDiff

namespace CompactTransformationGroups

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (J : ModelWithCorners ℝ EG HG)
  {G : Type} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup J ∞ G]

/-- **Exercise VI.9** (p. 367). Let the group `G = ℤ₃` act smoothly on `S⁸ × S⁸`. Then the
representations of `G` on the tangent spaces at any two fixed points `x` and `y` are equivalent. The
sphere `S⁸` is the unit sphere of a real inner product space of dimension 9. -/
theorem exercise_VI_9 [DiscreteTopology G] (hG : Nat.card G = 3)
    {E E' : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [Fact (finrank ℝ E = 8 + 1)] [Fact (finrank ℝ E' = 8 + 1)]
    [MulAction G (sphere (0 : E) 1 × sphere (0 : E') 1)]
    [ContMDiffSMul J ((𝓡 8).prod (𝓡 8)) ∞ G (sphere (0 : E) 1 × sphere (0 : E') 1)]
    {x y : sphere (0 : E) 1 × sphere (0 : E') 1}
    (hx : ∀ g : G, g • x = x) (hy : ∀ g : G, g • y = y) :
    Nonempty (tangentRep J ((𝓡 8).prod (𝓡 8)) hx ≅ tangentRep J ((𝓡 8).prod (𝓡 8)) hy) :=
  nonempty_tangentRep_iso_sphere_prod J hG hx hy

include J in
/-- **Exercise VI.13, first statement** (p. 367). Let `M = S^{n_1} × ⋯ × S^{n_k}` be a product of
spheres of dimensions `n_i ≥ 1`, `n_i ≠ 2`, and let the circle group `G` act smoothly and semifreely
on `M`. Then the components of the fixed point set have equal dimensions. The spheres `S^{n_i}` are
of positive dimension, so that `M` is connected. -/
theorem exercise_VI_13_part1 [FiniteDimensional ℝ EG] [J.Boundaryless] [CompactSpace G]
    [IsTopologicalGroup G] {χ : G →ₜ* Circle} (hχ : Bijective χ)
    {ι : Type} [Fintype ι] (n : ι → ℕ) (hn : ∀ i, n i ≠ 0) (hn2 : ∀ i, n i ≠ 2)
    [MulAction G (SphereFamily n)]
    [ContMDiffSMul J (ModelWithCorners.pi fun i => 𝓡 (n i)) ∞ G (SphereFamily n)]
    (hG : ∀ (g : G) (z : SphereFamily n), g ≠ 1 → g • z = z → ∀ h : G, h • z = z)
    {x y : SphereFamily n} (hx : ∀ g : G, g • x = x) (hy : ∀ g : G, g • y = y) :
    finrank ℝ (TauCeti.fixedTangentSubspace (ModelWithCorners.pi fun i => 𝓡 (n i)) G x) =
      finrank ℝ (TauCeti.fixedTangentSubspace (ModelWithCorners.pi fun i => 𝓡 (n i)) G y) :=
  finrank_fixedTangentSubspace_eq_sphere_pi n J hn hn2 hχ hx hy hG

end CompactTransformationGroups
