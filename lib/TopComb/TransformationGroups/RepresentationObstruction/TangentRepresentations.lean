module

public import TopComb.CompactClassifyingFiltration.FreeComplex
public import TopComb.CompactLie.LieBridge
public import TopComb.TransformationGroups.OrbitFundamentalGroup
public import TopComb.TransformationGroups.EquivariantJoinMapsSphere
public import TopComb.TransformationGroups.RepresentationObstruction.SkeletonHomotopy

/-!
# The representations at two fixed points of an action of a compact Lie group

Let the compact Lie group `G` act smoothly on the simply connected manifold `M`, and let `x` and `y`
be fixed points. Let `E` be a contractible free `G`-complex with finitely many cells in every
dimension; the orbit space `E/G` is a classifying space `B_G`, a CW complex with finite skeletons,
and the skeleton `E^(m)` is the inverse image of the skeleton of `B_G`. Such a complex exists for
every compact Lie group (`TopComb.exists_contractible_free_complex_lie`).

* `TopComb.RelGCWComplex.homotopyCohomology`: the group `H^i(B_G; π_i(M))`, `i ≥ 2`, as the
  equivariant cellular cohomology of `E` with coefficients in `π_i(M)`, a module over the group ring
  of the group `G/G₀` of components.
* `TopComb.pointPullback_tangentRep_skeleton_eq_zero_of_cohomology`: if these groups vanish for
  `2 ≤ i ≤ m`, then `Θ_x - Θ_y` is in the kernel of `KO_G(pt) → KO_G(X^(m))` for every free
  `G`-complex `X` with finitely many cells in the dimensions `≤ m`, in particular for `X = E`.
* `TopComb.pointPullback_tangentDifference_skeleton_eq_zero_of_cohomology`: the same for the
  complexifications and `KU_G`.

See G. E. Bredon, *Introduction to Compact Transformation Groups*, Theorem VI.10.2 (p. 355).
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval Manifold
open Algebra (GrothendieckAddGroup)
open scoped ContDiff

namespace TopComb

open EquivariantVectorBundle

/-- **The cohomology groups `H^{i+2}(B_G; π_{i+2}(M))`** for a compact Lie group `G`, a free
`G`-complex `E`, for example a contractible one, and a simply connected `G`-space `M` with base
point `x`: the equivariant cellular cohomology of `E` with coefficients in `π_{i+2}(M, x)`, on which
the group `G/G₀` of components acts by translations. This is the cellular cohomology of the
complex `E/G₀` with coefficients in this module over the group ring of `G/G₀`, that is the
cohomology of `B_G = E/G` with the local coefficients `π_{i+2}(M)`. -/
def RelGCWComplex.homotopyCohomology {G E : Type} [Group G] [TopologicalSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [TopologicalSpace E] [MulAction G E]
    [ContinuousSMul G E] (K : GCWComplex G (univ : Set E)) {M : Type} [TopologicalSpace M]
    [SimplyConnectedSpace M] [MulAction G M] [ContinuousSMul G M] (x : M) (i : ℕ) :
    ModuleCat ℤ :=
  haveI := hG.isTopologicalGroup
  haveI := locallyPathConnectedSpace_of_isFiniteDimRealLieGroup hG
  haveI := OrbitProjection.pathConnected_component G
  K.componentCohomology ℤ (Subgroup.connectedComponentOfOne G)
    (homotopyCoefficients _ (isNSimple_of_simplyConnected (i + 2)) x) (i + 2)

namespace RelGCWComplex

variable {G E : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [TopologicalSpace E] [MulAction G E]
  [ContinuousSMul G E] (K : GCWComplex G (univ : Set E))

omit [CompactSpace G] in
include hG in
/-- **The homotopy between two constant maps for a compact Lie group.** Let `E` be a contractible
free `G`-complex and let `x`, `y` be fixed points of an action of `G` on the simply connected space
`M`. If `H^i(B_G; π_i(M)) = 0` for `2 ≤ i ≤ m`, then on the skeleton of dimension `m` of every free
`G`-complex `X` the constant maps to `x` and `y` are homotopic through equivariant maps. -/
theorem exists_homotopy_of_homotopyCohomology [ContractibleSpace E]
    (hfree : ∀ (g : G) (z : E), g • z = z → g = 1) {M : Type} [TopologicalSpace M]
    [SimplyConnectedSpace M] [MulAction G M] [ContinuousSMul G M] {x y : M}
    (hx : ∀ g : G, g • x = x) (hy : ∀ g : G, g • y = y) {m : ℕ}
    (hH : ∀ i, i + 2 ≤ m → Subsingleton (K.homotopyCohomology hG x i))
    {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    (L : GCWComplex G (univ : Set X)) (hL : ∀ (g : G) (z : X), g • z = z → g = 1) :
    ∃ F : C(L.skeletonAction m × I, M), (∀ (g : G) z s, F (g • z, s) = g • F (z, s)) ∧
      (∀ z, F (z, 0) = x) ∧ ∀ z, F (z, 1) = y := by
  have := hG.isTopologicalGroup
  have := locallyPathConnectedSpace_of_isFiniteDimRealLieGroup hG
  have := OrbitProjection.pathConnected_component G
  have := OrbitProjection.discrete_components G
  exact K.exists_homotopy_skeleton_of_contractible (Subgroup.connectedComponentOfOne G) hfree
    hx hy x hH L hL

omit [CompactSpace G] in
/-- The skeleta of a `G`-complex are Hausdorff spaces. -/
theorem t2Space_skeletonAction [IsTopologicalGroup G] (m : ℕ) : T2Space (K.skeletonAction m) :=
  K.t2Space_skeletonLT (m + 1)

/-- The skeleta of a complex of a compact group are compact, if there are finitely many cells in
each dimension. -/
theorem compactSpace_skeletonAction (m : ℕ) (hfin : ∀ n ≤ m, Finite (K.cell n)) :
    CompactSpace (K.skeletonAction m) :=
  isCompact_iff_compactSpace.1
    (K.isCompact_skeletonLT_of_finite (m + 1) fun n hn ↦ hfin n (Nat.lt_succ_iff.1 hn))

end RelGCWComplex

section Tangent

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (J : ModelWithCorners ℝ EG HG) [J.Boundaryless]
  {G : Type} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup J ∞ G] [CompactSpace G]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [SimplyConnectedSpace M]
  [MulAction G M] [ContinuousSMul G M] [ContMDiffSMul J IM ∞ G M] {x y : M}
  (hx : ∀ g : G, g • x = x) (hy : ∀ g : G, g • y = y)
  {E : Type} [TopologicalSpace E] [ContractibleSpace E] [MulAction G E] [ContinuousSMul G E]
  (K : GCWComplex G (univ : Set E)) (hfree : ∀ (g : G) (z : E), g • z = z → g = 1) {m : ℕ}
  (hH : ∀ i, i + 2 ≤ m → Subsingleton
    (K.homotopyCohomology (isFiniteDimRealLieGroup_of_lieGroup J G) x i))
  {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  (L : GCWComplex G (univ : Set X)) (hL : ∀ (g : G) (z : X), g • z = z → g = 1)
  (hfin : ∀ n ≤ m, Finite (L.cell n))

include hfree hH hL hfin

/-- **The representations at two fixed points of a compact Lie group.** Let the compact Lie group
`G` act smoothly on the simply connected manifold `M` with fixed points `x` and `y`, let `E` be a
contractible free `G`-complex and let `H^i(B_G; π_i(M)) = 0` for `2 ≤ i ≤ m`, `B_G = E/G`. Then
`Θ_x - Θ_y` is in the kernel of `KO_G(pt) → KO_G(X^(m))` for the skeleton `X^(m)` of every free
`G`-complex `X` with finitely many cells in the dimensions `≤ m`. See G. E. Bredon, *Introduction to
Compact Transformation Groups*, Theorem VI.10.2 (p. 355). -/
theorem pointPullback_tangentRep_skeleton_eq_zero_of_cohomology :
    pointPullback ℝ G (L.skeletonAction m) (GrothendieckAddGroup.of (tangentRep J IM hx).cls -
      GrothendieckAddGroup.of (tangentRep J IM hy).cls) = 0 := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup J G
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have := L.t2Space_skeletonAction m
  have := L.compactSpace_skeletonAction m hfin
  obtain ⟨F, hF, h0, h1⟩ :=
    K.exists_homotopy_of_homotopyCohomology hG hfree hx hy hH L hL
  exact pointPullback_tangentRep_eq_zero J IM hx hy F hF h0 h1

/-- The analogue of `TopComb.pointPullback_tangentRep_skeleton_eq_zero_of_cohomology` for the
difference of the complexifications of `Θ_x` and `Θ_y` and complex `G`-vector bundles. -/
theorem pointPullback_tangentDifference_skeleton_eq_zero_of_cohomology :
    pointPullback ℂ G (L.skeletonAction m) (tangentDifference J IM hx hy) = 0 := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup J G
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have := L.t2Space_skeletonAction m
  have := L.compactSpace_skeletonAction m hfin
  obtain ⟨F, hF, h0, h1⟩ :=
    K.exists_homotopy_of_homotopyCohomology hG hfree hx hy hH L hL
  exact pointPullback_complexRep_tangentRep_eq_zero J IM hx hy F hF h0 h1

end Tangent

end TopComb
