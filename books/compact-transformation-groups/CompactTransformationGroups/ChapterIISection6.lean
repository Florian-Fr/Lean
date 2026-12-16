module

public import TopComb.TransformationGroups.OrbitFundamentalGroup

/-!
# Chapter II, Section 6: path lifting

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), Chapter II, Section 6: cross sections over arcs (Lemma II.6.1), the lifting of paths in
orbit spaces (Theorem II.6.2) and its consequences for fundamental groups and first homology of
orbit spaces (Corollaries II.6.3–II.6.5).

Encodings. A compact Lie group is, as in Section II.5, a compact group with a smooth structure
`LieGroup I ∞ G` modelled on a finite-dimensional real space `E`. A `G`-space is a Hausdorff space
with a continuous action `[ContinuousSMul G X]`, as in Chapter I. The orbit space `X/G` is
`MulAction.orbitRel.Quotient G X`, and the orbit map `π : X → X/G` is
`Quotient.mk (orbitRel G X)`, as a continuous map `TopComb.orbitMap G X`. `I = [0, 1]` is
`unitInterval`; a path `I → Y` is a continuous map `C(unitInterval, Y)`, and a global cross section
of `π` is a continuous map `σ : X/G → X` with `π ∘ σ = id`. Arcwise connected is
`[PathConnectedSpace X]`. The fundamental group of `X` at `x` is `FundamentalGroup X x`, with the
map `FundamentalGroup.map (orbitMap G X) x` to that of `X/G` at `π x`. A space `Y` is locally
simply connected (`TopComb.IsLocallySimplyConnected Y`) when every neighbourhood `V` of a point `y`
contains a neighbourhood `U` of `y` such that every loop at `y` in `U` is null-homotopic in `V`,
that is, `π₁(U, y) → π₁(V, y)` is trivial: the form used in the proof of Corollary II.6.4. A
completely regular `G`-space has `[CompletelyRegularSpace X] [T2Space X]`. Singular homology
`H₁(Y; R)` is the homology in degree `1` of the singular chain complex
`(TauCeti.singularChains R).obj (TopCat.of Y)`, and the map induced by `π` is
`ContinuousMap.singularHomologyMap R 1 (orbitMap G X)`; these statements take `X` in the lowest
universe `Type`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function TopComb

open scoped ContDiff

namespace CompactTransformationGroups

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E M)
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]

include I

/-- **Lemma II.6.1** (p. 90). If `X` is a `G`-space, `G` compact Lie, and if `X/G` is
homeomorphic to `I = [0, 1]`, then there is a global cross section for the orbit map
`π : X → X/G`. -/
theorem lemma_II_6_1 [CompactSpace G] {X : Type*} [TopologicalSpace X] [T2Space X]
    [MulAction G X] [ContinuousSMul G X] (e : orbitRel.Quotient G X ≃ₜ unitInterval) :
    ∃ σ : C(orbitRel.Quotient G X, X), ∀ q, Quotient.mk (orbitRel G X) (σ q) = q :=
  exists_section_of_homeomorph_unitInterval (isFiniteDimRealLieGroup_of_lieGroup I G) e

/-- **Lemma II.6.1 for intervals.** If `X` is a completely regular `G`-space, `G` compact Lie,
and if `X/G` is homeomorphic to an interval `J` of `ℝ` (an order-connected subset), then there is
a global cross section for the orbit map `π : X → X/G`. -/
theorem lemma_II_6_1_interval [CompactSpace G] {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompletelyRegularSpace X] [MulAction G X] [ContinuousSMul G X] {J : Set ℝ}
    (hJ : J.OrdConnected) (e : orbitRel.Quotient G X ≃ₜ J) :
    ∃ σ : C(orbitRel.Quotient G X, X), ∀ q, Quotient.mk (orbitRel G X) (σ q) = q :=
  exists_section_of_homeomorph (isFiniteDimRealLieGroup_of_lieGroup I G) hJ e

/-- **Theorem II.6.2** (p. 91). Let `X` be a `G`-space, `G` compact Lie, and let
`f : I → X/G` be any path. Then there exists a lifting `f' : I → X`, `π ∘ f' = f`. -/
theorem theorem_II_6_2 [CompactSpace G] {X : Type*} [TopologicalSpace X] [T2Space X]
    [MulAction G X] [ContinuousSMul G X] (f : C(unitInterval, orbitRel.Quotient G X)) :
    ∃ f' : C(unitInterval, X), ∀ t, Quotient.mk (orbitRel G X) (f' t) = f t :=
  exists_lift_path (isFiniteDimRealLieGroup_of_lieGroup I G) f

/-- **Theorem II.6.2 with a prescribed starting point.** Let `X` be a `G`-space, `G` compact Lie,
let `f : I → X/G` be a path and let `x₀ ∈ X` lie over `f(0)`. Then there is a lifting
`f' : I → X` of `f` with `f'(0) = x₀`. -/
theorem theorem_II_6_2_start [CompactSpace G] {X : Type*} [TopologicalSpace X] [T2Space X]
    [MulAction G X] [ContinuousSMul G X] (f : C(unitInterval, orbitRel.Quotient G X)) {x₀ : X}
    (hx₀ : Quotient.mk (orbitRel G X) x₀ = f 0) :
    ∃ f' : C(unitInterval, X), (∀ t, Quotient.mk (orbitRel G X) (f' t) = f t) ∧ f' 0 = x₀ :=
  exists_lift_path_of_mk_eq (isFiniteDimRealLieGroup_of_lieGroup I G) f hx₀

/-- **Corollary II.6.3** (p. 91), first part. If `X` is an arcwise connected `G`-space, `G`
compact Lie, and if there is an orbit which is connected, then the fundamental group of `X` maps
onto that of `X/G` (at every base point `x`). -/
theorem corollary_II_6_3 [CompactSpace G] {X : Type*} [TopologicalSpace X] [T2Space X]
    [MulAction G X] [ContinuousSMul G X] [PathConnectedSpace X]
    (h : ∃ x : X, IsConnected (orbit G x)) (x : X) :
    Surjective (FundamentalGroup.map (orbitMap G X) x) :=
  fundamentalGroup_map_orbitMap_surjective (isFiniteDimRealLieGroup_of_lieGroup I G) h x

/-- **Corollary II.6.3** (p. 91), second part. If `X` is a simply connected `G`-space, `G`
compact Lie, and if there is an orbit which is connected, then `X/G` is simply connected. -/
theorem corollary_II_6_3_simplyConnected [CompactSpace G] {X : Type*} [TopologicalSpace X]
    [T2Space X] [MulAction G X] [ContinuousSMul G X] [SimplyConnectedSpace X]
    (h : ∃ x : X, IsConnected (orbit G x)) : SimplyConnectedSpace (orbitRel.Quotient G X) :=
  simplyConnectedSpace_orbitRel_quotient (isFiniteDimRealLieGroup_of_lieGroup I G) h

/-- **Corollary II.6.4** (p. 92). If `X` is an arcwise connected, locally simply connected,
completely regular `G`-space, `G` compact Lie, then `X/G` is locally simply connected. -/
theorem corollary_II_6_4 [CompactSpace G] {X : Type*}
    [TopologicalSpace X] [T2Space X] [CompletelyRegularSpace X] [MulAction G X]
    [ContinuousSMul G X] [PathConnectedSpace X] (hX : IsLocallySimplyConnected X) :
    IsLocallySimplyConnected (orbitRel.Quotient G X) :=
  isLocallySimplyConnected_orbitRel_quotient (isFiniteDimRealLieGroup_of_lieGroup I G) hX

/-- **Corollary II.6.5** (p. 92). Let `X` be an arcwise connected `G`-space, `G` compact Lie.
Then `H₁(X; ℚ) → H₁(X/G; ℚ)` is onto (rational singular homology). -/
theorem corollary_II_6_5 [CompactSpace G] {X : Type} [TopologicalSpace X] [T2Space X]
    [MulAction G X] [ContinuousSMul G X] [PathConnectedSpace X] :
    Surjective (ContinuousMap.singularHomologyMap ℚ 1 (orbitMap G X)) :=
  singularHomologyMap_orbitMap_surjective_rat (isFiniteDimRealLieGroup_of_lieGroup I G)

/-- **Corollary II.6.5, integral form** (the main step of its proof, p. 92). Let `X` be an
arcwise connected `G`-space, `G` compact Lie. Then for every `a ∈ H₁(X/G; ℤ)` there is `n ≥ 1`
such that `n a` is the image of a class in `H₁(X; ℤ)`. -/
theorem corollary_II_6_5_integral [CompactSpace G] {X : Type} [TopologicalSpace X] [T2Space X]
    [MulAction G X] [ContinuousSMul G X] [PathConnectedSpace X]
    (a : ((TauCeti.singularChains ℤ).obj (TopCat.of (orbitRel.Quotient G X))).homology 1) :
    ∃ n : ℕ, 0 < n ∧
      n • a ∈ LinearMap.range (ContinuousMap.singularHomologyMap ℤ 1 (orbitMap G X)) :=
  exists_nsmul_mem_range_singularHomologyMap (isFiniteDimRealLieGroup_of_lieGroup I G) a

end CompactTransformationGroups
