module

public import TopComb.TransformationGroups.CoveringAction
public import TopComb.TransformationGroups.CoveringLifts
public import TopComb.TransformationGroups.OrientationLift
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.Topology
public import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# Chapter I, Section 9: covering actions

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), Chapter I, Section 9: lifting the action of a connected Lie group to a covering space
(Theorem I.9.1), lifting an action with a stationary point (Theorem I.9.2) and lifting the action
of a Lie group, not necessarily connected, to a regular covering (Theorem I.9.3).

Encodings. A Lie group is, as in Section 0.6, a group with a smooth structure `LieGroup I ∞ G`
modelled on a finite-dimensional real space `E`; it is a topological group, locally path connected
and semilocally simply connected (TauCeti's `ModelWithCorners.semilocallySimplyConnectedSpace`),
which is what the proofs use of it (p. 62). "Locally arcwise connected" is
`LocallyPathConnectedSpace`. A covering space of `X` is a covering map `p : X' → X`
(`IsCoveringMap p`) with connected total space `X'`. An effective action is `FaithfulSMul`. A
covering group of `G` is a connected topological group `G'` with a homomorphism `π : G' →* G` that
is a covering map, and an action of `G'` on `X'` covers the action on `X` when
`p (g' • x') = π g' • p x'`. The deck transformations of `p` are Mathlib's `deck p`, and `F(G, X)`
is `MulAction.fixedPoints G X`. In Theorem I.9.2, `g ∈ G` fixing `x₀` acts on `π₁(X, x₀)` by the
map induced by `x ↦ g x` (`FundamentalGroup.mapOfEq`), and `p_* π₁(X', x₀')` is the range of the
map induced by `p`.

In Theorem I.9.3, a regular covering is one whose deck transformations act transitively on the
fibres (TauCeti's `Deck.IsRegular`). The set `[S¹, X]` of free homotopy classes of loops is the set
of path components of the free loop space `C(S¹, X)` (TauCeti's free loop components), and the
action of `G` on `[S¹, X]` preserves the image of `[S¹, X'] → [S¹, X]` when, for every `g ∈ G` and
every free loop `γ'` of `X'`, the loop `g ∘ p ∘ γ'` is joined in `C(S¹, X)` to `p ∘ δ'` for a free
loop `δ'` of `X'`. A covering group of `G` in the nonconnected sense is a topological group `G'`
with a surjective homomorphism `π : G' →* G` that is a covering map (no connectedness of `G'`).

The statements on the kernel, the number of sheets and stationary points in Theorem I.9.1 are made
for every covering group with an effective covering action, which by the uniqueness part
(`theorem_I_9_1_unique`) is the covering group of the theorem.

Corollary I.9.4. A manifold of dimension `n` is a topological manifold: a Hausdorff space `M` with
charts to `ℝⁿ`, `ChartedSpace (EuclideanSpace ℝ (Fin n)) M` (no smoothness, no countability
condition). An orientation of `M` is TauCeti's homological orientation
`HomologicalOrientation M (EuclideanSpace ℝ (Fin n)) n`: a choice of generators of the local
homology groups `H_n(M, M ∖ {x}; ℤ)` invariant under transport along paths. A nonorientable manifold
is a connected manifold with no orientation.

The orientable double covering of `M` is `TopComb.OrientationCover M (EuclideanSpace ℝ (Fin n)) n`,
the space of pairs of a point `x` of `M` and a generator of `H_n(M, M ∖ {x}; ℤ)`, with projection
`TopComb.OrientationCover.proj`; it is a Hausdorff `n`-manifold with charts pulled back from `M`,
the projection is a two-sheeted covering map, it is connected when `M` is nonorientable, and it is
orientable, with the canonical orientation `TopComb.OrientationCover.canonicalOrientation`
(`corollary_I_9_4_cover`). An action of `G` on it covers the action on `M` when
`(g • p).proj = g • p.proj`, and `g` acts by an orientation preserving homeomorphism when the
pullback of an orientation of the covering along `p ↦ g • p` is that orientation.
-/

@[expose] public section

open Set Topology Manifold Function

open scoped ContDiff

namespace CompactTransformationGroups

universe u v

/-- **Theorem I.9.1** (p. 63), existence. Let `G` be a connected Lie group acting effectively on a
connected, locally arcwise connected space `X` and let `p : X' → X` be a covering space of `X`.
Then there is a covering group `G'` of `G`, a connected topological group with a homomorphism
`π : G' →* G` that is a covering map, with an effective action of `G'` on `X'` covering the given
action. -/
theorem theorem_I_9_1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    {X : Type*} [TopologicalSpace X] [ConnectedSpace X] [LocallyPathConnectedSpace X]
    [MulAction G X] [ContinuousSMul G X] {X' : Type*} [TopologicalSpace X'] [ConnectedSpace X']
    {p : X' → X}
    [ConnectedSpace G] [FaithfulSMul G X] (hp : IsCoveringMap p) :
    ∃ (G' : Type u) (_ : Group G') (_ : TopologicalSpace G') (_ : IsTopologicalGroup G')
      (_ : ConnectedSpace G') (π : G' →* G) (_ : MulAction G' X'),
      IsCoveringMap π ∧ ContinuousSMul G' X' ∧ FaithfulSMul G' X' ∧
        ∀ (g' : G') (x' : X'), p (g' • x') = π g' • p x' := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ : LocallyPathConnectedSpace G := I.locallyPathConnectedSpace_of_chartedSpace G
  let _ := I.semilocallySimplyConnectedSpace G
  have := hp.isLocalHomeomorph.locallyPathConnectedSpace
  have : PathConnectedSpace X' := PathConnectedSpace.of_locallyPathConnectedSpace
  exact ⟨TopComb.CoveringGroup G hp, inferInstance, inferInstance, inferInstance, inferInstance,
    TopComb.coveringGroupProj G hp, inferInstance, TopComb.isCoveringMap_coveringGroupProj hp,
    inferInstance, inferInstance, TopComb.coveringGroupProj_smul hp⟩

/-- **Theorem I.9.1** (p. 63), uniqueness: "`G'` and its action on `X'` are unique". Two covering
groups `G₁`, `G₂` of the connected Lie group `G` with effective actions on `X'` covering the given
effective action are isomorphic as topological groups over `G`, by an isomorphism carrying one
action to the other. -/
theorem theorem_I_9_1_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    {X : Type*} [TopologicalSpace X] [ConnectedSpace X] [LocallyPathConnectedSpace X]
    [MulAction G X] [ContinuousSMul G X] {X' : Type*} [TopologicalSpace X'] [ConnectedSpace X']
    {p : X' → X}
    [ConnectedSpace G] [FaithfulSMul G X] (hp : IsCoveringMap p)
    {G₁ : Type*} [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁] [ConnectedSpace G₁]
    [MulAction G₁ X'] [ContinuousSMul G₁ X'] [FaithfulSMul G₁ X'] (π₁ : G₁ →* G)
    (hπ₁ : IsCoveringMap π₁) (h₁ : ∀ (g : G₁) (x' : X'), p (g • x') = π₁ g • p x')
    {G₂ : Type*} [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂] [ConnectedSpace G₂]
    [MulAction G₂ X'] [ContinuousSMul G₂ X'] [FaithfulSMul G₂ X'] (π₂ : G₂ →* G)
    (hπ₂ : IsCoveringMap π₂) (h₂ : ∀ (g : G₂) (x' : X'), p (g • x') = π₂ g • p x') :
    ∃ φ : G₁ ≃ₜ* G₂, (∀ g, π₂ (φ g) = π₁ g) ∧ ∀ g (x' : X'), φ g • x' = g • x' := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ : LocallyPathConnectedSpace G := I.locallyPathConnectedSpace_of_chartedSpace G
  let _ := I.semilocallySimplyConnectedSpace G
  have : PathConnectedSpace X' :=
    have := hp.isLocalHomeomorph.locallyPathConnectedSpace
    PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨φ₁, hφ₁, hφ₁'⟩ := TopComb.exists_continuousMulEquiv_coveringGroup hp π₁ hπ₁ h₁
  obtain ⟨φ₂, hφ₂, hφ₂'⟩ := TopComb.exists_continuousMulEquiv_coveringGroup hp π₂ hπ₂ h₂
  refine ⟨φ₁.symm.trans φ₂, fun g ↦ ?_, fun g x' ↦ ?_⟩
  · obtain ⟨c, rfl⟩ := φ₁.surjective g
    simp [hφ₁, hφ₂]
  · obtain ⟨c, rfl⟩ := φ₁.surjective g
    simp [hφ₁', hφ₂']

/-- **Theorem I.9.1** (p. 64), the kernel: "the kernel of `G' → G` is a subgroup of the group of
deck transformations of `X' → X`". For a covering group `G'` of the connected Lie group `G` with
an effective action on `X'` covering the given effective action, each element of the kernel of
`π : G' → G` acts on `X'` as a deck transformation, and this embeds the kernel in `deck p`. -/
theorem theorem_I_9_1_kernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    {X : Type*} [TopologicalSpace X] [ConnectedSpace X] [LocallyPathConnectedSpace X]
    [MulAction G X] [ContinuousSMul G X] {X' : Type*} [TopologicalSpace X'] [ConnectedSpace X']
    {p : X' → X}
    [ConnectedSpace G] [FaithfulSMul G X] (_hp : IsCoveringMap p)
    {G' : Type*} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [ConnectedSpace G']
    [MulAction G' X'] [ContinuousSMul G' X'] [FaithfulSMul G' X'] (π : G' →* G)
    (_hπ : IsCoveringMap π) (hcov : ∀ (g' : G') (x' : X'), p (g' • x') = π g' • p x') :
    ∃ ι : π.ker →* deck p, Injective ι ∧
      ∀ (k : π.ker) (x' : X'), ((ι k : deck p) : X' ≃ₜ X') x' = (k : G') • x' :=
  ⟨TopComb.kerToDeck hcov, TopComb.injective_kerToDeck hcov, TopComb.kerToDeck_apply hcov⟩

/-- **Theorem I.9.1** (p. 64), the number of sheets: if `X' → X` has finitely many sheets, then
so does `G' → G`, for a covering group `G'` of the connected Lie group `G` with an effective action
on `X'` covering the given effective action. -/
theorem theorem_I_9_1_finite {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    {X : Type*} [TopologicalSpace X] [ConnectedSpace X] [LocallyPathConnectedSpace X]
    [MulAction G X] [ContinuousSMul G X] {X' : Type*} [TopologicalSpace X'] [ConnectedSpace X']
    {p : X' → X}
    [ConnectedSpace G] [FaithfulSMul G X] (hp : IsCoveringMap p)
    {G' : Type*} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [ConnectedSpace G']
    [MulAction G' X'] [ContinuousSMul G' X'] [FaithfulSMul G' X'] (π : G' →* G)
    (_hπ : IsCoveringMap π) (hcov : ∀ (g' : G') (x' : X'), p (g' • x') = π g' • p x')
    (hfin : ∀ x : X, (p ⁻¹' {x}).Finite) : ∀ g : G, (π ⁻¹' {g}).Finite := by
  have : PathConnectedSpace X' :=
    have := hp.isLocalHomeomorph.locallyPathConnectedSpace
    PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  exact TopComb.finite_preimage_singleton_of_finite_fiber hp hcov (hfin x)

/-- **Theorem I.9.1** (p. 64), stationary points: if `G` has a stationary point in `X`, then
`G' = G` and `F(G', X')` is the full inverse image of `F(G, X)`. Here `G'` is a covering group of
the connected Lie group `G` with an effective action on `X'` covering the given effective action,
and `G' = G` means that `π : G' → G` is an isomorphism of topological groups. -/
theorem theorem_I_9_1_stationary {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    {X : Type*} [TopologicalSpace X] [ConnectedSpace X] [LocallyPathConnectedSpace X]
    [MulAction G X] [ContinuousSMul G X] {X' : Type*} [TopologicalSpace X'] [ConnectedSpace X']
    {p : X' → X}
    [ConnectedSpace G] [FaithfulSMul G X] (hp : IsCoveringMap p)
    {G' : Type*} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [ConnectedSpace G']
    [MulAction G' X'] [ContinuousSMul G' X'] [FaithfulSMul G' X'] (π : G' →* G)
    (hπ : IsCoveringMap π) (hcov : ∀ (g' : G') (x' : X'), p (g' • x') = π g' • p x')
    {x : X} (hx : x ∈ MulAction.fixedPoints G X) :
    (∃ e : G' ≃ₜ* G, ⇑e = π) ∧
      MulAction.fixedPoints G' X' = p ⁻¹' MulAction.fixedPoints G X := by
  have : PathConnectedSpace X' :=
    have := hp.isLocalHomeomorph.locallyPathConnectedSpace
    PathConnectedSpace.of_locallyPathConnectedSpace
  have hsurj : Surjective π := hπ.surjective
  exact ⟨TopComb.exists_continuousMulEquiv_of_mem_fixedPoints hp hcov hπ hsurj hx,
    TopComb.fixedPoints_eq_preimage hp hcov hsurj⟩

/-- **Theorem I.9.2** (p. 64). Let `G` be a Lie group (not necessarily connected) acting on a
connected and locally arcwise connected space `X`, and let `p : X' → X` be a covering space of
`X`. Let `x₀' ∈ X'` project to `x₀ ∈ X` and suppose that `G` leaves `x₀` stationary. Then there
exists a `G`-action on `X'` leaving `x₀'` stationary and covering the given action on `X` if and
only if the subgroup `p_*(π₁(X', x₀'))` is invariant under the action of `G` on `π₁(X, x₀)`. The
action is unique (`theorem_I_9_2_unique`). -/
theorem theorem_I_9_2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    {X : Type*} [TopologicalSpace X] [ConnectedSpace X] [LocallyPathConnectedSpace X]
    [MulAction G X] [ContinuousSMul G X] {X' : Type*} [TopologicalSpace X'] [ConnectedSpace X']
    {p : X' → X}
    (hp : IsCoveringMap p)
    (x₀' : X') (x₀ : X) (hx₀ : p x₀' = x₀) (hfix : ∀ g : G, g • x₀ = x₀) :
    (∃ _ : MulAction G X', ContinuousSMul G X' ∧ (∀ g : G, g • x₀' = x₀') ∧
        ∀ (g : G) (x' : X'), p (g • x') = g • p x') ↔
      ∀ g : G, (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ hx₀).range.map
          (FundamentalGroup.mapOfEq ⟨fun x ↦ g • x, continuous_const_smul g⟩ (hfix g)) ≤
        (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ hx₀).range := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ : LocallyPathConnectedSpace G := I.locallyPathConnectedSpace_of_chartedSpace G
  let _ := I.semilocallySimplyConnectedSpace G
  have : PathConnectedSpace X' :=
    have := hp.isLocalHomeomorph.locallyPathConnectedSpace
    PathConnectedSpace.of_locallyPathConnectedSpace
  subst hx₀
  rw [FundamentalGroup.mapOfEq_rfl]
  exact TopComb.exists_mulAction_lift_fixing_iff hp x₀' hfix

/-- **Theorem I.9.2** (p. 64), uniqueness. Any two actions of the Lie group `G` on `X'` leaving
`x₀'` stationary and covering the given action agree; this holds for any two families of maps
`Φ₁ g, Φ₂ g : X' → X'`, each continuous, fixing `x₀'` and covering `x ↦ g x`. -/
theorem theorem_I_9_2_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    {X : Type*} [TopologicalSpace X] [ConnectedSpace X] [LocallyPathConnectedSpace X]
    [MulAction G X] [ContinuousSMul G X] {X' : Type*} [TopologicalSpace X'] [ConnectedSpace X']
    {p : X' → X}
    (hp : IsCoveringMap p)
    (x₀' : X') (x₀ : X) (_hx₀ : p x₀' = x₀) (_hfix : ∀ g : G, g • x₀ = x₀)
    {Φ₁ Φ₂ : G → X' → X'} (h₁ : ∀ g, Continuous (Φ₁ g)) (h₂ : ∀ g, Continuous (Φ₂ g))
    (hΦ₁ : ∀ g x', p (Φ₁ g x') = g • p x') (hΦ₂ : ∀ g x', p (Φ₂ g x') = g • p x')
    (hx₁ : ∀ g, Φ₁ g x₀' = x₀') (hx₂ : ∀ g, Φ₂ g x₀' = x₀') : Φ₁ = Φ₂ := by
  have : PathConnectedSpace X' :=
    have := hp.isLocalHomeomorph.locallyPathConnectedSpace
    PathConnectedSpace.of_locallyPathConnectedSpace
  exact TopComb.eq_of_lifts_fixing hp h₁ h₂ hΦ₁ hΦ₂ hx₁ hx₂

/-- **Theorem I.9.3** (p. 66). Let `G` be a Lie group (not necessarily connected) acting
effectively on a connected, locally arcwise connected and semilocally 1-connected space `X`. Let
`X'` be a regular covering space of `X`. A necessary and sufficient condition for there to exist a
covering group `G'` of `G` (in the nonconnected sense) and an effective action of `G'` on `X'`
covering that of `G` on `X` is that the action of `G` on the set `[S¹, X]` of free homotopy
classes preserves the image of `[S¹, X'] → [S¹, X]`. The exact sequence is
`theorem_I_9_3_exact`. -/
theorem theorem_I_9_3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    {X : Type*} [TopologicalSpace X] [ConnectedSpace X] [LocallyPathConnectedSpace X]
    [TauCeti.SemilocallySimplyConnectedSpace X] [MulAction G X] [ContinuousSMul G X]
    [FaithfulSMul G X]
    {X' : Type v} [TopologicalSpace X'] [ConnectedSpace X'] {p : X' → X}
    (hp : IsCoveringMap p) (hreg : TauCeti.Deck.IsRegular p) :
    (∃ (G' : Type v) (_ : Group G') (_ : TopologicalSpace G') (_ : IsTopologicalGroup G')
        (π : G' →* G) (_ : MulAction G' X'),
        IsCoveringMap π ∧ Surjective π ∧ ContinuousSMul G' X' ∧ FaithfulSMul G' X' ∧
          ∀ (g' : G') (x' : X'), p (g' • x') = π g' • p x') ↔
      ∀ (g : G) (γ' : C(Circle, X')), ∃ δ' : C(Circle, X'),
        Joined ((⟨fun x ↦ g • x, continuous_const_smul g⟩ : C(X, X)).comp
            ((⟨p, hp.continuous⟩ : C(X', X)).comp γ'))
          ((⟨p, hp.continuous⟩ : C(X', X)).comp δ') := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ : LocallyPathConnectedSpace G := I.locallyPathConnectedSpace_of_chartedSpace G
  let _ := I.semilocallySimplyConnectedSpace G
  have := hp.isLocalHomeomorph.locallyPathConnectedSpace
  have : PathConnectedSpace X' := PathConnectedSpace.of_locallyPathConnectedSpace
  have : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  constructor
  · rintro ⟨G', _, _, _, π, _, -, hπ, _, -, hcov⟩ g
    exact TopComb.preservesCoveringLoops_of_surjective hp hπ hcov g
  · intro hG
    exact ⟨TopComb.CoveringLiftGroup G hp, inferInstance, inferInstance, inferInstance,
      TopComb.CoveringLiftGroup.proj G hp, inferInstance,
      TopComb.CoveringLiftGroup.isCoveringMap_proj hp hreg hG,
      TopComb.CoveringLiftGroup.surjective_proj hp hreg hG, inferInstance, inferInstance,
      TopComb.CoveringLiftGroup.proj_smul hp⟩

/-- **Theorem I.9.3** (p. 66), the exact sequence. Under the condition of Theorem I.9.3, `G'` can
be chosen so that there is an exact sequence `1 → Δ' → G' → G → 1`, where `Δ'` is the group of
deck transformations of `X' → X`: the kernel of `π` is isomorphic to `Δ'`, an element of the
kernel acting on `X'` as the corresponding deck transformation. -/
theorem theorem_I_9_3_exact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    {X : Type*} [TopologicalSpace X] [ConnectedSpace X] [LocallyPathConnectedSpace X]
    [TauCeti.SemilocallySimplyConnectedSpace X] [MulAction G X] [ContinuousSMul G X]
    [FaithfulSMul G X]
    {X' : Type v} [TopologicalSpace X'] [ConnectedSpace X'] {p : X' → X}
    (hp : IsCoveringMap p) (hreg : TauCeti.Deck.IsRegular p)
    (hG : ∀ (g : G) (γ' : C(Circle, X')), ∃ δ' : C(Circle, X'),
      Joined ((⟨fun x ↦ g • x, continuous_const_smul g⟩ : C(X, X)).comp
          ((⟨p, hp.continuous⟩ : C(X', X)).comp γ'))
        ((⟨p, hp.continuous⟩ : C(X', X)).comp δ')) :
    ∃ (G' : Type v) (_ : Group G') (_ : TopologicalSpace G') (_ : IsTopologicalGroup G')
      (π : G' →* G) (_ : MulAction G' X'),
      IsCoveringMap π ∧ Surjective π ∧ ContinuousSMul G' X' ∧ FaithfulSMul G' X' ∧
        (∀ (g' : G') (x' : X'), p (g' • x') = π g' • p x') ∧
        ∃ e : π.ker ≃* deck p, ∀ (k : π.ker) (x' : X'), (e k : X' ≃ₜ X') x' = (k : G') • x' := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ : LocallyPathConnectedSpace G := I.locallyPathConnectedSpace_of_chartedSpace G
  let _ := I.semilocallySimplyConnectedSpace G
  have := hp.isLocalHomeomorph.locallyPathConnectedSpace
  have : PathConnectedSpace X' := PathConnectedSpace.of_locallyPathConnectedSpace
  have : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  exact ⟨TopComb.CoveringLiftGroup G hp, inferInstance, inferInstance, inferInstance,
    TopComb.CoveringLiftGroup.proj G hp, inferInstance,
    TopComb.CoveringLiftGroup.isCoveringMap_proj hp hreg hG,
    TopComb.CoveringLiftGroup.surjective_proj hp hreg hG, inferInstance, inferInstance,
    TopComb.CoveringLiftGroup.proj_smul hp,
    MulEquiv.ofBijective _ (TopComb.CoveringLiftGroup.bijective_kerToDeck_proj hp),
    fun k x' ↦ TopComb.kerToDeck_apply (TopComb.CoveringLiftGroup.proj_smul hp) k x'⟩

section Orientation

open TopComb TauCeti

/-- **Corollary I.9.4** (p. 67), the orientable double covering. For a nonorientable manifold `M`
of dimension `n`, the orientation cover `M'` is a two-sheeted covering space of `M`, connected and
orientable. -/
theorem corollary_I_9_4_cover {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ConnectedSpace M]
    (hM : IsEmpty (HomologicalOrientation M (EuclideanSpace ℝ (Fin n)) n)) :
    IsCoveringMap (OrientationCover.proj : OrientationCover M (EuclideanSpace ℝ (Fin n)) n → M) ∧
      (∀ x : M, Nat.card
        ((OrientationCover.proj : OrientationCover M (EuclideanSpace ℝ (Fin n)) n → M) ⁻¹' {x}) =
          2) ∧
      ConnectedSpace (OrientationCover M (EuclideanSpace ℝ (Fin n)) n) ∧
      Nonempty (HomologicalOrientation (OrientationCover M (EuclideanSpace ℝ (Fin n)) n)
        (EuclideanSpace ℝ (Fin n)) n) :=
  ⟨OrientationCover.isCoveringMap_proj, OrientationCover.natCard_fiber (by simp),
    (OrientationCover.connectedSpace_iff_isEmpty_homologicalOrientation (by simp)).2 hM,
    ⟨OrientationCover.canonicalOrientation⟩⟩

/-- **Corollary I.9.4** (p. 67), existence. If `G` is a Lie group (not necessarily connected)
acting on a nonorientable manifold `M`, then there is a covering action of `G` on the orientable
double covering `M'` of `M` by orientation preserving homeomorphisms: a continuous action of `G` on
`M'` covering the action on `M`, each element of `G` preserving each orientation of `M'`. The
action is unique (`corollary_I_9_4_unique`). -/
theorem corollary_I_9_4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ConnectedSpace M] [MulAction G M]
    [ContinuousSMul G M] (hM : IsEmpty (HomologicalOrientation M (EuclideanSpace ℝ (Fin n)) n)) :
    ∃ _ : MulAction G (OrientationCover M (EuclideanSpace ℝ (Fin n)) n),
      ContinuousSMul G (OrientationCover M (EuclideanSpace ℝ (Fin n)) n) ∧
      (∀ (g : G) (p : OrientationCover M (EuclideanSpace ℝ (Fin n)) n),
        (g • p).proj = g • p.proj) ∧
      ∀ (o : HomologicalOrientation (OrientationCover M (EuclideanSpace ℝ (Fin n)) n)
        (EuclideanSpace ℝ (Fin n)) n) (g : G),
        ∃ h : IsOpenEmbedding fun p : OrientationCover M (EuclideanSpace ℝ (Fin n)) n ↦ g • p,
          o.comap h = o := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ : LocallyPathConnectedSpace G := I.locallyPathConnectedSpace_of_chartedSpace G
  have := (OrientationCover.connectedSpace_iff_isEmpty_homologicalOrientation
    (E := EuclideanSpace ℝ (Fin n)) (by simp)).2 hM
  refine ⟨OrientationCover.instMulAction, OrientationCover.instContinuousSMul,
    OrientationCover.proj_smul, fun o g ↦ ⟨OrientationCover.isOpenEmbedding_smul g, ?_⟩⟩
  exact (OrientationCover.comap_eq_self_iff_comap_canonicalOrientation_eq (by simp) _ o).2
    (OrientationCover.comap_smul_canonicalOrientation g)

/-- **Corollary I.9.4** (p. 67), uniqueness. Any two actions of `G` on the orientable double
covering `M'` of a nonorientable manifold `M` covering the action on `M` by orientation preserving
homeomorphisms agree; this holds for any two families of open embeddings `Φ₁ g, Φ₂ g : M' → M'`,
each covering `x ↦ g x` and preserving a given orientation of `M'`. -/
theorem corollary_I_9_4_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ConnectedSpace M] [MulAction G M]
    [ContinuousSMul G M] (hM : IsEmpty (HomologicalOrientation M (EuclideanSpace ℝ (Fin n)) n))
    (o : HomologicalOrientation (OrientationCover M (EuclideanSpace ℝ (Fin n)) n)
      (EuclideanSpace ℝ (Fin n)) n)
    {Φ₁ Φ₂ : G → OrientationCover M (EuclideanSpace ℝ (Fin n)) n →
      OrientationCover M (EuclideanSpace ℝ (Fin n)) n}
    (h₁ : ∀ g, IsOpenEmbedding (Φ₁ g)) (h₂ : ∀ g, IsOpenEmbedding (Φ₂ g))
    (hΦ₁ : ∀ g p, (Φ₁ g p).proj = g • p.proj) (hΦ₂ : ∀ g p, (Φ₂ g p).proj = g • p.proj)
    (ho₁ : ∀ g, o.comap (h₁ g) = o) (ho₂ : ∀ g, o.comap (h₂ g) = o) : Φ₁ = Φ₂ := by
  have := (OrientationCover.connectedSpace_iff_isEmpty_homologicalOrientation
    (E := EuclideanSpace ℝ (Fin n)) (by simp)).2 hM
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  funext g
  exact (OrientationCover.eq_smul_of_comap_eq hd h₁ hΦ₁
      (fun g ↦ (OrientationCover.comap_eq_self_iff_comap_canonicalOrientation_eq hd _ o).1
        (ho₁ g)) g).trans
    (OrientationCover.eq_smul_of_comap_eq hd h₂ hΦ₂
      (fun g ↦ (OrientationCover.comap_eq_self_iff_comap_canonicalOrientation_eq hd _ o).1
        (ho₂ g)) g).symm

end Orientation

end CompactTransformationGroups
