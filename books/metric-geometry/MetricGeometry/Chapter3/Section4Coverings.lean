module

public import TopComb.MetricCoverings.Overview
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Deck
import TauCeti.AlgebraicTopology.UniversalCover.SemilocallySimplyConnected

/-!
# Chapter 3, Section 4: coverings

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 3.4.2, pp. 79–83.

A covering map is `IsCoveringMap f`. The group of deck transformations is `deck f`, a subgroup of
the homeomorphisms of `X`. A covering is regular if it is `TauCeti.Deck.IsRegular f`: it is
surjective, and the deck transformations act transitively on the fibres. A covering is universal if
the covering space is simply connected.
-/

@[expose] public section

open Set TauCeti Metric TopComb.LengthStructures TopComb.MetricGluing TopComb.MetricCoverings
open scoped Topology ENNReal

namespace MetricGeometry

/-- **Section 3.4.2** (p. 79), covering maps: `f` is a covering map if and only if every point `y`
has an open neighbourhood `V` whose preimage is a disjoint union of open sets, each of which `f`
maps homeomorphically onto `V`. -/
theorem text_3_4_2_covering {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} :
    IsCoveringMap f ↔ ∀ y, ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧
      ∃ S : Set (Set X), ⋃₀ S = f ⁻¹' V ∧ S.PairwiseDisjoint id ∧
        ∀ U ∈ S, ∃ φ : OpenPartialHomeomorph X Y, ⇑φ = f ∧ φ.source = U ∧ φ.target = V :=
  isCoveringMap_iff_isEvenlyCoveredSet

section Metric

variable {X Y : Type*} [EMetricSpace X] [EMetricSpace Y] {f : X → Y}

/-- **Exercise 3.4.7** (p. 79): let `f` be a covering map and a local isometry of length spaces. If
the ball of radius `r` at `y` is evenly covered, then different points over `y` have distance at
least `2 r`. -/
theorem exercise_3_4_7 [IsLengthSpace X] (hf : IsLocalIsometry f) {y : Y} {r : ℝ≥0∞}
    (h : IsEvenlyCoveredSet f (eball y r)) {x x' : X} (hx : f x = y) (hx' : f x' = y)
    (hne : x ≠ x') : 2 * r ≤ edist x x' :=
  two_mul_le_edist_of_isEvenlyCoveredSet hf.isArcwiseIsometry h hx hx' hne

/-- **Exercise 3.4.8** (p. 80): let `f : X → Y` be a covering map and a local isometry of length
spaces. If `Y` is complete, then `X` is complete. -/
theorem exercise_3_4_8 [IsLengthSpace X] [CompleteSpace Y] (hc : IsCoveringMap f)
    (hf : IsLocalIsometry f) : CompleteSpace X :=
  completeSpace_of_isCoveringMap hc hf.isArcwiseIsometry

/-- **Exercise 3.4.9** (p. 80): let `f : X → Y` be a covering map and a local isometry of length
spaces, `f x₁ = y₁` and `ε > 0`. There is a point `x₂` over `y₂` with `|x₁x₂| ≤ |y₁y₂| + ε`. -/
theorem exercise_3_4_9 [IsLengthSpace Y] (hc : IsCoveringMap f) (hf : IsLocalIsometry f)
    {x₁ : X} {y₁ y₂ : Y} (h₁ : f x₁ = y₁) {ε : ℝ≥0∞} (hε : 0 < ε) :
    y₂ ∈ range f → ∃ x₂, f x₂ = y₂ ∧ edist x₁ x₂ ≤ edist y₁ y₂ + ε := by
  subst h₁
  rintro ⟨x, rfl⟩
  rcases eq_or_ne (edist (f x₁) (f x)) ∞ with h | h
  · exact ⟨x, rfl, by simp [h]⟩
  · obtain ⟨x₂, h1, h2⟩ := hc.hasCurveLifting.exists_edist_lt hf.isArcwiseIsometry
      (ENNReal.lt_add_right h hε.ne')
    exact ⟨x₂, h1, h2.le⟩

/-- **Exercise 3.4.9** (p. 80), strictly intrinsic metrics: if the metric of `Y` is strictly
intrinsic, then `x₂` can be chosen with `|x₁x₂| = |y₁y₂|`, if this distance is finite. -/
theorem exercise_3_4_9_strictly [IsLengthSpace X] [IsStrictlyIntrinsic Y] (hc : IsCoveringMap f)
    (hf : IsLocalIsometry f) {x₁ : X} {y₁ y₂ : Y} (h₁ : f x₁ = y₁) (h : edist y₁ y₂ ≠ ∞) :
    ∃ x₂, f x₂ = y₂ ∧ edist x₁ x₂ = edist y₁ y₂ := by
  subst h₁
  exact hc.hasCurveLifting.exists_edist_eq hf.isArcwiseIsometry h

/-- **Exercise 3.4.10** (p. 80): let `f : X → Y` be a surjective covering map and a local isometry
of length spaces. If `X` is complete, then `Y` is complete. -/
theorem exercise_3_4_10 [IsLengthSpace X] [IsLengthSpace Y] [CompleteSpace X]
    (hc : IsCoveringMap f) (hf : IsLocalIsometry f) (hs : Function.Surjective f) :
    CompleteSpace Y :=
  hc.hasCurveLifting.completeSpace hf.isArcwiseIsometry hs

end Metric

/-! ### Universal coverings -/

/-- **Theorem 3.4.11** (p. 80), existence: a connected, locally arcwise connected space that is
locally simply connected in the large has a universal covering. -/
theorem theorem_3_4_11_exists.{u} {Y : Type u} [TopologicalSpace Y] [ConnectedSpace Y]
    [LocallyPathConnectedSpace Y] [SemilocallySimplyConnectedSpace Y] :
    ∃ (X : Type u) (_ : TopologicalSpace X) (f : X → Y),
      IsCoveringMap f ∧ Function.Surjective f ∧ SimplyConnectedSpace X := by
  have : PathConnectedSpace Y := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  obtain ⟨y⟩ : Nonempty Y := inferInstance
  exact ⟨UniversalCover y, inferInstance, UniversalCover.proj, UniversalCover.isCoveringMap y,
    UniversalCover.proj_surjective, inferInstance⟩

/-- **Theorem 3.4.11** (p. 80), uniqueness: two universal coverings of a locally arcwise connected
space `Y` are equivalent, by an equivalence that maps a given point `x₁` to a given point `x₂` over
the same point of `Y`. -/
theorem theorem_3_4_11_unique {X₁ X₂ Y : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    [TopologicalSpace Y] [LocallyPathConnectedSpace Y] [SimplyConnectedSpace X₁]
    [SimplyConnectedSpace X₂] {f₁ : X₁ → Y} {f₂ : X₂ → Y} (h₁ : IsCoveringMap f₁)
    (h₂ : IsCoveringMap f₂) {x₁ : X₁} {x₂ : X₂} (h : f₁ x₁ = f₂ x₂) :
    ∃ e : X₁ ≃ₜ X₂, e x₁ = x₂ ∧ f₂ ∘ e = f₁ := by
  have := h₁.isLocalHomeomorph.locallyPathConnectedSpace
  have := h₂.isLocalHomeomorph.locallyPathConnectedSpace
  exact IsCoveringMap.exists_homeomorph_comp_eq_of_simplyConnectedSpace h₁ h₂ h rfl

/-- **Section 3.4.2** (pp. 81–82), regular coverings: let `f` be a covering map of an arcwise
connected, locally arcwise connected space onto an arcwise connected space. The following are
equivalent: the deck transformations act transitively on the fibres; the image of the fundamental
group of `X` in the one of `Y` is a normal subgroup. -/
theorem text_3_4_2_regular {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] [LocallyPathConnectedSpace X] [PathConnectedSpace Y] {f : X → Y}
    (hf : IsCoveringMap f) {y : Y} (x : f ⁻¹' {y}) :
    (Function.Surjective f ∧ ∀ x₁ x₂, f x₁ = f x₂ → ∃ h ∈ deck f, h x₁ = x₂) ↔
      (FundamentalGroup.mapOfEq ⟨f, hf.continuous⟩ x.2).range.Normal := by
  rw [← IsCoveringMap.isRegular_iff_normal_range hf x, Deck.isRegular_iff_exists_apply_eq]
  refine and_congr_right fun _ => ⟨fun h x₁ x₂ h1 => ?_, fun h x₁ x₂ h1 => ?_⟩
  · obtain ⟨g, hg, h2⟩ := h x₁ x₂ h1
    exact ⟨⟨g, hg⟩, h2⟩
  · obtain ⟨g, h2⟩ := h h1
    exact ⟨g.1, g.2, h2⟩

/-- **Section 3.4.2** (p. 82): universal coverings are regular, and their group of deck
transformations is isomorphic to the fundamental group of the base. (A group is isomorphic to its
opposite group by `g ↦ g⁻¹`.) -/
theorem text_3_4_2_deck {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [PathConnectedSpace Y] {f : X → Y}
    (hf : IsCoveringMap f) (y : Y) :
    Deck.IsRegular f ∧ Nonempty (deck f ≃* FundamentalGroup Y y) := by
  have h := isRegular_of_simplyConnectedSpace hf
  obtain ⟨x, hx⟩ := h.1 y
  exact ⟨h, ⟨(h.deckFundamentalGroupEquiv hf ⟨x, hx⟩).trans (MulEquiv.inv' _).symm⟩⟩

/-- **Example 3.4.12** (p. 82), the circle: the deck transformations of `x ↦ (cos x, sin x)` are the
maps `x ↦ x + 2πk` with an integer `k`. -/
theorem example_3_4_12_circle :
    (∀ x : ℝ, (Circle.exp x : ℂ) = Real.cos x + Real.sin x * Complex.I) ∧
    IsCoveringMap Circle.exp ∧
    ∀ φ : ℝ ≃ₜ ℝ, φ ∈ deck Circle.exp ↔ ∃ k : ℤ, ∀ x, φ x = x + 2 * Real.pi * k :=
  ⟨fun x => by rw [Circle.coe_exp, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin],
    Circle.isCoveringMap_exp, fun _ => mem_deck_circle_exp_iff⟩

/-- **Example 3.4.12** (p. 82), the torus: the deck transformations of the standard covering of the
torus by the plane are the translations by the vectors `(2πk, 2πl)` with integers `k`, `l`. -/
theorem example_3_4_12_torus :
    IsCoveringMap (Prod.map Circle.exp Circle.exp : ℝ × ℝ → Circle × Circle) ∧
    ∀ φ : ℝ × ℝ ≃ₜ ℝ × ℝ, φ ∈ deck (Prod.map Circle.exp Circle.exp : ℝ × ℝ → Circle × Circle) ↔
      ∃ k l : ℤ, ∀ x, φ x = x + (2 * Real.pi * k, 2 * Real.pi * l) :=
  ⟨isCoveringMap_torus, fun _ => mem_deck_torus_iff⟩

/-- **Example 3.4.12** (p. 82), the projective plane: the deck transformations of the covering of
the projective plane by the sphere are the identity and `x ↦ -x`, and they are different. -/
theorem example_3_4_12_projective :
    IsCoveringMap (RealProjectiveSpace.mk 2) ∧
    (∀ φ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      φ ∈ deck (RealProjectiveSpace.mk 2) ↔ (∀ x, φ x = x) ∨ ∀ x, φ x = -x) ∧
    Nat.card (deck (RealProjectiveSpace.mk 2)) = 2 := by
  refine ⟨(RealProjectiveSpace.isQuotientCoveringMap_mk 2).isCoveringMap,
    fun φ => ⟨fun h => ?_, ?_⟩, RealProjectiveSpace.card_deck 2 (by norm_num)⟩
  · rcases RealProjectiveSpace.eq_one_or_eq_antipode 2 (by norm_num) ⟨φ, h⟩ with h1 | h1
    · exact .inl fun x => congrArg (fun ψ : deck (RealProjectiveSpace.mk 2) => ψ.1 x) h1
    · exact .inr fun x => (congrArg (fun ψ : deck (RealProjectiveSpace.mk 2) => ψ.1 x) h1).trans
        (RealProjectiveSpace.antipode_apply 2 x)
  · rintro (h | h)
    · rw [show φ = 1 from Homeomorph.ext h]
      exact one_mem _
    · rw [show φ = (RealProjectiveSpace.antipode 2).1 from
        Homeomorph.ext fun x => (h x).trans (RealProjectiveSpace.antipode_apply 2 x).symm]
      exact (RealProjectiveSpace.antipode 2).2

/-- **Section 3.4.2** (p. 82): let `f : X → Y` be a covering map to a length space, and let `X` have
the lifted length metric. Then all deck transformations are isometries. -/
theorem text_3_4_2_isometries {X Y : Type*} [EMetricSpace X] [EMetricSpace Y] [IsLengthSpace X]
    {f : X → Y} (hf : IsLocalIsometry f) {h : X ≃ₜ X} (hh : f = f ∘ h) : Isometry h :=
  isometry_of_mem_deck hf.isArcwiseIsometry (deck.mem_iff.2 hh.symm)

/-- **Section 3.4.2** (p. 82): the fundamental group of a length space acts by isometries on the
universal covering with the lifted metric; the projection is a local isometry, and its fibres are
the orbits. -/
theorem text_3_4_2_fundamentalGroup {X : Type*} [MetricSpace X] [IsLengthSpace X]
    [SemilocallySimplyConnectedSpace X] (x₀ : X) :
    IsLengthSpace (UniversalCover x₀) ∧
    IsLocalIsometry (UniversalCover.proj : UniversalCover x₀ → X) ∧
    IsIsometricSMul (FundamentalGroup X x₀) (UniversalCover x₀) ∧
    ∀ p q : UniversalCover x₀, p.proj = q.proj ↔
      p ∈ MulAction.orbit (FundamentalGroup X x₀) q :=
  ⟨inferInstance, isLocalIsometry_proj x₀, inferInstance, fun _ _ =>
    UniversalCover.proj_eq_iff_mem_orbit⟩

/-! ### Groups of deck transformations -/

/-- **Definition 3.4.13** (p. 83): an action is free if `g x ≠ x` for all `x` and all `g ≠ e`. -/
theorem definition_3_4_13 {G X : Type*} [Group G] [MulAction G X] :
    IsCancelSMul G X ↔ ∀ (x : X) (g : G), g ≠ 1 → g • x ≠ x := by
  rw [isCancelSMul_iff_eq_one_of_smul_eq]
  exact ⟨fun h x g hg hx => hg (h g x hx), fun h g x hx => by_contra fun hg => h x g hg hx⟩

/-- **Definition 3.4.14** (p. 83): an action of `G` on a topological space is totally discontinuous
if every point `x` has a neighbourhood `U` with `g U ∩ U = ∅` for all `g` with `g x ≠ x`. -/
theorem definition_3_4_14 {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X] :
    IsTotallyDiscontinuous G X ↔
      ∀ x : X, ∃ U ∈ 𝓝 x, ∀ g : G, g • x ≠ x → (g • ·) '' U ∩ U = ∅ := by
  simp only [IsTotallyDiscontinuous, disjoint_iff_inter_eq_empty]

/-- **Section 3.4.2** (p. 83): the deck transformations of a covering with connected covering space
act freely and totally discontinuously. -/
theorem text_3_4_2_deck_action {X Y : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsCoveringMap f) :
    (∀ (x : X) (g : deck f), g ≠ 1 → g • x ≠ x) ∧ IsTotallyDiscontinuous (deck f) X :=
  have h := free_and_isTotallyDiscontinuous_deck hf
  ⟨fun x g hg hx => hg (h.1 g x hx), h.2⟩

/-- **Proposition 3.4.15** (p. 83): let `G` act freely and totally discontinuously on `X` by
homeomorphisms. Then the projection to the space of orbits is a regular covering map. If `X` is
connected, then the deck transformations are the maps `x ↦ g x`, and `G` is isomorphic to the group
of deck transformations. -/
theorem proposition_3_4_15 {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (hfree : ∀ (x : X) (g : G), g ≠ 1 → g • x ≠ x)
    (h : IsTotallyDiscontinuous G X) :
    IsCoveringMap (Quotient.mk (MulAction.orbitRel G X)) ∧
    Deck.IsRegular (Quotient.mk (MulAction.orbitRel G X)) ∧
    ∀ [ConnectedSpace X], ∃ e : G ≃* deck (Quotient.mk (MulAction.orbitRel G X)),
      ∀ (g : G) (x : X), (e g).1 x = g • x := by
  have h1 := h.isQuotientCoveringMap fun g x hx => by_contra fun hg => hfree x g hg hx
  exact ⟨h1.isCoveringMap, h1.isRegular, ⟨h1.deckMulEquiv, h1.deckMulEquiv_apply⟩⟩

/-- **Proposition 3.4.16** (p. 83): let `f : X → Y` be a regular covering with connected covering
space, and let `G` be the group of deck transformations. The length metrics on `Y` are in one-to-one
correspondence with the length metrics on `X` that are invariant under `G`: for each metric on one
side there is exactly one on the other side for which `f` is a local isometry. -/
theorem proposition_3_4_16 {X Y : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    [TopologicalSpace Y] {f : X → Y} (hc : IsCoveringMap f) (hr : Deck.IsRegular f) :
    (∀ dY : EMetricSpace Y, IsLengthMetric dY → ∃! dX : EMetricSpace X,
      (IsLengthMetric dX ∧ ∀ g ∈ deck f, ∀ x y, dX.edist (g x) (g y) = dX.edist x y) ∧
        @IsLocalIsometry X Y dX.toPseudoEMetricSpace dY.toPseudoEMetricSpace f) ∧
    ∀ dX : EMetricSpace X, IsLengthMetric dX →
      (∀ g ∈ deck f, ∀ x y, dX.edist (g x) (g y) = dX.edist x y) →
      ∃! dY : EMetricSpace Y, IsLengthMetric dY ∧
        @IsLocalIsometry X Y dX.toPseudoEMetricSpace dY.toPseudoEMetricSpace f := by
  have h (d : EMetricSpace X) : @IsIsometricSMul (deck f) X d.toPseudoEMetricSpace _ ↔
      ∀ g ∈ deck f, ∀ x y, d.edist (g x) (g y) = d.edist x y :=
    ⟨fun h g hg x y => h.isometry_smul (⟨g, hg⟩ : deck f) x y, fun h => ⟨fun g => h g.1 g.2⟩⟩
  simpa only [h] using lengthMetric_correspondence (hr.isQuotientCoveringMap hc)

end MetricGeometry
