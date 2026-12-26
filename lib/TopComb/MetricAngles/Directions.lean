module

public import TopComb.MetricAngles.Curves
public import TopComb.AlexandrovSpaces.Nonbranching
public import Mathlib.Topology.MetricSpace.Completion

/-!
# The space of directions at a point

A curve has a direction at its starting point `p` if it leaves `p` and forms an angle with itself
(`HasDirection`); this angle is then zero. Two curves with a direction at `p` have the same
direction if they form the angle zero, which is an equivalence relation. The upper angle is a metric
on the set of classes (`CurveDirection p`).

The **space of directions** `SpaceOfDirections p` uses only the shortest paths from `p`
(`ShortestFrom p`). It is the completion of the set of their directions (`GeodesicDirection p`),
with the angle as distance. The definition makes sense in every metric space, with the upper angle.
If the curvature is bounded from above or from below, the angle between two shortest paths exists,
and it is the distance of their directions (`hasAngle_dist_direction_of_curvatureLE`,
`hasAngle_dist_direction_of_curvatureGE`).

* `direction γ`: the direction of a shortest path; `denseRange_direction`, `dist_direction`,
  `direction_eq_iff`, `diam_spaceOfDirections_le`.
* `direction_eq_iff_eqOn`: for curvature bounded from below two shortest paths have the same
  direction if and only if they coincide near `p`.
* `spaceOfDirectionsEquiv`: a dilation or isometry whose range is a neighbourhood of `f p`
  identifies the spaces of directions at `p` and at `f p`.

See D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Section 3.6.6.
-/

@[expose] public section

open Real Set Filter TauCeti TopComb.LengthSpaces
open scoped Topology

namespace TopComb.MetricAngles

section Pseudo

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {γ η σ : ℝ → X} {θ κ : ℝ} {p : X}

/-! ### Curves with a direction -/

/-- The angle of a curve with itself is zero if it exists (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Exercise 3.6.40 (ii)). -/
theorem _root_.TopComb.LengthSpaces.HasAngle.self_eq_zero (h : HasAngle γ γ θ) : θ = 0 := by
  have hdiag : Tendsto (fun s : ℝ => (s, s)) (𝓝[>] 0) (𝓝[>] 0 ×ˢ 𝓝[>] 0) :=
    tendsto_id.prodMk tendsto_id
  refine tendsto_nhds_unique (h.comp hdiag) (tendsto_const_nhds.congr fun s => ?_)
  exact (compAngleAt_diag γ s).symm

/-- A curve **has a direction** at its starting point if it is continuous near the parameter `0`,
leaves the starting point, and forms an angle with itself (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Definition 3.6.39). -/
structure HasDirection (γ : ℝ → X) : Prop where
  exists_continuousOn : ∃ ε > 0, ContinuousOn γ (Icc 0 ε)
  eventually_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < dist (γ 0) (γ t)
  exists_hasAngle : ∃ θ, HasAngle γ γ θ

namespace HasDirection

theorem hasAngle_self (h : HasDirection γ) : HasAngle γ γ 0 := by
  obtain ⟨θ, hθ⟩ := h.exists_hasAngle
  have := hθ.self_eq_zero
  rwa [this] at hθ

theorem tendsto (h : HasDirection γ) : Tendsto γ (𝓝[>] 0) (𝓝 (γ 0)) := by
  obtain ⟨ε, hε, hc⟩ := h.exists_continuousOn
  exact (hc 0 (left_mem_Icc.2 hε.le)).mono_left (nhdsWithin_le_of_mem
    (mem_of_superset (Ioc_mem_nhdsGT hε) Ioc_subset_Icc_self))

/-- The triangle inequality for upper angles, where the middle curve has a direction. -/
theorem upperAngle_triangle (h : HasDirection η) (hγ : Tendsto γ (𝓝[>] 0) (𝓝 (γ 0)))
    (hσ : Tendsto σ (𝓝[>] 0) (𝓝 (σ 0))) (h₁ : γ 0 = η 0) (h₂ : η 0 = σ 0) :
    upperAngle γ σ ≤ upperAngle γ η + upperAngle η σ := by
  obtain ⟨ε, hε, hc⟩ := h.exists_continuousOn
  exact MetricAngles.upperAngle_triangle hγ hσ hε hc h.eventually_pos.frequently h₁ h₂

end HasDirection

/-- Shortest paths have a direction. -/
theorem _root_.TopComb.LengthSpaces.IsShortestOn.hasDirection {a : ℝ} (ha : 0 < a)
    (h : IsShortestOn γ (Icc 0 a)) : HasDirection γ where
  exists_continuousOn := ⟨a, ha, h.isLocalGeodesicOn.continuousOn⟩
  eventually_pos := by
    filter_upwards [Ioo_mem_nhdsGT ha] with t ht
    rw [h.dist_zero (Ioo_subset_Icc_self ht)]
    exact ht.1
  exists_hasAngle := ⟨0, hasAngle_zero_self ha h⟩

/-- Near its starting point a geodesic is a shortest path. -/
theorem _root_.TopComb.LengthSpaces.IsLocalGeodesicOn.exists_isShortestOn_zero {a : ℝ} (ha : 0 < a)
    (h : IsLocalGeodesicOn γ (Icc 0 a)) : ∃ b ∈ Ioc 0 a, IsShortestOn γ (Icc 0 b) := by
  obtain ⟨ε, hε, h'⟩ := h 0 (left_mem_Icc.2 ha.le)
  refine ⟨min a (ε / 2), ⟨by positivity, min_le_left _ _⟩, h'.mono fun t ht => ⟨⟨ht.1, ?_⟩, ?_⟩⟩
  · exact ht.2.trans (min_le_left _ _)
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2.trans (min_le_right _ _)]

/-- Geodesics have a direction (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*,
2001, Exercise 3.6.40 (iii)). -/
theorem _root_.TopComb.LengthSpaces.IsLocalGeodesicOn.hasDirection {a : ℝ} (ha : 0 < a)
    (h : IsLocalGeodesicOn γ (Icc 0 a)) : HasDirection γ :=
  let ⟨_, hb, hγ⟩ := h.exists_isShortestOn_zero ha
  hγ.hasDirection hb.1

/-- Curves with a direction that have the same direction as a common curve have the same direction.
-/
theorem hasAngle_zero_trans (hγ : HasDirection γ) (hη : HasDirection η) (hσ : HasDirection σ)
    (h₁ : γ 0 = η 0) (h₂ : η 0 = σ 0) (h : HasAngle γ η 0) (h' : HasAngle η σ 0) :
    HasAngle γ σ 0 := by
  refine hasAngle_zero_iff.2 (le_antisymm ?_ (upperAngle_nonneg _ _))
  simpa [h.upperAngle_eq, h'.upperAngle_eq] using hη.upperAngle_triangle hγ.tendsto hσ.tendsto h₁ h₂

/-! ### The metric on the directions of curves -/

/-- The curves from `p` that have a direction at `p`. -/
structure DirectedCurve (p : X) where
  /-- the curve -/
  toFun : ℝ → X
  source : toFun 0 = p
  hasDirection : HasDirection toFun

/-- The upper angle is a pseudometric on the curves from `p` with a direction. -/
noncomputable instance (p : X) : PseudoMetricSpace (DirectedCurve p) where
  dist γ η := upperAngle γ.toFun η.toFun
  dist_self γ := γ.hasDirection.hasAngle_self.upperAngle_eq
  dist_comm γ η := upperAngle_comm _ _
  dist_triangle γ η σ := η.hasDirection.upperAngle_triangle γ.hasDirection.tendsto
    σ.hasDirection.tendsto (γ.source.trans η.source.symm) (η.source.trans σ.source.symm)

theorem DirectedCurve.dist_eq (γ η : DirectedCurve p) :
    dist γ η = upperAngle γ.toFun η.toFun := rfl

/-- **The directions of curves at `p`**: classes of curves with the angle zero between them. The
distance is the upper angle. -/
abbrev CurveDirection (p : X) : Type _ := SeparationQuotient (DirectedCurve p)

theorem CurveDirection.mk_eq_mk_iff {γ η : DirectedCurve p} :
    (SeparationQuotient.mk γ : CurveDirection p) = SeparationQuotient.mk η ↔
      HasAngle γ.toFun η.toFun 0 := by
  rw [SeparationQuotient.mk_eq_mk, Metric.inseparable_iff, DirectedCurve.dist_eq, hasAngle_zero_iff]

/-! ### The space of directions -/

/-- The nonconstant shortest paths from `p`, parametrized by arc length. -/
structure ShortestFrom (p : X) where
  /-- the curve -/
  toFun : ℝ → X
  source : toFun 0 = p
  exists_isShortestOn : ∃ a > 0, IsShortestOn toFun (Icc 0 a)

theorem ShortestFrom.hasDirection (γ : ShortestFrom p) : HasDirection γ.toFun :=
  let ⟨_, ha, h⟩ := γ.exists_isShortestOn
  h.hasDirection ha

/-- A shortest path from `p` as a curve with a direction. -/
def ShortestFrom.toDirectedCurve (γ : ShortestFrom p) : DirectedCurve p :=
  ⟨γ.toFun, γ.source, γ.hasDirection⟩

/-- The upper angle is a pseudometric on the shortest paths from `p`. -/
noncomputable instance (p : X) : PseudoMetricSpace (ShortestFrom p) :=
  PseudoMetricSpace.induced ShortestFrom.toDirectedCurve inferInstance

theorem ShortestFrom.dist_eq (γ η : ShortestFrom p) : dist γ η = upperAngle γ.toFun η.toFun := rfl

/-- **The directions of shortest paths** at `p`: classes of shortest paths from `p` with the angle
zero between them. The distance is the angle. -/
abbrev GeodesicDirection (p : X) : Type _ := SeparationQuotient (ShortestFrom p)

/-- **The space of directions** at `p`: the completion of the set of directions of the shortest
paths from `p`, with the angle as distance (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Section 3.6.6). -/
abbrev SpaceOfDirections (p : X) : Type _ := UniformSpace.Completion (GeodesicDirection p)

/-- The direction of a shortest path from `p`. -/
noncomputable def direction (γ : ShortestFrom p) : SpaceOfDirections p :=
  ((SeparationQuotient.mk γ : GeodesicDirection p) : SpaceOfDirections p)

/-- The distance of two directions is the upper angle of the shortest paths. -/
theorem dist_direction (γ η : ShortestFrom p) :
    dist (direction γ) (direction η) = upperAngle γ.toFun η.toFun := by
  rw [direction, direction, UniformSpace.Completion.dist_eq, SeparationQuotient.dist_mk]
  rfl

theorem denseRange_direction : DenseRange (direction : ShortestFrom p → SpaceOfDirections p) :=
  UniformSpace.Completion.denseRange_coe.comp SeparationQuotient.surjective_mk.denseRange
    (UniformSpace.Completion.continuous_coe _)

theorem direction_eq_iff {γ η : ShortestFrom p} :
    direction γ = direction η ↔ HasAngle γ.toFun η.toFun 0 := by
  rw [← dist_eq_zero, dist_direction, hasAngle_zero_iff]

theorem dist_spaceOfDirections_le (ξ ζ : SpaceOfDirections p) : dist ξ ζ ≤ π := by
  refine denseRange_direction.induction_on₂ (isClosed_le continuous_dist continuous_const)
    (fun γ η => ?_) ξ ζ
  rw [dist_direction]
  exact upperAngle_le_pi _ _

theorem diam_spaceOfDirections_le (p : X) : Metric.diam (univ : Set (SpaceOfDirections p)) ≤ π :=
  Metric.diam_le_of_forall_dist_le pi_pos.le fun ξ _ ζ _ => dist_spaceOfDirections_le ξ ζ

instance (p : X) : BoundedSpace (SpaceOfDirections p) :=
  ⟨Metric.isBounded_iff.2 ⟨π, fun ξ _ ζ _ => dist_spaceOfDirections_le ξ ζ⟩⟩

theorem nonempty_spaceOfDirections_iff :
    Nonempty (SpaceOfDirections p) ↔ Nonempty (ShortestFrom p) :=
  ⟨fun ⟨ξ⟩ => denseRange_direction.nonempty_iff.2 ⟨ξ⟩, fun ⟨γ⟩ => ⟨direction γ⟩⟩

/-- For curvature at most `κ` the distance of the directions of two shortest paths is the angle
between them. -/
theorem hasAngle_dist_direction_of_curvatureLE (κ : ℝ) [CurvatureLE κ X] (γ η : ShortestFrom p) :
    HasAngle γ.toFun η.toFun (dist (direction γ) (direction η)) := by
  obtain ⟨a, ha, hγ⟩ := γ.exists_isShortestOn
  obtain ⟨b, hb, hη⟩ := η.exists_isShortestOn
  obtain ⟨θ, hθ⟩ := CurvatureLE.exists_hasAngle (κ := κ) ha hb hγ hη
    (γ.source.trans η.source.symm)
  rwa [dist_direction, hθ.upperAngle_eq]

/-- For curvature at least `κ` the distance of the directions of two shortest paths is the angle
between them. -/
theorem hasAngle_dist_direction_of_curvatureGE (κ : ℝ) [CurvatureGE κ X] (γ η : ShortestFrom p) :
    HasAngle γ.toFun η.toFun (dist (direction γ) (direction η)) := by
  obtain ⟨a, ha, hγ⟩ := γ.exists_isShortestOn
  obtain ⟨b, hb, hη⟩ := η.exists_isShortestOn
  obtain ⟨θ, hθ⟩ := CurvatureGE.exists_hasAngle (κ := κ) ha hb hγ hη
    (γ.source.trans η.source.symm)
  rwa [dist_direction, hθ.upperAngle_eq]

/-! ### Dilations and isometries -/

/-- The image of a shortest path under a dilation, parametrized by arc length. -/
noncomputable def ShortestFrom.map {f : X → Y} {l : ℝ} (hl : 0 < l) (hf : ∀ x y, dist (f x) (f y) =
    l * dist x y)
    (γ : ShortestFrom p) : ShortestFrom (f p) where
  toFun t := f (γ.toFun (l⁻¹ * t))
  source := by simp [γ.source]
  exists_isShortestOn := by
    obtain ⟨a, ha, h⟩ := γ.exists_isShortestOn
    refine ⟨l * a, by positivity, fun u hu v hv => ?_⟩
    have hm {w : ℝ} (hw : w ∈ Icc 0 (l * a)) : l⁻¹ * w ∈ Icc 0 a :=
      ⟨mul_nonneg (by positivity) hw.1, by rw [inv_mul_le_iff₀ hl]; exact hw.2⟩
    rw [hf, h _ (hm hu) _ (hm hv), ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hl),
      mul_inv_cancel_left₀ hl.ne']

theorem ShortestFrom.dist_map {f : X → Y} {l : ℝ} (hl : 0 < l)
    (hf : ∀ x y, dist (f x) (f y) = l * dist x y) (γ η : ShortestFrom p) :
    dist (γ.map hl hf) (η.map hl hf) = dist γ η := by
  rw [dist_eq, dist_eq]
  have h1 := upperAngle_comp_mul (γ := f ∘ γ.toFun) (η := f ∘ η.toFun) (inv_pos.2 hl) (inv_pos.2 hl)
  rw [upperAngle_dilation hl hf] at h1
  exact h1

/-- If the range of a dilation is a neighbourhood of `f p`, every direction at `f p` of a shortest
path is the direction of the image of a shortest path from `p`. -/
theorem ShortestFrom.exists_dist_map_eq_zero {f : X → Y} {l : ℝ} (hl : 0 < l)
    (hf : ∀ x y, dist (f x) (f y) = l * dist x y) (hr : range f ∈ 𝓝 (f p))
    (η : ShortestFrom (f p)) : ∃ γ : ShortestFrom p, dist (γ.map hl hf) η = 0 := by
  classical
  obtain ⟨a, ha, hη⟩ := η.exists_isShortestOn
  obtain ⟨ε, hε, hεr⟩ := Metric.mem_nhds_iff.1 hr
  have hmem : ∀ t ∈ Ioc 0 (min a (ε / 2)), ∃ x, f x = η.toFun t := fun t ht => hεr (by
    have h1 := hη.dist_zero ⟨ht.1.le, ht.2.trans (min_le_left _ _)⟩
    rw [η.source] at h1
    rw [Metric.mem_ball', h1]
    linarith [ht.2.trans (min_le_right _ _)])
  have : Nonempty X := ⟨p⟩
  choose! g hg using hmem
  set b := min a (ε / 2)
  have hb : 0 < b := by positivity
  have hfg : ∀ t ∈ Icc 0 b, f (if t = 0 then p else g t) = η.toFun t := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | h0
    · simp [η.source]
    · rw [ite_eq_right h0.ne']; exact hg t ⟨h0, ht.2⟩
  let γ : ShortestFrom p :=
    { toFun := fun t => if l * t = 0 then p else g (l * t)
      source := by simp
      exists_isShortestOn := by
        refine ⟨l⁻¹ * b, by positivity, fun u hu v hv => ?_⟩
        have hm {w : ℝ} (hw : w ∈ Icc 0 (l⁻¹ * b)) : l * w ∈ Icc 0 b :=
          ⟨mul_nonneg hl.le hw.1, by have := hw.2; rwa [le_inv_mul_iff₀ hl] at this⟩
        have h1 := hf (if l * u = 0 then p else g (l * u)) (if l * v = 0 then p else g (l * v))
        rw [hfg _ (hm hu), hfg _ (hm hv), (hη.mono (Icc_subset_Icc_right (min_le_left _ _))) _ (hm
          hu)
          _ (hm hv), ← mul_sub, abs_mul, abs_of_pos hl] at h1
        exact (mul_left_cancel₀ hl.ne' h1).symm }
  refine ⟨γ, ?_⟩
  rw [dist_eq, ← η.hasDirection.hasAngle_self.upperAngle_eq]
  refine upperAngle_congr ((γ.map hl hf).source.trans η.source.symm) ?_ rfl .rfl
  filter_upwards [Ioo_mem_nhdsGT hb] with t ht
  have := hfg t (Ioo_subset_Icc_self ht)
  simpa only [ShortestFrom.map, γ, mul_inv_cancel_left₀ hl.ne'] using this

/-- The map of directions of shortest paths that is induced by a dilation. -/
noncomputable def GeodesicDirection.map {f : X → Y} {l : ℝ} (hl : 0 < l)
    (hf : ∀ x y, dist (f x) (f y) = l * dist x y) :
    GeodesicDirection p → GeodesicDirection (f p) :=
  SeparationQuotient.lift (fun γ => SeparationQuotient.mk (ShortestFrom.map hl hf γ))
    fun γ η h => SeparationQuotient.mk_eq_mk.2 (Metric.inseparable_iff.2 (by
      rw [ShortestFrom.dist_map, Metric.inseparable_iff.1 h]))

theorem GeodesicDirection.isometry_map {f : X → Y} {l : ℝ} (hl : 0 < l)
    (hf : ∀ x y, dist (f x) (f y) = l * dist x y) :
    Isometry (GeodesicDirection.map (p := p) hl hf) := by
  refine Isometry.of_dist_eq fun x y => ?_
  obtain ⟨γ, rfl⟩ := SeparationQuotient.surjective_mk x
  obtain ⟨η, rfl⟩ := SeparationQuotient.surjective_mk y
  exact ShortestFrom.dist_map hl hf γ η

theorem GeodesicDirection.surjective_map {f : X → Y} {l : ℝ} (hl : 0 < l)
    (hf : ∀ x y, dist (f x) (f y) = l * dist x y) (hr : range f ∈ 𝓝 (f p)) :
    Function.Surjective (GeodesicDirection.map (p := p) hl hf) := fun y => by
  obtain ⟨η, rfl⟩ := SeparationQuotient.surjective_mk y
  obtain ⟨γ, hγ⟩ := ShortestFrom.exists_dist_map_eq_zero hl hf hr η
  exact ⟨SeparationQuotient.mk γ,
    SeparationQuotient.mk_eq_mk.2 (Metric.inseparable_iff.2 hγ)⟩

/-- **Dilations and isometries identify spaces of directions.** Let `f` multiply all distances by
`l > 0`, and let the range of `f` be a neighbourhood of `f p`. Then `f` induces an isometry of the
spaces of directions at `p` and at `f p`. With `l = 1` this applies to isometries and to the
inclusion of a neighbourhood of `p`. -/
noncomputable def spaceOfDirectionsEquiv {f : X → Y} {l : ℝ} (hl : 0 < l)
    (hf : ∀ x y, dist (f x) (f y) = l * dist x y) (hr : range f ∈ 𝓝 (f p)) :
    SpaceOfDirections p ≃ᵢ SpaceOfDirections (f p) :=
  have hi := (GeodesicDirection.isometry_map (p := p) hl hf).completion_map
  ⟨Equiv.ofBijective _ ⟨hi.injective, by
    refine range_eq_univ.1 (hi.isClosedEmbedding.isClosed_range.closure_eq.symm.trans
      (Dense.closure_eq (UniformSpace.Completion.denseRange_coe.mono ?_)))
    rintro _ ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := GeodesicDirection.surjective_map hl hf hr y
    exact ⟨x, UniformSpace.Completion.map_coe
      (GeodesicDirection.isometry_map hl hf).uniformContinuous x⟩⟩, hi⟩

theorem spaceOfDirectionsEquiv_direction {f : X → Y} {l : ℝ} (hl : 0 < l)
    (hf : ∀ x y, dist (f x) (f y) = l * dist x y) (hr : range f ∈ 𝓝 (f p)) (γ : ShortestFrom p) :
    spaceOfDirectionsEquiv hl hf hr (direction γ) = direction (γ.map hl hf) :=
  UniformSpace.Completion.map_coe (GeodesicDirection.isometry_map hl hf).uniformContinuous _

end Pseudo

/-! ### Curvature bounded from below -/

/-- For curvature bounded from below two shortest paths from `p` have the same direction if and only
if they coincide near `p`. -/
theorem direction_eq_iff_eqOn {X : Type*} [MetricSpace X] {p : X} (κ : ℝ) [CurvatureGE κ X]
    {γ η : ShortestFrom p} :
    direction γ = direction η ↔ ∃ ε > 0, EqOn γ.toFun η.toFun (Icc 0 ε) := by
  rw [direction_eq_iff]
  constructor
  · intro h
    obtain ⟨a, ha, hγ⟩ := γ.exists_isShortestOn
    obtain ⟨b, hb, hη⟩ := η.exists_isShortestOn
    exact AlexandrovSpaces.CurvatureGE.exists_eqOn_of_upperAngle_eq_zero (κ := κ) (lt_min ha hb)
      (hγ.mono (Icc_subset_Icc_right (min_le_left _ _)))
      (hη.mono (Icc_subset_Icc_right (min_le_right _ _))) (γ.source.trans η.source.symm)
      h.upperAngle_eq
  · rintro ⟨ε, hε, h⟩
    refine (hasAngle_congr (γ.source.trans η.source.symm) ?_ rfl .rfl).2
      η.hasDirection.hasAngle_self
    filter_upwards [Ioo_mem_nhdsGT hε] with t ht using h (Ioo_subset_Icc_self ht)

end TopComb.MetricAngles
