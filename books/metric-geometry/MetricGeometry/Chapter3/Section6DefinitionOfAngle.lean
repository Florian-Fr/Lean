module

public import TopComb.ComparisonTriangles.Euclidean
public import TopComb.MetricAngles.Overview
public import TopComb.NormalBalls.ModelPlanes

/-!
# Chapter 3, Section 6: comparison angles, angles and upper angles

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, pp. 96–100: 3.6.25, 3.6.26,
3.6.30–3.6.35, 3.6.38.

The comparison angle is `compAngle 0 a b c`, the angle opposite `c` in the Euclidean triangle with
the sides `a`, `b`, `c`. A curve is a function on `ℝ` of which only the values at small nonnegative
parameters are used. `HasAngle α β θ` says that the angle between `α` and `β` at their common
starting point exists and equals `θ`, and `upperAngle α β` is the upper angle. A shortest path
parametrized by arc length is a curve with `IsShortestOn γ (Icc 0 a)`, that is,
`d(γ s, γ t) = |s - t|` for `s, t ∈ [0, a]`.
-/

@[expose] public section

open Real Set Filter Asymptotics TauCeti TopComb.LengthSpaces TopComb.MetricAngles
  TopComb.ComparisonTriangles
open scoped Topology EuclideanGeometry

namespace MetricGeometry

variable {X : Type*} [MetricSpace X] {α β γ γ₁ γ₂ γ₃ : ℝ → X} {a b c θ : ℝ}

/-- **Definition 3.6.25** (p. 96): the comparison angle `∠̃ x y z` of three different points is
given by the law of cosines. It is the angle at `y'` of every triangle `x'y'z'` in the Euclidean
plane with the same sides, and such a triangle exists. -/
theorem definition_3_6_25 {x y z : X} (hxy : x ≠ y) (hzy : z ≠ y) :
    compAngle 0 (dist x y) (dist y z) (dist x z) =
        arccos ((dist x y ^ 2 + dist y z ^ 2 - dist x z ^ 2) / (2 * dist x y * dist y z)) ∧
      (∀ x' y' z' : EuclideanSpace ℝ (Fin 2), dist x' y' = dist x y → dist y' z' = dist y z →
        dist x' z' = dist x z → ∠ x' y' z' = compAngle 0 (dist x y) (dist y z) (dist x z)) ∧
      ∃ x' y' z' : EuclideanSpace ℝ (Fin 2), dist x' y' = dist x y ∧ dist y' z' = dist y z ∧
        dist x' z' = dist x z := by
  refine ⟨compAngle_zero_eq_arccos (dist_ne_zero.2 hxy) (dist_ne_zero.2 hzy.symm) _,
    fun x' y' z' h1 h2 h3 => ?_, ?_⟩
  · have hx : x' ≠ y' := dist_ne_zero.1 (h1 ▸ dist_ne_zero.2 hxy)
    have hz : z' ≠ y' := (dist_ne_zero.1 (h2 ▸ dist_ne_zero.2 hzy.symm)).symm
    rw [angle_eq_compAngle hx hz, dist_comm y' x', h1, h2, h3]
  · have h : IsModelTriangle 0 (dist x y) (dist y z) (dist x z) :=
      .of_nonpos le_rfl (by linarith [dist_triangle x z y, dist_comm z y])
        (by linarith [dist_triangle y x z, dist_comm x y]) (dist_triangle x y z)
    obtain ⟨y', x', z', h1, h2, h3⟩ := TopComb.NormalBalls.hasModelTriangles_euclideanPlane _ _ _ h
    exact ⟨x', y', z', by rw [dist_comm, h1], h2, h3⟩

private theorem eventually_and {P Q : ℝ → Prop} (hP : ∀ᶠ s in 𝓝[>] (0 : ℝ), P s)
    (hQ : ∀ᶠ s in 𝓝[>] (0 : ℝ), Q s) :
    ∀ᶠ q : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝[>] 0, P q.1 ∧ Q q.2 :=
  hP.prod_mk hQ

/-- **Definition 3.6.26** (p. 96): the angle between two curves with the starting point `p` is the
limit of the comparison angles `∠̃ (α s) p (β t)` for `s, t → 0`. The curves do not return to `p` at
small parameters, so that the comparison angles are defined. -/
theorem definition_3_6_26 {p : X} (hα : α 0 = p) (hβ : β 0 = p)
    (hα' : ∀ᶠ s in 𝓝[>] (0 : ℝ), α s ≠ p) (hβ' : ∀ᶠ t in 𝓝[>] (0 : ℝ), β t ≠ p) :
    (HasAngle α β θ ↔ Tendsto (fun q : ℝ × ℝ => arccos ((dist (α q.1) p ^ 2 + dist p (β q.2) ^ 2 -
        dist (α q.1) (β q.2) ^ 2) / (2 * dist (α q.1) p * dist p (β q.2))))
        (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 θ)) ∧
      (HasAngle α β θ ↔ ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Ioo 0 δ, ∀ t ∈ Ioo 0 δ,
        |compAngle 0 (dist p (α s)) (dist p (β t)) (dist (α s) (β t)) - θ| < ε) := by
  constructor
  · refine tendsto_congr' ?_
    filter_upwards [eventually_and hα' hβ'] with q hq
    rw [compAngleAt, hα, hβ, compAngle_zero_eq_arccos (dist_ne_zero.2 hq.1.symm)
      (dist_ne_zero.2 hq.2.symm), dist_comm p (α q.1)]
  · rw [HasAngle, Metric.tendsto_nhds]
    refine forall₂_congr fun ε _ => ?_
    rw [eventually_prod_nhdsGT]
    simp only [compAngleAt, hα, hβ, Real.dist_eq]

/-- **The angle of shortest paths** (p. 97): for shortest paths parametrized by arc length the angle
exists and equals `θ` if and only if `d(α s, β t)² = s² + t² - 2 s t cos θ + o(s t)` for
`s, t → 0`. -/
theorem hasAngle_iff_isLittleO (ha : 0 < a) (hb : 0 < b) (hα : IsShortestOn α (Icc 0 a))
    (hβ : IsShortestOn β (Icc 0 b)) (h0 : α 0 = β 0) (hθ : θ ∈ Icc 0 π) :
    HasAngle α β θ ↔ (fun q : ℝ × ℝ => dist (α q.1) (β q.2) ^ 2 -
      (q.1 ^ 2 + q.2 ^ 2 - 2 * q.1 * q.2 * cos θ)) =o[𝓝[>] 0 ×ˢ 𝓝[>] 0] fun q => q.1 * q.2 := by
  have hev : ∀ᶠ q : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝[>] 0, (0 < q.1 ∧ q.1 ≤ a) ∧ 0 < q.2 ∧ q.2 ≤ b :=
    eventually_and (P := fun s => 0 < s ∧ s ≤ a) (Q := fun t => 0 < t ∧ t ≤ b)
      (by filter_upwards [Ioo_mem_nhdsGT ha] with s hs using ⟨hs.1, hs.2.le⟩)
      (by filter_upwards [Ioo_mem_nhdsGT hb] with s hs using ⟨hs.1, hs.2.le⟩)
  -- the law of cosines for the comparison angle
  have hcos : ∀ᶠ q : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝[>] 0, (dist (α q.1) (β q.2) ^ 2 -
      (q.1 ^ 2 + q.2 ^ 2 - 2 * q.1 * q.2 * cos θ)) / (q.1 * q.2) =
        2 * (cos θ - cos (compAngleAt 0 α β q)) := by
    filter_upwards [hev] with q hq
    have e1 := hα.dist_zero ⟨hq.1.1.le, hq.1.2⟩
    have e2 := hβ.dist_zero ⟨hq.2.1.le, hq.2.2⟩
    have h1 := hq.1.1
    have h2 := hq.2.1
    have hm : IsModelTriangle 0 q.1 q.2 (dist (α q.1) (β q.2)) := by
      refine .of_nonpos le_rfl ?_ ?_ ?_
      · linarith [dist_triangle (α 0) (β q.2) (α q.1), dist_comm (β q.2) (α q.1), h0 ▸ e2]
      · linarith [dist_triangle (β 0) (α q.1) (β q.2), h0 ▸ e1]
      · linarith [dist_triangle (α q.1) (α 0) (β q.2), dist_comm (α 0) (α q.1), h0 ▸ e2]
    rw [compAngleAt, e1, e2, hm.cos_compAngle_zero h1 h2]
    field_simp
    ring
  rw [isLittleO_iff_tendsto' (by
    filter_upwards [hev] with q hq h
    exact absurd h (mul_pos hq.1.1 hq.2.1).ne'), tendsto_congr' hcos]
  constructor
  · intro h
    have := ((continuous_cos.tendsto θ).comp h).const_sub (cos θ) |>.const_mul 2
    simpa using this
  · intro h
    have h1 : Tendsto (fun q => cos (compAngleAt 0 α β q)) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (cos θ)) := by
      have := (h.div_const 2).const_sub (cos θ)
      simpa using this
    have h2 := (continuous_arccos.tendsto (cos θ)).comp h1
    rw [arccos_cos hθ.1 hθ.2] at h2
    refine h2.congr fun q => ?_
    exact arccos_cos (compAngleAt_nonneg _ _ _ _) (compAngleAt_le_pi _ _ _ _)

/-- **Proposition 3.6.30 (1)** (p. 98): every shortest path forms the angle zero with itself. -/
theorem proposition_3_6_30_1 (ha : 0 < a) (h : IsShortestOn γ (Icc 0 a)) : HasAngle γ γ 0 :=
  hasAngle_zero_self ha h

/-- **Proposition 3.6.30 (2)** (p. 98): if the concatenation `γ` of two shortest paths `[a, b]` and
`[b, c]` is a shortest path, then the angle between `[b, a]` and `[b, c]` is `π`. The point `b` is
`γ 0`, and the path `[b, a]` is `t ↦ γ (-t)`. -/
theorem proposition_3_6_30_2 (ha : 0 < a) (hb : 0 < b) (h : IsShortestOn γ (Icc (-a) b)) :
    HasAngle (fun t => γ (-t)) γ π :=
  (hasAngle_pi_of_isShortestOn ha hb h).symm

/-- **Remark 3.6.31** (p. 98): in a space with an upper or a lower curvature bound the angle between
two shortest paths with a common starting point is defined, and it is the upper angle. -/
theorem remark_3_6_31 {κ : ℝ} (hκ : CurvatureLE κ X ∨ CurvatureGE κ X) (ha : 0 < a) (hb : 0 < b)
    (hα : IsShortestOn α (Icc 0 a)) (hβ : IsShortestOn β (Icc 0 b)) (h0 : α 0 = β 0) :
    HasAngle α β (upperAngle α β) := by
  obtain ⟨θ, h⟩ : ∃ θ, HasAngle α β θ := by
    rcases hκ with hκ | hκ
    · exact CurvatureLE.exists_hasAngle (κ := κ) ha hb hα hβ h0
    · exact CurvatureGE.exists_hasAngle (κ := κ) ha hb hα hβ h0
  rwa [h.upperAngle_eq]

/-- **Definition 3.6.32** (p. 98): the upper angle is the upper limit of the comparison angles
`∠̃ (α s) p (β t)` for `s, t → 0`, that is, the infimum for `δ > 0` of the suprema over
`s, t ∈ (0, δ)`. It exists for any two curves, it lies in `[0, π]`, and it is the angle if the angle
exists. -/
theorem definition_3_6_32 {p : X} (hα : α 0 = p) (hβ : β 0 = p) :
    upperAngle α β = limsup (fun q : ℝ × ℝ =>
        compAngle 0 (dist p (α q.1)) (dist p (β q.2)) (dist (α q.1) (β q.2)))
        (𝓝[>] 0 ×ˢ 𝓝[>] 0) ∧
      IsGLB {u | ∃ δ > 0, IsLUB {v | ∃ s ∈ Ioo 0 δ, ∃ t ∈ Ioo 0 δ,
        compAngle 0 (dist p (α s)) (dist p (β t)) (dist (α s) (β t)) = v} u} (upperAngle α β) ∧
      upperAngle α β ∈ Icc 0 π ∧ ∀ θ, HasAngle α β θ → θ = upperAngle α β := by
  have hF : (fun q : ℝ × ℝ => compAngle 0 (dist p (α q.1)) (dist p (β q.2))
      (dist (α q.1) (β q.2))) = compAngleAt 0 α β := by
    funext q
    rw [compAngleAt, hα, hβ]
  have hL : upperAngle α β = limsup (compAngleAt 0 α β) (𝓝[>] 0 ×ˢ 𝓝[>] 0) := rfl
  refine ⟨by rw [hF, hL], ⟨?_, fun u hu => ?_⟩,
    ⟨upperAngle_nonneg _ _, upperAngle_le_pi _ _⟩, fun θ h => h.upperAngle_eq.symm⟩
  · rintro u ⟨δ, hδ, hu⟩
    refine limsup_le_of_le (isCoboundedUnder_le_of_le _ (x := 0) fun q =>
      compAngleAt_nonneg _ _ _ _) ?_
    refine eventually_prod_nhdsGT.2 ⟨δ, hδ, fun s hs t ht => hu.1 ⟨s, hs, t, ht, ?_⟩⟩
    rw [compAngleAt, hα, hβ]
  · rw [hL, limsup_eq]
    refine le_csInf ⟨π, mem_ofPred.2 (.of_forall (compAngleAt_le_pi 0 α β))⟩ fun v hv => ?_
    obtain ⟨δ, hδ, h⟩ := eventually_prod_nhdsGT.1 hv
    set S : Set ℝ := {v | ∃ s ∈ Ioo 0 δ, ∃ t ∈ Ioo 0 δ,
      compAngle 0 (dist p (α s)) (dist p (β t)) (dist (α s) (β t)) = v} with hS
    have hv' : v ∈ upperBounds S := by
      rintro _ ⟨s, hs, t, ht, rfl⟩
      have := h s hs t ht
      rwa [compAngleAt, hα, hβ] at this
    have hne : S.Nonempty :=
      ⟨_, δ / 2, ⟨by linarith, by linarith⟩, δ / 2, ⟨by linarith, by linarith⟩, rfl⟩
    exact (hu ⟨δ, hδ, isLUB_csSup hne ⟨v, hv'⟩⟩).trans (csSup_le hne hv')

/-- **Remark 3.6.33** (p. 98), a reading: curvature bounds, which can be stated by angles, can also
be stated without them. In a space with a strictly intrinsic metric the condition on the angles of
triangles for curvature at most `κ` in the large is equivalent to a condition on the distances of
four points. -/
theorem remark_3_6_33 {κ : ℝ} [IsGeodesicSpace X] :
    (∀ (α β : ℝ → X) (a b : ℝ), 0 < a → 0 < b → IsShortestOn α (Icc 0 a) →
        IsShortestOn β (Icc 0 b) → α 0 = β 0 → √κ * (a + dist (α a) (β b) + b) < 2 * π →
        upperAngle α β ≤ compAngle κ a b (dist (α a) (β b))) ↔
      ∀ x y z m : X, dist x m + dist m y = dist x y →
        √κ * (dist x y + dist y z + dist z x) < 2 * π →
        dist z m ≤ cevianDist κ (dist z x) (dist z y) (dist x m) (dist m y) := by
  rw [← isCATSpace_iff_upperAngle_le]
  refine ⟨fun h x y z m hm hp => (IsCATSpace.isCATOn (κ := κ) univ).dist_le (mem_univ x)
    (mem_univ y) (mem_univ z) hm hp, fun h => ⟨⟨fun {x y} _ _ _ => ?_, fun _ _ _ hm hp =>
      h _ _ _ _ hm hp⟩⟩⟩
  exact IsGeodesicSpace.exists_isGeodesicSegment x y

/-- **Remark 3.6.35** (p. 98): the triangle inequality for upper angles, which always exist. The
curves are continuous near `0` and `γ₃` does not stay at the common starting point. -/
theorem remark_3_6_35 {ε : ℝ} (hε : 0 < ε) (h₁ : ContinuousOn γ₁ (Icc 0 ε))
    (h₂ : ContinuousOn γ₂ (Icc 0 ε)) (h₃ : ContinuousOn γ₃ (Icc 0 ε))
    (h₃' : ∃ᶠ t in 𝓝[>] (0 : ℝ), γ₃ t ≠ γ₃ 0) (h₁₃ : γ₁ 0 = γ₃ 0) (h₂₃ : γ₂ 0 = γ₃ 0) :
    upperAngle γ₁ γ₂ ≤ upperAngle γ₂ γ₃ + upperAngle γ₁ γ₃ := by
  have hc {γ : ℝ → X} (h : ContinuousOn γ (Icc 0 ε)) : Tendsto γ (𝓝[>] 0) (𝓝 (γ 0)) :=
    ((h 0 ⟨le_rfl, hε.le⟩).mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGE hε))).mono_left
      (nhdsWithin_mono _ Ioi_subset_Ici_self)
  rw [add_comm, upperAngle_comm γ₂]
  exact upperAngle_triangle (hc h₁) (hc h₂) hε h₃
    (h₃'.mono fun t ht => dist_pos.2 ht.symm) h₁₃ h₂₃.symm

/-- **Theorem 3.6.34** (p. 98), the triangle inequality for angles: if the angles `α₁` between `γ₂`
and `γ₃`, `α₂` between `γ₁` and `γ₃`, and `α₃` between `γ₁` and `γ₂` exist, then `α₃ ≤ α₁ + α₂`. -/
theorem theorem_3_6_34 {α₁ α₂ α₃ ε : ℝ} (hε : 0 < ε) (h₁ : ContinuousOn γ₁ (Icc 0 ε))
    (h₂ : ContinuousOn γ₂ (Icc 0 ε)) (h₃ : ContinuousOn γ₃ (Icc 0 ε))
    (h₃' : ∃ᶠ t in 𝓝[>] (0 : ℝ), γ₃ t ≠ γ₃ 0) (h₁₃ : γ₁ 0 = γ₃ 0) (h₂₃ : γ₂ 0 = γ₃ 0)
    (hα₁ : HasAngle γ₂ γ₃ α₁) (hα₂ : HasAngle γ₁ γ₃ α₂) (hα₃ : HasAngle γ₁ γ₂ α₃) :
    α₃ ≤ α₁ + α₂ := by
  rw [← hα₁.upperAngle_eq, ← hα₂.upperAngle_eq, ← hα₃.upperAngle_eq]
  exact remark_3_6_35 hε h₁ h₂ h₃ h₃' h₁₃ h₂₃

/-- **Exercise 3.6.38** (p. 100): the sum of adjacent angles is at least `π`. The shortest path
`γ` from `a` to `c` passes through `b = γ 0`, the shortest path `η` starts at `b`, and `θ₁`, `θ₂`
are the angles of `η` with the paths from `b` to `a` and to `c`. -/
theorem exercise_3_6_38 {η : ℝ → X} {θ₁ θ₂ : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hγ : IsShortestOn γ (Icc (-a) b)) (hη : IsShortestOn η (Icc 0 c)) (h0 : η 0 = γ 0)
    (h₁ : HasAngle η (fun t => γ (-t)) θ₁) (h₂ : HasAngle η γ θ₂) : π ≤ θ₁ + θ₂ := by
  have h1 : IsShortestOn (fun t => γ (-t)) (Icc 0 a) := fun u hu v hv => by
    rw [hγ _ ⟨by linarith [hu.2], by linarith [hu.1]⟩ _ ⟨by linarith [hv.2], by linarith [hv.1]⟩,
      ← abs_neg]
    congr 1; ring
  have h2 := hγ.mono (Icc_subset_Icc_left (neg_nonpos.2 ha.le))
  have := upperAngle_le_add ha hc hb h1 hη h2 (by simp [h0]) h0
  rwa [(proposition_3_6_30_2 ha hb hγ).upperAngle_eq, h₁.symm.upperAngle_eq, h₂.upperAngle_eq]
    at this

end MetricGeometry
