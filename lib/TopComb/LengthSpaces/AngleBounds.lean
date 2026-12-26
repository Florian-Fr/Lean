module

public import TopComb.LengthSpaces.Angles
public import TopComb.LengthSpaces.UpperBounds

/-!
# Angles and curvature bounds

* `IsCATOn.exists_hasAngle`, `IsCBBOn.exists_hasAngle`: under a curvature bound two shortest paths
  from a common point form an angle, and it is at most, or at least, the comparison angle of the
  whole triangle. `CurvatureLE.exists_hasAngle` and `CurvatureGE.exists_hasAngle` are the local
  forms.
* `CurvatureGE.upperAngle_add_eq_pi`: for curvature at least `κ` adjacent angles add up to `π`.
* `isCATSpace_iff_upperAngle_le`, `isCBBSpace_iff_compAngle_le_upperAngle`: the angle condition, D.
  Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Definition 4.1.15, for all
  real `κ` and in the large.
* `isCBBSpace_iff_quadruple`, `curvatureGE_iff_quadruple`: a geodesic space is a CBB(κ) space if and
  only if for every point `p` and points `a`, `b`, `c` the three comparison angles at `p` add up to
  at most `2π`; the second theorem is the local form.
-/

@[expose] public section

open Real Set Filter TauCeti
open scoped Topology

namespace TopComb.LengthSpaces

/-! ### Limits of monotone functions of two variables -/

private theorem exists_tendsto_of_mono {f : ℝ × ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h0 : ∀ q, 0 ≤ f q) (hmono : ∀ s ∈ Ioc 0 a, ∀ s' ∈ Ioc 0 a, ∀ t ∈ Ioc 0 b, ∀ t' ∈ Ioc 0 b,
      s ≤ s' → t ≤ t' → f (s, t) ≤ f (s', t')) :
    ∃ θ, Tendsto f (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 θ) ∧ ∀ s ∈ Ioc 0 a, ∀ t ∈ Ioc 0 b, θ ≤ f (s, t) := by
  have hbdd : BddBelow (f '' (Ioc 0 a ×ˢ Ioc 0 b)) := ⟨0, by rintro _ ⟨q, -, rfl⟩; exact h0 q⟩
  have hle : ∀ s ∈ Ioc 0 a, ∀ t ∈ Ioc 0 b, sInf (f '' (Ioc 0 a ×ˢ Ioc 0 b)) ≤ f (s, t) :=
    fun s hs t ht => csInf_le hbdd (mem_image_of_mem f (mk_mem_prod hs ht))
  refine ⟨_, tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩, hle⟩
  · filter_upwards [prod_mem_prod (Ioc_mem_nhdsGT ha) (Ioc_mem_nhdsGT hb)] with q hq
    exact hc.trans_le (hle q.1 hq.1 q.2 hq.2)
  · obtain ⟨_, ⟨⟨s, t⟩, hq, rfl⟩, h⟩ := exists_lt_of_csInf_lt
      (((nonempty_Ioc.2 ha).prod (nonempty_Ioc.2 hb)).image f) hc
    filter_upwards [prod_mem_prod (Ioc_mem_nhdsGT hq.1.1) (Ioc_mem_nhdsGT hq.2.1)] with q hq'
    exact (hmono q.1 ⟨hq'.1.1, hq'.1.2.trans hq.1.2⟩ s hq.1 q.2 ⟨hq'.2.1, hq'.2.2.trans hq.2.2⟩ t
      hq.2
      hq'.1.2 hq'.2.2).trans_lt h

/-! ### Angles exist under curvature bounds -/

section Exists

variable {X : Type*} [PseudoMetricSpace X] {κ : ℝ} {U : Set X} {γ η : ℝ → X} {a b : ℝ}

theorem IsShortestOn.dist_add_dist_zero (h : IsShortestOn γ (Icc 0 a)) {s s' : ℝ} (hs : s ∈ Icc 0 a)
    (hs' : s' ∈ Icc 0 a) (hss : s ≤ s') :
    dist (γ 0) (γ s) + dist (γ s) (γ s') = dist (γ 0) (γ s') := by
  rw [h.dist_zero hs, h.dist_zero hs', h s hs s' hs', abs_sub_comm, abs_of_nonneg (by linarith)]
  ring

private theorem hinge_perimeter (hγ : IsShortestOn γ (Icc 0 a)) (hη : IsShortestOn η (Icc 0 b))
    (hp : √κ * (a + dist (γ a) (η b) + b) < 2 * π) {s t : ℝ} (hs : s ∈ Icc 0 a) (ht : t ∈ Icc 0 b) :
    √κ * (dist (γ 0) (γ s) + dist (γ s) (η t) + dist (η t) (η 0)) < 2 * π := by
  refine (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg κ)).trans_lt hp
  have h1 := hγ s hs a ⟨hs.1.trans hs.2, le_rfl⟩
  have h2 := hη t ht b ⟨ht.1.trans ht.2, le_rfl⟩
  rw [abs_sub_comm, abs_of_nonneg (by linarith [hs.2])] at h1
  rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.2])] at h2
  rw [hγ.dist_zero hs, dist_comm (η t) (η 0), hη.dist_zero ht]
  linarith [dist_triangle4_right (γ s) (η t) (γ a) (η b)]

/-- **Angles exist for curvature at most `κ`**, and the angle at `p` of a triangle with the vertices
`p`, `x`, `y` is at most the comparison angle. The sides `γ` and `η` have the lengths `a` and `b`.
-/
theorem IsCATOn.exists_hasAngle (h : IsCATOn κ U) (ha : 0 < a) (hb : 0 < b)
    (hγ : IsShortestOn γ (Icc 0 a)) (hη : IsShortestOn η (Icc 0 b)) (h0 : γ 0 = η 0)
    (hγU : MapsTo γ (Icc 0 a) U) (hηU : MapsTo η (Icc 0 b) U)
    (hp : √κ * (a + dist (γ a) (η b) + b) < 2 * π) :
    ∃ θ, HasAngle γ η θ ∧ θ ≤ compAngle κ a b (dist (γ a) (η b)) := by
  obtain ⟨θ, hθ, hle⟩ := exists_tendsto_of_mono (f := compAngleAt κ γ η) ha hb
    (compAngleAt_nonneg κ γ η) (by
    intro s hs s' hs' t ht t' ht' hss htt
    have i1 := Ioc_subset_Icc_self hs
    have i2 := Ioc_subset_Icc_self hs'
    have i3 := Ioc_subset_Icc_self ht
    have i4 := Ioc_subset_Icc_self ht'
    have hper := hinge_perimeter hγ hη hp i2 i4
    have e1 := hγ.dist_zero i1
    have e2 := hη.dist_zero i3
    have b2 := hη.dist_add_dist_zero i3 i4 htt
    simp only [compAngleAt]
    rw [← h0] at hper e2 b2 ⊢
    exact h.compAngle_le_compAngle (hγU ⟨le_rfl, ha.le⟩) (hγU i2) (hηU i4) (hγU i1)
      (hγ.dist_add_dist_zero i1 i2 hss) b2 hper (by rw [e1]; exact hs.1) (by rw [e2]; exact ht.1))
  refine ⟨θ, (tendsto_compAngleAt_iff κ ha hb hγ hη h0).1 hθ, ?_⟩
  have := hle a ⟨ha, le_rfl⟩ b ⟨hb, le_rfl⟩
  rwa [compAngleAt, hγ.dist_zero ⟨ha.le, le_rfl⟩, hη.dist_zero ⟨hb.le, le_rfl⟩] at this

/-- **Angles exist for curvature at least `κ`**, and the angle at `p` of a triangle with the
vertices `p`, `x`, `y` is at least the comparison angle. The sides `γ` and `η` have the lengths `a`
and `b`. -/
theorem IsCBBOn.exists_hasAngle (h : IsCBBOn κ U) (ha : 0 < a) (hb : 0 < b)
    (hγ : IsShortestOn γ (Icc 0 a)) (hη : IsShortestOn η (Icc 0 b)) (h0 : γ 0 = η 0)
    (hγU : MapsTo γ (Icc 0 a) U) (hηU : MapsTo η (Icc 0 b) U)
    (hp : √κ * (a + dist (γ a) (η b) + b) < 2 * π) :
    ∃ θ, HasAngle γ η θ ∧ compAngle κ a b (dist (γ a) (η b)) ≤ θ := by
  obtain ⟨θ, hθ, hle⟩ := exists_tendsto_of_mono (f := fun q => π - compAngleAt κ γ η q) ha hb
    (fun q => sub_nonneg.2 (compAngleAt_le_pi κ γ η q)) (by
      intro s hs s' hs' t ht t' ht' hss htt
      have i1 := Ioc_subset_Icc_self hs
      have i2 := Ioc_subset_Icc_self hs'
      have i3 := Ioc_subset_Icc_self ht
      have i4 := Ioc_subset_Icc_self ht'
      have hper := hinge_perimeter hγ hη hp i2 i4
      have e1 := hγ.dist_zero i1
      have e2 := hη.dist_zero i3
      have b2 := hη.dist_add_dist_zero i3 i4 htt
      simp only [compAngleAt]
      rw [← h0] at hper e2 b2 ⊢
      exact sub_le_sub_left (h.compAngle_le_compAngle (hγU ⟨le_rfl, ha.le⟩) (hγU i2) (hηU i4)
        (hγU i1)
        (hγ.dist_add_dist_zero i1 i2 hss) b2 hper (by rw [e1]; exact hs.1) (by rw [e2]; exact ht.1))
        _)
  have hθ' := hθ.const_sub π
  simp only [sub_sub_cancel] at hθ'
  refine ⟨π - θ, (tendsto_compAngleAt_iff κ ha hb hγ hη h0).1 hθ', ?_⟩
  have := hle a ⟨ha, le_rfl⟩ b ⟨hb, le_rfl⟩
  rw [compAngleAt, hγ.dist_zero ⟨ha.le, le_rfl⟩, hη.dist_zero ⟨hb.le, le_rfl⟩] at this
  linarith

/-- Short pieces of two shortest paths from a common point lie in a given neighbourhood and form a
triangle of small perimeter. -/
private theorem exists_short (κ : ℝ) (ha : 0 < a) (hb : 0 < b) (hγ : IsShortestOn γ (Icc 0 a))
    (hη : IsShortestOn η (Icc 0 b)) (h0 : γ 0 = η 0) (hU : U ∈ 𝓝 (γ 0)) : ∃ c > 0, c ≤ a ∧ c ≤ b ∧
      MapsTo γ (Icc 0 c) U ∧ MapsTo η (Icc 0 c) U ∧ √κ * (c + dist (γ c) (η c) + c) < 2 * π := by
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  have hc : 0 < min (min a b) (min (r / 2) (π / (2 * (√κ + 1)))) := by positivity
  set c := min (min a b) (min (r / 2) (π / (2 * (√κ + 1))))
  have hca : c ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hcb : c ≤ b := (min_le_left _ _).trans (min_le_right _ _)
  have hcr : c ≤ r / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hck : c ≤ π / (2 * (√κ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c, hc, hca, hcb, fun t ht => hrU ?_, fun t ht => hrU ?_, ?_⟩
  · rw [Metric.mem_ball', hγ.dist_zero ⟨ht.1, ht.2.trans hca⟩]; linarith [ht.2]
  · rw [Metric.mem_ball', h0, hη.dist_zero ⟨ht.1, ht.2.trans hcb⟩]; linarith [ht.2]
  · have h1 := hγ.dist_zero ⟨hc.le, hca⟩
    have h2 := hη.dist_zero ⟨hc.le, hcb⟩
    have h3 := dist_triangle_left (γ c) (η c) (γ 0)
    rw [h1, h0, h2] at h3
    rw [le_div_iff₀ (by positivity)] at hck
    nlinarith [sqrt_nonneg κ, pi_pos]

/-- **Angles exist in spaces of curvature at most `κ`** between shortest paths from a common point
(D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Section 4.3). -/
theorem CurvatureLE.exists_hasAngle [CurvatureLE κ X] (ha : 0 < a) (hb : 0 < b)
    (hγ : IsShortestOn γ (Icc 0 a)) (hη : IsShortestOn η (Icc 0 b)) (h0 : γ 0 = η 0) :
    ∃ θ, HasAngle γ η θ := by
  obtain ⟨U, hU, h⟩ := CurvatureLE.exists_isCATOn (κ := κ) (γ 0)
  obtain ⟨c, hc, hca, hcb, h1, h2, h3⟩ := exists_short κ ha hb hγ hη h0 hU
  obtain ⟨θ, hθ, -⟩ := h.exists_hasAngle hc hc (hγ.mono (Icc_subset_Icc_right hca))
    (hη.mono (Icc_subset_Icc_right hcb)) h0 h1 h2 h3
  exact ⟨θ, hθ⟩

/-- **Angles exist in spaces of curvature at least `κ`** between shortest paths from a common point
(D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Section 4.3). -/
theorem CurvatureGE.exists_hasAngle [CurvatureGE κ X] (ha : 0 < a) (hb : 0 < b)
    (hγ : IsShortestOn γ (Icc 0 a)) (hη : IsShortestOn η (Icc 0 b)) (h0 : γ 0 = η 0) :
    ∃ θ, HasAngle γ η θ := by
  obtain ⟨U, hU, h⟩ := CurvatureGE.exists_isCBBOn (κ := κ) (γ 0)
  obtain ⟨c, hc, hca, hcb, h1, h2, h3⟩ := exists_short κ ha hb hγ hη h0 hU
  obtain ⟨θ, hθ, -⟩ := h.exists_hasAngle hc hc (hγ.mono (Icc_subset_Icc_right hca))
    (hη.mono (Icc_subset_Icc_right hcb)) h0 h1 h2 h3
  exact ⟨θ, hθ⟩

theorem IsCATSpace.upperAngle_le [IsCATSpace κ X] (ha : 0 < a) (hb : 0 < b)
    (hγ : IsShortestOn γ (Icc 0 a)) (hη : IsShortestOn η (Icc 0 b)) (h0 : γ 0 = η 0)
    (hp : √κ * (a + dist (γ a) (η b) + b) < 2 * π) :
    upperAngle γ η ≤ compAngle κ a b (dist (γ a) (η b)) := by
  obtain ⟨θ, hθ, hle⟩ := (IsCATSpace.isCATOn univ).exists_hasAngle ha hb hγ hη h0 (mapsTo_univ _ _)
    (mapsTo_univ _ _) hp
  rwa [hθ.upperAngle_eq]

theorem IsCBBOn.compAngle_le_upperAngle (h : IsCBBOn κ U) (ha : 0 < a) (hb : 0 < b)
    (hγ : IsShortestOn γ (Icc 0 a)) (hη : IsShortestOn η (Icc 0 b)) (h0 : γ 0 = η 0)
    (hγU : MapsTo γ (Icc 0 a) U) (hηU : MapsTo η (Icc 0 b) U)
    (hp : √κ * (a + dist (γ a) (η b) + b) < 2 * π) :
    compAngle κ a b (dist (γ a) (η b)) ≤ upperAngle γ η := by
  obtain ⟨θ, hθ, hle⟩ := h.exists_hasAngle ha hb hγ hη h0 hγU hηU hp
  rwa [hθ.upperAngle_eq]

theorem IsCBBSpace.compAngle_le_upperAngle [IsCBBSpace κ X] (ha : 0 < a) (hb : 0 < b)
    (hγ : IsShortestOn γ (Icc 0 a)) (hη : IsShortestOn η (Icc 0 b)) (h0 : γ 0 = η 0)
    (hp : √κ * (a + dist (γ a) (η b) + b) < 2 * π) :
    compAngle κ a b (dist (γ a) (η b)) ≤ upperAngle γ η :=
  (IsCBBSpace.isCBBOn univ).compAngle_le_upperAngle ha hb hγ hη h0 (mapsTo_univ _ _)
  (mapsTo_univ _ _) hp

/-- **Adjacent angles for curvature at least `κ`**: a shortest path `γ` through `γ 0` and a shortest
path `η` from `γ 0` form two angles whose sum is at most `π`. By the triangle inequality for angles
the sum is equal to `π`. -/
theorem CurvatureGE.upperAngle_add_eq_pi [CurvatureGE κ X] {c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c)
    (hγ : IsShortestOn γ (Icc (-a) b)) (hη : IsShortestOn η (Icc 0 c)) (h0 : γ 0 = η 0) :
    upperAngle γ η + upperAngle η (fun t => γ (-t)) = π := by
  have h1 : IsShortestOn γ (Icc 0 b) := hγ.mono (Icc_subset_Icc_left (by linarith))
  have h2 : IsShortestOn (fun t => γ (-t)) (Icc 0 a) := fun u hu v hv => by
    rw [hγ _ ⟨by linarith [hu.2], by linarith [hu.1]⟩ _ ⟨by linarith [hv.2], by linarith [hv.1]⟩,
      ← abs_neg]
    congr 1; ring
  have h0' : γ (-0) = η 0 := by rw [neg_zero, h0]
  refine le_antisymm ?_ ?_
  · obtain ⟨θ₁, hθ₁⟩ := CurvatureGE.exists_hasAngle (κ := κ) hb hc h1 hη h0
    obtain ⟨θ₂, hθ₂⟩ := CurvatureGE.exists_hasAngle (κ := κ) ha hc h2 hη h0'
    rw [upperAngle_comm η, hθ₁.upperAngle_eq, hθ₂.upperAngle_eq]
    obtain ⟨r₁, hr₁, hU⟩ := CurvatureGE.exists_ball (κ := κ) (γ 0)
    obtain ⟨r₂, hr₂, hper⟩ := exists_ball_perimeter_lt κ (γ 0)
    refine le_of_tendsto (((tendsto_compAngleAt_iff κ hb hc h1 hη h0).2 hθ₁).add
      ((tendsto_compAngleAt_iff κ ha hc h2 hη h0').2 hθ₂)) ?_
    set r := min (min a b) (min c (min r₁ r₂))
    have hr : 0 < r := by positivity
    have hra : r ≤ a := (min_le_left _ _).trans (min_le_left _ _)
    have hrb : r ≤ b := (min_le_left _ _).trans (min_le_right _ _)
    have hrc : r ≤ c := (min_le_right _ _).trans (min_le_left _ _)
    have hr1 : r ≤ r₁ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hr2 : r ≤ r₂ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT hr) (Ioo_mem_nhdsGT hr)] with ⟨s, t⟩ hq
    obtain ⟨hs, ht⟩ := hq
    have d1 := h1.dist_zero ⟨hs.1.le, hs.2.le.trans hrb⟩
    have d2 : dist (γ 0) (γ (-s)) = s := by
      have := h2.dist_zero ⟨hs.1.le, hs.2.le.trans hra⟩
      simpa only [neg_zero] using this
    have d3 := hη.dist_zero ⟨ht.1.le, ht.2.le.trans hrc⟩
    have m1 : γ s ∈ Metric.ball (γ 0) r := by rw [Metric.mem_ball', d1]; exact hs.2
    have m2 : γ (-s) ∈ Metric.ball (γ 0) r := by rw [Metric.mem_ball', d2]; exact hs.2
    have m3 : η t ∈ Metric.ball (γ 0) r := by rw [Metric.mem_ball', h0, d3]; exact ht.2
    have sub1 := Metric.ball_subset_ball (x := γ 0) hr1
    have sub2 := Metric.ball_subset_ball (x := γ 0) hr2
    have hbet : dist (γ s) (γ 0) + dist (γ 0) (γ (-s)) = dist (γ s) (γ (-s)) := by
      rw [dist_comm (γ s), d1, d2, hγ s ⟨by linarith [hs.1], by linarith [hs.2]⟩ (-s)
        ⟨by linarith [hs.2], by linarith [hs.1]⟩, sub_neg_eq_add, abs_of_pos (by linarith [hs.1])]
    have := hU.add_le_pi (sub1 m1) (sub1 m2) (sub1 m3) hbet
      (hper _ (sub2 m1) _ (sub2 m2) _ (sub2 m3)) (by rw [dist_comm, d1]; exact hs.1)
      (by rw [d2]; exact hs.1) (by rw [h0, dist_comm, d3]; exact ht.1)
    simp only [compAngleAt, neg_zero]
    rw [compAngle_comm, compAngle_comm _ (dist (γ 0) (γ (-s))), dist_comm (γ s) (η t),
      dist_comm (γ (-s)) (η t)]
    rwa [dist_comm (γ s) (γ 0), show dist (η t) (γ 0) = dist (η 0) (η t) by rw [h0, dist_comm]] at
      this
  · rw [← (hasAngle_pi_of_isShortestOn ha hb hγ).upperAngle_eq]
    exact upperAngle_le_add hb hc ha h1 hη h2 h0 h0'.symm

end Exists

/-! ### The angle condition -/

section Condition

variable {X : Type*} [MetricSpace X] {κ : ℝ}

/-- A geodesic segment, parametrized by arc length. -/
theorem exists_isShortestOn {x y : X} {γ : ℝ → X} (h : IsGeodesicSegment γ x y) :
    ∃ σ : ℝ → X, IsShortestOn σ (Icc 0 (dist x y)) ∧ σ 0 = x ∧ σ (dist x y) = y ∧
      ∀ U : Set X, MapsTo γ (Icc 0 1) U → MapsTo σ (Icc 0 (dist x y)) U := by
  refine ⟨fun t => γ (t / dist x y), h.isShortestOn, by simp [h.source], ?_, fun U hU t ht =>
    hU ⟨div_nonneg ht.1 dist_nonneg, div_le_one_of_le₀ ht.2 dist_nonneg⟩⟩
  rcases eq_or_ne (dist x y) 0 with h0 | h0
  · simp only [h0, div_zero, h.source]; exact dist_eq_zero.1 h0
  · simp only [div_self h0, h.target]

/-- A geodesic segment through a point `m` between `x` and `y`, parametrized by arc length with
parameter zero at `m`. -/
theorem exists_isShortestOn_through {x y m : X} {γ₁ γ₂ : ℝ → X} (h₁ : IsGeodesicSegment γ₁ x m)
    (h₂ : IsGeodesicSegment γ₂ m y) (hm : dist x m + dist m y = dist x y) :
    ∃ σ : ℝ → X, IsShortestOn σ (Icc (-dist x m) (dist m y)) ∧ σ 0 = m ∧ σ (-dist x m) = x ∧
      σ (dist m y) = y := by
  obtain ⟨σ₁, s1, a1, b1, -⟩ := exists_isShortestOn h₁
  obtain ⟨σ₂, s2, a2, b2, -⟩ := exists_isShortestOn h₂
  have h := s1.append dist_nonneg dist_nonneg s2 (b1.trans a2.symm) (by rw [a1, b2, hm])
  refine ⟨fun t => if t + dist x m ≤ dist x m then σ₁ (t + dist x m) else σ₂
    (t + dist x m - dist x m),
    fun u hu v hv => ?_, by simp [b1], by simp [a1], ?_⟩
  · rw [h _ ⟨by linarith [hu.1], by linarith [hu.2]⟩ _ ⟨by linarith [hv.1], by linarith [hv.2]⟩]
    congr 1; ring
  · rcases (dist_nonneg (x := m) (y := y)).eq_or_lt with h0 | h0
    · have : m = y := dist_eq_zero.1 h0.symm
      subst this
      simp [b1]
    · have h1 : ¬ dist m y + dist x m ≤ dist x m := by linarith
      simp only [h1, ite_false, add_sub_cancel_right, b2]

/-- **The angle condition for curvature at most `κ`** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Definition 4.1.15): a geodesic space is a CAT(κ) space if and only if the
upper angles of triangles of perimeter less than `2π / √κ` are at most the comparison angles. -/
theorem isCATSpace_iff_upperAngle_le [IsGeodesicSpace X] : IsCATSpace κ X ↔
    ∀ (γ η : ℝ → X) (a b : ℝ), 0 < a → 0 < b → IsShortestOn γ (Icc 0 a) → IsShortestOn η (Icc 0 b) →
      γ 0 = η 0 → √κ * (a + dist (γ a) (η b) + b) < 2 * π →
      upperAngle γ η ≤ compAngle κ a b (dist (γ a) (η b)) := by
  refine ⟨fun h γ η a b ha hb hγ hη h0 hp => h.upperAngle_le ha hb hγ hη h0 hp, fun h => ⟨?_⟩⟩
  refine isCATOn_iff_pi_le.2 ⟨fun x _ y _ _ => IsGeodesicSpace.exists_isGeodesicSegment x y,
    fun x _ y _ z _ m hm hp hxm hmy hzm => ?_⟩
  obtain ⟨γ₁, h₁⟩ := IsGeodesicSpace.exists_isGeodesicSegment x m
  obtain ⟨γ₂, h₂⟩ := IsGeodesicSpace.exists_isGeodesicSegment m y
  obtain ⟨γ₃, h₃⟩ := IsGeodesicSpace.exists_isGeodesicSegment m z
  obtain ⟨σ, s1, s0, sx, sy⟩ := exists_isShortestOn_through h₁ h₂ hm
  obtain ⟨ζ, z1, z0, zz, -⟩ := exists_isShortestOn h₃
  rw [dist_comm] at hzm
  have g1 : IsShortestOn σ (Icc 0 (dist m y)) := s1.mono (Icc_subset_Icc_left (by linarith))
  have g2 : IsShortestOn (fun t => σ (-t)) (Icc 0 (dist x m)) := fun u hu v hv => by
    rw [s1 _ ⟨by linarith [hu.2], by linarith [hu.1]⟩ _ ⟨by linarith [hv.2], by linarith [hv.1]⟩,
      ← abs_neg]
    congr 1; ring
  have g0 : σ (-0) = ζ 0 := by rw [neg_zero, s0, z0]
  have hπ := upperAngle_le_add hmy hzm hxm g1 z1 g2 (s0.trans z0.symm) g0.symm
  rw [(hasAngle_pi_of_isShortestOn hxm hmy s1).upperAngle_eq] at hπ
  have k1 := h σ ζ _ _ hmy hzm g1 z1 (s0.trans z0.symm) (by
    rw [sy, zz]
    refine (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg κ)).trans_lt hp
    linarith [dist_triangle m x z, dist_comm m x, dist_comm x z])
  have k2 := h (fun t => σ (-t)) ζ _ _ hxm hzm g2 z1 g0 (by
    rw [sx, zz]
    refine (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg κ)).trans_lt hp
    linarith [dist_triangle m y z, dist_comm x z])
  rw [upperAngle_comm ζ] at hπ
  rw [sy, zz] at k1
  rw [sx, zz] at k2
  rw [compAngle_comm, compAngle_comm _ (dist z m) (dist m y), dist_comm z m, dist_comm z x,
    dist_comm z y]
  linarith

/-- **The angle condition for curvature at least `κ`** (D. Burago, Y. Burago, S. Ivanov, *A Course
in Metric Geometry*, 2001, Definition 4.1.15): a geodesic space is a CBB(κ) space if and only if the
upper angles of triangles of perimeter less than `2π / √κ` are at least the comparison angles and
adjacent angles add up to at most `π`. -/
theorem isCBBSpace_iff_compAngle_le_upperAngle [IsGeodesicSpace X] : IsCBBSpace κ X ↔
    (∀ (γ η : ℝ → X) (a b : ℝ), 0 < a → 0 < b → IsShortestOn γ (Icc 0 a) →
    IsShortestOn η (Icc 0 b) →
      γ 0 = η 0 → √κ * (a + dist (γ a) (η b) + b) < 2 * π →
      compAngle κ a b (dist (γ a) (η b)) ≤ upperAngle γ η) ∧
    ∀ (γ η : ℝ → X) (a b c : ℝ), 0 < a → 0 < b → 0 < c → IsShortestOn γ (Icc (-a) b) →
      IsShortestOn η (Icc 0 c) → γ 0 = η 0 →
      upperAngle γ η + upperAngle η (fun t => γ (-t)) ≤ π := by
  refine ⟨fun h => ⟨fun γ η a b ha hb hγ hη h0 hp => h.compAngle_le_upperAngle ha hb hγ hη h0 hp,
    fun γ η a b c ha hb hc hγ hη h0 =>
      (CurvatureGE.upperAngle_add_eq_pi (κ := κ) ha hb hc hγ hη h0).le⟩, fun ⟨h, h'⟩ => ⟨?_⟩⟩
  refine isCBBOn_iff_le_pi.2 ⟨fun x _ y _ _ => IsGeodesicSpace.exists_isGeodesicSegment x y,
    fun x _ y _ z _ m hm hp hxm hmy hzm => ?_⟩
  obtain ⟨γ₁, h₁⟩ := IsGeodesicSpace.exists_isGeodesicSegment x m
  obtain ⟨γ₂, h₂⟩ := IsGeodesicSpace.exists_isGeodesicSegment m y
  obtain ⟨γ₃, h₃⟩ := IsGeodesicSpace.exists_isGeodesicSegment m z
  obtain ⟨σ, s1, s0, sx, sy⟩ := exists_isShortestOn_through h₁ h₂ hm
  obtain ⟨ζ, z1, z0, zz, -⟩ := exists_isShortestOn h₃
  rw [dist_comm] at hzm
  have g1 : IsShortestOn σ (Icc 0 (dist m y)) := s1.mono (Icc_subset_Icc_left (by linarith))
  have g2 : IsShortestOn (fun t => σ (-t)) (Icc 0 (dist x m)) := fun u hu v hv => by
    rw [s1 _ ⟨by linarith [hu.2], by linarith [hu.1]⟩ _ ⟨by linarith [hv.2], by linarith [hv.1]⟩,
      ← abs_neg]
    congr 1; ring
  have g0 : σ (-0) = ζ 0 := by rw [neg_zero, s0, z0]
  have hπ := h' σ ζ _ _ _ hxm hmy hzm s1 z1 (s0.trans z0.symm)
  have k1 := h σ ζ _ _ hmy hzm g1 z1 (s0.trans z0.symm) (by
    rw [sy, zz]
    refine (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg κ)).trans_lt hp
    linarith [dist_triangle m x z, dist_comm m x, dist_comm x z])
  have k2 := h (fun t => σ (-t)) ζ _ _ hxm hzm g2 z1 g0 (by
    rw [sx, zz]
    refine (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg κ)).trans_lt hp
    linarith [dist_triangle m y z, dist_comm x z])
  rw [upperAngle_comm ζ] at hπ
  rw [sy, zz] at k1
  rw [sx, zz] at k2
  rw [compAngle_comm, compAngle_comm _ (dist z m) (dist m y), dist_comm z m, dist_comm z x,
    dist_comm z y]
  linarith

end Condition

/-! ### The quadruple condition -/

section Quadruple

/-- Comparison angles depend continuously on the sides. -/
theorem tendsto_compAngle {ι : Type*} {l : Filter ι} {a b c : ι → ℝ} {a₀ b₀ c₀ κ : ℝ}
    (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀)) (hc : Tendsto c l (𝓝 c₀))
    (ha₀ : curvatureSine κ a₀ ≠ 0) (hb₀ : curvatureSine κ b₀ ≠ 0) :
    Tendsto (fun i => compAngle κ (a i) (b i) (c i)) l (𝓝 (compAngle κ a₀ b₀ c₀)) := by
  have hs : Continuous (curvatureSine κ) := (contDiff_curvatureSine κ).continuous
  have hs' {u : ι → ℝ} {u₀ : ℝ} (hu : Tendsto u l (𝓝 u₀)) :
      Tendsto (fun i => curvatureSine κ (u i)) l (𝓝 (curvatureSine κ u₀)) := (hs.tendsto u₀).comp hu
  refine (continuous_arccos.tendsto _).comp (Tendsto.const_sub 1 (Tendsto.const_mul 2 ?_))
  exact ((hs' (((hc.add ha).sub hb).div_const 2)).mul (hs' (((hc.sub ha).add hb).div_const 2))).div
    ((hs' ha).mul (hs' hb)) (mul_ne_zero ha₀ hb₀)

variable {X : Type*} [MetricSpace X] {κ : ℝ}

/-- The quadruple condition for points `p`, `a`, `b`, `c` of a set `V`, if the comparison holds in a
set `W` such that segments between points of `V` lie in `V'` and segments between points of `V'` lie
in `W`. -/
private theorem quadruple_aux [CurvatureGE κ X] {V V' W : Set X} (hW : IsCBBOn κ W)
    (hV' : ∀ x ∈ V', ∀ y ∈ V', ∀ γ : ℝ → X, IsGeodesicSegment γ x y → MapsTo γ (Icc 0 1) W)
    (hV : ∀ x ∈ V, ∀ y ∈ V, ∀ γ : ℝ → X, IsGeodesicSegment γ x y → MapsTo γ (Icc 0 1) V')
    {p a b c : X} (hpV : p ∈ V) (haV : a ∈ V) (hbV : b ∈ V) (hcV : c ∈ V) (ha : 0 < dist p a)
    (hb : 0 < dist p b) (hc : 0 < dist p c) (hab : √κ * (dist p a + dist a b + dist b p) < 2 * π)
    (hbc : √κ * (dist p b + dist b c + dist c p) < 2 * π)
    (hca : √κ * (dist p c + dist c a + dist a p) < 2 * π) :
    compAngle κ (dist p a) (dist p b) (dist a b) + compAngle κ (dist p b) (dist p c) (dist b c) +
      compAngle κ (dist p c) (dist p a) (dist c a) ≤ 2 * π := by
  have hVV' : V ⊆ V' := fun x hx => by
    simpa using hV x hx x hx _ (isGeodesicSegment_const x) (left_mem_Icc.2 zero_le_one)
  have hVW : V' ⊆ W := fun x hx => by
    simpa using hV' x hx x hx _ (isGeodesicSegment_const x) (left_mem_Icc.2 zero_le_one)
  have hlt {x y z : X} (h : √κ * (dist x y + dist y z + dist z x) < 2 * π) : √κ * dist x y < π := by
    have := (isModelTriangle_dist h).lt₂
    exact this
  obtain ⟨γ₀, hγ₀⟩ := hW.exists_isGeodesicSegment (hVW (hVV' hpV)) (hVW (hVV' haV)) (hlt hab)
  obtain ⟨α, hα, α0, αa, hαm⟩ := exists_isShortestOn hγ₀
  have hαV := hαm V' (hV p hpV a haV _ hγ₀)
  set A := dist p a
  -- the points `α s` on the shortest path from `p` to `a`, for small `s > 0`
  have hmem : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 A := Ioo_mem_nhdsGT ha
  have hdp : ∀ s ∈ Ioo 0 A, dist p (α s) = s := fun s hs => by
    rw [← α0]; exact hα.dist_zero (Ioo_subset_Icc_self hs)
  have hda : ∀ s ∈ Ioo 0 A, dist (α s) a = A - s := fun s hs => by
    conv_lhs => rw [← αa]
    rw [hα s (Ioo_subset_Icc_self hs) A ⟨ha.le, le_rfl⟩, abs_sub_comm,
      abs_of_pos (by linarith [hs.2])]
  have hlim : Tendsto α (𝓝[>] 0) (𝓝 p) := by
    refine tendsto_iff_dist_tendsto_zero.2
      ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr' ?_)
    filter_upwards [hmem] with s hs
    rw [dist_comm, hdp s hs]; rfl
  have hd (x : X) : Tendsto (fun s => dist (α s) x) (𝓝[>] 0) (𝓝 (dist p x)) :=
    hlim.dist tendsto_const_nhds
  have t₁ := isModelTriangle_dist hab
  have t₂ := isModelTriangle_dist hbc
  have t₃ := isModelTriangle_dist hca
  have pa := sn_pos ha t₁.lt₂
  have pb := sn_pos hb t₂.lt₂
  have pc := sn_pos hc t₃.lt₂
  refine le_of_tendsto (((tendsto_compAngle (hd a) (hd b) (tendsto_const_nhds (x := dist a b))
    pa.ne'
    pb.ne').add (tendsto_compAngle (hd b) (hd c) (tendsto_const_nhds (x := dist b c)) pb.ne'
    pc.ne')).add
    (tendsto_compAngle (hd c) (hd a) (tendsto_const_nhds (x := dist c a)) pc.ne' pa.ne')) ?_
  have ebc : ∀ᶠ s in 𝓝[>] (0 : ℝ), √κ * (dist (α s) b + dist b c + dist (α s) c) < 2 * π := by
    refine (tendsto_order.1 (((((hd b).add_const _).add (hd c))).const_mul √κ)).2 _ ?_
    rwa [dist_comm c p] at hbc
  filter_upwards [hmem, ebc, (tendsto_order.1 (hd b)).1 0 hb, (tendsto_order.1 (hd c)).1 0 hc] with
    s hs
    ebc hsb hsc
  have h₁ : √κ * (dist (α s) a + dist a b + dist (α s) b) < 2 * π := by
    refine (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg κ)).trans_lt hab
    rw [hda s hs, dist_comm b p]
    linarith [dist_triangle_left (α s) b p, hdp s hs]
  have h₃ : √κ * (dist (α s) c + dist c a + dist (α s) a) < 2 * π := by
    refine (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg κ)).trans_lt hca
    rw [hda s hs, dist_comm a p]
    linarith [dist_triangle_left (α s) c p, hdp s hs]
  rw [dist_comm (α s) b] at h₁
  rw [dist_comm (α s) a] at h₃
  rw [dist_comm (α s) c] at ebc
  have hsV := hαV (Ioo_subset_Icc_self hs)
  obtain ⟨β₀, hβ₀⟩ := hW.exists_isGeodesicSegment (hVW hsV) (hVW (hVV' hbV)) (hlt ebc)
  obtain ⟨δ₀, hδ₀⟩ := hW.exists_isGeodesicSegment (hVW hsV) (hVW (hVV' hcV)) (hlt h₃)
  obtain ⟨β, hβ, β0, βb, hβm⟩ := exists_isShortestOn hβ₀
  obtain ⟨δ, hδ, δ0, δc, hδm⟩ := exists_isShortestOn hδ₀
  have hβW := hβm W (hV' _ hsV b (hVV' hbV) _ hβ₀)
  have hδW := hδm W (hV' _ hsV c (hVV' hcV) _ hδ₀)
  have hsa : 0 < dist (α s) a := by rw [hda s hs]; linarith [hs.2]
  -- the shortest path from `p` to `a` with parameter zero at `α s`
  have hσ : IsShortestOn (fun u => α (s + u)) (Icc (-s) (dist (α s) a)) := fun u hu v hv => by
    rw [hda s hs] at hu hv
    rw [hα _ ⟨by linarith [hu.1], by linarith [hu.2]⟩ _ ⟨by linarith [hv.1], by linarith [hv.2]⟩]
    congr 1; ring
  have σa : α (s + dist (α s) a) = a := by rw [hda s hs, add_sub_cancel, αa]
  have σ0 : α (s + 0) = α s := by rw [add_zero]
  have σ1 : IsShortestOn (fun u => α (s + u)) (Icc 0 (dist (α s) a)) :=
    hσ.mono (Icc_subset_Icc_left (by linarith [hs.1]))
  have σ2 : IsShortestOn (fun u => α (s + -u)) (Icc 0 s) := fun u hu v hv => by
    rw [hσ (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩ (-v)
      ⟨by linarith [hv.2], by linarith [hv.1]⟩,
      ← abs_neg]
    congr 1; ring
  have σ0' : α (s + -0) = α s := by rw [neg_zero, add_zero]
  have hσW : MapsTo (fun u => α (s + u)) (Icc 0 (dist (α s) a)) W := fun u hu => by
    rw [hda s hs] at hu
    exact hVW (hαV ⟨by linarith [hu.1, hs.1], by linarith [hu.2]⟩)
  have k1 := hW.compAngle_le_upperAngle hsa hsb σ1 hβ (σ0.trans β0.symm) hσW hβW
    (by rw [σa, βb]; rwa [dist_comm b] at h₁)
  have k2 := hW.compAngle_le_upperAngle hsb hsc hβ hδ (β0.trans δ0.symm) hβW hδW
    (by rw [βb, δc]; rwa [dist_comm c (α s)] at ebc)
  have k3 := hW.compAngle_le_upperAngle hsc hsa hδ σ1 (δ0.trans σ0.symm) hδW hσW
    (by rw [δc, σa]; rwa [dist_comm a (α s)] at h₃)
  simp only [σa, βb, δc] at k1 k2 k3
  have m1 := CurvatureGE.upperAngle_add_eq_pi (κ := κ) hs.1 hsa hsb hσ hβ (σ0.trans β0.symm)
  have m2 := CurvatureGE.upperAngle_add_eq_pi (κ := κ) hs.1 hsa hsc hσ hδ (σ0.trans δ0.symm)
  have m3 := upperAngle_le_add hsb hs.1 hsc hβ σ2 hδ (β0.trans σ0'.symm) (σ0'.trans δ0.symm)
  rw [upperAngle_comm δ] at m2
  rw [upperAngle_comm δ] at k3
  linarith

/-- **The quadruple condition for curvature at least `κ` in the large**: for points `a`, `b`, `c`
different from `p` such that the triangles `pab`, `pbc`, `pca` have perimeter less than `2π / √κ`,
the three comparison angles at `p` add up to at most `2π`. -/
theorem IsCBBSpace.quadruple [IsCBBSpace κ X] {p a b c : X} (ha : 0 < dist p a) (hb : 0 < dist p b)
    (hc : 0 < dist p c) (hab : √κ * (dist p a + dist a b + dist b p) < 2 * π)
    (hbc : √κ * (dist p b + dist b c + dist c p) < 2 * π)
    (hca : √κ * (dist p c + dist c a + dist a p) < 2 * π) :
    compAngle κ (dist p a) (dist p b) (dist a b) + compAngle κ (dist p b) (dist p c) (dist b c) +
      compAngle κ (dist p c) (dist p a) (dist c a) ≤ 2 * π :=
  quadruple_aux (IsCBBSpace.isCBBOn univ) (V' := univ) (V := univ)
    (fun _ _ _ _ _ _ => mapsTo_univ _ _) (fun _ _ _ _ _ _ => mapsTo_univ _ _) (mem_univ p)
    (mem_univ a)
    (mem_univ b) (mem_univ c) ha hb hc hab hbc hca

/-- The quadruple condition for the point `m` between `x` and `y` and the points `x`, `y`, `z`. -/
private theorem isCBBOn_of_quadruple [IsGeodesicSpace X] {U V : Set X}
    (hU : ∀ p ∈ U, ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, 0 < dist p a → 0 < dist p b → 0 < dist p c →
      √κ * (dist p a + dist a b + dist b p) < 2 * π → √κ * (dist p b + dist b c + dist c p) < 2 *
      π →
      √κ * (dist p c + dist c a + dist a p) < 2 * π →
      compAngle κ (dist p a) (dist p b) (dist a b) + compAngle κ (dist p b) (dist p c) (dist b c) +
        compAngle κ (dist p c) (dist p a) (dist c a) ≤ 2 * π)
    (hV : ∀ x ∈ V, ∀ y ∈ V, ∀ γ : ℝ → X, IsGeodesicSegment γ x y → MapsTo γ (Icc 0 1) U) :
    IsCBBOn κ V := by
  have hVU : V ⊆ U := fun x hx => by
    simpa using hV x hx x hx _ (isGeodesicSegment_const x) (left_mem_Icc.2 zero_le_one)
  refine isCBBOn_iff_le_pi.2 ⟨fun x _ y _ _ => IsGeodesicSpace.exists_isGeodesicSegment x y,
    fun x hx y hy z hz m hm hp hxm hmy hzm => ?_⟩
  have hmU : m ∈ U := by
    obtain ⟨γ, hγ, t, ht, rfl⟩ := exists_isGeodesicSegment_apply_eq hm
    exact hV x hx y hy γ hγ ht
  have hd := isModelTriangle_dist hp
  have h1 := hU m hmU x (hVU hx) y (hVU hy) z (hVU hz) (by rwa [dist_comm]) hmy (by rwa [dist_comm])
    (by
      rw [dist_comm m x, dist_comm y m, show dist x m + dist x y + dist m y = 2 *
        dist x y by linarith]
      linarith [hd.lt₂])
    (by
      refine (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg κ)).trans_lt hp
      linarith [dist_triangle_right z m x, dist_comm x m])
    (by
      refine (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg κ)).trans_lt hp
      linarith [dist_triangle m y z, dist_comm x m])
  have hdeg : IsModelTriangle κ (dist m x) (dist m y) (dist x y) := by
    rw [dist_comm m x]
    refine ⟨by linarith, by linarith, hm.ge, ?_⟩
    rw [hm, ← two_mul]
    linarith [hd.lt₂]
  rw [(compAngle_eq_pi_iff hdeg (by rwa [dist_comm]) hmy).2 (by rw [dist_comm m x, hm])] at h1
  rw [compAngle_comm _ (dist m y), dist_comm m z, dist_comm m x, dist_comm y z] at h1
  linarith

/-- **Curvature at least `κ` in the large in terms of distances between four points**: a geodesic
space is a CBB(κ) space if and only if the quadruple condition holds. -/
theorem isCBBSpace_iff_quadruple [IsGeodesicSpace X] : IsCBBSpace κ X ↔
    ∀ p a b c : X, 0 < dist p a → 0 < dist p b → 0 < dist p c →
      √κ * (dist p a + dist a b + dist b p) < 2 * π → √κ * (dist p b + dist b c + dist c p) < 2 *
      π →
      √κ * (dist p c + dist c a + dist a p) < 2 * π →
      compAngle κ (dist p a) (dist p b) (dist a b) + compAngle κ (dist p b) (dist p c) (dist b c) +
        compAngle κ (dist p c) (dist p a) (dist c a) ≤ 2 * π :=
  ⟨fun h _ _ _ _ ha hb hc hab hbc hca => h.quadruple ha hb hc hab hbc hca, fun h =>
    ⟨isCBBOn_of_quadruple (U := univ) (fun p _ a _ b _ c _ => h p a b c) fun _ _ _ _ _ _ =>
    mapsTo_univ _ _⟩⟩

/-- **Curvature at least `κ` in terms of distances between four points** (D. Burago, Y. Burago, S.
Ivanov, *A Course in Metric Geometry*, 2001, Proposition 10.1.1): a geodesic space has curvature at
least `κ` if and only if every point has a neighbourhood in which the quadruple condition holds. -/
theorem curvatureGE_iff_quadruple [IsGeodesicSpace X] : CurvatureGE κ X ↔
    ∀ x : X, ∃ U ∈ 𝓝 x, ∀ p ∈ U, ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, 0 < dist p a → 0 < dist p b → 0 <
    dist p c →
      √κ * (dist p a + dist a b + dist b p) < 2 * π → √κ * (dist p b + dist b c + dist c p) < 2 *
      π →
      √κ * (dist p c + dist c a + dist a p) < 2 * π →
      compAngle κ (dist p a) (dist p b) (dist a b) + compAngle κ (dist p b) (dist p c) (dist b c) +
        compAngle κ (dist p c) (dist p a) (dist c a) ≤ 2 * π := by
  refine ⟨fun h x => ?_, fun h => ⟨fun x => ?_⟩⟩
  · obtain ⟨W, hW, hc⟩ := h.exists_isCBBOn x
    obtain ⟨V', hV', h'⟩ := exists_nhds_mapsTo hW
    obtain ⟨V, hV, h''⟩ := exists_nhds_mapsTo hV'
    exact ⟨V, hV, fun p hp a ha b hb c hc' => quadruple_aux hc h' h'' hp ha hb hc'⟩
  · obtain ⟨U, hU, hq⟩ := h x
    obtain ⟨V, hV, h'⟩ := exists_nhds_mapsTo hU
    exact ⟨V, hV, isCBBOn_of_quadruple hq h'⟩

end Quadruple

end TopComb.LengthSpaces
