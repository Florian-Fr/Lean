module

public import TopComb.MetricAngles.Curves
public import TopComb.LengthSpaces.AngleBounds

/-!
# Semicontinuity of angles

Let `γ i` and `η i` be shortest paths with a common starting point, and suppose that they converge
to shortest paths `γ₀` and `η₀`, along a filter on the index set. In a space with a curvature bound
the angles are semicontinuous:

* `limsup_upperAngle_le_of_curvatureLE`: for curvature at most `κ` the upper limit of the angles
  between `γ i` and `η i` is at most the angle between `γ₀` and `η₀`;
* `le_liminf_upperAngle_of_curvatureGE`: for curvature at least `κ` the lower limit of the angles
  is at least the angle between `γ₀` and `η₀`.

Pointwise convergence on an interval `[0, c]` is enough. The versions for geodesic segments that are
parametrized on `[0, 1]` with constant speed are `limsup_upperAngle_segment_le_of_curvatureLE` and
`le_liminf_upperAngle_segment_of_curvatureGE`. This is Theorem 4.3.11 of D. Burago, Y. Burago, S.
Ivanov, *A Course in Metric Geometry* (2001), for all bounds `κ`.
-/

@[expose] public section

open Real Set Filter TauCeti TopComb.LengthSpaces
open scoped Topology

namespace TopComb.MetricAngles

variable {X : Type*} [MetricSpace X] {κ : ℝ} {ι : Type*} {l : Filter ι} {γ η : ι → ℝ → X}
  {γ₀ η₀ : ℝ → X} {a b : ι → X} {a₀ b₀ : X} {c x : ℝ}

/-! ### Limits of shortest paths -/

/-- A pointwise limit of shortest paths is a shortest path. -/
theorem isShortestOn_of_tendsto [l.NeBot] {s : Set ℝ} (hγ : ∀ᶠ i in l, IsShortestOn (γ i) s)
    (h : ∀ t ∈ s, Tendsto (fun i => γ i t) l (𝓝 (γ₀ t))) : IsShortestOn γ₀ s := fun u hu v hv =>
  tendsto_nhds_unique ((h u hu).dist (h v hv))
    (tendsto_const_nhds.congr' (hγ.mono fun _ hi => (hi u hu v hv).symm))

/-- A pointwise limit of geodesic segments is a geodesic segment. -/
theorem isGeodesicSegment_of_tendsto [l.NeBot] (hγ : ∀ᶠ i in l, IsGeodesicSegment (γ i) (a i) (b i))
    (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun i => γ i t) l (𝓝 (γ₀ t))) :
    IsGeodesicSegment γ₀ a₀ b₀ where
  source := tendsto_nhds_unique (h 0 (left_mem_Icc.2 zero_le_one))
    (ha.congr' (hγ.mono fun _ hi => hi.source.symm))
  target := tendsto_nhds_unique (h 1 (right_mem_Icc.2 zero_le_one))
    (hb.congr' (hγ.mono fun _ hi => hi.target.symm))
  dist_eq s hs t ht := tendsto_nhds_unique ((h s hs).dist (h t ht))
    (((ha.dist hb).const_mul |s - t|).congr' (hγ.mono fun _ hi => (hi.dist_eq s hs t ht).symm))

/-- Convergent geodesic segments converge also if they are parametrized by arc length. -/
theorem tendsto_segment_div_dist (hγ : ∀ᶠ i in l, IsGeodesicSegment (γ i) (a i) (b i))
    (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀)) (hab : a₀ ≠ b₀)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun i => γ i t) l (𝓝 (γ₀ t))) {t : ℝ}
    (ht : t ∈ Ico 0 (dist a₀ b₀)) :
    Tendsto (fun i => γ i (t / dist (a i) (b i))) l (𝓝 (γ₀ (t / dist a₀ b₀))) := by
  have hd := ha.dist hb
  have hd0 : 0 < dist a₀ b₀ := dist_pos.2 hab
  have hs : t / dist a₀ b₀ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hd0.le, (div_le_one hd0).2 ht.2.le⟩
  refine (h _ hs).congr_dist ?_
  have h1 : Tendsto (fun i => |t / dist a₀ b₀ - t / dist (a i) (b i)| * dist (a i) (b i)) l
      (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := t / dist a₀ b₀)).sub
      ((tendsto_const_nhds (x := t)).div hd hd0.ne')).abs).mul hd
  refine h1.congr' ?_
  filter_upwards [hγ, (tendsto_order.1 hd).1 t ht.2] with i hi hti
  exact (hi.dist_eq _ hs _ ⟨div_nonneg ht.1 dist_nonneg,
    div_le_one_of_le₀ hti.le dist_nonneg⟩).symm

/-! ### Semicontinuity -/

/-- The common part of the proofs: comparison angles at a small distance `s` from the vertices. -/
private theorem exists_scale (κ : ℝ) {U : Set X} (hU : U ∈ 𝓝 (γ₀ 0)) (hc : 0 < c)
    (hγ₀ : IsShortestOn γ₀ (Icc 0 c)) (hη₀ : IsShortestOn η₀ (Icc 0 c)) (h₀ : γ₀ 0 = η₀ 0) {θ : ℝ}
    (hθ : HasAngle γ₀ η₀ θ) {Q : Set ℝ} (hQ : Q ∈ 𝓝 θ)
    (hγ : ∀ᶠ i in l, IsShortestOn (γ i) (Icc 0 c)) (hη : ∀ᶠ i in l, IsShortestOn (η i) (Icc 0 c))
    (h0 : ∀ᶠ i in l, γ i 0 = η i 0) (hγl : ∀ t ∈ Icc 0 c, Tendsto (fun i => γ i t) l (𝓝 (γ₀ t)))
    (hηl : ∀ t ∈ Icc 0 c, Tendsto (fun i => η i t) l (𝓝 (η₀ t))) :
    ∃ s : ℝ, 0 < s ∧ ∀ᶠ i in l, IsShortestOn (γ i) (Icc 0 s) ∧ IsShortestOn (η i) (Icc 0 s) ∧
      γ i 0 = η i 0 ∧ MapsTo (γ i) (Icc 0 s) U ∧ MapsTo (η i) (Icc 0 s) U ∧
      √κ * (s + dist (γ i s) (η i s) + s) < 2 * π ∧
      compAngle κ s s (dist (γ i s) (η i s)) ∈ Q := by
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  have hdiag : Tendsto (fun s : ℝ => (s, s)) (𝓝[>] 0) (𝓝[>] 0 ×ˢ 𝓝[>] 0) :=
    tendsto_id.prodMk tendsto_id
  have h1 := ((tendsto_compAngleAt_iff κ hc hc hγ₀ hη₀ h₀).2 hθ).comp hdiag
  have hm : 0 < min c (min (r / 2) (π / (2 * (√κ + 1)))) := by positivity
  obtain ⟨s, hsQ, hs⟩ := ((h1.eventually (eventually_mem_nhds_iff.2 hQ)).and
    (Ioo_mem_nhdsGT hm)).exists
  obtain ⟨hs0, hs1⟩ := hs
  rw [lt_min_iff, lt_min_iff] at hs1
  obtain ⟨hsc, hsr, hsκ⟩ := hs1
  rw [lt_div_iff₀ (by positivity)] at hsκ
  have hκ0 := sqrt_nonneg κ
  have hsI : s ∈ Icc 0 c := ⟨hs0.le, hsc.le⟩
  have hsub : Icc 0 s ⊆ Icc 0 c := Icc_subset_Icc_right hsc.le
  refine ⟨s, hs0, ?_⟩
  rw [Function.comp_apply, compAngleAt] at hsQ
  simp only [hγ₀.dist_zero hsI, hη₀.dist_zero hsI] at hsQ
  have hsn : curvatureSine κ s ≠ 0 := (sn_pos hs0 (by nlinarith [mul_nonneg hκ0 hs0.le])).ne'
  have h2 := (tendsto_compAngle (κ := κ) (tendsto_const_nhds (x := s)) (tendsto_const_nhds (x := s))
    ((hγl s hsI).dist (hηl s hsI)) hsn hsn).eventually hsQ
  filter_upwards [hγ, hη, h0, h2, hγl 0 ⟨le_rfl, hc.le⟩ (Metric.ball_mem_nhds _ (half_pos hr))]
    with i h1 h2 h3 h4 h5
  have h5 : dist (γ i 0) (γ₀ 0) < r / 2 := h5
  have hmaps {ζ : ℝ → X} (hζ : IsShortestOn ζ (Icc 0 c)) (h : ζ 0 = γ i 0) :
      MapsTo ζ (Icc 0 s) U := fun t ht => hrU (by
    have h6 := hζ.dist_zero (hsub ht)
    rw [Metric.mem_ball]
    rw [h] at h6
    linarith [dist_triangle_left (ζ t) (γ₀ 0) (γ i 0), ht.2])
  refine ⟨h1.mono hsub, h2.mono hsub, h3, hmaps h1 rfl, hmaps h2 h3.symm, ?_, h4⟩
  have h6 := dist_triangle_left (γ i s) (η i s) (γ i 0)
  rw [h1.dist_zero hsI, h3, h2.dist_zero hsI] at h6
  nlinarith [mul_le_mul_of_nonneg_left h6 hκ0]

/-- **Semicontinuity of angles for curvature at most `κ`**: if the angle of the limits is less than
`x`, the angles of the shortest paths are eventually less than `x`. -/
theorem eventually_upperAngle_lt_of_curvatureLE (κ : ℝ) [CurvatureLE κ X] (hc : 0 < c)
    (hγ : ∀ᶠ i in l, IsShortestOn (γ i) (Icc 0 c)) (hη : ∀ᶠ i in l, IsShortestOn (η i) (Icc 0 c))
    (h0 : ∀ᶠ i in l, γ i 0 = η i 0) (hγl : ∀ t ∈ Icc 0 c, Tendsto (fun i => γ i t) l (𝓝 (γ₀ t)))
    (hηl : ∀ t ∈ Icc 0 c, Tendsto (fun i => η i t) l (𝓝 (η₀ t))) (hx : upperAngle γ₀ η₀ < x) :
    ∀ᶠ i in l, upperAngle (γ i) (η i) < x := by
  rcases l.eq_or_neBot with rfl | hl
  · exact eventually_bot
  have hγ₀ := isShortestOn_of_tendsto hγ hγl
  have hη₀ := isShortestOn_of_tendsto hη hηl
  have h₀ : γ₀ 0 = η₀ 0 := tendsto_nhds_unique (hγl 0 ⟨le_rfl, hc.le⟩)
    ((hηl 0 ⟨le_rfl, hc.le⟩).congr' (h0.mono fun _ h => h.symm))
  obtain ⟨U, hU, hUκ⟩ := CurvatureLE.exists_isCATOn (κ := κ) (γ₀ 0)
  obtain ⟨θ, hθ⟩ := CurvatureLE.exists_hasAngle (κ := κ) hc hc hγ₀ hη₀ h₀
  rw [hθ.upperAngle_eq] at hx
  obtain ⟨s, hs, h⟩ := exists_scale κ hU hc hγ₀ hη₀ h₀ hθ (Iio_mem_nhds hx) hγ hη h0 hγl hηl
  filter_upwards [h] with i ⟨h1, h2, h3, h4, h5, h6, h7⟩
  obtain ⟨θ', hθ', hle⟩ := hUκ.exists_hasAngle hs hs h1 h2 h3 h4 h5 h6
  rw [hθ'.upperAngle_eq]
  exact hle.trans_lt h7

/-- **Semicontinuity of angles for curvature at least `κ`**: if the angle of the limits is greater
than `x`, the angles of the shortest paths are eventually greater than `x`. -/
theorem eventually_lt_upperAngle_of_curvatureGE (κ : ℝ) [CurvatureGE κ X] (hc : 0 < c)
    (hγ : ∀ᶠ i in l, IsShortestOn (γ i) (Icc 0 c)) (hη : ∀ᶠ i in l, IsShortestOn (η i) (Icc 0 c))
    (h0 : ∀ᶠ i in l, γ i 0 = η i 0) (hγl : ∀ t ∈ Icc 0 c, Tendsto (fun i => γ i t) l (𝓝 (γ₀ t)))
    (hηl : ∀ t ∈ Icc 0 c, Tendsto (fun i => η i t) l (𝓝 (η₀ t))) (hx : x < upperAngle γ₀ η₀) :
    ∀ᶠ i in l, x < upperAngle (γ i) (η i) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact eventually_bot
  have hγ₀ := isShortestOn_of_tendsto hγ hγl
  have hη₀ := isShortestOn_of_tendsto hη hηl
  have h₀ : γ₀ 0 = η₀ 0 := tendsto_nhds_unique (hγl 0 ⟨le_rfl, hc.le⟩)
    ((hηl 0 ⟨le_rfl, hc.le⟩).congr' (h0.mono fun _ h => h.symm))
  obtain ⟨U, hU, hUκ⟩ := CurvatureGE.exists_isCBBOn (κ := κ) (γ₀ 0)
  obtain ⟨θ, hθ⟩ := CurvatureGE.exists_hasAngle (κ := κ) hc hc hγ₀ hη₀ h₀
  rw [hθ.upperAngle_eq] at hx
  obtain ⟨s, hs, h⟩ := exists_scale κ hU hc hγ₀ hη₀ h₀ hθ (Ioi_mem_nhds hx) hγ hη h0 hγl hηl
  filter_upwards [h] with i ⟨h1, h2, h3, h4, h5, h6, h7⟩
  exact h7.trans_le (hUκ.compAngle_le_upperAngle hs hs h1 h2 h3 h4 h5 h6)

private theorem isBoundedUnder_le_upperAngle :
    IsBoundedUnder (· ≤ ·) l fun i => upperAngle (γ i) (η i) :=
  isBoundedUnder_of ⟨π, fun _ => upperAngle_le_pi _ _⟩

private theorem isBoundedUnder_ge_upperAngle :
    IsBoundedUnder (· ≥ ·) l fun i => upperAngle (γ i) (η i) :=
  isBoundedUnder_of ⟨0, fun _ => upperAngle_nonneg _ _⟩

/-- **Semicontinuity of angles for curvature at most `κ`** (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Theorem 4.3.11). -/
theorem limsup_upperAngle_le_of_curvatureLE (κ : ℝ) [CurvatureLE κ X] [l.NeBot] (hc : 0 < c)
    (hγ : ∀ᶠ i in l, IsShortestOn (γ i) (Icc 0 c)) (hη : ∀ᶠ i in l, IsShortestOn (η i) (Icc 0 c))
    (h0 : ∀ᶠ i in l, γ i 0 = η i 0) (hγl : ∀ t ∈ Icc 0 c, Tendsto (fun i => γ i t) l (𝓝 (γ₀ t)))
    (hηl : ∀ t ∈ Icc 0 c, Tendsto (fun i => η i t) l (𝓝 (η₀ t))) :
    limsup (fun i => upperAngle (γ i) (η i)) l ≤ upperAngle γ₀ η₀ :=
  le_of_forall_gt_imp_ge_of_dense fun _ hx =>
    limsup_le_of_le isBoundedUnder_ge_upperAngle.isCoboundedUnder_le
      ((eventually_upperAngle_lt_of_curvatureLE κ hc hγ hη h0 hγl hηl hx).mono fun _ h => h.le)

/-- **Semicontinuity of angles for curvature at least `κ`** (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Theorem 4.3.11). -/
theorem le_liminf_upperAngle_of_curvatureGE (κ : ℝ) [CurvatureGE κ X] [l.NeBot] (hc : 0 < c)
    (hγ : ∀ᶠ i in l, IsShortestOn (γ i) (Icc 0 c)) (hη : ∀ᶠ i in l, IsShortestOn (η i) (Icc 0 c))
    (h0 : ∀ᶠ i in l, γ i 0 = η i 0) (hγl : ∀ t ∈ Icc 0 c, Tendsto (fun i => γ i t) l (𝓝 (γ₀ t)))
    (hηl : ∀ t ∈ Icc 0 c, Tendsto (fun i => η i t) l (𝓝 (η₀ t))) :
    upperAngle γ₀ η₀ ≤ liminf (fun i => upperAngle (γ i) (η i)) l :=
  le_of_forall_lt_imp_le_of_dense fun _ hx =>
    le_liminf_of_le isBoundedUnder_le_upperAngle.isCoboundedUnder_ge
      ((eventually_lt_upperAngle_of_curvatureGE κ hc hγ hη h0 hγl hηl hx).mono fun _ h => h.le)

/-! ### Geodesic segments with constant speed -/

section Segments

variable {c : ι → X} {c₀ : X}

/-- Geodesic segments of positive length, parametrized by arc length, on a common interval. -/
private theorem segments_aux (hγ : ∀ᶠ i in l, IsGeodesicSegment (γ i) (a i) (b i))
    (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀)) {r : ℝ}
    (hr : r < dist a₀ b₀) :
    ∀ᶠ i in l, IsShortestOn (fun t => γ i (t / dist (a i) (b i))) (Icc 0 r) := by
  filter_upwards [hγ, (tendsto_order.1 (ha.dist hb)).1 r hr] with i h1 h2
  exact h1.isShortestOn.mono (Icc_subset_Icc_right h2.le)

private theorem upperAngle_segments {p q u v : X} {σ τ : ℝ → X} (h : 0 < dist p q)
    (h' : 0 < dist u v) :
    (upperAngle (fun t => σ (t / dist p q)) fun t => τ (t / dist u v)) = upperAngle σ τ := by
  simp only [div_eq_inv_mul]
  exact upperAngle_comp_mul (inv_pos.2 h) (inv_pos.2 h')

/-- **Semicontinuity of angles for curvature at most `κ`, for geodesic segments** on `[0, 1]` with
constant speed (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem
4.3.11). -/
theorem limsup_upperAngle_segment_le_of_curvatureLE (κ : ℝ) [CurvatureLE κ X] [l.NeBot]
    (hγ : ∀ᶠ i in l, IsGeodesicSegment (γ i) (a i) (b i))
    (hη : ∀ᶠ i in l, IsGeodesicSegment (η i) (a i) (c i)) (ha : Tendsto a l (𝓝 a₀))
    (hb : Tendsto b l (𝓝 b₀)) (hc : Tendsto c l (𝓝 c₀)) (hab : a₀ ≠ b₀) (hac : a₀ ≠ c₀)
    (hγl : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun i => γ i t) l (𝓝 (γ₀ t)))
    (hηl : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun i => η i t) l (𝓝 (η₀ t))) :
    limsup (fun i => upperAngle (γ i) (η i)) l ≤ upperAngle γ₀ η₀ := by
  have h1 : 0 < dist a₀ b₀ := dist_pos.2 hab
  have h2 : 0 < dist a₀ c₀ := dist_pos.2 hac
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min h1 h2)
  rw [lt_min_iff] at hr'
  have := limsup_upperAngle_le_of_curvatureLE κ hr (segments_aux hγ ha hb hr'.1)
    (segments_aux hη ha hc hr'.2)
    (by filter_upwards [hγ, hη] with i h1 h2; simp [h1.source, h2.source])
    (fun t ht => tendsto_segment_div_dist hγ ha hb hab hγl ⟨ht.1, ht.2.trans_lt hr'.1⟩)
    (fun t ht => tendsto_segment_div_dist hη ha hc hac hηl ⟨ht.1, ht.2.trans_lt hr'.2⟩)
  rw [upperAngle_segments h1 h2] at this
  refine (le_of_eq (limsup_congr ?_)).trans this
  filter_upwards [(tendsto_order.1 (ha.dist hb)).1 0 h1, (tendsto_order.1 (ha.dist hc)).1 0 h2]
    with i h3 h4 using (upperAngle_segments h3 h4).symm

/-- **Semicontinuity of angles for curvature at least `κ`, for geodesic segments** on `[0, 1]` with
constant speed (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem
4.3.11). -/
theorem le_liminf_upperAngle_segment_of_curvatureGE (κ : ℝ) [CurvatureGE κ X] [l.NeBot]
    (hγ : ∀ᶠ i in l, IsGeodesicSegment (γ i) (a i) (b i))
    (hη : ∀ᶠ i in l, IsGeodesicSegment (η i) (a i) (c i)) (ha : Tendsto a l (𝓝 a₀))
    (hb : Tendsto b l (𝓝 b₀)) (hc : Tendsto c l (𝓝 c₀)) (hab : a₀ ≠ b₀) (hac : a₀ ≠ c₀)
    (hγl : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun i => γ i t) l (𝓝 (γ₀ t)))
    (hηl : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun i => η i t) l (𝓝 (η₀ t))) :
    upperAngle γ₀ η₀ ≤ liminf (fun i => upperAngle (γ i) (η i)) l := by
  have h1 : 0 < dist a₀ b₀ := dist_pos.2 hab
  have h2 : 0 < dist a₀ c₀ := dist_pos.2 hac
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min h1 h2)
  rw [lt_min_iff] at hr'
  have := le_liminf_upperAngle_of_curvatureGE κ hr (segments_aux hγ ha hb hr'.1)
    (segments_aux hη ha hc hr'.2)
    (by filter_upwards [hγ, hη] with i h1 h2; simp [h1.source, h2.source])
    (fun t ht => tendsto_segment_div_dist hγ ha hb hab hγl ⟨ht.1, ht.2.trans_lt hr'.1⟩)
    (fun t ht => tendsto_segment_div_dist hη ha hc hac hηl ⟨ht.1, ht.2.trans_lt hr'.2⟩)
  rw [upperAngle_segments h1 h2] at this
  refine this.trans (le_of_eq (liminf_congr ?_))
  filter_upwards [(tendsto_order.1 (ha.dist hb)).1 0 h1, (tendsto_order.1 (ha.dist hc)).1 0 h2]
    with i h3 h4 using upperAngle_segments h3 h4

end Segments

end TopComb.MetricAngles
