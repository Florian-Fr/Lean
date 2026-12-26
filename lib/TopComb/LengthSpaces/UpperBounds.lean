module

public import TopComb.LengthSpaces.CurvatureBounds
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.LinearCombination

/-!
# First properties of spaces with curvature at most `κ`

* `IsCATOn.dist_eq_zero_of_between`, `IsCATSpace.eqOn_of_isGeodesicSegment`: geodesic segments of
  length less than `π / √κ` are determined by their end points.
* `IsCATOn.dist_le_of_between`, `IsCATSpace.isGeodConvex_ball`: balls of radius at most
  `π / (2 √κ)` contain the shortest paths between their points.
* `IsCATSpace.isShortestOn_of_isLocalGeodesicOn`: in the large, a geodesic of length less than
  `π / √κ` is a shortest path.
* `curvatureLE_iff_forall_segments`, `curvatureGE_iff_forall_segments`: in a geodesic space the
  local curvature bounds can be tested on triangles whose sides lie in the neighbourhood. This is
  the form of the definition in D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*
  (2001), Definition 4.6.2.
-/

@[expose] public section

open Real Set TauCeti

namespace TopComb.LengthSpaces

variable {κ : ℝ}

/-! ### Two facts about triangles in the model plane -/

theorem cs_nonneg {t : ℝ} (ht : 0 ≤ t) (h : √κ * t ≤ π / 2) : 0 ≤ curvatureCosine κ t := by
  rcases h.lt_or_eq with h | h
  · exact (cs_pos ht h).le
  · have hκ : 0 < κ := by
      by_contra h0
      rw [sqrt_eq_zero_of_nonpos (not_lt.1 h0), zero_mul] at h
      linarith [pi_pos]
    rw [curvatureCosine_of_pos hκ, h, cos_pi_div_two]

namespace IsModelTriangle

variable {a b p q r : ℝ}

/-- **Balls of radius at most `π / (2 √κ)` in the model plane are convex.** -/
theorem cevianDist_le_of_le (h : IsModelTriangle κ a (p + q) b) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha : a ≤ r)
    (hb : b ≤ r) (hr : √κ * r ≤ π / 2) : cevianDist κ a b p q ≤ r := by
  have hr0 : 0 ≤ r := h.nonneg₁.trans ha
  have hr1 : √κ * r ≤ π := by linarith [pi_pos]
  rcases (add_nonneg hp hq).eq_or_lt with h0 | h0
  · obtain rfl : p = 0 := by linarith
    rwa [h.cevianDist_zero_left_part]
  rw [cevianDist_le_iff_stewart h hp hq h0 hr0 hr1]
  have h1 := hav_le_hav h.nonneg₁ ha hr1
  have h2 := hav_le_hav h.nonneg₃ hb hr1
  have h3 := sn_nonneg hp (h.lt_left hq).le
  have h4 := sn_nonneg hq (h.lt_right hp).le
  have h5 := mul_two_mul_sn_half κ p q
  have h6 := mul_hav κ r
  have h7 := cs_nonneg hr0 hr
  have h8 {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ p + q) : 0 ≤ curvatureSine κ (t / 2) := by
    refine sn_nonneg (by linarith) ?_
    have := mul_le_mul_of_nonneg_left (show t / 2 ≤ p + q by linarith) (sqrt_nonneg κ)
    exact this.trans h.lt₂.le
  have h9 := mul_nonneg (mul_nonneg (h8 h0.le le_rfl) (h8 hp (by linarith))) (h8 hq (by linarith))
  have h10 := mul_le_mul_of_nonneg_left h1 h4
  have h11 := mul_le_mul_of_nonneg_left h2 h3
  have h12 := mul_nonneg h7 h9
  have h13 : (curvatureSine κ p + curvatureSine κ q - curvatureSine κ (p + q)) * hav κ r =
      2 * (1 - curvatureCosine κ r) * (curvatureSine κ ((p + q) / 2) * curvatureSine κ (p / 2) *
        curvatureSine κ (q / 2)) := by
    linear_combination -2 * hav κ r * h5 + 4 * (curvatureSine κ ((p + q) / 2) *
      curvatureSine κ (p / 2) * curvatureSine κ (q / 2)) * h6
  linarith

/-- In a degenerate triangle distances add up. -/
theorem cevianDist_of_eq_add (h : IsModelTriangle κ a (p + q) (a + (p + q))) (hp : 0 ≤ p)
    (hq : 0 ≤ q) :
    cevianDist κ a (a + (p + q)) p q = a + p := by
  refine le_antisymm (h.cevianDist_le_add hp hq) ?_
  rw [h.cevianDist_swap hp hq]
  have h' : IsModelTriangle κ (a + (p + q)) (q + p) a := by rw [add_comm q]; exact h.rotate.swap
  refine le_trans ?_ (h'.abs_sub_le_cevianDist hq hp)
  rw [show a + (p + q) - q = a + p by ring]
  exact le_abs_self _

end IsModelTriangle

/-! ### Uniqueness of shortest paths and convexity of balls -/

section Pseudo

variable {X : Type*} [PseudoMetricSpace X] {U : Set X} {x y z m m' : X}

/-- Two points between `x` and `y` with the same distance from `x` have distance zero. -/
theorem IsCATOn.dist_eq_zero_of_between (h : IsCATOn κ U) (hx : x ∈ U) (hy : y ∈ U) (hm' : m' ∈ U)
    (hd : √κ * dist x y < π) (h1 : dist x m + dist m y = dist x y)
    (h2 : dist x m' + dist m' y = dist x y) (h3 : dist x m = dist x m') : dist m' m = 0 := by
  have hp : √κ * (dist x y + dist y m' + dist m' x) < 2 * π := by
    rw [dist_comm y m', dist_comm m' x, show dist x y + dist m' y + dist x m' = 2 *
      dist x y by linarith]
    linarith
  have h4 := h.dist_le hx hy hm' h1 hp
  have h5 := isModelTriangle_dist_add h1 hp
  have h6 : dist m' x = dist x m := by rw [h3, dist_comm]
  have h7 : dist m' y = dist m y := by linarith
  rw [h6, h7] at h4 h5
  rw [h5.cevianDist_self] at h4
  exact le_antisymm h4 dist_nonneg

/-- **Convexity of balls**: a point between `x` and `y` is at most as far from `z` as the farther
one of `x` and `y` if these distances are at most `π / (2 √κ)`. -/
theorem IsCATOn.dist_le_of_between (h : IsCATOn κ U) (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) {r : ℝ}
    (hm : dist x m + dist m y = dist x y) (h1 : dist z x ≤ r) (h2 : dist z y ≤ r)
    (hr : √κ * r ≤ π / 2)
    (hp : √κ * (dist x y + dist y z + dist z x) < 2 * π) : dist z m ≤ r :=
  (h.dist_le hx hy hz hm hp).trans
    ((isModelTriangle_dist_add hm hp).cevianDist_le_of_le dist_nonneg dist_nonneg h1 h2 hr)

/-- **Balls of radius at most `π / (2 √κ)` in a CAT(κ) space are convex.** -/
theorem IsCATSpace.isGeodConvex_ball [IsCATSpace κ X] (z : X) {r : ℝ} (hr : √κ * r ≤ π / 2) :
    IsGeodConvex (Metric.ball z r) := by
  intro x hx y hy m hm
  rw [Metric.mem_ball'] at hx hy ⊢
  refine ((IsCATSpace.isCATOn (κ := κ) univ).dist_le_of_between (mem_univ x) (mem_univ y)
    (mem_univ z) hm
    (le_max_left _ (dist z y)) (le_max_right _ _) ?_ ?_).trans_lt (max_lt hx hy)
  · exact (mul_le_mul_of_nonneg_left (max_lt hx hy).le (sqrt_nonneg κ)).trans hr
  · have h1 := dist_triangle_left x y z
    have h2 := dist_comm y z
    rcases (sqrt_nonneg κ).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]; positivity
    · nlinarith

end Pseudo

section Metric

variable {X : Type*} [MetricSpace X] {x y : X}

/-- **Uniqueness of shortest paths** of length less than `π / √κ` in a CAT(κ) space. -/
theorem IsCATSpace.eqOn_of_isGeodesicSegment [IsCATSpace κ X] {γ σ : ℝ → X}
    (hγ : IsGeodesicSegment γ x y)
    (hσ : IsGeodesicSegment σ x y) (hd : √κ * dist x y < π) : EqOn γ σ (Icc 0 1) := by
  intro t ht
  refine (dist_eq_zero.1 ((IsCATSpace.isCATOn (κ := κ) univ).dist_eq_zero_of_between (mem_univ x)
    (mem_univ y) (mem_univ _) hd (hγ.dist_add_dist ht) (hσ.dist_add_dist ht) ?_)).symm
  rw [hγ.dist_source_apply ht, hσ.dist_source_apply ht]

/-- A shortest path of length `s` that is prolonged by `e ≤ s` such that the last piece of length
`2 * e` is a shortest path has end points at distance `s + e`. -/
private theorem extend_shortest [IsCATSpace κ X] {γ : ℝ → X} {s e : ℝ} (he : 0 < e) (hes : e ≤ s)
    (hd : √κ * (s + e) < π) (h1 : IsShortestOn γ (Icc 0 s))
    (h2 : IsShortestOn γ (Icc (s - e) (s + e))) :
    dist (γ 0) (γ (s + e)) = s + e := by
  have d1 : dist (γ 0) (γ s) = s := by
    rw [h1 0 ⟨le_rfl, by linarith⟩ s ⟨by linarith, le_rfl⟩, zero_sub, abs_neg,
      abs_of_pos (by linarith)]
  have d2 : dist (γ 0) (γ (s - e)) = s - e := by
    rw [h1 0 ⟨le_rfl, by linarith⟩ _ ⟨by linarith, by linarith⟩, zero_sub, abs_neg,
      abs_of_nonneg (by linarith)]
  have d3 : dist (γ (s - e)) (γ s) = e := by
    rw [h2 _ ⟨le_rfl, by linarith⟩ s ⟨by linarith, by linarith⟩, sub_sub_cancel_left, abs_neg,
      abs_of_pos he]
  have d4 : dist (γ s) (γ (s + e)) = e := by
    rw [h2 _ ⟨by linarith, by linarith⟩ _ ⟨by linarith, le_rfl⟩, sub_add_cancel_left, abs_neg,
      abs_of_pos he]
  have d5 : dist (γ (s - e)) (γ (s + e)) = e + e := by
    rw [h2 _ ⟨le_rfl, by linarith⟩ _ ⟨by linarith, le_rfl⟩, abs_sub_comm, abs_of_pos (by linarith)]
    ring
  have hle : dist (γ 0) (γ (s + e)) ≤ s + e := by
    linarith [dist_triangle (γ 0) (γ s) (γ (s + e))]
  have hb : √κ * dist (γ 0) (γ (s + e)) < π :=
    (mul_le_mul_of_nonneg_left hle (sqrt_nonneg κ)).trans_lt hd
  have hp : √κ * (dist (γ (s - e)) (γ (s + e)) + dist (γ (s + e)) (γ 0) + dist (γ 0) (γ (s - e))) <
      2 * π := by
    rw [d5, d2, dist_comm (γ (s + e))]
    nlinarith [sqrt_nonneg κ]
  have hm : dist (γ (s - e)) (γ s) + dist (γ s) (γ (s + e)) = dist (γ (s - e)) (γ (s + e)) := by
    rw [d3, d4, d5]
  have h3 := (IsCATSpace.isCATOn (κ := κ) univ).dist_le (mem_univ _) (mem_univ _) (mem_univ (γ 0))
    hm hp
  have h4 := isModelTriangle_dist_add hm hp
  rw [d1, d2, d3, d4] at h3
  rw [d2, d3, d4] at h4
  have hdeg : IsModelTriangle κ (s - e) (e + e) (s - e + (e + e)) :=
    ⟨by linarith, by linarith, le_rfl, by linarith⟩
  have h5 := hdeg.stewart he.le he.le
  rw [hdeg.cevianDist_of_eq_add he.le he.le, sub_add_cancel, show s - e + (e + e) = s + e by ring]
    at h5
  rw [le_cevianDist_iff_stewart h4 he.le he.le (by linarith) (by linarith)
    ((mul_le_mul_of_nonneg_left (by linarith) (sqrt_nonneg κ)).trans hd.le), h5] at h3
  refine le_antisymm hle ((hav_le_hav_iff (by linarith) dist_nonneg hd.le hb.le).1 ?_)
  refine le_of_mul_le_mul_left (?_ : curvatureSine κ e * _ ≤ curvatureSine κ e * _)
    (sn_pos he ((mul_le_mul_of_nonneg_left (by linarith) (sqrt_nonneg κ)).trans_lt hd))
  linarith

/-- **Geodesics of length less than `π / √κ` in a CAT(κ) space are shortest paths.** -/
theorem IsCATSpace.isShortestOn_of_isLocalGeodesicOn [IsCATSpace κ X] {γ : ℝ → X} {d : ℝ}
    (hd : 0 ≤ d)
    (hd' : √κ * d < π) (hγ : IsLocalGeodesicOn γ (Icc 0 d)) : IsShortestOn γ (Icc 0 d) := by
  have hle {u v : ℝ} (hu : u ∈ Icc 0 d) (hv : v ∈ Icc 0 d) := hγ.dist_le ordConnected_Icc hu hv
  -- a curve that does not increase distances is shortest if its end points have the right distance
  have hiff {t : ℝ} (ht : t ∈ Icc 0 d) (h : t ≤ dist (γ 0) (γ t)) : IsShortestOn γ (Icc 0 t) := by
    intro u hu v hv
    wlog huv : u ≤ v generalizing u v
    · rw [dist_comm, abs_sub_comm]
      exact this v hv u hu (le_of_not_ge huv)
    refine le_antisymm (hle ⟨hu.1, hu.2.trans ht.2⟩ ⟨hv.1, hv.2.trans ht.2⟩) ?_
    have h1 := hle ⟨le_rfl, hd⟩ ⟨hu.1, hu.2.trans ht.2⟩
    have h2 := hle ⟨hv.1, hv.2.trans ht.2⟩ ht
    rw [zero_sub, abs_neg, abs_of_nonneg hu.1] at h1
    rw [abs_sub_comm, abs_of_nonneg (by linarith [hv.2])] at h2
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith [dist_triangle4 (γ 0) (γ u) (γ v) (γ t)]
  have key : Icc 0 d ⊆ {t | t ≤ dist (γ 0) (γ t)} := by
    have hclosed : IsClosed ({t | t ≤ dist (γ 0) (γ t)} ∩ Icc 0 d) := by
      rw [inter_comm]
      have : ContinuousOn (fun w => w - dist (γ 0) (γ w)) (Icc 0 d) :=
        continuousOn_id.sub ((continuous_const.dist continuous_id).comp_continuousOn
        hγ.continuousOn)
      have h' := this.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := (0 : ℝ)))
      convert h' using 1
      ext w
      simp
    refine hclosed.Icc_subset_of_forall_exists_gt (by simp) fun s hs z hz => ?_
    have hs' : s ∈ Icc 0 d := ⟨hs.2.1, hs.2.2.le⟩
    obtain ⟨ε, hε, h'⟩ := hγ s hs'
    rcases hs.2.1.eq_or_lt with h0 | h0
    · subst h0
      obtain ⟨w, hw⟩ := exists_between (lt_min (lt_min hz hs.2.2) hε)
      have hw₂ := hw.2
      simp only [lt_min_iff] at hw₂
      refine ⟨w, ?_, hw.1, hw₂.1.1.le⟩
      have h1 := h' 0 ⟨hs', Metric.mem_ball_self hε⟩ w ⟨⟨hw.1.le, hw₂.1.2.le⟩, by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hw.1]; exact hw₂.2⟩
      rw [zero_sub, abs_neg, abs_of_pos hw.1] at h1
      exact h1.ge
    · obtain ⟨e, he⟩ := exists_between (lt_min (lt_min (sub_pos.2 hz) (sub_pos.2 hs.2.2))
        (lt_min hε h0))
      have he₂ := he.2
      simp only [lt_min_iff] at he₂
      obtain ⟨⟨e1, e2⟩, e3, e4⟩ := he₂
      refine ⟨s + e, ?_, by simpa using he.1, by linarith⟩
      refine (extend_shortest (κ := κ) he.1 e4.le ?_ (hiff hs' hs.1) (h'.mono fun u hu => ?_)).ge
      · exact (mul_le_mul_of_nonneg_left (by linarith) (sqrt_nonneg κ)).trans_lt hd'
      · refine ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  exact hiff (right_mem_Icc.2 hd) (key (right_mem_Icc.2 hd))

/-! ### Triangles contained in a neighbourhood -/

/-- Near every point, geodesic segments between points of a smaller ball stay in a given
neighbourhood. -/
theorem exists_nhds_mapsTo {p : X} {U : Set X} (hU : U ∈ nhds p) : ∃ V ∈ nhds p,
    ∀ x ∈ V, ∀ y ∈ V, ∀ γ : ℝ → X, IsGeodesicSegment γ x y → MapsTo γ (Icc 0 1) U := by
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨Metric.ball p (r / 3), Metric.ball_mem_nhds _ (by positivity), fun x hx y hy γ hγ t ht =>
    ?_⟩
  refine hrU ?_
  rw [Metric.mem_ball] at hx hy ⊢
  have h1 := hγ.dist_add_dist ht
  linarith [dist_triangle_left (γ t) p x, dist_triangle_right x y p,
    dist_nonneg (x := γ t) (y := y)]

/-- **The local upper curvature bound for triangles contained in a neighbourhood** (D. Burago, Y.
Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Definition 4.6.2). -/
theorem curvatureLE_iff_forall_segments [IsGeodesicSpace X] : CurvatureLE κ X ↔
    ∀ p : X, ∃ U ∈ nhds p, ∀ (x y z : X) (γ₁ γ₂ γ₃ : ℝ → X), IsGeodesicSegment γ₁ x y →
      IsGeodesicSegment γ₂ y z → IsGeodesicSegment γ₃ z x → MapsTo γ₁ (Icc 0 1) U →
      MapsTo γ₂ (Icc 0 1) U → MapsTo γ₃ (Icc 0 1) U →
      √κ * (dist x y + dist y z + dist z x) < 2 * π → ∀ t ∈ Icc (0 : ℝ) 1,
      dist z (γ₁ t) ≤ cevianDist κ (dist z x) (dist z y) (t * dist x y) ((1 - t) * dist x y) := by
  refine ⟨fun h p => ?_, fun h => ⟨fun p => ?_⟩⟩
  · obtain ⟨U, hU, hc⟩ := h.exists_isCATOn p
    refine ⟨U, hU, fun x y z γ₁ γ₂ γ₃ h₁ h₂ _ m₁ m₂ _ hp t ht => ?_⟩
    exact hc.dist_apply_le (h₁.source ▸ m₁ (left_mem_Icc.2 zero_le_one))
      (h₂.source ▸ m₂ (left_mem_Icc.2 zero_le_one)) (h₂.target ▸ m₂ (right_mem_Icc.2 zero_le_one))
      hp h₁ ht
  · obtain ⟨U, hU, hc⟩ := h p
    obtain ⟨V, hV, hVU⟩ := exists_nhds_mapsTo hU
    refine ⟨V, hV, fun {x y} _ _ _ => IsGeodesicSpace.exists_isGeodesicSegment x y,
      fun {x y z m} hx hy hz hm hp => ?_⟩
    obtain ⟨γ₁, h₁, t, ht, rfl⟩ := exists_isGeodesicSegment_apply_eq hm
    obtain ⟨γ₂, h₂⟩ := IsGeodesicSpace.exists_isGeodesicSegment y z
    obtain ⟨γ₃, h₃⟩ := IsGeodesicSpace.exists_isGeodesicSegment z x
    rw [h₁.dist_source_apply ht, h₁.dist_apply_target ht]
    exact hc x y z γ₁ γ₂ γ₃ h₁ h₂ h₃ (hVU x hx y hy _ h₁) (hVU y hy z hz _ h₂) (hVU z hz x hx _ h₃)
      hp t ht

/-- **The local lower curvature bound for triangles contained in a neighbourhood** (D. Burago, Y.
Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Definition 4.6.2). -/
theorem curvatureGE_iff_forall_segments [IsGeodesicSpace X] : CurvatureGE κ X ↔
    ∀ p : X, ∃ U ∈ nhds p, ∀ (x y z : X) (γ₁ γ₂ γ₃ : ℝ → X), IsGeodesicSegment γ₁ x y →
      IsGeodesicSegment γ₂ y z → IsGeodesicSegment γ₃ z x → MapsTo γ₁ (Icc 0 1) U →
      MapsTo γ₂ (Icc 0 1) U → MapsTo γ₃ (Icc 0 1) U →
      √κ * (dist x y + dist y z + dist z x) < 2 * π → ∀ t ∈ Icc (0 : ℝ) 1,
      cevianDist κ (dist z x) (dist z y) (t * dist x y) ((1 - t) * dist x y) ≤ dist z (γ₁ t) := by
  refine ⟨fun h p => ?_, fun h => ⟨fun p => ?_⟩⟩
  · obtain ⟨U, hU, hc⟩ := h.exists_isCBBOn p
    refine ⟨U, hU, fun x y z γ₁ γ₂ γ₃ h₁ h₂ _ m₁ m₂ _ hp t ht => ?_⟩
    exact hc.le_dist_apply (h₁.source ▸ m₁ (left_mem_Icc.2 zero_le_one))
      (h₂.source ▸ m₂ (left_mem_Icc.2 zero_le_one)) (h₂.target ▸ m₂ (right_mem_Icc.2 zero_le_one))
      hp h₁ ht
  · obtain ⟨U, hU, hc⟩ := h p
    obtain ⟨V, hV, hVU⟩ := exists_nhds_mapsTo hU
    refine ⟨V, hV, fun {x y} _ _ _ => IsGeodesicSpace.exists_isGeodesicSegment x y,
      fun {x y z m} hx hy hz hm hp => ?_⟩
    obtain ⟨γ₁, h₁, t, ht, rfl⟩ := exists_isGeodesicSegment_apply_eq hm
    obtain ⟨γ₂, h₂⟩ := IsGeodesicSpace.exists_isGeodesicSegment y z
    obtain ⟨γ₃, h₃⟩ := IsGeodesicSpace.exists_isGeodesicSegment z x
    rw [h₁.dist_source_apply ht, h₁.dist_apply_target ht]
    exact hc x y z γ₁ γ₂ γ₃ h₁ h₂ h₃ (hVU x hx y hy _ h₁) (hVU y hy z hz _ h₂) (hVU z hz x hx _ h₃)
      hp t ht

end Metric

end TopComb.LengthSpaces
