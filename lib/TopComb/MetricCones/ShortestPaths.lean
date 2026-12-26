module

public import TopComb.MetricCones.Lengths
public import TopComb.MetricCones.Spheres
public import TopComb.LengthSpaces.Angles
import TopComb.LengthSpaces.UpperBounds
import TopComb.LengthStructures.LocalProperties
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Shortest paths in cones

Let `X` be a space whose distances may be infinite and `κ` a curvature.

* `KCone.isShortestOn_ray`, `KCone.eq_ray`: the ray over a point is the only shortest path from the
  apex to a point of the cone.
* `KCone.dist_eq_radius_add_radius_iff`, `KCone.exists_apply_eq_apex_iff`: two rays together form a
  shortest path if and only if their base points have distance at least `π`.
* `KCone.hasAngle_ray`: the angle of two rays at the apex is `min (d(x, y)) π`.
* `KCone.isometry_overPath`: **the cone over a shortest path of length `L ≤ π` is an isometric
  image of the cone over `[0, L]`**, which is a geodesic space and a convex sector of the plane of
  curvature `κ` (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Lemma 3.6.15
  and Exercise 3.6.22 (2)).
* `KCone.exists_projection`, `KCone.exists_eqOn_overPath`: **shortest paths in the cone outside the
  poles project to shortest paths of length less than `π` in the base**, and over each such path
  there is exactly one shortest path between two given points.
-/

@[expose] public section

open Real Set Filter TauCeti TopComb.LengthSpaces TopComb.LengthStructures TopComb.Discontinuity
open scoped ENNReal Topology

noncomputable section

namespace TopComb.MetricCones

/-! ### Intervals as arcs of the circle -/

/-- The point `e^{it}` of the unit circle. -/
def circlePoint (t : ℝ) : AngSphere ℂ :=
  .ofSphere ⟨Complex.exp (t * Complex.I), by simp [Complex.norm_exp_ofReal_mul_I]⟩

theorem coe_circlePoint (t : ℝ) : (circlePoint t : ℂ) = Complex.exp (t * Complex.I) :=
  AngSphere.coe_ofSphere _

theorem dist_circlePoint {s t : ℝ} (h : |s - t| ≤ π) :
    dist (circlePoint s) (circlePoint t) = |s - t| := by
  rw [AngSphere.dist_eq_arccos, coe_circlePoint, coe_circlePoint, Complex.inner,
    ← Complex.exp_conj, ← Complex.exp_add]
  have : t * Complex.I + (starRingEnd ℂ) (s * Complex.I) = ((t - s : ℝ) : ℂ) * Complex.I := by
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_sub]
    ring
  rw [this, Complex.exp_ofReal_mul_I_re, ← cos_abs, abs_sub_comm, arccos_cos (abs_nonneg _) h]

/-- An interval of length at most `π` is an arc of the unit circle. -/
theorem isometry_circlePoint {a b : ℝ} (h : b - a ≤ π) :
    Isometry (fun t : Icc a b => circlePoint t) :=
  Isometry.of_dist_eq fun s t => by
    rw [dist_circlePoint, Subtype.dist_eq, Real.dist_eq]
    exact (abs_sub_le_iff.2 ⟨by linarith [s.2.2, t.2.1], by linarith [s.2.1, t.2.2]⟩).trans h

namespace KCone

variable {κ r s : ℝ}

section Rays

variable {X : Type*} [PseudoEMetricSpace X] {x y : X}

/-! ### Rays -/

/-- The ray over `x`, parametrized by the distance from the apex, is a shortest path. -/
theorem isShortestOn_ray {a : ℝ} (ha : √κ * a ≤ π) (x : X) :
    IsShortestOn (fun t => mk κ t x) (Icc 0 a) := fun u hu v hv => by
  have h {t : ℝ} (ht : t ∈ Icc 0 a) : √κ * t ≤ π :=
    (mul_le_mul_of_nonneg_left ht.2 (sqrt_nonneg κ)).trans ha
  rw [dist_mk_mk hu.1 (h hu) hv.1 (h hv), angDist_self,
    sideDist_of_mul_eq_zero hu.1 (h hu) hv.1 (h hv) (by simp)]

/-- **The shortest path from the apex to a point of the cone is unique**: it is the segment of the
ray over this point. -/
theorem eq_ray (hr : 0 ≤ r) (hr' : √κ * r < π) {Γ : ℝ → KCone κ X}
    (hΓ : IsGeodesicSegment Γ apex (mk κ r x)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Γ t = mk κ (t * r) x := by
  have : Nonempty X := ⟨x⟩
  have h1 : radius (Γ t) = t * r := by
    have := hΓ.dist_eq 0 (left_mem_Icc.2 zero_le_one) t ht
    rwa [hΓ.source, dist_apex_left, dist_apex_left, radius_mk hr hr'.le, zero_sub, abs_neg,
      abs_of_nonneg ht.1] at this
  obtain ⟨z, hz⟩ := (Γ t).exists_eq_mk
  rw [h1] at hz
  have h2 : 0 ≤ t * r := mul_nonneg ht.1 hr
  have h3 : t * r ≤ r := mul_le_of_le_one_left hr ht.2
  have h4 : √κ * (t * r) < π := (mul_le_mul_of_nonneg_left h3 (sqrt_nonneg κ)).trans_lt hr'
  have h5 : dist (Γ t) (mk κ r x) = |t * r - r| := by
    have := hΓ.dist_eq t ht 1 (right_mem_Icc.2 zero_le_one)
    rw [hΓ.target, dist_apex_left, radius_mk hr hr'.le] at this
    rw [this, show t * r - r = (t - 1) * r by ring, abs_mul, abs_of_nonneg hr]
  rw [hz, dist_mk_mk h2 h4.le hr hr'.le, sideDist_eq_abs_sub_iff h2 h4.le hr hr'.le] at h5
  rw [hz, mk_eq_mk_iff h2 h4.le h2 h4.le]
  refine ⟨rfl, ?_⟩
  rcases h2.eq_or_lt with h6 | h6
  · exact .inl h6.symm
  have h7 : 0 < r := h6.trans_le h3
  rcases mul_eq_zero.1 h5 with h8 | h8
  · rcases mul_eq_zero.1 h8 with h8 | h8
    · exact ((sn_pos_iff h2 h4.le).2 ⟨h6, h4⟩).ne' h8 |>.elim
    · exact ((sn_pos_iff hr hr'.le).2 ⟨h7, hr'⟩).ne' h8 |>.elim
  · refine .inr (.inr (angDist_eq_zero_iff.1 ?_))
    by_contra h9
    have h10 := (angDist_nonneg z x).lt_of_ne' h9
    exact (sin_pos_of_pos_of_lt_pi (half_pos h10)
      (by linarith [angDist_le_pi z x, pi_pos])).ne' (pow_eq_zero_iff two_ne_zero |>.1 h8)

/-- The path through the apex is a shortest path if and only if the base points have distance at
least `π`. -/
theorem dist_eq_radius_add_radius_iff (hr : 0 < r) (hs : 0 < s) (h : √κ * (r + s) ≤ π) :
    dist (mk κ r x) (mk κ s y) = r + s ↔ ENNReal.ofReal π ≤ edist x y := by
  have hr' : √κ * r < π := by
    rcases (sqrt_nonneg κ).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]; exact pi_pos
    · nlinarith
  have hs' : √κ * s < π := by
    rcases (sqrt_nonneg κ).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]; exact pi_pos
    · nlinarith
  rw [dist_mk_mk hr.le hr'.le hs.le hs'.le, ← sideDist_pi hr.le hr'.le hs.le hs'.le h,
    sideDist_inj hr hr' hs hs' (angDist_mem x y) ⟨pi_pos.le, le_rfl⟩]
  refine ⟨fun h => ?_, angDist_of_ge⟩
  by_contra! h1
  exact ((angDist_lt_iff le_rfl).2 h1).ne h

/-- Some shortest path between two points passes through the apex if and only if the base points
have distance at least `π`. -/
theorem exists_apply_eq_apex_iff (hr : 0 < r) (hs : 0 < s) (h : √κ * (r + s) ≤ π) :
    (∃ Γ : ℝ → KCone κ X, IsGeodesicSegment Γ (mk κ r x) (mk κ s y) ∧
      ∃ t ∈ Icc (0 : ℝ) 1, Γ t = apex) ↔ ENNReal.ofReal π ≤ edist x y := by
  have h0 := sqrt_nonneg κ
  have hr' : √κ * r ≤ π := by nlinarith
  have hs' : √κ * s ≤ π := by nlinarith
  rw [← dist_eq_radius_add_radius_iff hr hs h]
  constructor
  · rintro ⟨Γ, hΓ, t, ht, h1⟩
    have h2 := hΓ.dist_add_dist ht
    rw [h1, dist_apex_right, dist_apex_left, radius_mk hr.le hr', radius_mk hs.le hs'] at h2
    exact h2.symm
  · intro h1
    have hx := isGeodesicSegment_ray hr.le hr' le_rfl (by simp [pi_pos.le]) x
    have hy := isGeodesicSegment_ray le_rfl (by simp [pi_pos.le]) hs.le hs' y
    rw [mk_zero] at hx hy
    exact exists_isGeodesicSegment_through hx hy
      (by rw [dist_apex_right, dist_apex_left, radius_mk hr.le hr', radius_mk hs.le hs', h1])

/-- **The angle at the apex** between the rays over `x` and `y` is `min (d(x, y)) π`. -/
theorem hasAngle_ray (κ : ℝ) (x y : X) :
    HasAngle (fun t => mk κ t x) (fun t => mk κ t y) (angDist x y) := by
  obtain ⟨ρ, hρ, hρ'⟩ := exists_radius κ
  have hρ'' : √κ * ρ ≤ π := by linarith [pi_pos]
  refine (tendsto_compAngleAt_iff κ hρ hρ (isShortestOn_ray hρ'' x) (isShortestOn_ray hρ'' y)
    (by rw [mk_zero, mk_zero])).1 (tendsto_const_nhds.congr' ?_)
  filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT hρ) (Ioo_mem_nhdsGT hρ)] with q hq
  have h {t : ℝ} (ht : t ∈ Ioo 0 ρ) : √κ * t < π :=
    (mul_le_mul_of_nonneg_left ht.2.le (sqrt_nonneg κ)).trans_lt (by linarith [pi_pos])
  rw [compAngleAt, mk_zero, mk_zero, dist_apex_left, dist_apex_left,
    radius_mk hq.1.1.le (h hq.1).le, radius_mk hq.2.1.le (h hq.2).le,
    compAngle_mk_mk hq.1.1 (h hq.1) hq.2.1 (h hq.2)]

end Rays

/-! ### The cone over an interval -/

section Interval

variable {a b : ℝ}

/-- The cone over an interval is a geodesic space. -/
theorem isGeodesicSpace_interval (κ : ℝ) (hab : a ≤ b) : IsGeodesicSpace (KCone κ (Icc a b)) := by
  have : Nonempty (Icc a b) := ⟨⟨a, le_rfl, hab⟩⟩
  have : IsGeodesicSpace (Icc a b) := isGeodesicSpace_of_convex (convex_Icc a b)
  infer_instance

/-- The cone over an interval of length at most `π` is a part of the plane of curvature `κ`: the
cone over the unit circle. -/
theorem isometry_map_circlePoint (κ : ℝ) (h : b - a ≤ π) :
    Isometry (map (κ := κ) (fun t : Icc a b => circlePoint t)
      (fun s t => ((isometry_circlePoint h).angDist_eq s t).le)) :=
  isometry_map (isometry_circlePoint h).angDist_eq

/-- **Convex sectors have constant curvature `κ`**. -/
theorem isCATSpace_and_isCBBSpace_interval (κ : ℝ) (hab : a ≤ b) (h : b - a ≤ π) :
    IsCATSpace κ (KCone κ (Icc a b)) ∧ IsCBBSpace κ (KCone κ (Icc a b)) := by
  have := isGeodesicSpace_interval κ hab
  exact ⟨.of_isometry (isometry_map_circlePoint κ h) fun x y _ =>
      IsGeodesicSpace.exists_isGeodesicSegment x y,
    .of_isometry (isometry_map_circlePoint κ h) fun x y _ =>
      IsGeodesicSpace.exists_isGeodesicSegment x y⟩

end Interval

/-! ### The cone over a shortest path -/

section OverPath

variable {X : Type*} [EMetricSpace X] {x y : X} {L : ℝ} {σ : Icc 0 L → X}

/-- The map from the cone over `[0, L]` to the cone over `X` induced by a shortest path `σ`. -/
def overPath (κ : ℝ) (hσ : Isometry σ) : KCone κ (Icc 0 L) → KCone κ X :=
  map σ fun s t => (hσ.angDist_eq s t).le

theorem overPath_mk (hσ : Isometry σ) (r : ℝ) (t : Icc 0 L) :
    overPath κ hσ (mk κ r t) = mk κ r (σ t) := map_mk ..

/-- **The cone over a shortest path** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Lemma 3.6.15 and Exercise 3.6.22 (2)) is an isometric image of the cone over an
interval. -/
theorem isometry_overPath (κ : ℝ) (hσ : Isometry σ) : Isometry (overPath κ hσ) :=
  isometry_map hσ.angDist_eq

theorem range_overPath [Nonempty (Icc 0 L)] (hσ : Isometry σ) :
    range (overPath κ hσ) = {p | ∃ r t, p = mk κ r (σ t)} := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨t, ht⟩ := q.exists_eq_mk
    exact ⟨_, t, by rw [ht, overPath_mk]⟩
  · rintro ⟨r, t, rfl⟩
    exact ⟨mk κ r t, overPath_mk hσ r t⟩

/-- **Projection of shortest paths** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Section 3.6.2). A shortest path between points over `x` and `y`, at distance less
than `π` in the base, lies over a shortest path from `x` to `y`. -/
theorem exists_projection (hr : 0 < r) (hr' : √κ * r < π) (hs : 0 < s) (hs' : √κ * s < π)
    (hxy : edist x y < ENNReal.ofReal π) {Γ : ℝ → KCone κ X}
    (hΓ : IsGeodesicSegment Γ (mk κ r x) (mk κ s y)) :
    ∃ γ : ℝ → X, IsCurveJoining γ x y ∧ eVariationOn γ (Icc 0 1) = edist x y ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Γ t = mk κ (radius (Γ t)) (γ t) := by
  have hd := (angDist_lt_iff le_rfl).2 hxy
  have hl : eVariationOn Γ (Icc 0 1) = ENNReal.ofReal (sideDist κ r s (angDist x y)) := by
    rw [hΓ.eVariationOn_eq, edist_dist, dist_mk_mk hr.le hr'.le hs.le hs'.le]
  have hlt := sideDist_lt_sideDist hr hr' hs hs' (angDist_nonneg x y) hd le_rfl
  obtain ⟨γ, hγ, hγΓ, h1⟩ := exists_base_curve hΓ.isCurveJoining fun t ht =>
    radius_mem_of_eVariationOn_lt hΓ.isCurveJoining (by
      rw [hl, radius_mk hr.le hr'.le, radius_mk hs.le hs'.le]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (sideDist_nonneg _ _ _ _)).2 hlt) ht
  rw [radius_mk hr.le hr'.le, radius_mk hs.le hs'.le, hl,
    ENNReal.ofReal_le_ofReal_iff (sideDist_nonneg _ _ _ _)] at h1
  have e {t ρ : ℝ} (hρ : 0 < ρ) (hρ' : √κ * ρ < π) (ht : t ∈ Icc (0 : ℝ) 1) {z : X}
      (hz : Γ t = mk κ ρ z) : γ t = z := by
    have h2 := hγΓ t ht
    rw [hz, radius_mk hρ.le hρ'.le, mk_eq_mk_iff hρ.le hρ'.le hρ.le hρ'.le] at h2
    rcases h2.2 with h2 | h2 | h2
    exacts [(hρ.ne' h2).elim, (hρ'.ne h2).elim, (edist_eq_zero.1 h2).symm]
  have hj : IsCurveJoining γ x y := ⟨hγ, e hr hr' (left_mem_Icc.2 zero_le_one) hΓ.source,
    e hs hs' (right_mem_Icc.2 zero_le_one) hΓ.target⟩
  refine ⟨γ, hj, le_antisymm ?_ hj.edist_le, hγΓ⟩
  rw [← ofReal_angDist_of_lt hd]
  by_contra! h4
  have h5 : angDist x y < (min (eVariationOn γ (Icc 0 1)) (ENNReal.ofReal π)).toReal := by
    rw [← ENNReal.ofReal_lt_iff_lt_toReal (angDist_nonneg x y)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _))]
    exact lt_min h4 ((ENNReal.ofReal_lt_ofReal_iff pi_pos).2 hd)
  exact h1.not_gt (sideDist_lt_sideDist hr hr' hs hs' (angDist_nonneg x y) h5
    (ENNReal.toReal_le_of_le_ofReal pi_pos.le (min_le_right _ _)))

/-- **Shortest paths over a given path** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Section 3.6.2). Over a shortest path `σ` of length `L < π` in the base there is a
shortest path of the cone between points with given radii over the ends of `σ`, and it is unique. -/
theorem exists_eqOn_overPath (hσ : Isometry σ) (hL : 0 ≤ L) (hL' : L < π) (hr : 0 < r)
    (hr' : √κ * r < π) (hs : 0 < s) (hs' : √κ * s < π) :
    ∃ Γ : ℝ → KCone κ X, IsGeodesicSegment Γ (mk κ r (σ ⟨0, le_rfl, hL⟩))
        (mk κ s (σ ⟨L, hL, le_rfl⟩)) ∧ MapsTo Γ (Icc 0 1) (range (overPath κ hσ)) ∧
      ∀ Γ' : ℝ → KCone κ X, IsGeodesicSegment Γ' (mk κ r (σ ⟨0, le_rfl, hL⟩))
        (mk κ s (σ ⟨L, hL, le_rfl⟩)) → MapsTo Γ' (Icc 0 1) (range (overPath κ hσ)) →
          EqOn Γ' Γ (Icc 0 1) := by
  have := isGeodesicSpace_interval κ hL
  have := (isCATSpace_and_isCBBSpace_interval κ hL (by linarith)).1
  have hF := isometry_overPath κ hσ
  obtain ⟨c, hc⟩ := IsGeodesicSpace.exists_isGeodesicSegment
    (mk κ r (⟨0, le_rfl, hL⟩ : Icc 0 L)) (mk κ s ⟨L, hL, le_rfl⟩)
  refine ⟨overPath κ hσ ∘ c, hc.comp_isometry hF, fun t _ => mem_range_self _, ?_⟩
  intro Γ' hΓ' hm
  have h1 (t : Icc (0 : ℝ) 1) : ∃ q, overPath κ hσ q = Γ' t := hm t.2
  choose c' hc' using h1
  let d : ℝ → KCone κ (Icc 0 L) := fun t => c' (projIcc 0 1 zero_le_one t)
  have hd {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : overPath κ hσ (d t) = Γ' t := by
    simp only [d, projIcc_of_mem zero_le_one ht, hc']
  have hdg : IsGeodesicSegment d (mk κ r (⟨0, le_rfl, hL⟩ : Icc 0 L)) (mk κ s ⟨L, hL, le_rfl⟩) := by
    refine ⟨hF.injective ?_, hF.injective ?_, fun u hu v hv => ?_⟩
    · rw [hd (left_mem_Icc.2 zero_le_one), hΓ'.source, overPath_mk]
    · rw [hd (right_mem_Icc.2 zero_le_one), hΓ'.target, overPath_mk]
    · rw [← hF.dist_eq, ← hF.dist_eq (mk _ _ _), hd hu, hd hv, hΓ'.dist_eq u hu v hv, overPath_mk,
        overPath_mk]
  have hlt : √κ * dist (mk κ r (⟨0, le_rfl, hL⟩ : Icc 0 L)) (mk κ s ⟨L, hL, le_rfl⟩) < π := by
    have h1 : angDist (⟨0, le_rfl, hL⟩ : Icc 0 L) ⟨L, hL, le_rfl⟩ < π := by
      rw [angDist_Icc (by linarith)]
      simpa [abs_of_nonneg hL] using hL'
    rcases (sqrt_nonneg κ).eq_or_lt with h | h
    · rw [← h, zero_mul]; exact pi_pos
    · rw [dist_mk_mk hr.le hr'.le hs.le hs'.le]
      exact (mul_lt_mul_of_pos_left (sideDist_lt_sideDist hr hr' hs hs' (angDist_nonneg _ _) h1
        le_rfl) h).trans_le (sqrt_mul_sideDist_le _ _ _ _)
  intro t ht
  rw [Function.comp_apply, ← hd ht, IsCATSpace.eqOn_of_isGeodesicSegment (κ := κ) hdg hc hlt ht]

end OverPath

end KCone

end TopComb.MetricCones
