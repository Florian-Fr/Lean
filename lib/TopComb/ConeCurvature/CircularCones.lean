module

public import TopComb.ConeCurvature.ConesOverMaps
public import TopComb.ConeCurvature.LengthSpaceBase
public import TopComb.MetricCones.Lengths
public import TopComb.MetricGluing.ConeAndCylinder
public import TopComb.NormalBalls.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TopComb.Circle.Arcs
import TopComb.Globalization.Overview
import TopComb.LengthSpaces.UpperBounds
import TopComb.MetricCoverings.Examples

/-!
# Circular cones in space

`MetricGluing.cone c`, for `c > 0`, is the surface `x² + y² = c z²`, `z ≥ 0` in `ℝ³`.

* `circularConeEquiv`: with its intrinsic metric the surface is the Euclidean cone over a circle of
  length `coneLength c = 2π √(c / (1 + c)) < 2π`.
* `circularConeDiffEquiv`: the surface without its vertex, with the intrinsic metric, is the cone
  over the circle without the apex. So it is dense in the surface with the vertex, which is
  complete, and has the same distances: the surface with the vertex is the completion.
* `isFlat_circularCone_diff`: **the surface without the vertex is flat.**
* `not_curvatureBoundedAbove_kCone_addCircle`: **the cone over a circle of length less than `2π` is
  not a space of curvature bounded above**, for any bound at the apex: two points at the same
  distance from the apex over opposite points of the circle are joined by two shortest paths.

This is Example 9.1.9 of D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001).
-/

@[expose] public section

noncomputable section

open Real Set Filter TauCeti TopComb.LengthSpaces TopComb.LengthStructures TopComb.MetricCones
open TopComb.MetricCones.KCone TopComb.MetricCoverings TopComb.MetricGluing TopComb.NormalBalls
open scoped ENNReal NNReal Topology

namespace TopComb.ConeCurvature

/-! ### The cone over a short circle -/

section Punctured

variable {X : Type*} [EMetricSpace X]

/-- The points of the Euclidean cone different from the apex are dense. -/
theorem dense_compl_apex [Nonempty X] : Dense ({apex}ᶜ : Set (KCone 0 X)) := by
  intro p
  by_cases hp : p = apex
  · subst hp
    obtain ⟨x⟩ := ‹Nonempty X›
    have h1 : Tendsto (fun r : ℝ => mk 0 r x) (𝓝[>] 0) (𝓝 (apex : KCone 0 X)) := by
      have := ((continuous_mk (κ := 0) (X := X)).comp (.prodMk_left x)).tendsto 0
      rw [Function.comp_apply, KCone.mk_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto h1 (eventually_nhdsWithin_of_forall fun r hr => ?_)
    rw [mem_compl_singleton_iff, ne_eq, ← radius_eq_zero_iff,
      radius_mk (le_of_lt hr) (by simp [pi_pos.le])]
    exact ne_of_gt hr
  · exact subset_closure hp

/-- If all distances in the base are less than `π`, a shortest path between two points of the
Euclidean cone different from the apex does not pass through the apex. -/
theorem exists_isGeodesicSegment_compl_apex [IsStrictlyIntrinsic X]
    (hX : ∀ x y : X, edist x y < ENNReal.ofReal π) {p q : KCone 0 X} (hp : p ≠ apex)
    (hq : q ≠ apex) : ∃ Γ : ℝ → KCone 0 X, IsGeodesicSegment Γ p q ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Γ t ≠ apex := by
  have key {p : KCone 0 X} (hp : p ≠ apex) : ∃ r x, 0 < r ∧ p = mk 0 r x := by
    rcases p.eq_apex_or_eq_coapex_or_exists with h | h | ⟨r, x, hr, -, h⟩
    · exact (hp h).elim
    · refine (hp ?_).elim
      rw [h, ← radius_eq_zero_iff, radius_coapex, sqrt_zero, div_zero]
    · exact ⟨r, x, hr, h⟩
  obtain ⟨r, x, hr, rfl⟩ := key hp
  obtain ⟨s, y, hs, rfl⟩ := key hq
  have : Nonempty X := ⟨x⟩
  obtain ⟨Γ, hΓ⟩ := IsGeodesicSpace.exists_isGeodesicSegment (mk 0 r x) (mk 0 s y)
  refine ⟨Γ, hΓ, fun t ht h => ?_⟩
  exact ((exists_apply_eq_apex_iff hr hs (by simp [pi_pos.le])).1 ⟨Γ, hΓ, t, ht, h⟩).not_gt (hX x y)

end Punctured

/-- **Two midpoints near the apex.** If two points of the base at distance less than `π` have two
different midpoints, then no neighbourhood of the apex of the Euclidean cone satisfies an upper
curvature bound. -/
theorem not_isCATOn_nhds_apex {X : Type*} [EMetricSpace X] {x y w w' : X} (hxy : angDist x y < π)
    (hw : w ≠ w') (h1 : angDist x w = angDist x y / 2) (h2 : angDist w y = angDist x y / 2)
    (h1' : angDist x w' = angDist x y / 2) (h2' : angDist w' y = angDist x y / 2) {κ : ℝ}
    {U : Set (KCone 0 X)} (hU : U ∈ 𝓝 (apex : KCone 0 X)) : ¬ IsCATOn κ U := by
  intro h
  set α := angDist x y / 2
  have hα0 : 0 ≤ α := div_nonneg (angDist_nonneg x y) zero_le_two
  have hα : α < π / 2 := by simp only [α]; linarith
  have h2α : angDist x y = 2 * α := by simp only [α]; ring
  have hc : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hα⟩
  have hs : 0 ≤ sin α := sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith [pi_pos])
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨ρ, hρ, hρ'⟩ := exists_radius κ
  -- a small radius
  set r := min (ε / 2) (ρ / 2)
  have hr : 0 < r := by positivity
  have h0 {s : ℝ} : √0 * s ≤ π := by rw [sqrt_zero, zero_mul]; exact pi_pos.le
  have hmem {s : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (z : X) : mk 0 s z ∈ U := by
    refine hεU ?_
    rw [Metric.mem_ball, dist_apex_right, radius_mk hs h0]
    linarith [min_le_left (ε / 2) (ρ / 2)]
  have hcr : 0 ≤ r * cos α := by positivity
  have hcr' : r * cos α ≤ r := mul_le_of_le_one_right hr.le (cos_le_one α)
  have hd {z w : X} (hzw : angDist z w = α) : dist (mk 0 r z) (mk 0 (r * cos α) w) = r * sin α := by
    refine (sq_eq_sq₀ dist_nonneg (by positivity)).1 ?_
    rw [dist_mk_mk_sq hr.le hcr, hzw]
    linear_combination -r ^ 2 * sin_sq_add_cos_sq α
  have hd' {z w : X} (hzw : angDist w z = α) :
      dist (mk 0 (r * cos α) w) (mk 0 r z) = r * sin α := by
    rw [dist_comm, hd (by rw [angDist_comm, hzw])]
  have hD : dist (mk 0 r x) (mk 0 r y) = 2 * (r * sin α) := by
    refine (sq_eq_sq₀ dist_nonneg (by positivity)).1 ?_
    rw [dist_mk_mk_sq hr.le hr.le, h2α, cos_two_mul]
    linear_combination -4 * r ^ 2 * sin_sq_add_cos_sq α
  have h3 := h.dist_eq_zero_of_between (hmem hr.le le_rfl x) (hmem hr.le le_rfl y)
    (m := mk 0 (r * cos α) w) (hmem hcr hcr' w') ?_ (by rw [hd h1, hd' h2, hD]; ring)
    (by rw [hd h1', hd' h2', hD]; ring) (by rw [hd h1, hd h1'])
  · rw [dist_eq_zero, mk_eq_mk_iff hcr h0 hcr h0] at h3
    rcases h3.2 with h4 | h4 | h4
    · exact (mul_pos hr hc).ne' h4
    · rw [sqrt_zero, zero_mul] at h4
      exact pi_pos.ne h4
    · exact hw (edist_eq_zero.1 h4).symm
  · rw [hD]
    have h4 : 2 * (r * sin α) < 2 * ρ := by
      have h5 : r * sin α ≤ r := mul_le_of_le_one_right hr.le (sin_le_one α)
      linarith [min_le_right (ε / 2) (ρ / 2)]
    rcases (sqrt_nonneg κ).eq_or_lt with h5 | h5
    · rw [← h5, zero_mul]; exact pi_pos
    · linarith [mul_lt_mul_of_pos_left h4 h5]

/-- **The cone over a circle of length less than `2π` is not a space of curvature bounded above**:
at the apex there is no upper curvature bound. -/
theorem not_isCATOn_kCone_addCircle {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ < 2 * π) {κ : ℝ}
    {U : Set (KCone 0 (AddCircle ℓ))} (hU : U ∈ 𝓝 (apex : KCone 0 (AddCircle ℓ))) :
    ¬ IsCATOn κ U := by
  have hd {s t : ℝ} (h : |s - t| ≤ ℓ / 2) : angDist (s : AddCircle ℓ) t = |s - t| := by
    have h1 : dist (s : AddCircle ℓ) t = |s - t| := by
      rw [dist_eq_norm, ← AddCircle.coe_sub]
      exact (AddCircle.norm_coe_eq_abs_iff ℓ hℓ.ne').2 (by rwa [abs_of_pos hℓ])
    rw [angDist_eq_dist (by linarith), h1]
  have e1 : |0 - ℓ / 2| = ℓ / 2 := by rw [zero_sub, abs_neg, abs_of_pos (by positivity)]
  have e2 : |0 - ℓ / 4| = ℓ / 4 := by rw [zero_sub, abs_neg, abs_of_pos (by positivity)]
  have e3 : |ℓ / 4 - ℓ / 2| = ℓ / 4 := by
    rw [show ℓ / 4 - ℓ / 2 = -(ℓ / 4) by ring, abs_neg, abs_of_pos (by positivity)]
  have e4 : |0 - -(ℓ / 4)| = ℓ / 4 := by rw [zero_sub, neg_neg, abs_of_pos (by positivity)]
  have e5 : |-(ℓ / 4) - (ℓ / 2 - ℓ)| = ℓ / 4 := by
    rw [show -(ℓ / 4) - (ℓ / 2 - ℓ) = ℓ / 4 by ring, abs_of_pos (by positivity)]
  have e6 : |ℓ / 4 - -(ℓ / 4)| = ℓ / 2 := by
    rw [show ℓ / 4 - -(ℓ / 4) = ℓ / 2 by ring, abs_of_pos (by positivity)]
  have h7 : ((ℓ / 2 : ℝ) : AddCircle ℓ) = ((ℓ / 2 - ℓ : ℝ) : AddCircle ℓ) := by
    rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
  have hxy : angDist ((0 : ℝ) : AddCircle ℓ) ((ℓ / 2 : ℝ) : AddCircle ℓ) = ℓ / 2 := by
    rw [hd e1.le, e1]
  refine not_isCATOn_nhds_apex (x := ((0 : ℝ) : AddCircle ℓ)) (y := ((ℓ / 2 : ℝ) : AddCircle ℓ))
    (w := ((ℓ / 4 : ℝ) : AddCircle ℓ)) (w' := ((-(ℓ / 4) : ℝ) : AddCircle ℓ)) ?_ ?_ ?_ ?_ ?_ ?_ hU
  · rw [hxy]; linarith
  · intro h
    have h1 := hd e6.le
    rw [h, angDist_self, e6] at h1
    linarith
  · rw [hxy, hd (by rw [e2]; linarith), e2]; ring
  · rw [hxy, hd (by rw [e3]; linarith), e3]; ring
  · rw [hxy, hd (by rw [e4]; linarith), e4]; ring
  · rw [hxy, h7, hd (by rw [e5]; linarith), e5]; ring

theorem not_curvatureBoundedAbove_kCone_addCircle {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ < 2 * π) :
    ¬ CurvatureBoundedAbove (KCone 0 (AddCircle ℓ)) := fun h => by
  obtain ⟨κ, U, hU, h1⟩ := h.exists_isCATOn (apex : KCone 0 (AddCircle ℓ))
  exact not_isCATOn_kCone_addCircle hℓ hℓ' hU h1

/-! ### Chords of circles -/

section Chord

variable {ℓ : ℝ}

/-- The chord that belongs to an arc of the circle of length `ℓ`, drawn as a unit circle. -/
theorem norm_toCircle_sub (hℓ : 0 < ℓ) (x y : AddCircle ℓ) :
    ‖(x.toCircle : ℂ) - y.toCircle‖ = 2 * sin (π / ℓ * dist x y) := by
  obtain ⟨a, ha, had⟩ := AddCircle.exists_coe_eq_sub x y
  have h1 : (x.toCircle : ℂ) - y.toCircle =
      y.toCircle * (Complex.exp (Complex.I * (2 * π / ℓ * a : ℝ)) - 1) := by
    have h2 : x = y + (a : AddCircle ℓ) := by rw [ha]; abel
    rw [h2, _root_.AddCircle.toCircle_add, Circle.coe_mul, _root_.AddCircle.toCircle_apply_mk,
      Circle.coe_exp, mul_comm Complex.I]
    ring
  have h3 : dist x y ≤ ℓ / 2 := by
    have := _root_.AddCircle.norm_le_half_period ℓ (x := x - y) hℓ.ne'
    rwa [abs_of_pos hℓ, ← dist_eq_norm] at this
  have h4 : 0 ≤ sin (π / ℓ * dist x y) := by
    refine sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
    calc π / ℓ * dist x y ≤ π / ℓ * (ℓ / 2) := by gcongr
      _ ≤ π := by field_simp; linarith [pi_pos]
  have h5 : 2 * π / ℓ * a / 2 = π / ℓ * a := by ring
  rw [h1, norm_mul, Circle.norm_coe, one_mul, Complex.norm_exp_I_mul_ofReal_sub_one, h5, norm_mul,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
  congr 1
  rw [← had] at h4 ⊢
  rcases abs_cases a with ⟨h6, -⟩ | ⟨h6, -⟩ <;> rw [h6] at h4 ⊢
  · exact abs_of_nonneg h4
  · rw [mul_neg, sin_neg] at h4 ⊢
    exact abs_of_nonpos (by linarith)

private theorem arc_mem (hℓ : 0 < ℓ) (x y : AddCircle ℓ) :
    π / ℓ * dist x y ∈ Icc 0 (π / 2) := by
  have h3 : dist x y ≤ ℓ / 2 := by
    have := _root_.AddCircle.norm_le_half_period ℓ (x := x - y) hℓ.ne'
    rwa [abs_of_pos hℓ, ← dist_eq_norm] at this
  refine ⟨by positivity, ?_⟩
  calc π / ℓ * dist x y ≤ π / ℓ * (ℓ / 2) := by gcongr
    _ = π / 2 := by field_simp

/-- A chord of the circle with radius `ℓ / 2π < 1` is at most the chord of the unit circle for an
arc of the same length. -/
private theorem chord_le (hℓ : 0 < ℓ) (hℓ' : ℓ ≤ 2 * π) (x y : AddCircle ℓ) :
    ℓ / (2 * π) * ‖(x.toCircle : ℂ) - y.toCircle‖ ≤ 2 * sin (angDist x y / 2) := by
  obtain ⟨h1, h2⟩ := arc_mem hℓ x y
  set v := π / ℓ * dist x y
  have h3 : dist x y / 2 = ℓ / (2 * π) * v := by simp only [v]; field_simp
  have h4 : ℓ / (2 * π) ≤ 1 := (div_le_one (by positivity)).2 hℓ'
  have h5 : dist x y ≤ π := by
    have h6 : ℓ / (2 * π) * v ≤ 1 * (π / 2) := by gcongr
    linarith
  rw [norm_toCircle_sub hℓ, angDist_eq_dist h5, h3]
  have h6 := strictConcaveOn_sin_Icc.concaveOn.2 (left_mem_Icc.2 pi_pos.le)
    (show v ∈ Icc 0 π from ⟨h1, by linarith [pi_pos]⟩) (sub_nonneg.2 h4)
    (by positivity : 0 ≤ ℓ / (2 * π)) (by ring)
  simp only [smul_eq_mul, sin_zero, mul_zero, zero_add] at h6
  linarith

/-- For short arcs the two chords are almost equal. -/
private theorem exists_le_chord (hℓ : 0 < ℓ) {C : ℝ} (hC : 1 < C) :
    ∃ δ > 0, ∀ x y : AddCircle ℓ, ‖(x.toCircle : ℂ) - y.toCircle‖ < δ →
      2 * sin (angDist x y / 2) ≤ C * (ℓ / (2 * π) * ‖(x.toCircle : ℂ) - y.toCircle‖) := by
  have hC0 : 0 < C := one_pos.trans hC
  have hC1 : 0 < 1 - 1 / C := sub_pos.2 ((div_lt_one hC0).2 hC)
  refine ⟨min 1 (1 - 1 / C), lt_min one_pos hC1, fun x y h => ?_⟩
  obtain ⟨h1, h2⟩ := arc_mem hℓ x y
  rw [norm_toCircle_sub hℓ] at h ⊢
  set v := π / ℓ * dist x y
  have h3 : dist x y = 2 * (ℓ / (2 * π)) * v := by simp only [v]; field_simp
  have h4 : 2 / π * v ≤ sin v := mul_le_sin h1 h2
  have h5 : v ≤ min 1 (1 - 1 / C) := by
    have h6 : v ≤ 2 * (2 * (2 / π * v)) / 2 := by
      have h7 : 1 ≤ 2 * (2 / π) := by
        rw [← mul_div_assoc, one_le_div pi_pos]
        linarith [pi_le_four]
      nlinarith
    linarith
  have h6 : v ≤ C * sin v := by
    rcases h1.eq_or_lt with h7 | h7
    · rw [← h7, sin_zero, mul_zero]
    · have h8 := sin_gt_sub_cube h7
      have h9 : v ^ 3 / 6 ≤ v * (1 - 1 / C) := by
        have h10 := h5.trans (min_le_left _ _)
        have h11 := h5.trans (min_le_right _ _)
        have h12 : v ^ 2 ≤ v := by nlinarith
        have h13 : v ^ 3 = v * v ^ 2 := by ring
        nlinarith
      have h10 : v / C ≤ sin v := by
        have : v / C = v - v * (1 - 1 / C) := by field_simp; ring
        linarith
      rwa [div_le_iff₀' hC0] at h10
  calc 2 * sin (angDist x y / 2) ≤ 2 * (angDist x y / 2) := by
        gcongr
        exact sin_le (div_nonneg (angDist_nonneg x y) zero_le_two)
    _ ≤ dist x y := by linarith [angDist_le_dist x y]
    _ = ℓ / (2 * π) * (2 * v) := by rw [h3]; ring
    _ ≤ ℓ / (2 * π) * (2 * (C * sin v)) := by gcongr
    _ = _ := by ring

end Chord

/-! ### The circular cone -/

section CircularCone

variable {c : ℝ}

/-- The length `2π √(c / (1 + c))` of the circle of the points at distance `1` from the vertex of
the cone `x² + y² = c z²`. -/
def coneLength (c : ℝ) : ℝ := 2 * π * √(c / (1 + c))

theorem coneLength_pos (hc : 0 < c) : 0 < coneLength c := by
  unfold coneLength
  positivity

theorem coneLength_lt (hc : 0 < c) : coneLength c < 2 * π := by
  refine mul_lt_of_lt_one_right (by positivity) ?_
  rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one (by positivity)]
  linarith

private theorem coneLength_div (c : ℝ) : coneLength c / (2 * π) = √(c / (1 + c)) := by
  unfold coneLength
  field_simp

/-- The point of the circular cone at distance `r` from the vertex in the direction `x`. -/
def circularConePoint (hc : 0 < c) (r : ℝ≥0) (x : AddCircle (coneLength c)) : cone c :=
  ⟨point3 ((√(c / (1 + c)) * r : ℝ) * x.toCircle) (√(1 / (1 + c)) * r), by
    refine ⟨?_, by rw [point3_snd]; positivity⟩
    rw [point3_fst, point3_snd, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    ring⟩

/-- The vertex of the circular cone. -/
def vertex (c : ℝ) : cone c := ⟨0, by simp [cone]⟩

theorem circularConePoint_zero (hc : 0 < c) (x : AddCircle (coneLength c)) :
    circularConePoint hc 0 x = vertex c := by
  refine Subtype.ext ?_
  change point3 _ _ = 0
  rw [NNReal.coe_zero, mul_zero, mul_zero, Complex.ofReal_zero, zero_mul]
  rfl

private theorem norm_mul_sub_mul_sq (a b : ℝ) {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖(a : ℂ) * u - b * v‖ ^ 2 = (a - b) ^ 2 + a * b * ‖u - v‖ ^ 2 := by
  have h1 : u.re * u.re + u.im * u.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hu, one_pow]
  have h2 : v.re * v.re + v.im * v.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hv, one_pow]
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  linear_combination (a ^ 2 - a * b) * h1 + (b ^ 2 - a * b) * h2

/-- The Euclidean distance of two points of the circular cone. -/
theorem dist_circularConePoint_sq (hc : 0 < c) (r s : ℝ≥0) (x y : AddCircle (coneLength c)) :
    dist (circularConePoint hc r x) (circularConePoint hc s y) ^ 2 = ((r : ℝ) - s) ^ 2 +
      r * s * (coneLength c / (2 * π) * ‖(x.toCircle : ℂ) - y.toCircle‖) ^ 2 := by
  rw [Subtype.dist_eq, dist_space3_sq]
  simp only [circularConePoint, point3_fst, point3_snd]
  rw [norm_mul_sub_mul_sq _ _ (Circle.norm_coe _) (Circle.norm_coe _), ← mul_sub, ← mul_sub,
    mul_pow, mul_pow, coneLength_div, mul_pow, Real.sq_sqrt (by positivity)]
  have h1 : √(c / (1 + c)) * r * (√(c / (1 + c)) * s) = c / (1 + c) * (r * s) := by
    rw [show √(c / (1 + c)) * r * (√(c / (1 + c)) * s) = √(c / (1 + c)) ^ 2 * (r * s) by ring,
      Real.sq_sqrt (by positivity)]
  rw [h1, Real.sq_sqrt (by positivity)]
  field_simp
  ring

/-- The distance in the Euclidean cone in the same form. -/
theorem dist_mk_mk_sq' {X : Type*} [PseudoEMetricSpace X] (r s : ℝ≥0) (x y : X) :
    dist (mk 0 (r : ℝ) x) (mk 0 (s : ℝ) y) ^ 2 =
      ((r : ℝ) - s) ^ 2 + r * s * (2 * sin (angDist x y / 2)) ^ 2 := by
  have h : cos (angDist x y) = 1 - 2 * sin (angDist x y / 2) ^ 2 := by
    rw [← cos_two_mul_eq_one_sub, mul_div_cancel₀ _ two_ne_zero]
  rw [dist_mk_mk_sq r.coe_nonneg s.coe_nonneg, h]
  ring

/-- The point of the circular cone that belongs to a point of the cone over the circle. -/
def circularConeMap (hc : 0 < c) (p : KCone 0 (AddCircle (coneLength c))) : cone c :=
  circularConePoint hc ⟨radius p, radius_nonneg p⟩ p.exists_eq_mk.choose

private theorem sqrt_zero_mul_le {s : ℝ} : √0 * s ≤ π := by
  rw [sqrt_zero, zero_mul]; exact pi_pos.le

theorem circularConeMap_mk (hc : 0 < c) (r : ℝ≥0) (x : AddCircle (coneLength c)) :
    circularConeMap hc (mk 0 r x) = circularConePoint hc r x := by
  have h1 := (mk 0 (r : ℝ) x).exists_eq_mk.choose_spec
  have h2 : radius (mk 0 (r : ℝ) x) = r := radius_mk r.coe_nonneg sqrt_zero_mul_le x
  have h3 : (⟨radius (mk 0 (r : ℝ) x), radius_nonneg _⟩ : ℝ≥0) = r := NNReal.eq h2
  rw [circularConeMap, h3]
  set y := (mk 0 (r : ℝ) x).exists_eq_mk.choose
  rw [h2, mk_eq_mk_iff r.coe_nonneg sqrt_zero_mul_le r.coe_nonneg sqrt_zero_mul_le] at h1
  rcases h1.2 with h4 | h4 | h4
  · rw [show r = 0 from NNReal.eq h4, circularConePoint_zero, circularConePoint_zero]
  · rw [sqrt_zero, zero_mul] at h4
    exact (pi_pos.ne h4).elim
  · rw [edist_eq_zero.1 h4]

theorem circularConeMap_apex (hc : 0 < c) : circularConeMap hc apex = vertex c := by
  rw [← KCone.mk_zero (κ := 0) (0 : AddCircle (coneLength c))]
  exact (circularConeMap_mk hc 0 0).trans (circularConePoint_zero hc 0)

private theorem exists_eq_mk_nnreal (p : KCone 0 (AddCircle (coneLength c))) :
    ∃ (r : ℝ≥0) (x : AddCircle (coneLength c)), p = mk 0 (r : ℝ) x :=
  ⟨⟨radius p, radius_nonneg p⟩, p.exists_eq_mk⟩

theorem lipschitzWith_circularConeMap (hc : 0 < c) : LipschitzWith 1 (circularConeMap hc) := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  rw [NNReal.coe_one, one_mul]
  obtain ⟨r, x, rfl⟩ := exists_eq_mk_nnreal p
  obtain ⟨s, y, rfl⟩ := exists_eq_mk_nnreal q
  refine abs_le_of_sq_le_sq' ?_ dist_nonneg |>.2
  rw [circularConeMap_mk, circularConeMap_mk, dist_circularConePoint_sq, dist_mk_mk_sq']
  have h1 := chord_le (coneLength_pos hc) (coneLength_lt hc).le x y
  have h2 : 0 ≤ coneLength c / (2 * π) * ‖(x.toCircle : ℂ) - y.toCircle‖ :=
    mul_nonneg (div_nonneg (coneLength_pos hc).le (by positivity)) (norm_nonneg _)
  gcongr

theorem dist_circularConeMap_vertex (hc : 0 < c) (p : KCone 0 (AddCircle (coneLength c))) :
    dist (vertex c) (circularConeMap hc p) = radius p := by
  obtain ⟨r, x, rfl⟩ := exists_eq_mk_nnreal p
  refine (sq_eq_sq₀ dist_nonneg (radius_nonneg _)).1 ?_
  rw [circularConeMap_mk, ← circularConePoint_zero hc x, dist_circularConePoint_sq,
    radius_mk r.coe_nonneg sqrt_zero_mul_le, NNReal.coe_zero]
  ring

theorem injective_circularConeMap (hc : 0 < c) : Function.Injective (circularConeMap hc) := by
  intro p q h
  have h1 : radius p = radius q := by
    rw [← dist_circularConeMap_vertex hc, h, dist_circularConeMap_vertex]
  obtain ⟨r, x, rfl⟩ := exists_eq_mk_nnreal p
  obtain ⟨s, y, rfl⟩ := exists_eq_mk_nnreal q
  rw [radius_mk r.coe_nonneg sqrt_zero_mul_le, radius_mk s.coe_nonneg sqrt_zero_mul_le] at h1
  obtain rfl : r = s := NNReal.eq h1
  rcases eq_or_ne r 0 with rfl | hr
  · rw [NNReal.coe_zero, KCone.mk_zero, KCone.mk_zero]
  have h2 := dist_circularConePoint_sq hc r r x y
  rw [← circularConeMap_mk, ← circularConeMap_mk, h, dist_self, sub_self, zero_pow two_ne_zero,
    zero_add, eq_comm, mul_eq_zero, or_iff_right (by positivity), sq_eq_zero_iff, mul_eq_zero,
    or_iff_right (div_pos (coneLength_pos hc) (by positivity)).ne', norm_eq_zero, sub_eq_zero,
    Circle.coe_inj] at h2
  rw [_root_.AddCircle.injective_toCircle (coneLength_pos hc).ne' h2]

theorem surjective_circularConeMap (hc : 0 < c) : Function.Surjective (circularConeMap hc) := by
  intro q
  have hs : 0 < √(1 / (1 + c)) := by positivity
  set r : ℝ≥0 := ⟨q.1.snd / √(1 / (1 + c)), div_nonneg q.2.2 hs.le⟩
  have hr : √(1 / (1 + c)) * r = q.1.snd := mul_div_cancel₀ _ hs.ne'
  have hn : √(c / (1 + c)) * r = ‖q.1.fst‖ := by
    refine (sq_eq_sq₀ (by positivity) (norm_nonneg _)).1 ?_
    rw [q.2.1, ← hr, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    ring
  obtain ⟨u, hu⟩ : ∃ u : Circle, (‖q.1.fst‖ : ℂ) * u = q.1.fst :=
    ⟨Circle.exp q.1.fst.arg, by rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]⟩
  obtain ⟨x, rfl⟩ := (_root_.AddCircle.homeomorphCircle (coneLength_pos hc).ne').surjective u
  rw [_root_.AddCircle.homeomorphCircle_apply] at hu
  refine ⟨mk 0 r x, ?_⟩
  rw [circularConeMap_mk]
  refine Subtype.ext ?_
  change point3 _ _ = point3 q.1.fst q.1.snd
  rw [hr, hn, hu]

/-- Near each point the map to the circular cone is almost isometric. -/
private theorem eventually_exists_circularConeMap_eq (hc : 0 < c)
    (p : KCone 0 (AddCircle (coneLength c))) (C : ℝ≥0) (hC : 1 < C) :
    ∀ᶠ q in 𝓝 (circularConeMap hc p), ∃ p', circularConeMap hc p' = q ∧
      edist p p' ≤ C * edist (circularConeMap hc p) q := by
  suffices H : ∀ᶠ q in 𝓝 (circularConeMap hc p), ∃ p', circularConeMap hc p' = q ∧
      dist p p' ≤ C * dist (circularConeMap hc p) q by
    refine H.mono fun q ⟨w, hw, h⟩ => ⟨w, hw, ?_⟩
    rw [edist_nndist, edist_nndist, ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    simpa using h
  have hC' : (1 : ℝ) < C := by exact_mod_cast hC
  obtain ⟨r, x, rfl⟩ := exists_eq_mk_nnreal p
  rcases eq_or_ne r 0 with rfl | hr
  · refine .of_forall fun q => ?_
    obtain ⟨w, rfl⟩ := surjective_circularConeMap hc q
    refine ⟨w, rfl, ?_⟩
    rw [NNReal.coe_zero, KCone.mk_zero, circularConeMap_apex, dist_circularConeMap_vertex,
      dist_apex_left]
    exact le_mul_of_one_le_left (radius_nonneg w) hC'.le
  obtain ⟨δ, hδ, hchord⟩ := exists_le_chord (coneLength_pos hc) hC'
  have hfst {s : ℝ≥0} (hs : s ≠ 0) (y : AddCircle (coneLength c)) :
      (circularConePoint hc s y).1.fst / ‖(circularConePoint hc s y).1.fst‖ = y.toCircle := by
    have h1 : 0 < √(c / (1 + c)) * s := by positivity
    change ((√(c / (1 + c)) * s : ℝ) * y.toCircle : ℂ) / ‖((√(c / (1 + c)) * s : ℝ) *
      y.toCircle : ℂ)‖ = _
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg h1.le]
    exact mul_div_cancel_left₀ _ (by exact_mod_cast h1.ne')
  have hne : (circularConePoint hc r x).1.fst ≠ 0 := by
    change ((√(c / (1 + c)) * r : ℝ) * x.toCircle : ℂ) ≠ 0
    have h1 : 0 < √(c / (1 + c)) * r := by positivity
    exact mul_ne_zero (by exact_mod_cast h1.ne') (Circle.coe_ne_zero _)
  rw [circularConeMap_mk]
  have hcf : Continuous fun q : cone c => q.1.fst := by fun_prop
  have hcont : ContinuousAt (fun q : cone c => q.1.fst / ‖q.1.fst‖) (circularConePoint hc r x) :=
    hcf.continuousAt.div (Complex.continuous_ofReal.comp hcf.norm).continuousAt
      (by simpa using hne)
  filter_upwards [hcont.eventually (Metric.ball_mem_nhds _ hδ),
    hcf.continuousAt.eventually_ne hne] with q hq hq0
  obtain ⟨w, rfl⟩ := surjective_circularConeMap hc q
  obtain ⟨s, y, rfl⟩ := exists_eq_mk_nnreal w
  refine ⟨_, rfl, ?_⟩
  rw [circularConeMap_mk] at hq hq0 ⊢
  have hs : s ≠ 0 := by
    rintro rfl
    rw [circularConePoint_zero] at hq0
    exact hq0 rfl
  rw [hfst hs, hfst hr, dist_comm, dist_eq_norm] at hq
  have h1 := hchord x y hq
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, dist_circularConePoint_sq, dist_mk_mk_sq', mul_add]
  have h2 : 0 ≤ 2 * sin (angDist x y / 2) := by
    refine mul_nonneg zero_le_two (sin_nonneg_of_nonneg_of_le_pi ?_ ?_) <;>
      linarith [angDist_nonneg x y, angDist_le_pi x y, pi_pos]
  have h3 := pow_le_pow_left₀ h2 h1 2
  rw [mul_pow] at h3
  have h4 : (1 : ℝ) ≤ (C : ℝ) ^ 2 := one_le_pow₀ hC'.le
  have h5 : (0 : ℝ) ≤ r * s := by positivity
  nlinarith [sq_nonneg ((r : ℝ) - s), mul_le_mul_of_nonneg_left h3 h5]

private theorem isGeodesicSpace_circle (hc : 0 < c) :
    IsGeodesicSpace (AddCircle (coneLength c)) :=
  Globalization.isGeodesicSpace_addCircle (coneLength_pos hc)

/-- The intrinsic distance of the circular cone is the distance of the cone over the circle. -/
theorem intrinsicEDist_circularConeMap (hc : 0 < c) (p q : KCone 0 (AddCircle (coneLength c))) :
    intrinsicEDist (circularConeMap hc p) (circularConeMap hc q) = edist p q := by
  have := isGeodesicSpace_circle hc
  rw [intrinsicEDist_eq_gluingEDist (lipschitzWith_circularConeMap hc)
    (surjective_circularConeMap hc) (eventually_exists_circularConeMap_eq hc)]
  refine le_antisymm (gluingEDist_le_edist _ p q) (le_gluingEDist edist_self edist_comm
    edist_triangle (fun _ _ => le_rfl) (fun x y h => ?_) p q)
  rw [injective_circularConeMap hc h, edist_self]

/-- **The circular cone `x² + y² = c z²`, `z ≥ 0`, with its intrinsic metric is the Euclidean cone
over a circle of length `2π √(c / (1 + c))`.** -/
def circularConeEquiv (hc : 0 < c) :
    KCone 0 (AddCircle (coneLength c)) ≃ᵢ IntrinsicSpace (cone c) where
  toEquiv := (Equiv.ofBijective (circularConeMap hc)
    ⟨injective_circularConeMap hc, surjective_circularConeMap hc⟩).trans toIntrinsicSpace
  isometry_toFun p q := (edist_toIntrinsicSpace (circularConeMap hc p) (circularConeMap hc q)).trans
    (intrinsicEDist_circularConeMap hc p q)

theorem circularConeEquiv_apply (hc : 0 < c) (p : KCone 0 (AddCircle (coneLength c))) :
    circularConeEquiv hc p = toIntrinsicSpace (circularConeMap hc p) := rfl

theorem circularConeEquiv_apex (hc : 0 < c) :
    circularConeEquiv hc apex = toIntrinsicSpace (vertex c) := by
  rw [circularConeEquiv_apply, circularConeMap_apex]

/-- The circular cone without its vertex. -/
abbrev circularConeDiff (c : ℝ) : Set Space3 := cone c \ {0}

theorem circularConeMap_mem (hc : 0 < c) {p : KCone 0 (AddCircle (coneLength c))}
    (hp : p ≠ apex) : (circularConeMap hc p : Space3) ∈ circularConeDiff c := by
  refine ⟨(circularConeMap hc p).2, fun h => hp (injective_circularConeMap hc ?_)⟩
  rw [circularConeMap_apex]
  exact Subtype.ext h

/-- **The circular cone without its vertex, with its intrinsic metric, is the cone over the circle
without its apex**, with the distances of the cone. So the metric space obtained by adding the
vertex is the completion. -/
def circularConeDiffEquiv (hc : 0 < c) :
    ({apex}ᶜ : Set (KCone 0 (AddCircle (coneLength c)))) ≃ᵢ
      IntrinsicSpace (circularConeDiff c) where
  toEquiv := (Equiv.ofBijective
      (fun p => (⟨_, circularConeMap_mem hc p.2⟩ : circularConeDiff c)) <| by
    constructor
    · intro p q h
      have h1 : (circularConeMap hc (p : KCone 0 (AddCircle (coneLength c))) : Space3) =
          circularConeMap hc (q : KCone 0 (AddCircle (coneLength c))) :=
        congrArg (fun z : circularConeDiff c => (z : Space3)) h
      exact Subtype.ext (injective_circularConeMap hc (Subtype.ext h1))
    · rintro ⟨z, hz, hz0⟩
      obtain ⟨p, hp⟩ := surjective_circularConeMap hc ⟨z, hz⟩
      have h1 : (circularConeMap hc p : Space3) = z := congrArg Subtype.val hp
      refine ⟨⟨p, ?_⟩, Subtype.ext h1⟩
      rintro rfl
      rw [circularConeMap_apex] at hp
      exact hz0 (congrArg Subtype.val hp).symm).trans toIntrinsicSpace
  isometry_toFun := by
    rintro ⟨p, hp⟩ ⟨q, hq⟩
    refine (edist_toIntrinsicSpace (⟨_, circularConeMap_mem hc hp⟩ : circularConeDiff c)
      ⟨_, circularConeMap_mem hc hq⟩).trans ?_
    change _ = edist p q
    refine le_antisymm ?_ ?_
    · -- a shortest path between `p` and `q` does not meet the apex
      have := isGeodesicSpace_circle hc
      have h1 (x y : AddCircle (coneLength c)) : edist x y < ENNReal.ofReal π := by
        rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff pi_pos, dist_eq_norm]
        have h2 := _root_.AddCircle.norm_le_half_period (coneLength c) (x := x - y)
          (coneLength_pos hc).ne'
        rw [abs_of_pos (coneLength_pos hc)] at h2
        linarith [coneLength_lt hc]
      obtain ⟨Γ, hΓ, hΓ'⟩ := exists_isGeodesicSegment_compl_apex h1 hp hq
      let G (t : ℝ) : circularConeDiff c :=
        ⟨_, circularConeMap_mem hc (hΓ' _ (projIcc (0 : ℝ) 1 zero_le_one t).2)⟩
      have hG {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (G t : Space3) = circularConeMap hc (Γ t) := by
        simp only [G, projIcc_of_mem zero_le_one ht]
      have hle : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (G s) (G t) ≤
          dist p q * |s - t| := by
        intro s hs t ht
        rw [Subtype.dist_eq, hG hs, hG ht, ← Subtype.dist_eq]
        have h3 := (lipschitzWith_circularConeMap hc).dist_le_mul (Γ s) (Γ t)
        rw [NNReal.coe_one, one_mul, hΓ.dist_eq s hs t ht] at h3
        linarith
      have hlip : LipschitzOnWith (nndist p q) G (Icc 0 1) :=
        LipschitzOnWith.of_dist_le_mul fun s hs t ht => by
          rw [coe_nndist, Real.dist_eq]; exact hle s hs t ht
      have h3 := intrinsicEDist_le_eVariationOn_Icc zero_le_one hlip.continuousOn
      have h4 := hlip.comp_eVariationOn_le (g := id) (s := Icc (0 : ℝ) 1) (fun _ h => h)
      have h5 : eVariationOn (id : ℝ → ℝ) (Icc 0 1) ≤ 1 := by
        simp
      have h0 : G 0 = ⟨_, circularConeMap_mem hc hp⟩ :=
        Subtype.ext ((hG (left_mem_Icc.2 zero_le_one)).trans (by rw [hΓ.source]))
      have h1 : G 1 = ⟨_, circularConeMap_mem hc hq⟩ :=
        Subtype.ext ((hG (right_mem_Icc.2 zero_le_one)).trans (by rw [hΓ.target]))
      rw [h0, h1] at h3
      rw [edist_nndist]
      calc _ ≤ _ := h3
        _ ≤ _ := h4
        _ ≤ (nndist p q : ℝ≥0∞) * 1 := by gcongr
        _ = _ := mul_one _
    · rw [← intrinsicEDist_circularConeMap hc p q]
      have hi : LipschitzWith 1 (inclusion (sdiff_subset : circularConeDiff c ⊆ cone c)) :=
        (show Isometry _ from fun _ _ => rfl).lipschitzWith
      exact intrinsicEDist_le_of_lipschitzWith_one hi ⟨_, circularConeMap_mem hc hp⟩
        ⟨_, circularConeMap_mem hc hq⟩

/-- **The circular cone without its vertex is flat.** -/
theorem isFlat_circularConeDiff (hc : 0 < c) : IsFlat (IntrinsicSpace (circularConeDiff c)) := by
  have : Fact (0 < coneLength c) := ⟨coneLength_pos hc⟩
  obtain ⟨n, h⟩ := isFlat_compl_apex (isLocalIsometry_addCircle_mk (coneLength c))
    QuotientAddGroup.mk_surjective
  exact ⟨n, h.of_isometryEquiv (circularConeDiffEquiv hc)⟩

/-- **The circular cone without its vertex has curvature at most `0`**, for its intrinsic metric.
The distances are finite, so there is one component of finiteness. -/
theorem curvatureLE_circularConeDiff (hc : 0 < c) (p : IntrinsicSpace (circularConeDiff c)) :
    CurvatureLE 0 (finiteComponent p) := by
  have : Fact (0 < coneLength c) := ⟨coneLength_pos hc⟩
  have : CurvatureLE 1 ℝ := CurvatureLE.mono_curvature zero_le_one
  have h1 : CurvatureLE 1 (AddCircle (coneLength c)) :=
    ((isLocalIsometry_addCircle_mk (coneLength c)).curvatureLE_iff
      QuotientAddGroup.mk_surjective 1).1 this
  have h2 : CurvatureLE 0 ({apex}ᶜ : Set (KCone 0 (AddCircle (coneLength c)))) := by
    rw [curvatureLE_compl_apex_iff le_rfl, ← curvatureLE_angleSpace_iff_finiteComponent,
      curvatureLE_angleSpace_iff]
    exact h1
  let e := (circularConeDiffEquiv hc).symm
  let f : finiteComponent p → ({apex}ᶜ : Set (KCone 0 (AddCircle (coneLength c)))) :=
    fun q => e (q : IntrinsicSpace (circularConeDiff c))
  have hf : Isometry f := fun q q' => e.edist_eq _ _
  have hs : Function.Surjective f := fun z => by
    refine ⟨⟨e.symm z, ?_⟩, e.apply_symm_apply z⟩
    rw [mem_finiteComponent, ← e.edist_eq, e.apply_symm_apply]
    exact edist_ne_top _ _
  exact (IsometryEquiv.mk (Equiv.ofBijective f ⟨hf.injective, hs⟩) hf).isLocalIsometry.curvatureLE 0

end CircularCone

end TopComb.ConeCurvature
