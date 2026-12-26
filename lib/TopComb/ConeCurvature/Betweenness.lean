module

public import TopComb.ConeCurvature.AngleSpace
public import TopComb.MetricCones.ShortestPaths
import TopComb.LengthSpaces.AngleBounds
import TopComb.LengthSpaces.UpperBounds
import TopComb.MetricCones.Scaling

/-!
# Points between two points of a cone

A point `m` is between `a` and `b` if `d(a, m) + d(m, b) = d(a, b)`. This file describes these
points in the cone `KCone κ X` by points of the base, without the use of curves.

* `exists_base_of_between`: a point between `(r, x)` and `(s, y)` has the form `(ρ, w)` with a point
  `w` between `x` and `y` for the distance truncated at `π`. If the truncated distance of `x` and
  `y` is `π`, then `w` can be chosen as `x` or `y`: the point lies on one of the two rays.
* `exists_radius_of_add_lt_pi`: conversely, over each point between `x` and `y` there is a point
  between `(r, x)` and `(s, y)`. This is a statement on numbers.
* `exists_isGeodesicSegment_mk`: a shortest path of `AngleSpace X` from `x` to `y` gives a shortest
  path of the cone from `(r, x)` to `(s, y)`.
* `exists_isGeodesicSegment_toAngleSpace`: a shortest path of the cone from `(r, x)` to `(s, y)`
  gives a shortest path of `AngleSpace X`, if the distance of `x` and `y` is less than `π`.
-/

public section

open Real Set Filter TauCeti TopComb.LengthSpaces TopComb.MetricCones TopComb.MetricCones.KCone
open TopComb.LengthStructures TopComb.Discontinuity
open scoped ENNReal Topology

namespace TopComb.ConeCurvature

variable {κ r s ρ α β : ℝ}

/-! ### Radii that are not poles -/

private theorem mul_lt_of_mul_lt {a b : ℝ} (h : a ≤ b) (hb : √κ * b < π) : √κ * a < π :=
  (mul_le_mul_of_nonneg_left h (sqrt_nonneg κ)).trans_lt hb

/-- Two angles with sum `π` and equality in the triangle inequality: one of them is zero, if the sum
of the radii is at most half of a great circle. -/
private theorem angle_eq_zero_aux (hr : 0 < r) (hr' : √κ * r < π) (hs : 0 < s) (hs' : √κ * s < π)
    (hρ : 0 < ρ) (hρ' : √κ * ρ < π) (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : α + β = π)
    (hrs : √κ * (r + s) < π)
    (hm : sideDist κ r ρ α + sideDist κ ρ s β = sideDist κ r s π) : α = 0 ∨ β = 0 := by
  have e1 : dist (circlePoint 0) (circlePoint α) = α := by
    have : |0 - α| = α := by rw [zero_sub, abs_neg, abs_of_nonneg hα]
    rw [dist_circlePoint, this]; rw [this]; linarith
  have e2 : dist (circlePoint α) (circlePoint π) = β := by
    have : |α - π| = β := by rw [abs_of_nonpos] <;> linarith
    rw [dist_circlePoint, this]; rw [this]; linarith
  have e3 : dist (circlePoint 0) (circlePoint π) = π := by
    have : |0 - π| = π := by rw [zero_sub, abs_neg, abs_of_nonneg pi_pos.le]
    rw [dist_circlePoint, this]; rw [this]
  have hd : sideDist κ r s π = r + s := sideDist_pi hr.le hr'.le hs.le hs'.le hrs.le
  let a : KCone κ (AngSphere ℂ) := mk κ r (circlePoint 0)
  let b : KCone κ (AngSphere ℂ) := mk κ s (circlePoint π)
  let m : KCone κ (AngSphere ℂ) := mk κ ρ (circlePoint α)
  have hab : dist a b = r + s := by
    rw [dist_mk_mk hr.le hr'.le hs.le hs'.le, angDist_angSphere, e3, hd]
  have ham : dist a m = sideDist κ r ρ α := by
    rw [dist_mk_mk hr.le hr'.le hρ.le hρ'.le, angDist_angSphere, e1]
  have hmb : dist m b = sideDist κ ρ s β := by
    rw [dist_mk_mk hρ.le hρ'.le hs.le hs'.le, angDist_angSphere, e2]
  have hcat : IsCATOn κ (univ : Set (KCone κ (AngSphere ℂ))) := IsCATSpace.isCATOn _
  have hbet : dist a m + dist m b = dist a b := by rw [ham, hmb, hab, hm, hd]
  have hlt : √κ * dist a b < π := by rwa [hab]
  rcases le_total (dist a m) r with h1 | h1
  · -- The point lies on the ray of `a`.
    have h2 : 0 ≤ r - dist a m := by linarith
    have h2' : √κ * (r - dist a m) < π :=
      mul_lt_of_mul_lt (by linarith [dist_nonneg (x := a) (y := m)]) hr'
    let n : KCone κ (AngSphere ℂ) := mk κ (r - dist a m) (circlePoint 0)
    have h3 : dist a n = dist a m := by
      rw [dist_mk_mk hr.le hr'.le h2 h2'.le, angDist_self,
        sideDist_of_mul_eq_zero hr.le hr'.le h2 h2'.le (by simp), sub_sub_cancel,
        abs_of_nonneg dist_nonneg]
    have h4 : dist n b = r - dist a m + s := by
      rw [dist_mk_mk h2 h2'.le hs.le hs'.le, angDist_angSphere, e3,
        sideDist_pi h2 h2'.le hs.le hs'.le]
      exact (mul_lt_of_mul_lt (by linarith [dist_nonneg (x := a) (y := m)]) hrs).le
    have h5 := dist_eq_zero.1 (hcat.dist_eq_zero_of_between (mem_univ a) (mem_univ b) (mem_univ n)
      hlt hbet (by rw [h3, h4, hab]; ring) h3.symm)
    rcases ((mk_eq_mk_iff h2 h2'.le hρ.le hρ'.le).1 h5).2 with h6 | h6 | h6
    · exact absurd (((mk_eq_mk_iff h2 h2'.le hρ.le hρ'.le).1 h5).1.symm.trans h6) hρ.ne'
    · exact absurd h6 h2'.ne
    · left
      rw [edist_dist, e1, ENNReal.ofReal_eq_zero] at h6
      exact le_antisymm h6 hα
  · have h2 : 0 ≤ dist a m - r := by linarith
    have h0 := dist_nonneg (x := m) (y := b)
    have h2' : √κ * (dist a m - r) < π := mul_lt_of_mul_lt (by linarith) hs'
    let n : KCone κ (AngSphere ℂ) := mk κ (dist a m - r) (circlePoint π)
    have h3 : dist a n = dist a m := by
      rw [dist_mk_mk hr.le hr'.le h2 h2'.le, angDist_angSphere, e3,
        sideDist_pi hr.le hr'.le h2 h2'.le, add_sub_cancel]
      exact (mul_lt_of_mul_lt (by linarith) hrs).le
    have h4 : dist n b = s - (dist a m - r) := by
      rw [dist_mk_mk h2 h2'.le hs.le hs'.le, angDist_self,
        sideDist_of_mul_eq_zero h2 h2'.le hs.le hs'.le (by simp), abs_of_nonpos (by linarith)]
      ring
    have h5 := dist_eq_zero.1 (hcat.dist_eq_zero_of_between (mem_univ a) (mem_univ b) (mem_univ n)
      hlt hbet (by rw [h3, h4, hab]; ring) h3.symm)
    rcases ((mk_eq_mk_iff h2 h2'.le hρ.le hρ'.le).1 h5).2 with h6 | h6 | h6
    · exact absurd (((mk_eq_mk_iff h2 h2'.le hρ.le hρ'.le).1 h5).1.symm.trans h6) hρ.ne'
    · exact absurd h6 h2'.ne
    · right
      rw [edist_comm, edist_dist, e2, ENNReal.ofReal_eq_zero] at h6
      exact le_antisymm h6 hβ

/-- Two angles with sum `π` and equality in the triangle inequality: one of them is zero. -/
private theorem angle_eq_zero (hr : 0 < r) (hr' : √κ * r < π) (hs : 0 < s) (hs' : √κ * s < π)
    (hρ : 0 < ρ) (hρ' : √κ * ρ < π) (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : α + β = π)
    (hd : √κ * sideDist κ r s π < π)
    (hm : sideDist κ r ρ α + sideDist κ ρ s β = sideDist κ r s π) : α = 0 ∨ β = 0 := by
  rcases lt_or_ge (√κ * (r + s)) π with h1 | h1
  · exact angle_eq_zero_aux hr hr' hs hs' hρ hρ' hα hβ h h1 hm
  have hκ : 0 < κ := by
    by_contra! h0
    rw [sqrt_eq_zero_of_nonpos h0, zero_mul] at h1
    exact pi_pos.not_ge h1
  have hq := sqrt_pos.2 hκ
  have hR : √κ * (π / √κ) = π := mul_div_cancel₀ _ hq.ne'
  have key {t : ℝ} (ht : 0 < t) (ht' : √κ * t < π) :
      0 < π / √κ - t ∧ √κ * (π / √κ - t) < π := by
    have : t < π / √κ := by rwa [lt_div_iff₀ hq, mul_comm]
    exact ⟨by linarith, by rw [mul_sub, hR]; nlinarith⟩
  rw [sideDist_pi_of_pi_le hκ hr'.le hs'.le h1, mul_sub, mul_left_comm, hR] at hd
  refine angle_eq_zero_aux (κ := κ) (key hr hr').1 (key hr hr').2 (key hs hs').1 (key hs hs').2
    (key hρ hρ').1 (key hρ hρ').2 hα hβ h ?_ ?_
  · rw [show π / √κ - r + (π / √κ - s) = 2 * (π / √κ) - (r + s) by ring, mul_sub, mul_left_comm, hR]
    exact hd
  · rwa [sideDist_reflect hκ, sideDist_reflect hκ, sideDist_reflect hκ]

/-! ### Points between two points of the cone -/

section Between

variable {X : Type*} [PseudoEMetricSpace X] {x y : X}

private theorem mk_congr (hr : 0 ≤ r) (hr' : √κ * r ≤ π)
    (h : r = 0 ∨ √κ * r = π ∨ angDist x y = 0) : mk κ r x = mk κ r y :=
  (mk_eq_mk_iff hr hr' hr hr').2 ⟨rfl, h.imp_right fun h => h.imp_right angDist_eq_zero_iff.1⟩

/-- The case in which the first point is a pole. -/
private theorem base_of_pole {w : X} (hr : 0 ≤ r) (hr' : √κ * r ≤ π) (hs : 0 ≤ s)
    (hs' : √κ * s ≤ π) (hρ : 0 < ρ) (hρ' : √κ * ρ < π)
    (hm : dist (mk κ r x) (mk κ ρ w) + dist (mk κ ρ w) (mk κ s y) = dist (mk κ r x) (mk κ s y))
    (hd : √κ * dist (mk κ r x) (mk κ s y) < π) (h0 : r = 0 ∨ √κ * r = π) :
    mk κ ρ w = mk κ ρ y := by
  have hsn : curvatureSine κ r = 0 := (sn_eq_zero_iff hr hr').2 h0
  rw [dist_mk_mk hr hr' hs hs', sideDist_of_mul_eq_zero hr hr' hs hs' (by simp [hsn])] at hm hd
  rw [dist_mk_mk hr hr' hρ.le hρ'.le, dist_mk_mk hρ.le hρ'.le hs hs',
    sideDist_of_mul_eq_zero hr hr' hρ.le hρ'.le (by simp [hsn])] at hm
  have hge := abs_sub_le_sideDist hρ.le hρ'.le hs hs' (angDist w y)
  have h1 : sideDist κ ρ s (angDist w y) = |ρ - s| ∧ 0 < s ∧ √κ * s < π := by
    rcases h0 with rfl | h0
    · rw [zero_sub, zero_sub, abs_neg, abs_neg, abs_of_nonneg hρ.le, abs_of_nonneg hs] at hm
      rw [zero_sub, abs_neg, abs_of_nonneg hs] at hd
      have := sideDist_nonneg κ ρ s (angDist w y)
      exact ⟨by rw [abs_of_nonpos (by linarith)]; linarith, by linarith, hd⟩
    · have hq : 0 < √κ := by
        refine (sqrt_nonneg κ).lt_of_ne' fun h => ?_
        rw [h, zero_mul] at h0
        exact pi_pos.ne h0
      have h2 : ρ < r := lt_of_mul_lt_mul_left (hρ'.trans_eq h0.symm) hq.le
      have h3 : s ≤ r := le_of_mul_le_mul_left (hs'.trans_eq h0.symm) hq
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hm
      rw [abs_of_nonneg (by linarith), mul_sub, h0] at hd
      have := sideDist_nonneg κ ρ s (angDist w y)
      refine ⟨by rw [abs_of_nonneg (by linarith)]; linarith, ?_, ?_⟩
      · by_contra! h4
        nlinarith
      · rw [← h0]
        exact mul_lt_mul_of_pos_left (by linarith) hq
  obtain ⟨h1, h2, h3⟩ := h1
  refine mk_congr hρ.le hρ'.le (.inr (.inr ?_))
  rw [sideDist_eq_abs_sub_iff hρ.le hρ'.le hs hs'] at h1
  have h4 := mul_pos ((sn_pos_iff hρ.le hρ'.le).2 ⟨hρ, hρ'⟩) ((sn_pos_iff hs hs').2 ⟨h2, h3⟩)
  have h5 := pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h1).resolve_left h4.ne')
  by_contra h6
  exact (sin_pos_of_pos_of_lt_pi (half_pos ((angDist_nonneg w y).lt_of_ne' h6))
    (by linarith [angDist_le_pi w y, pi_pos])).ne' h5

/-- **A point between two points of the cone lies over a point between the base points.** Here `x`
and `y` are any base points of the two points, also if these are poles. If the distance of `x` and
`y` is at least `π`, the point lies on the ray over `x` or over `y`. -/
theorem exists_base_of_between (hr : 0 ≤ r) (hr' : √κ * r ≤ π) (hs : 0 ≤ s) (hs' : √κ * s ≤ π)
    {m : KCone κ X}
    (hm : dist (mk κ r x) m + dist m (mk κ s y) = dist (mk κ r x) (mk κ s y))
    (hd : √κ * dist (mk κ r x) (mk κ s y) < π) :
    ∃ w, m = mk κ (radius m) w ∧ angDist x w + angDist w y = angDist x y ∧
      (angDist x y = π → w = x ∨ w = y) := by
  have : Nonempty X := ⟨x⟩
  obtain ⟨w, hw⟩ := m.exists_eq_mk
  have hρ := radius_nonneg m
  have hρ' := sqrt_mul_radius_le m
  generalize radius m = ρ at hw hρ hρ'
  subst hw
  rcases hρ.eq_or_lt with h0 | hρ0
  · exact ⟨x, mk_congr hρ hρ' (.inl h0.symm), by simp, fun _ => .inl rfl⟩
  rcases hρ'.eq_or_lt with h0 | hρ1
  · exact ⟨x, mk_congr hρ hρ' (.inr (.inl h0)), by simp, fun _ => .inl rfl⟩
  by_cases h1 : r = 0 ∨ √κ * r = π
  · exact ⟨y, base_of_pole hr hr' hs hs' hρ0 hρ1 hm hd h1, by simp, fun _ => .inr rfl⟩
  by_cases h2 : s = 0 ∨ √κ * s = π
  · refine ⟨x, base_of_pole hs hs' hr hr' hρ0 hρ1 (y := x) (x := y) ?_ ?_ h2, by simp,
      fun _ => .inl rfl⟩
    · rw [add_comm, dist_comm _ (mk κ r x), dist_comm (mk κ s y) (mk κ ρ w), hm, dist_comm]
    · rwa [dist_comm]
  push Not at h1 h2
  have hr0 := hr.lt_of_ne' h1.1
  have hr1 := hr'.lt_of_ne h1.2
  have hs0 := hs.lt_of_ne' h2.1
  have hs1 := hs'.lt_of_ne h2.2
  rw [dist_mk_mk hr hr' hs hs'] at hm hd
  rw [dist_mk_mk hr hr' hρ hρ', dist_mk_mk hρ hρ' hs hs'] at hm
  have hx := angDist_mem x w
  have hy := angDist_mem w y
  have hxy := angDist_mem x y
  have ht := angDist_triangle x w y
  have h3 : angDist x y = min (angDist x w + angDist w y) π := by
    have h4 : min (angDist x w + angDist w y) π ∈ Icc 0 π :=
      ⟨le_min (add_nonneg hx.1 hy.1) pi_pos.le, min_le_right _ _⟩
    refine le_antisymm (le_min ht hxy.2) (not_lt.1 fun h5 => ?_)
    have h6 := sideDist_lt_sideDist hr0 hr1 hs0 hs1 hxy.1 h5 h4.2
    have h7 := sideDist_triangle hr hr' hρ hρ' hs hs' hx hy h4 (min_le_left _ _)
    linarith
  have h4 : angDist x w + angDist w y ≤ π := by
    by_contra! h5
    rw [min_eq_right h5.le] at h3
    have h6 := sideDist_lt_sideDist hr0 hr1 hρ0 hρ1 (show 0 ≤ π - angDist w y by linarith [hy.2])
      (by linarith) hx.2
    have h7 := sideDist_triangle (α := π - angDist w y) hr hr' hρ hρ' hs hs'
      ⟨by linarith [hy.2], by linarith [hy.1]⟩ hy ⟨pi_pos.le, le_rfl⟩ (by linarith)
    rw [h3] at hm
    linarith
  rw [min_eq_left h4] at h3
  by_cases h5 : angDist x y = π
  · rw [h5] at hm hd
    rcases angle_eq_zero hr0 hr1 hs0 hs1 hρ0 hρ1 hx.1 hy.1 (by rw [← h3, h5]) hd hm with h6 | h6
    · exact ⟨x, mk_congr hρ hρ' (.inr (.inr (by rwa [angDist_comm]))), by simp, fun _ => .inl rfl⟩
    · exact ⟨y, mk_congr hρ hρ' (.inr (.inr h6)), by simp, fun _ => .inr rfl⟩
  · exact ⟨w, rfl, h3.symm, fun h => (h5 h).elim⟩

end Between

/-! ### Shortest paths -/

/-- Over a shortest path of `AngleSpace X` between two points there is a shortest path of the cone
between two given points of the rays. -/
theorem exists_isGeodesicSegment_mk {X : Type*} [EMetricSpace X] {x y : X} (hr : 0 ≤ r)
    (hr' : √κ * r ≤ π) (hs : 0 ≤ s) (hs' : √κ * s ≤ π)
    (h : angDist x y < π → ∃ γ : ℝ → AngleSpace X,
      IsGeodesicSegment γ (toAngleSpace x) (toAngleSpace y)) :
    ∃ Γ : ℝ → KCone κ X, IsGeodesicSegment Γ (mk κ r x) (mk κ s y) := by
  rcases (angDist_le_pi x y).eq_or_lt with h0 | h0
  · exact exists_isGeodesicSegment_of_angDist_eq_pi hr hr' hs hs' h0
  obtain ⟨γ, hγ⟩ := h h0
  set L := angDist x y with hL
  have hL0 : 0 ≤ L := angDist_nonneg _ _
  obtain ⟨σ, hσ, hσ0, hσ1, -⟩ := exists_isShortestOn hγ
  rw [dist_toAngleSpace, ← hL] at hσ hσ1
  have hiso : Isometry fun t : Icc 0 L => toAngleSpace.symm (σ t) := by
    intro t u
    have h1 : dist (σ t) (σ u) = |(t : ℝ) - u| := hσ t t.2 u u.2
    have h2 : dist (σ t) (σ u) = angDist (toAngleSpace.symm (σ t)) (toAngleSpace.symm (σ u)) := rfl
    have h3 : |(t : ℝ) - u| ≤ L := abs_sub_le_iff.2
      ⟨by linarith [t.2.2, u.2.1], by linarith [u.2.2, t.2.1]⟩
    rw [← ofReal_angDist_of_lt (by rw [← h2, h1]; linarith), ← h2, h1, edist_dist, Subtype.dist_eq,
      Real.dist_eq]
  have := isGeodesicSpace_interval κ hL0
  obtain ⟨Γ, hΓ⟩ := IsGeodesicSpace.exists_isGeodesicSegment
    (mk κ r (⟨0, le_rfl, hL0⟩ : Icc 0 L)) (mk κ s (⟨L, hL0, le_rfl⟩ : Icc 0 L))
  have h4 := isometry_overPath κ hiso
  refine ⟨overPath κ hiso ∘ Γ, ?_, ?_, fun t ht u hu => ?_⟩
  · rw [Function.comp_apply, hΓ.source, overPath_mk, hσ0, Equiv.symm_apply_apply]
  · rw [Function.comp_apply, hΓ.target, overPath_mk, hσ1, Equiv.symm_apply_apply]
  · have h5 := hΓ.dist_eq t ht u hu
    rw [← h4.dist_eq, ← h4.dist_eq (mk κ r _), overPath_mk, overPath_mk, hσ0, hσ1,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h5
    exact h5

/-- A shortest path of the cone between two rays with an angle less than `π` gives a shortest path
of `AngleSpace X`. -/
theorem exists_isGeodesicSegment_toAngleSpace {X : Type*} [EMetricSpace X] {x y : X} (hr : 0 < r)
    (hr' : √κ * r < π) (hs : 0 < s) (hs' : √κ * s < π) (hxy : angDist x y < π)
    {Γ : ℝ → KCone κ X} (hΓ : IsGeodesicSegment Γ (mk κ r x) (mk κ s y)) :
    ∃ γ : ℝ → AngleSpace X, IsGeodesicSegment γ (toAngleSpace x) (toAngleSpace y) := by
  obtain ⟨γ, hγ, hl, -⟩ := exists_projection hr hr' hs hs' ((angDist_lt_iff le_rfl).1 hxy) hΓ
  have h1 := isCurveJoining_comp lipschitzWith_toAngleSpace.continuous hγ
  refine exists_isGeodesicSegment_of_eVariationOn_eq h1 (le_antisymm ?_ ?_)
  · have h2 := (lipschitzWith_toAngleSpace (X := X)).lipschitzOnWith (s := univ)
      |>.comp_eVariationOn_le (mapsTo_univ γ (Icc 0 1))
    rw [ENNReal.coe_one, one_mul, hl, ← ofReal_angDist_of_lt hxy] at h2
    rwa [edist_dist, dist_toAngleSpace]
  · have h3 := eVariationOn.edist_le (toAngleSpace ∘ γ) (s := Icc (0 : ℝ) 1)
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    rwa [Function.comp_apply, Function.comp_apply, hγ.source, hγ.target] at h3

/-- **Over a point between two base points there is a point between two points of the rays**, if the
angle of the rays is less than `π`. This is the statement on numbers. -/
theorem exists_radius_of_add_lt_pi (hr : 0 < r) (hr' : √κ * r < π) (hs : 0 < s) (hs' : √κ * s < π)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : α + β < π) :
    ∃ ρ, 0 < ρ ∧ √κ * ρ < π ∧
      sideDist κ r ρ α + sideDist κ ρ s β = sideDist κ r s (α + β) := by
  have hL : 0 ≤ α + β := add_nonneg hα hβ
  let x : Icc 0 (α + β) := ⟨0, le_rfl, hL⟩
  let y : Icc 0 (α + β) := ⟨α + β, hL, le_rfl⟩
  let w : Icc 0 (α + β) := ⟨α, hα, by linarith⟩
  have hbd : α + β - 0 ≤ π := by linarith
  have hxy : angDist x y = α + β := by
    rw [angDist_Icc hbd, zero_sub, abs_neg, abs_of_nonneg hL]
  have hxw : angDist x w = α := by rw [angDist_Icc hbd, zero_sub, abs_neg, abs_of_nonneg hα]
  have hwy : angDist w y = β := by
    rw [angDist_Icc hbd, abs_of_nonpos (by linarith)]; ring
  have := isGeodesicSpace_interval κ hL
  obtain ⟨Γ, hΓ⟩ := IsGeodesicSpace.exists_isGeodesicSegment (mk κ r x) (mk κ s y)
  obtain ⟨γ, hγ, -, h1⟩ := exists_projection hr hr' hs hs'
    ((angDist_lt_iff le_rfl).1 (by rwa [hxy])) hΓ
  obtain ⟨t, ht, htw⟩ : ∃ t ∈ Icc (0 : ℝ) 1, γ t = w := by
    have h2 : ContinuousOn (fun t => ((γ t : Icc 0 (α + β)) : ℝ)) (Icc 0 1) :=
      continuous_subtype_val.comp_continuousOn hγ.continuousOn
    obtain ⟨t, ht, h3⟩ := intermediate_value_Icc zero_le_one h2
      (show α ∈ Icc _ _ by rw [hγ.source, hγ.target]; exact w.2)
    exact ⟨t, ht, Subtype.ext h3⟩
  have h2 := hΓ.dist_add_dist ht
  have h3 := h1 t ht
  rw [htw] at h3
  have hρ := radius_nonneg (Γ t)
  have hρ' := sqrt_mul_radius_le (Γ t)
  rw [h3] at h2
  rw [dist_mk_mk hr.le hr'.le hρ hρ', dist_mk_mk hρ hρ' hs.le hs'.le,
    dist_mk_mk hr.le hr'.le hs.le hs'.le, hxw, hwy, hxy] at h2
  have h4 : sideDist κ r s (α + β) < sideDist κ r s π :=
    sideDist_lt_sideDist hr hr' hs hs' hL h le_rfl
  have h5 := sideDist_le_add hr.le hr'.le hs.le hs'.le π
  refine ⟨radius (Γ t), hρ.lt_of_ne' fun h0 => ?_, hρ'.lt_of_ne fun h0 => ?_, h2⟩
  · rw [h0, sideDist_of_mul_eq_zero hr.le hr'.le le_rfl (by simp [pi_pos.le]) (by simp),
      sideDist_of_mul_eq_zero le_rfl (by simp [pi_pos.le]) hs.le hs'.le (by simp), sub_zero,
      zero_sub, abs_neg, abs_of_pos hr, abs_of_pos hs] at h2
    linarith
  · have hsn : curvatureSine κ (radius (Γ t)) = 0 := (sn_eq_zero_iff hρ hρ').2 (.inr h0)
    have hq : 0 < √κ := by
      refine (sqrt_nonneg κ).lt_of_ne' fun h => ?_
      rw [h, zero_mul] at h0
      exact pi_pos.ne h0
    have h6 : r < radius (Γ t) := lt_of_mul_lt_mul_left (hr'.trans_eq h0.symm) hq.le
    have h7 : s < radius (Γ t) := lt_of_mul_lt_mul_left (hs'.trans_eq h0.symm) hq.le
    rw [sideDist_of_mul_eq_zero hr.le hr'.le hρ hρ' (by simp [hsn]),
      sideDist_of_mul_eq_zero hρ hρ' hs.le hs'.le (by simp [hsn]), abs_of_neg (by linarith),
      abs_of_pos (by linarith)] at h2
    rcases le_total (√κ * (r + s)) π with h8 | h8
    · have h9 : r + s ≤ radius (Γ t) := le_of_mul_le_mul_left (h8.trans_eq h0.symm) hq
      linarith
    · rw [sideDist_pi_of_pi_le (sqrt_pos.1 hq) hr'.le hs'.le h8, ← eq_pi_div_sqrt h0] at h4
      linarith

end TopComb.ConeCurvature
