module

public import TopComb.MetricCones.Topology
public import TopComb.LengthSpaces.Midpoints
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Sectors of the model planes

The cone over an interval of length less than `π` is a convex sector in the plane of curvature `κ`.
It is a geodesic space (`KCone.isGeodesicSpace_Icc`): the midpoint of two points with polar
coordinates `(r, 0)` and `(s, θ)` is found by vector addition (`exists_sector_midpoint`), and a
complete space with midpoints is geodesic.
-/

@[expose] public section

open Real Set TauCeti TopComb.LengthSpaces

namespace TopComb.MetricCones

variable {κ r s θ : ℝ}

/-- Every point of the model surface has a radius. -/
theorem exists_cs_sn_eq {A B : ℝ} (hB : 0 ≤ B) (hA : κ ≤ 0 → 0 < A) (h : A ^ 2 + κ * B ^ 2 = 1) :
    ∃ ρ, 0 ≤ ρ ∧ √κ * ρ ≤ π ∧ curvatureCosine κ ρ = A ∧ curvatureSine κ ρ = B := by
  rcases lt_trichotomy 0 κ with hκ | rfl | hκ
  · have h0 := sqrt_pos.2 hκ
    have hA1 : A ^ 2 ≤ 1 := by nlinarith [mul_nonneg hκ.le (sq_nonneg B)]
    have hA3 := abs_le.1 ((sq_le_one_iff_abs_le_one A).1 hA1)
    refine ⟨arccos A / √κ, div_nonneg (arccos_nonneg A) h0.le, ?_, ?_, ?_⟩
    · rw [mul_div_cancel₀ _ h0.ne']; exact arccos_le_pi A
    · rw [curvatureCosine_of_pos hκ, mul_div_cancel₀ _ h0.ne', cos_arccos hA3.1 hA3.2]
    · rw [curvatureSine_of_pos hκ, mul_div_cancel₀ _ h0.ne', sin_arccos,
        show 1 - A ^ 2 = κ * B ^ 2 by linarith, sqrt_mul hκ.le, sqrt_sq hB,
        mul_div_cancel_left₀ _ h0.ne']
  · refine ⟨B, hB, by simp [pi_pos.le], ?_, by simp⟩
    have := hA le_rfl
    rw [curvatureCosine_zero_left]
    nlinarith
  · have h0 := sqrt_pos.2 (neg_pos.2 hκ)
    refine ⟨arsinh (√(-κ) * B) / √(-κ), div_nonneg (arsinh_nonneg_iff.2 (by positivity)) h0.le,
      by rw [sqrt_eq_zero_of_nonpos hκ.le, zero_mul]; exact pi_pos.le, ?_, ?_⟩
    · rw [curvatureCosine_of_neg hκ, mul_div_cancel₀ _ h0.ne', cosh_arsinh, mul_pow,
        sq_sqrt (neg_pos.2 hκ).le, show 1 + -κ * B ^ 2 = A ^ 2 by linarith, sqrt_sq (hA hκ.le).le]
    · rw [curvatureSine_of_neg hκ, mul_div_cancel₀ _ h0.ne', sinh_arsinh,
        mul_div_cancel_left₀ _ h0.ne']

/-- The direction of the sum of two vectors of lengths `a`, `b` with the angle `θ < π` lies between
their directions. -/
private theorem exists_sum_direction {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : 0 ≤ θ)
    (hθ' : θ < π) : ∃ R φ : ℝ, 0 ≤ R ∧ φ ∈ Icc 0 θ ∧ R * cos φ = a + b * cos θ ∧
      R * cos (θ - φ) = a * cos θ + b ∧ R ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b * cos θ := by
  let z : ℂ := ⟨a + b * cos θ, b * sin θ⟩
  have h1 : ‖z‖ * cos z.arg = a + b * cos θ := Complex.norm_mul_cos_arg z
  have h2 : ‖z‖ * sin z.arg = b * sin θ := Complex.norm_mul_sin_arg z
  have h3 : ‖z‖ ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b * cos θ := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    linear_combination b ^ 2 * sin_sq_add_cos_sq θ
  have hs := sin_nonneg_of_nonneg_of_le_pi hθ hθ'.le
  have h4 : 0 ≤ z.arg := Complex.arg_nonneg_iff.2 (mul_nonneg hb hs)
  have h5 : ‖z‖ * cos (θ - z.arg) = a * cos θ + b := by
    rw [cos_sub]
    linear_combination cos θ * h1 + sin θ * h2 + b * sin_sq_add_cos_sq θ
  have h6 : ‖z‖ * sin (θ - z.arg) = a * sin θ := by
    rw [sin_sub]
    linear_combination sin θ * h1 - cos θ * h2
  rcases (norm_nonneg z).eq_or_lt with h0 | h0
  · refine ⟨‖z‖, 0, norm_nonneg z, ⟨le_rfl, hθ⟩, ?_, ?_, h3⟩
    · rw [← h1, ← h0, zero_mul, zero_mul]
    · rw [← h5, ← h0, zero_mul, zero_mul]
  · refine ⟨‖z‖, z.arg, norm_nonneg z, ⟨h4, ?_⟩, h1, h5, h3⟩
    by_contra! h7
    have h8 : 0 ≤ sin (θ - z.arg) := by
      refine nonneg_of_mul_nonneg_right ?_ h0
      rw [h6]; exact mul_nonneg ha hs
    have h9 : θ - z.arg = -π := by
      refine le_antisymm ?_ (by linarith [Complex.arg_le_pi z])
      by_contra! h10
      exact (sin_neg_of_neg_of_neg_pi_lt (sub_neg.2 h7) h10).not_ge h8
    have h10 : θ = 0 := by linarith [Complex.arg_le_pi z]
    rw [show z.arg = π by linarith, cos_pi, h10, cos_zero] at h1
    linarith

/-- **Midpoints in a sector.** Two points of the plane of curvature `κ` with polar coordinates
`(r, 0)` and `(s, θ)`, `θ < π`, have a midpoint `(ρ, φ)` with `0 ≤ φ ≤ θ`. -/
theorem exists_sector_midpoint (hr : 0 ≤ r) (hr' : √κ * r ≤ π) (hs : 0 ≤ s) (hs' : √κ * s ≤ π)
    (hθ : 0 ≤ θ) (hθ' : θ < π) : ∃ ρ φ : ℝ, 0 ≤ ρ ∧ √κ * ρ ≤ π ∧ φ ∈ Icc 0 θ ∧
      sideDist κ r ρ φ = sideDist κ r s θ / 2 ∧ sideDist κ ρ s (θ - φ) = sideDist κ r s θ / 2 := by
  have hm : 0 ≤ (r + s) / 2 := by positivity
  have hm' : √κ * ((r + s) / 2) ≤ π := by linarith
  -- one of the points is a pole
  by_cases h0 : curvatureSine κ r * curvatureSine κ s = 0
  · rw [sideDist_of_mul_eq_zero hr hr' hs hs' (by rw [h0, zero_mul])]
    have e1 : |r - (r + s) / 2| = |r - s| / 2 := by
      rw [show r - (r + s) / 2 = (r - s) / 2 by ring, abs_div, abs_two]
    have e2 : |(r + s) / 2 - s| = |r - s| / 2 := by
      rw [show (r + s) / 2 - s = (r - s) / 2 by ring, abs_div, abs_two]
    rcases mul_eq_zero.1 h0 with h0 | h0
    · refine ⟨(r + s) / 2, θ, hm, hm', ⟨hθ, le_rfl⟩, ?_, ?_⟩
      · rw [sideDist_of_mul_eq_zero hr hr' hm hm' (by rw [h0, zero_mul, zero_mul]), e1]
      · rw [sideDist_of_mul_eq_zero hm hm' hs hs' (by simp), e2]
    · refine ⟨(r + s) / 2, 0, hm, hm', ⟨le_rfl, hθ⟩, ?_, ?_⟩
      · rw [sideDist_of_mul_eq_zero hr hr' hm hm' (by simp), e1]
      · rw [sideDist_of_mul_eq_zero hm hm' hs hs' (by rw [h0, mul_zero, zero_mul]), e2]
  -- otherwise the points are not antipodal
  have hsr : 0 < curvatureSine κ r :=
    (sn_nonneg hr hr').lt_of_ne fun h => h0 (by rw [← h, zero_mul])
  have hss : 0 < curvatureSine κ s :=
    (sn_nonneg hs hs').lt_of_ne fun h => h0 (by rw [← h, mul_zero])
  obtain ⟨hr0, hr1⟩ := (sn_pos_iff hr hr').1 hsr
  obtain ⟨hs0, hs1⟩ := (sn_pos_iff hs hs').1 hss
  have hD0 := sideDist_nonneg κ r s θ
  have hD : √κ * sideDist κ r s θ < π := by
    rcases (sqrt_nonneg κ).eq_or_lt with h | h
    · rw [← h, zero_mul]; exact pi_pos
    · exact (mul_lt_mul_of_pos_left (sideDist_lt_sideDist hr0 hr1 hs0 hs1 hθ hθ' le_rfl) h).trans_le
        (sqrt_mul_sideDist_le _ _ _ _)
  have hcos := cs_sideDist hr hr' hs hs' θ
  have hsq := sideDist_zero_curvature_sq hr hs θ
  generalize hDD : sideDist κ r s θ = D at *
  have hc : 0 < curvatureCosine κ (D / 2) := cs_pos (by positivity) (by linarith)
  have hcD : curvatureCosine κ D = 2 * curvatureCosine κ (D / 2) ^ 2 - 1 := by
    have h1 := cs_add κ (D / 2) (D / 2)
    rw [add_halves] at h1
    linear_combination h1 - curvatureCosine_sq_add_mul_curvatureSine_sq κ (D / 2)
  obtain ⟨R, φ, hR, hφ, h1, h2, h3⟩ := exists_sum_direction hsr.le hss.le hθ hθ'
  generalize hcc : curvatureCosine κ (D / 2) = c at *
  have hr2 := curvatureCosine_sq_add_mul_curvatureSine_sq κ r
  have hs2 := curvatureCosine_sq_add_mul_curvatureSine_sq κ s
  have hpos : κ ≤ 0 → 0 < (curvatureCosine κ r + curvatureCosine κ s) / (2 * c) := by
    intro hκ
    have h4 {x : ℝ} (hx : 0 ≤ x) : 0 < curvatureCosine κ x :=
      cs_pos hx (by rw [sqrt_eq_zero_of_nonpos hκ, zero_mul]; positivity)
    have := h4 hr; have := h4 hs
    positivity
  obtain ⟨ρ, hρ, hρ', hcρ, hsρ⟩ := exists_cs_sn_eq (κ := κ) (B := R / (2 * c)) (by positivity) hpos
    (by
      field_simp
      rw [h3]
      linear_combination hr2 + hs2 + 2 * hcos.symm + 2 * hcD)
  refine ⟨ρ, φ, hρ, hρ', hφ, ?_, ?_⟩
  · rcases eq_or_ne κ 0 with rfl | hκ
    · rw [← sq_eq_sq₀ (sideDist_nonneg _ _ _ _) (by positivity),
        sideDist_zero_curvature_sq hr hρ, div_pow, ← hDD, hsq]
      simp only [curvatureCosine_zero_left, curvatureSine_zero_left] at hcc hsρ h1 h3
      rw [hsρ, ← hcc]
      linear_combination h3 / 4 - r * h1
    · refine eq_of_cs_eq hκ (sideDist_nonneg _ _ _ _) (by positivity) (sqrt_mul_sideDist_le _ _ _ _)
        (by linarith) ?_
      rw [cs_sideDist hr hr' hρ hρ', hcρ, hsρ, hcc]
      field_simp
      linear_combination hr2 + κ * curvatureSine κ r * h1 - hcos + hcD
  · rcases eq_or_ne κ 0 with rfl | hκ
    · rw [← sq_eq_sq₀ (sideDist_nonneg _ _ _ _) (by positivity),
        sideDist_zero_curvature_sq hρ hs, div_pow, ← hDD, hsq]
      simp only [curvatureCosine_zero_left, curvatureSine_zero_left] at hcc hsρ h2 h3
      rw [hsρ, ← hcc]
      linear_combination h3 / 4 - s * h2
    · refine eq_of_cs_eq hκ (sideDist_nonneg _ _ _ _) (by positivity) (sqrt_mul_sideDist_le _ _ _ _)
        (by linarith) ?_
      rw [cs_sideDist hρ hρ' hs hs', hcρ, hsρ, hcc]
      field_simp
      linear_combination hs2 + κ * curvatureSine κ s * h2 - hcos + hcD

theorem angDist_Icc {a b : ℝ} (h : b - a ≤ π) (x y : Icc a b) :
    angDist x y = |(x : ℝ) - y| := by
  have : |(x : ℝ) - y| ≤ b - a := abs_sub_le_iff.2
    ⟨by linarith [x.2.2, y.2.1], by linarith [x.2.1, y.2.2]⟩
  exact angDist_eq_dist (this.trans h)

namespace KCone

/-- **Sectors are geodesic spaces**: the cone over a compact interval of length less than `π`.
-/
theorem isGeodesicSpace_Icc (κ : ℝ) {a b : ℝ} (hab : a ≤ b) (h : b - a < π) :
    IsGeodesicSpace (KCone κ (Icc a b)) := by
  have : Nonempty (Icc a b) := ⟨⟨a, le_rfl, hab⟩⟩
  refine isGeodesicSpace_of_exists_midpoint fun p q => ?_
  -- midpoints, for ordered angles
  have key (r s : ℝ) (x y : Icc a b) (hr : 0 ≤ r) (hr' : √κ * r ≤ π) (hs : 0 ≤ s)
      (hs' : √κ * s ≤ π) (hxy : x ≤ y) : ∃ m, dist (mk κ r x) m = dist (mk κ r x) (mk κ s y) / 2 ∧
        dist m (mk κ s y) = dist (mk κ r x) (mk κ s y) / 2 := by
    have hxy' : (x : ℝ) ≤ y := hxy
    obtain ⟨ρ, φ, hρ, hρ', hφ, h1, h2⟩ := exists_sector_midpoint hr hr' hs hs'
      (sub_nonneg.2 hxy') (by linarith [x.2.1, y.2.2])
    let z : Icc a b := ⟨x + φ, by linarith [x.2.1, hφ.1], by linarith [y.2.2, hφ.2]⟩
    have e1 : angDist x z = φ := by
      rw [angDist_Icc h.le, abs_sub_comm, abs_of_nonneg] <;> simp [z, hφ.1]
    have e2 : angDist z y = y - x - φ := by
      rw [angDist_Icc h.le, abs_sub_comm, abs_of_nonneg]
      · simp only [z]; ring
      · simp only [z]; linarith [hφ.2]
    have e3 : angDist x y = y - x := by
      rw [angDist_Icc h.le, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hxy')]
    exact ⟨mk κ ρ z, by rw [dist_mk_mk hr hr' hρ hρ', dist_mk_mk hr hr' hs hs', e1, e3, h1],
      by rw [dist_mk_mk hρ hρ' hs hs', dist_mk_mk hr hr' hs hs', e2, e3, h2]⟩
  obtain ⟨x, hx⟩ := p.exists_eq_mk
  obtain ⟨y, hy⟩ := q.exists_eq_mk
  rw [hx, hy]
  rcases le_total x y with hxy | hxy
  · obtain ⟨m, h1, h2⟩ := key _ _ x y (radius_nonneg p) (sqrt_mul_radius_le p) (radius_nonneg q)
      (sqrt_mul_radius_le q) hxy
    exact ⟨m, h1.le, h2.le⟩
  · obtain ⟨m, h1, h2⟩ := key _ _ y x (radius_nonneg q) (sqrt_mul_radius_le q) (radius_nonneg p)
      (sqrt_mul_radius_le p) hxy
    exact ⟨m, by rw [dist_comm, h2, dist_comm], by rw [dist_comm, h1, dist_comm]⟩

end KCone

end TopComb.MetricCones
