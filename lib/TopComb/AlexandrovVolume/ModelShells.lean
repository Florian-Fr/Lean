module

public import TopComb.LengthSpaces.ComparisonAngle
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Curvature.Sturm

/-!
# Estimates for thin spherical shells in the model planes

Consider points at distance about `s` from a point `p` in a plane of curvature `κ`, and points at
distance about `s'` in a plane of curvature `κ'`. Move each point of the first kind to the second
plane, on the ray with the same direction, such that the radius `s + x` becomes `s' + l * x` with
`l = sn_κ'(s') / sn_κ(s)`. Then small distances are multiplied by about `l`, in the direction of the
radius and orthogonal to it. `exists_shell_estimate` states this as an inequality between
distances, for a map that does not decrease the angles at `p`. The law of cosines is used in the
form `hav c = hav (a - b) + sn a * sn b * S`, where `S` is the square of the sine of half the angle.
-/

@[expose] public section

open Real Set Filter TauCeti TopComb.LengthSpaces
open scoped Topology

namespace TopComb.AlexandrovVolume

variable {κ κ' : ℝ}

/-- Near `0` the model sine is almost the identity. -/
theorem exists_forall_curvatureSine_bounds (κ : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ t ∈ Icc 0 δ, (1 - η) * t ≤ curvatureSine κ t ∧ curvatureSine κ t ≤ (1 + η) * t := by
  have h := (tendsto_curvatureSine_div_zero κ).eventually
    (Ioo_mem_nhds (show 1 - η < 1 by linarith) (show 1 < 1 + η by linarith))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
  obtain ⟨δ, hδ, h⟩ := h
  refine ⟨δ / 2, half_pos hδ, fun t ht => ?_⟩
  rcases ht.1.eq_or_lt with rfl | h0
  · simp
  have := h (y := t) (by rw [dist_zero_right, norm_of_nonneg h0.le]; linarith [ht.2]) h0.ne'
  rw [lt_div_iff₀ h0, div_lt_iff₀ h0] at this
  exact ⟨this.1.le, this.2.le⟩

/-- If the model sine of half of `d` is at most `m` times that of half of `d'`, and `d'` is small,
then `d ≤ K * d'` for every constant `K > m`. -/
theorem exists_forall_le_mul_of_curvatureSine_le (κ κ' : ℝ) {m K : ℝ} (hm : 0 < m) (hmK : m < K) :
    ∃ δ > 0, ∀ d d' : ℝ, 0 ≤ d → √κ * d ≤ π → 0 ≤ d' → d' < δ →
      curvatureSine κ (d / 2) ≤ m * curvatureSine κ' (d' / 2) → d ≤ K * d' := by
  set η := (K - m) / (K + m) with hη'
  have hKm : 0 < K + m := by linarith
  have hη : 0 < η := div_pos (by linarith) hKm
  have hη1 : η < 1 := (div_lt_one hKm).2 (by linarith)
  have hηm : m * (1 + η) = K * (1 - η) := by rw [hη']; field_simp; ring
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_forall_curvatureSine_bounds κ hη
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_forall_curvatureSine_bounds κ' hη
  refine ⟨min (2 * δ₂) (δ₁ / K), lt_min (by positivity) (div_pos hδ₁ (hm.trans hmK)),
    fun d d' hd hdπ hd' hδ h => ?_⟩
  have h2 := (h₂ (d' / 2) ⟨by positivity, by linarith [hδ.trans_le (min_le_left _ _)]⟩).2
  have h3 : d' * K < δ₁ := (lt_div_iff₀ (hm.trans hmK)).1 (hδ.trans_le (min_le_right _ _))
  have h4 : curvatureSine κ (d / 2) ≤ (1 - η) * (K * (d' / 2)) := by
    refine h.trans ((mul_le_mul_of_nonneg_left h2 hm.le).trans_eq ?_)
    linear_combination (d' / 2) * hηm
  have h5 : d / 2 ≤ δ₁ := by
    by_contra! hlt
    have h6 := sn_le_sn hδ₁.le hlt.le (κ := κ) (by linarith)
    have h7 := (h₁ δ₁ ⟨hδ₁.le, le_rfl⟩).1
    have h8 : (1 - η) * (K * (d' / 2)) < (1 - η) * δ₁ :=
      mul_lt_mul_of_pos_left (by linarith) (by linarith)
    linarith
  have h6 := (h₁ (d / 2) ⟨by positivity, h5⟩).1.trans h4
  have := le_of_mul_le_mul_left h6 (by linarith)
  linarith

/-- The comparison of the squares of the model sines of half of the distances. -/
theorem curvatureSine_half_le_of_hav_le {m d d' : ℝ} (hm : 0 ≤ m) (hd' : 0 ≤ d')
    (hdπ' : √κ' * d' ≤ π) (h : hav κ d ≤ m ^ 2 * hav κ' d') :
    curvatureSine κ (d / 2) ≤ m * curvatureSine κ' (d' / 2) := by
  refine le_of_sq_le_sq (by rwa [mul_pow]) (mul_nonneg hm (sn_nonneg (by positivity) ?_))
  linarith [pi_pos]

/-- **Thin shells in two model planes.** Let `s`, `s'` be radii with `sn_κ(s) < K * sn_κ'(s')`, and
put `l = sn_κ'(s') / sn_κ(s)`. For points with radii `s + x`, `s + y` and a distance `d` in the
plane of curvature `κ`, and points with radii `s' + l * x`, `s' + l * y`, an angle that is not
smaller, and a small distance `d'` in the plane of curvature `κ'`, one has `d ≤ K * d'`, if `x` and
`y` are small. -/
theorem exists_shell_estimate {s s' K : ℝ} (hs : 0 < curvatureSine κ s)
    (hs' : 0 < curvatureSine κ' s') (hK : curvatureSine κ s < K * curvatureSine κ' s') :
    ∃ h₀ > 0, ∃ δ > 0, ∀ x ∈ Ico 0 h₀, ∀ y ∈ Ico 0 h₀, ∀ S d d' : ℝ, 0 ≤ S → 0 ≤ d → √κ * d ≤ π →
      0 ≤ d' → √κ' * d' ≤ π → d' < δ →
      hav κ d ≤ hav κ (x - y) + curvatureSine κ (s + x) * curvatureSine κ (s + y) * S →
      hav κ' (curvatureSine κ' s' / curvatureSine κ s * (x - y)) +
        curvatureSine κ' (s' + curvatureSine κ' s' / curvatureSine κ s * x) *
        curvatureSine κ' (s' + curvatureSine κ' s' / curvatureSine κ s * y) * S ≤ hav κ' d' →
      d ≤ K * d' := by
  set l := curvatureSine κ' s' / curvatureSine κ s with hl'
  have hl : 0 < l := div_pos hs' hs
  have hlK : 1 / l < K := by rw [hl', one_div_div, div_lt_iff₀ hs']; exact hK
  obtain ⟨m, hm, hmK⟩ := exists_between hlK
  have hm0 : 0 < m := (one_div_pos.2 hl).trans hm
  have hsm : curvatureSine κ s < m * curvatureSine κ' s' := by
    rwa [hl', one_div_div, div_lt_iff₀ hs'] at hm
  -- The factor of the distances orthogonal to the radius.
  have h1 : ∀ᶠ x in 𝓝 (0 : ℝ), curvatureSine κ (s + x) < m * curvatureSine κ' (s' + l * x) ∧
      0 < curvatureSine κ (s + x) ∧ 0 < curvatureSine κ' (s' + l * x) := by
    have c (μ : ℝ) := (contDiff_curvatureSine μ).continuous
    have c1 : Continuous fun x => curvatureSine κ (s + x) := (c κ).comp' (by fun_prop)
    have c2 : Continuous fun x => curvatureSine κ' (s' + l * x) := (c κ').comp' (by fun_prop)
    refine (c1.continuousAt.eventually_lt (c2.const_mul m).continuousAt (by simpa)).and
      ((c1.continuousAt.eventually_const_lt (by simpa)).and
        (c2.continuousAt.eventually_const_lt (by simpa)))
  obtain ⟨h₁, hh₁, h1⟩ := Metric.eventually_nhds_iff.1 h1
  -- The factor of the distances in the direction of the radius.
  set η := (m - 1 / l) / (m + 1 / l) with hη'
  have hml : 0 < m + 1 / l := by positivity
  have hη : 0 < η := div_pos (by linarith) hml
  have hηm : (1 + η) = m * (1 - η) * l := by rw [hη']; field_simp; ring
  obtain ⟨δ₁, hδ₁, H₁⟩ := exists_forall_curvatureSine_bounds κ hη
  obtain ⟨δ₂, hδ₂, H₂⟩ := exists_forall_curvatureSine_bounds κ' hη
  have h2 (u : ℝ) (hu : |u| ≤ δ₁) (hu' : |u| ≤ δ₂ / l) : hav κ u ≤ m ^ 2 * hav κ' (l * u) := by
    have h0 := abs_nonneg u
    rw [← hav_abs κ u, ← hav_abs κ' (l * u), abs_mul, abs_of_pos hl, hav, hav, ← mul_pow]
    rw [le_div_iff₀ hl] at hu'
    have h3 := (H₁ (|u| / 2) ⟨by positivity, by linarith⟩)
    have h4 := (H₂ (l * |u| / 2) ⟨by positivity, by nlinarith⟩).1
    have hη1 : η < 1 := (div_lt_one hml).2 (by linarith [one_div_pos.2 hl])
    refine pow_le_pow_left₀ ((mul_nonneg (by linarith) (by positivity)).trans h3.1)
      (h3.2.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h4 hm0.le))) 2
    exact le_of_eq (by linear_combination (|u| / 2) * hηm)
  obtain ⟨δ, hδ, H⟩ := exists_forall_le_mul_of_curvatureSine_le κ κ' hm0 hmK
  refine ⟨min h₁ (min δ₁ (δ₂ / l)), by positivity, δ, hδ,
    fun x hx y hy S d d' hS hd hdπ hd' hdπ' hδ' hle hle' =>
      H d d' hd hdπ hd' hδ' (curvatureSine_half_le_of_hav_le hm0.le hd' hdπ' ?_)⟩
  have hxy : |x - y| ≤ min δ₁ (δ₂ / l) := by
    have := hx.2.trans_le (min_le_right _ _)
    have := hy.2.trans_le (min_le_right _ _)
    rw [abs_le]
    constructor <;> linarith [hx.1, hy.1]
  have hx1 := h1 (y := x) (by
    rw [dist_zero_right, norm_of_nonneg hx.1]; exact hx.2.trans_le (min_le_left _ _))
  have hy1 := h1 (y := y) (by
    rw [dist_zero_right, norm_of_nonneg hy.1]; exact hy.2.trans_le (min_le_left _ _))
  have h3 := h2 (x - y) (hxy.trans (min_le_left _ _)) (hxy.trans (min_le_right _ _))
  have h4 := mul_le_mul hx1.1.le hy1.1.le hy1.2.1.le (mul_nonneg hm0.le hx1.2.2.le)
  have h5 := mul_le_mul_of_nonneg_right h4 hS
  have h6 := mul_le_mul_of_nonneg_left hle' (sq_nonneg m)
  linarith

/-- A rescaling of the argument is a change of the curvature. -/
theorem curvatureSine_mul_eq (κ : ℝ) {l : ℝ} (hl : l ≠ 0) (t : ℝ) :
    curvatureSine κ (l * t) = l * curvatureSine (κ * l ^ 2) t := by
  rw [← curvatureSine_div_sq_mul, mul_div_cancel_right₀ _ (pow_ne_zero 2 hl)]

/-- For `κ ≤ 0` the model sine satisfies `sn (l t) ≤ l sn t` for `0 ≤ l ≤ 1`. -/
theorem curvatureSine_mul_le (hκ : κ ≤ 0) {l t : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 1) (ht : 0 ≤ t) :
    curvatureSine κ (l * t) ≤ l * curvatureSine κ t := by
  rcases hl.eq_or_lt with rfl | hl
  · simp
  rw [curvatureSine_mul_eq κ hl.ne']
  refine mul_le_mul_of_nonneg_left (curvatureSine_le_curvatureSine_of_ge ?_ ht fun h => ?_) hl.le
  · nlinarith [pow_le_one₀ (n := 2) hl.le hl1]
  · exact absurd h (mul_nonpos_of_nonpos_of_nonneg hκ (sq_nonneg l)).not_gt

/-- For `κ ≤ 0` and `0 ≤ l ≤ 1` the quotient `sn (l t) / sn t` decreases in `t`. -/
theorem curvatureSine_mul_mul_le (hκ : κ ≤ 0) {l t R : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 1) (ht : 0 ≤ t)
    (htR : t ≤ R) : curvatureSine κ (l * R) * curvatureSine κ t ≤
      curvatureSine κ (l * t) * curvatureSine κ R := by
  rcases hl.eq_or_lt with rfl | hl
  · simp
  rw [curvatureSine_mul_eq κ hl.ne', curvatureSine_mul_eq κ hl.ne']
  have h0 : κ * l ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hκ (sq_nonneg l)
  have h := sn_mul_sn_le (μ := κ) (κ := κ * l ^ 2) (by nlinarith [pow_le_one₀ (n := 2) hl.le hl1])
    ht htR (by rw [sqrt_eq_zero_of_nonpos h0, zero_mul]; exact pi_pos)
  nlinarith [mul_le_mul_of_nonneg_left h hl.le]

/-- **Homotheties in a model plane of curvature `κ ≤ 0`.** If two points with radii `a, b ≤ R` are
moved to the radii `l a`, `l b` and the angle does not become smaller, then the distance is
multiplied at least by `sn (l R) / sn R`. -/
theorem curvatureSine_div_mul_le (hκ : κ ≤ 0) {l R a b d d' S : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 1)
    (hR : 0 < R) (ha : 0 ≤ a) (haR : a ≤ R) (hb : 0 ≤ b) (hbR : b ≤ R) (hS : 0 ≤ S) (hd : 0 ≤ d)
    (hd' : 0 ≤ d')
    (h : hav κ d ≤ hav κ (a - b) + curvatureSine κ a * curvatureSine κ b * S)
    (h' : hav κ (l * a - l * b) + curvatureSine κ (l * a) * curvatureSine κ (l * b) * S ≤
      hav κ d') : curvatureSine κ (l * R) / curvatureSine κ R * d ≤ d' := by
  have h0 : √κ = 0 := sqrt_eq_zero_of_nonpos hκ
  have hbd (t : ℝ) : √κ * t ≤ π := by rw [h0, zero_mul]; exact pi_pos.le
  have hsR : 0 < curvatureSine κ R := sn_pos hR (by rw [h0, zero_mul]; exact pi_pos)
  set c := curvatureSine κ (l * R) / curvatureSine κ R with hc'
  have hc : 0 ≤ c := div_nonneg (sn_nonneg (by positivity) (hbd _)) hsR.le
  have hc1 : c ≤ 1 := by
    rw [hc', div_le_one hsR]
    exact (curvatureSine_mul_le hκ hl hl1 hR.le).trans (mul_le_of_le_one_left hsR.le hl1)
  have key {t : ℝ} (ht : 0 ≤ t) (htR : t ≤ R) : c * curvatureSine κ t ≤
      curvatureSine κ (l * t) := by
    rw [hc', div_mul_eq_mul_div, div_le_iff₀ hsR]
    exact curvatureSine_mul_mul_le hκ hl hl1 ht htR
  have hsn {t : ℝ} (ht : 0 ≤ t) : 0 ≤ curvatureSine κ t := sn_nonneg ht (hbd _)
  have h1 : c ^ 2 * hav κ (a - b) ≤ hav κ (l * a - l * b) := by
    rw [← mul_sub, ← hav_abs κ (a - b), ← hav_abs κ (l * (a - b)), abs_mul, abs_of_nonneg hl, hav,
      hav, ← mul_pow, mul_div_assoc]
    have h0 := abs_nonneg (a - b)
    refine pow_le_pow_left₀ (mul_nonneg hc (hsn (by positivity))) (key (by positivity) ?_) 2
    have : |a - b| ≤ R := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  have h2 : c ^ 2 * (curvatureSine κ a * curvatureSine κ b * S) ≤
      curvatureSine κ (l * a) * curvatureSine κ (l * b) * S := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul (key ha haR) (key hb hbR)
      (mul_nonneg hc (hsn hb)) (hsn (mul_nonneg hl ha))) hS
    linarith
  have h3 : hav κ (c * d) ≤ hav κ d' := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left h (sq_nonneg c)).trans (by linarith))
    rw [hav, hav, ← mul_pow, mul_div_assoc]
    exact pow_le_pow_left₀ (hsn (by positivity)) (curvatureSine_mul_le hκ hc hc1 (by positivity)) 2
  exact (hav_le_hav_iff (by positivity) hd' (hbd _) (hbd _)).1 h3

end TopComb.AlexandrovVolume
