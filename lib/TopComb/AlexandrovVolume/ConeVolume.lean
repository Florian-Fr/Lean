module

public import TopComb.AlexandrovVolume.BishopGromov
public import TopComb.MetricCones.SpaceForms
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TopComb.AlexandrovVolume.MonotoneRatios
import TopComb.AlexandrovVolume.Shells
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Curvature.Sturm

/-!
# The volume of balls in cones and in spaces of constant curvature

Let `Y` be a metric space, and let `KCone κ Y` be the cone of curvature `κ` over `Y`. If the unit
ball about the apex of the Euclidean cone `KCone 0 Y` has finite `n`-dimensional volume `v`, then
the ball of radius `r` about the apex of `KCone κ Y` has the volume `n * v * ∫ sn_κ(t) ^ (n - 1)`,
where the integral is over `0 ≤ t ≤ r`, and `t ≤ π / √κ` if `κ > 0` (`KCone.measure_ball_apex`).

For the unit sphere `Y` of a Euclidean space `E` of dimension `n` the cone is the space of constant
curvature `κ` and dimension `n`: Euclidean space, a sphere, or a hyperbolic space. So the number
`modelVolume κ n r`, the volume of a ball of radius `r` in this space, is
`n ω_n ∫ sn_κ(t) ^ (n - 1)` with the volume `ω_n` of the unit ball of `ℝⁿ` (`modelVolume_eq`,
`measure_ball_apex_angSphere`). This gives the inequality of Bishop and Gromov in the form of D.
Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Theorem 10.6.6:
`IsAlexandrov.antitoneOn_measure_ball_div_model`.

## Proof

The point with the polar coordinates `(s + x, y)` of `KCone κ Y` is mapped to the point
`(sn_κ(s) + x, y)` of the Euclidean cone. For small `x` this changes small distances by a factor
close to `1`. So the right derivative of the volume at `s` is that of the volume of Euclidean balls
at the radius `sn_κ(s)`, and the latter is known, because homotheties of the Euclidean cone multiply
all distances by a constant.
-/

@[expose] public section

open Real Set Filter TauCeti TopComb.LengthSpaces TopComb.AlexandrovSpaces MeasureTheory Measure
  Metric TopComb.MetricCones TopComb.Discontinuity
open scoped Topology ENNReal

noncomputable section

/-- The Borel sets of a cone. -/
instance TopComb.MetricCones.KCone.instMeasurableSpace {κ : ℝ} {Y : Type*} [PseudoEMetricSpace Y] :
    MeasurableSpace (KCone κ Y) := borel _

instance TopComb.MetricCones.KCone.instBorelSpace {κ : ℝ} {Y : Type*} [PseudoEMetricSpace Y] :
    BorelSpace (KCone κ Y) := ⟨rfl⟩

namespace TopComb.AlexandrovVolume

open KCone

variable {Y : Type*} [PseudoEMetricSpace Y] {κ κ' : ℝ} {n : ℕ}

/-! ### Maps between cones over the same space -/

section Transfer

variable [Nonempty Y]

/-- The map between two cones over the same space that changes the radius by `ρ`. -/
private def transfer (κ κ' : ℝ) (ρ : ℝ → ℝ) (p : KCone κ Y) : KCone κ' Y :=
  mk κ' (ρ (radius p)) p.exists_eq_mk.choose

private theorem radius_transfer {ρ : ℝ → ℝ} {p : KCone κ Y} (h : 0 ≤ ρ (radius p))
    (h' : √κ' * ρ (radius p) ≤ π) : radius (transfer κ κ' ρ p) = ρ (radius p) :=
  radius_mk h h' _

private theorem hav_dist_transfer {ρ : ℝ → ℝ} {p q : KCone κ Y} (hp : 0 ≤ ρ (radius p))
    (hp' : √κ' * ρ (radius p) ≤ π) (hq : 0 ≤ ρ (radius q)) (hq' : √κ' * ρ (radius q) ≤ π) :
    ∃ S ≥ 0, hav κ (dist p q) = hav κ (radius p - radius q) +
        curvatureSine κ (radius p) * curvatureSine κ (radius q) * S ∧
      hav κ' (dist (transfer κ κ' ρ p) (transfer κ κ' ρ q)) = hav κ' (ρ (radius p) - ρ (radius q)) +
        curvatureSine κ' (ρ (radius p)) * curvatureSine κ' (ρ (radius q)) * S := by
  have h1 := p.exists_eq_mk.choose_spec
  have h2 := q.exists_eq_mk.choose_spec
  refine ⟨sin (angDist p.exists_eq_mk.choose q.exists_eq_mk.choose / 2) ^ 2, sq_nonneg _, ?_, ?_⟩
  · conv_lhs => rw [h1, h2]
    rw [dist_mk_mk (radius_nonneg p) p.sqrt_mul_radius_le (radius_nonneg q) q.sqrt_mul_radius_le,
      hav_sideDist (radius_nonneg p) p.sqrt_mul_radius_le (radius_nonneg q) q.sqrt_mul_radius_le]
  · rw [transfer, transfer, dist_mk_mk hp hp' hq hq', hav_sideDist hp hp' hq hq']

omit [Nonempty Y] in
private theorem mem_ball_apex {p : KCone κ Y} {r : ℝ} : p ∈ ball (apex : KCone κ Y) r ↔
    radius p < r := by rw [mem_ball', dist_apex_left]

/-- The volumes of thin shells in the cones of two curvatures over the same space. -/
private theorem eventually_measure_shell_apex_le (n : ℕ) {s s' K : ℝ} (hs : 0 < s)
    (hsπ : √κ * s < π) (hs' : 0 < s') (hsπ' : √κ' * s' < π) (hK0 : 0 < K)
    (hK : curvatureSine κ s < K * curvatureSine κ' s')
    (h1l : curvatureSine κ' s' = curvatureSine κ s) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), μHE[n] (ball (apex : KCone κ Y) (s + t) \ ball apex s) ≤
      ENNReal.ofReal (K ^ n) * μHE[n] (ball (apex : KCone κ' Y) (s' + t) \ ball apex s') := by
  have h1 := sn_pos hs hsπ
  have h2 := sn_pos hs' hsπ'
  obtain ⟨h₁, hh₁, hπ⟩ : ∃ h₁ > 0, √κ' * (s' + h₁) ≤ π := by
    refine ⟨(π - √κ' * s') / (√κ' + 1), div_pos (by linarith) (by positivity), ?_⟩
    have h4 : √κ' * ((π - √κ' * s') / (√κ' + 1)) ≤ π - √κ' * s' := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith [sqrt_nonneg κ']
    linarith
  have hl : curvatureSine κ' s' / curvatureSine κ s = 1 := by rw [h1l, div_self h1.ne']
  have hρ {p : KCone κ Y} (hp : s ≤ radius p) (hp' : radius p < s + h₁) :
      0 ≤ s' + (radius p - s) ∧ √κ' * (s' + (radius p - s)) ≤ π :=
    ⟨by linarith, (mul_le_mul_of_nonneg_left (by linarith) (sqrt_nonneg _)).trans hπ⟩
  have := eventually_measure_shell_le (X := KCone κ Y) (Y := KCone κ' Y) n (p := apex) (q := apex)
    h1 h2 hh₁ hK0 hK sqrt_mul_dist_le sqrt_mul_dist_le
    (transfer κ κ' fun r => s' + (r - s)) (fun p hp hp' => ?_) fun p q hp hp' hq hq' => ?_
  · simpa only [hl, one_mul] using this
  · rw [dist_apex_left] at hp hp'
    rw [dist_apex_left, dist_apex_left, hl, one_mul, radius_transfer (hρ hp hp').1 (hρ hp hp').2]
  · rw [dist_apex_left] at hp hp' hq hq'
    obtain ⟨S, hS, h3, h4⟩ := hav_dist_transfer (κ' := κ') (ρ := fun r => s' + (r - s))
      (hρ hp hp').1 (hρ hp hp').2 (hρ hq hq').1 (hρ hq hq').2
    refine ⟨S, hS, ?_, ?_⟩
    · rw [dist_apex_left, dist_apex_left]; exact h3.le
    · rw [dist_apex_left, dist_apex_left, radius_transfer (hρ hp hp').1 (hρ hp hp').2,
        radius_transfer (hρ hq hq').1 (hρ hq hq').2]
      exact h4.ge

/-- A crude comparison of the volumes of balls in the cones of two curvatures. -/
private theorem measure_ball_apex_le (n : ℕ) {r m : ℝ} (hm : 0 < m) (hr' : √κ' * r ≤ π)
    (h : ∀ t ∈ Icc 0 r, curvatureSine κ t ≤ m * curvatureSine κ' t) (hr : √κ * r ≤ π) :
    μHE[n] (ball (apex : KCone κ Y) r) ≤
      ENNReal.ofReal ((2 * m) ^ n) * μHE[n] (ball (apex : KCone κ' Y) r) := by
  obtain ⟨δ, hδ, H⟩ := exists_forall_le_mul_of_curvatureSine_le κ κ' hm
    (show m < 2 * m by linarith)
  have hρ {p : KCone κ Y} (hp : radius p < r) : √κ' * radius p ≤ π :=
    (mul_le_mul_of_nonneg_left hp.le (sqrt_nonneg _)).trans hr'
  refine euclideanHausdorffMeasure_le_of_locally_dist_le n (by linarith) hδ
    (f := transfer κ κ' fun r => r) (fun p hp => ?_) fun p hp q hq hpq => ?_
  · rw [mem_ball_apex] at *
    rwa [radius_transfer (radius_nonneg p) (hρ hp)]
  · rw [mem_ball_apex] at hp hq
    obtain ⟨S, hS, h3, h4⟩ := hav_dist_transfer (κ' := κ') (ρ := fun r => r)
      (radius_nonneg p) (hρ hp) (radius_nonneg q) (hρ hq)
    refine H _ _ dist_nonneg (sqrt_mul_dist_le p q) dist_nonneg hpq
      (curvatureSine_half_le_of_hav_le hm.le dist_nonneg (sqrt_mul_dist_le _ _) ?_)
    have hp0 := radius_nonneg p
    have hq0 := radius_nonneg q
    have hsn {t : ℝ} (ht : 0 ≤ t) (htr : t ≤ r) : 0 ≤ curvatureSine κ t :=
      sn_nonneg ht ((mul_le_mul_of_nonneg_left htr (sqrt_nonneg _)).trans hr)
    have h5 : hav κ (radius p - radius q) ≤ m ^ 2 * hav κ' (radius p - radius q) := by
      have h6 := abs_nonneg (radius p - radius q)
      have h7 : |radius p - radius q| < r := abs_lt.2 ⟨by linarith, by linarith⟩
      rw [← hav_abs κ, ← hav_abs κ', hav, hav, ← mul_pow]
      exact pow_le_pow_left₀ (hsn (by positivity) (by linarith))
        (h _ ⟨by positivity, by linarith⟩) 2
    have h6 := mul_le_mul_of_nonneg_right (mul_le_mul (h _ ⟨hp0, hp.le⟩) (h _ ⟨hq0, hq.le⟩)
      (hsn hq0 hq.le) ((hsn hp0 hp.le).trans (h _ ⟨hp0, hp.le⟩))) hS
    rw [h3, h4]
    linarith

end Transfer

/-! ### The Euclidean cone -/

/-- The volume of balls about the apex of the Euclidean cone. -/
theorem measure_ball_apex_zero (n : ℕ) {r : ℝ} (hr : 0 < r) :
    μHE[n] (ball (apex : KCone 0 Y) r) =
      ENNReal.ofReal (r ^ n) * μHE[n] (ball (apex : KCone 0 Y) 1) := by
  have key {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : μHE[n] (ball (apex : KCone 0 Y) a) ≤
      ENNReal.ofReal ((a / b) ^ n) * μHE[n] (ball (apex : KCone 0 Y) b) := by
    refine euclideanHausdorffMeasure_le_of_locally_dist_le n (div_pos ha hb) one_pos
      (f := homothety (b / a)) (fun p hp => ?_) fun p _ q _ _ => ?_
    · rw [mem_ball', dist_apex_left] at *
      rw [radius_homothety (by positivity), div_mul_eq_mul_div, div_lt_iff₀ ha]
      exact mul_lt_mul_of_pos_left hp hb
    · rw [KCone.dist_homothety (by positivity)]
      refine le_of_eq ?_
      field_simp
  refine le_antisymm (by simpa using key hr one_pos) ?_
  have h1 := mul_le_mul_right (key one_pos hr) (ENNReal.ofReal (r ^ n))
  rwa [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow, mul_one_div_cancel hr.ne',
    one_pow, ENNReal.ofReal_one, one_mul] at h1

/-! ### Cones of all curvatures -/

private theorem exists_curvatureSine_le_mul {r : ℝ} (hr : 0 < r) (hrπ : √κ * r ≤ π) :
    ∃ m > 0, ∀ t ∈ Icc 0 r, curvatureSine κ t ≤ m * curvatureSine 0 t := by
  have hμ : min κ 0 ≤ 0 := min_le_right _ _
  have h0 : 0 < curvatureSine (min κ 0) r :=
    sn_pos hr (by rw [sqrt_eq_zero_of_nonpos hμ, zero_mul]; exact pi_pos)
  refine ⟨curvatureSine (min κ 0) r / r, div_pos h0 hr, fun t ht => ?_⟩
  refine (curvatureSine_le_curvatureSine_of_ge (min_le_left κ 0) ht.1 fun hκ => ?_).trans ?_
  · rw [← sqrt_mul_le_iff hκ]
    exact (mul_le_mul_of_nonneg_left ht.2 (sqrt_nonneg _)).trans hrπ
  · have := curvatureSine_mul_le hμ (l := t / r) (t := r) (div_nonneg ht.1 hr.le)
      ((div_le_one hr).2 ht.2) hr.le
    rw [div_mul_cancel₀ _ hr.ne'] at this
    rw [curvatureSine_zero_left]
    linarith [show t / r * curvatureSine (min κ 0) r = curvatureSine (min κ 0) r / r * t by ring]

/-- The formula for radii less than `π / √κ`, in real numbers. -/
private theorem measureReal_ball_apex [Nonempty Y] (hn : n ≠ 0)
    (hv : μHE[n] (ball (apex : KCone 0 Y) 1) ≠ ∞) {r : ℝ} (hr : 0 < r) (hrπ : √κ * r < π) :
    μHE[n] (ball (apex : KCone κ Y) r) ≠ ∞ ∧ (μHE[n]).real (ball (apex : KCone κ Y) r) =
      n * radialVolume κ n r * (μHE[n]).real (ball (apex : KCone 0 Y) 1) := by
  set v₀ := (μHE[n]).real (ball (apex : KCone 0 Y) 1) with hv₀
  have hv₀0 : 0 ≤ v₀ := measureReal_nonneg
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hle {t : ℝ} (ht : t ≤ r) : √κ * t < π :=
    (mul_le_mul_of_nonneg_left ht (sqrt_nonneg _)).trans_lt hrπ
  have h00 {t : ℝ} : √0 * t < π := by simp [pi_pos]
  -- The volume in the Euclidean cone.
  have hfin0 {t : ℝ} (ht : 0 < t) : μHE[n] (ball (apex : KCone 0 Y) t) ≠ ∞ := by
    rw [measure_ball_apex_zero n ht]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv
  have hreal0 {t : ℝ} (ht : 0 < t) : (μHE[n]).real (ball (apex : KCone 0 Y) t) = t ^ n * v₀ := by
    rw [Measure.real, measure_ball_apex_zero n ht, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), hv₀, Measure.real]
  -- A crude bound: the volumes are finite and tend to zero.
  obtain ⟨m, hm, H⟩ := exists_curvatureSine_le_mul hr hrπ.le
  have hcr {t : ℝ} (ht : 0 < t) (htr : t ≤ r) := measure_ball_apex_le (Y := Y) (κ := κ) (κ' := 0) n
    hm h00.le (fun u hu => H u ⟨hu.1, hu.2.trans htr⟩) (hle htr).le
  have hfin {t : ℝ} (htr : t ≤ r) : μHE[n] (ball (apex : KCone κ Y) t) ≠ ∞ :=
    measure_ne_top_of_subset (ball_subset_ball htr) (ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin0 hr)) (hcr hr le_rfl))
  refine ⟨hfin le_rfl, ?_⟩
  set v : ℝ → ℝ := fun t => (μHE[n]).real (ball (apex : KCone κ Y) t) with hv'
  have hvlim : Tendsto v (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => (2 * m) ^ n * (t ^ n * v₀)) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Continuous fun t : ℝ => (2 * m) ^ n * (t ^ n * v₀) := by fun_prop
      have h3 := h2.tendsto 0
      rw [zero_pow hn, zero_mul, mul_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (Eventually.of_forall fun t => measureReal_nonneg) ?_
    filter_upwards [Ioo_mem_nhdsGT hr] with t ht
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin0 ht.1))
      (hcr ht.1 ht.2.le)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h2
    change (μHE[n]).real _ ≤ _ * (μHE[n]).real _ at h2
    rwa [hreal0 ht.1] at h2
  have hWlim : Tendsto (radialVolume κ n) (𝓝[>] 0) (𝓝 0) := by
    have := (continuous_radialVolume κ n).tendsto 0
    rw [radialVolume_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hvmono {a b : ℝ} (hab : a ≤ b) (hb : b ≤ r) : v a ≤ v b :=
    measureReal_mono (ball_subset_ball hab) (hfin hb)
  -- The increments of the two functions at a radius `s`.
  have hinc {s : ℝ} (hs : 0 < s) (hsr : s < r) {K : ℝ} (hK : 1 < K) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        v (s + t) - v s ≤ K ^ n * (((curvatureSine κ s + t) ^ n - curvatureSine κ s ^ n) * v₀) ∧
        ((curvatureSine κ s + t) ^ n - curvatureSine κ s ^ n) * v₀ ≤ K ^ n * (v (s + t) - v s) := by
    have hK0 : 0 < K := one_pos.trans hK
    have h1 := sn_pos hs (hle hsr.le)
    have e1 := eventually_measure_shell_apex_le (Y := Y) (κ := κ) (κ' := 0) n
      (s' := curvatureSine κ s) hs (hle hsr.le) h1 h00 hK0
      (by rw [curvatureSine_zero_left]; exact lt_mul_of_one_lt_left h1 hK)
      (curvatureSine_zero_left _)
    have e2 := eventually_measure_shell_apex_le (Y := Y) (κ := 0) (κ' := κ) n
      (s := curvatureSine κ s) h1 h00 hs (hle hsr.le) hK0
      (by rw [curvatureSine_zero_left]; exact lt_mul_of_one_lt_left h1 hK)
      (curvatureSine_zero_left _).symm
    filter_upwards [e1, e2, Ioo_mem_nhdsGT (sub_pos.2 hsr)] with t h3 h4 ht
    have h5 : μHE[n] (ball (apex : KCone κ Y) (s + t)) ≠ ∞ := hfin (by linarith [ht.2])
    have h6 : μHE[n] (ball (apex : KCone 0 Y) (curvatureSine κ s + t)) ≠ ∞ :=
      hfin0 (by linarith [ht.1])
    have h7 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top_of_subset sdiff_subset h6)) h3
    have h8 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top_of_subset sdiff_subset h5)) h4
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h7 h8
    change (μHE[n]).real _ ≤ _ * (μHE[n]).real _ at h7
    change (μHE[n]).real _ ≤ _ * (μHE[n]).real _ at h8
    rw [measureReal_shell ht.1.le h5, measureReal_shell ht.1.le h6, hreal0 h1,
      hreal0 (by linarith [ht.1]), ← sub_mul] at h7 h8
    exact ⟨h7, h8⟩
  -- The derivatives of the functions that occur in `hinc`.
  have hd1 {s : ℝ} (hs : 0 < s) (hsr : s < r) : HasDerivAt
      (fun t => radialVolume κ n (s + t) - radialVolume κ n s) (curvatureSine κ s ^ (n - 1)) 0 := by
    have h4 : HasDerivAt (radialVolume κ n) (curvatureSine κ s ^ (n - 1)) (s + 0) := by
      rw [add_zero]; exact hasDerivAt_radialVolume hs (hle hsr.le)
    exact (h4.comp_const_add s 0).sub_const _
  have hd2 (σ : ℝ) : HasDerivAt (fun t => ((σ + t) ^ n - σ ^ n) * v₀)
      (n * σ ^ (n - 1) * v₀) 0 := by
    have h4 := hasDerivAt_pow n (σ + 0)
    rw [add_zero] at h4
    have h5 : HasDerivAt (fun x : ℝ => x ^ n) (n * σ ^ (n - 1)) (σ + 0) := by rwa [add_zero]
    exact ((h5.comp_const_add σ 0).sub_const _).mul_const _
  have hpos {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0) (hf0 : f 0 = 0) (hf' : 0 < f') :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < f t := by
    have h6 := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
      (hf.hasDerivWithinAt (s := Ioi 0))
    filter_upwards [h6.eventually_const_lt hf', self_mem_nhdsWithin] with t ht h0
    have h0 : 0 < t := h0
    rw [slope_def_field, hf0, sub_zero, sub_zero] at ht
    exact (div_pos_iff_of_pos_right h0).1 ht
  have hKex {a b : ℝ} (hab : a < b) : ∃ K > 1, K ^ n * a < b := by
    have h1 : Tendsto (fun K : ℝ => K ^ n * a) (𝓝[>] 1) (𝓝 (1 ^ n * a)) :=
      (Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds
    rw [one_pow, one_mul] at h1
    obtain ⟨K, h2, h3⟩ := ((h1.eventually_lt_const hab).and self_mem_nhdsWithin).exists
    exact ⟨K, h3, h2⟩
  have hWle {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) := radialVolume_mono (κ := κ) (n := n) ha.le hab
  -- The upper and the lower bound.
  have hup {c : ℝ} (hc : n * v₀ < c) {a : ℝ} (ha : a ∈ Ioo 0 r) :
      c * radialVolume κ n a - v a ≤ c * radialVolume κ n r - v r := by
    have hc0 : 0 < c := lt_of_le_of_lt (by positivity) hc
    refine le_of_frequently_right_le (g := fun s => c * radialVolume κ n s - v s) ha.2.le
      (fun σ hσ η hη => ?_) fun s hs => ?_
    · have h3 := (continuousWithinAt_measureReal_ball (hfin hσ.2)).eventually_const_lt
        (show v σ - η < v σ by linarith)
      filter_upwards [h3, Ioo_mem_nhdsLT (ha.1.trans hσ.1)] with s hs hs'
      have := mul_le_mul_of_nonneg_left (hWle hs'.1 hs'.2.le) hc0.le
      change v σ - η < v s at hs
      linarith
    · have hs0 := ha.1.trans_le hs.1
      have h1 := pow_pos (sn_pos hs0 (hle hs.2.le)) (n - 1)
      obtain ⟨K, hK, hK'⟩ := hKex hc
      have h2 := ((hd1 hs0 hs.2).const_mul c).sub ((hd2 (curvatureSine κ s)).const_mul (K ^ n))
      refine (((hinc hs0 hs.2 hK).and (hpos h2 (by simp) ?_)).mono fun t ht => ?_).frequently
      · have := mul_lt_mul_of_pos_right hK' h1
        linarith
      · have h3 := ht.2
        simp only [Pi.sub_apply] at h3
        linarith [ht.1.1]
  have hlo {c : ℝ} (hc : c < n * v₀) (hc0 : 0 ≤ c) {a : ℝ} (ha : a ∈ Ioo 0 r) :
      v a - c * radialVolume κ n a ≤ v r - c * radialVolume κ n r := by
    refine le_of_frequently_right_le (g := fun s => v s - c * radialVolume κ n s) ha.2.le
      (fun σ hσ η hη => ?_) fun s hs => ?_
    · have h3 := (((continuous_radialVolume κ n).const_mul c).continuousAt.eventually_const_lt
        (show c * radialVolume κ n σ - η < c * radialVolume κ n σ by linarith))
      filter_upwards [nhdsWithin_le_nhds h3, self_mem_nhdsWithin] with s hs hs'
      have := hvmono (le_of_lt hs') hσ.2
      linarith
    · have hs0 := ha.1.trans_le hs.1
      have h1 := pow_pos (sn_pos hs0 (hle hs.2.le)) (n - 1)
      obtain ⟨K, hK, hK'⟩ := hKex hc
      have hKn : 0 < K ^ n := pow_pos (one_pos.trans hK) n
      have h2 := (hd2 (curvatureSine κ s)).sub ((hd1 hs0 hs.2).const_mul (K ^ n * c))
      refine (((hinc hs0 hs.2 hK).and (hpos h2 (by simp) ?_)).mono fun t ht => ?_).frequently
      · have := mul_lt_mul_of_pos_right hK' h1
        linarith
      · have h3 := ht.2
        simp only [Pi.sub_apply] at h3
        have h4 : K ^ n * (c * (radialVolume κ n (s + t) - radialVolume κ n s)) ≤
            K ^ n * (v (s + t) - v s) := by linarith [ht.1.2]
        have := le_of_mul_le_mul_left h4 hKn
        linarith
  -- The limit for `a → 0` and then for `c → n v₀`.
  have hup' {c : ℝ} (hc : n * v₀ < c) : v r ≤ c * radialVolume κ n r := by
    have h1 : Tendsto (fun a => c * radialVolume κ n a - v a) (𝓝[>] 0) (𝓝 (c * 0 - 0)) :=
      (hWlim.const_mul c).sub hvlim
    have h2 := le_of_tendsto h1 (by
      filter_upwards [Ioo_mem_nhdsGT hr] with a ha using hup hc ha)
    linarith
  have hlo' {c : ℝ} (hc : c < n * v₀) (hc0 : 0 ≤ c) : c * radialVolume κ n r ≤ v r := by
    have h1 : Tendsto (fun a => v a - c * radialVolume κ n a) (𝓝[>] 0) (𝓝 (0 - c * 0)) :=
      hvlim.sub (hWlim.const_mul c)
    have h2 := le_of_tendsto h1 (by
      filter_upwards [Ioo_mem_nhdsGT hr] with a ha using hlo hc hc0 ha)
    linarith
  have hWr := radialVolume_pos (κ := κ) (n := n) hr
  have hcont : Continuous fun c => c * radialVolume κ n r := continuous_id.mul continuous_const
  have h1 : v r ≤ n * v₀ * radialVolume κ n r := by
    refine ge_of_tendsto (x := 𝓝[>] (n * v₀))
      ((hcont.tendsto (n * v₀)).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with c hc using hup' hc
  have h2 : n * v₀ * radialVolume κ n r ≤ v r := by
    rcases (mul_nonneg hn0.le hv₀0).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]; exact measureReal_nonneg
    refine le_of_tendsto (x := 𝓝[<] (n * v₀))
      ((hcont.tendsto (n * v₀)).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsLT h0] with c hc using hlo' hc.2 hc.1.le
  change v r = _
  linarith

/-- The case of infinite volume. -/
private theorem measure_ball_apex_eq_top [Nonempty Y]
    (hv : μHE[n] (ball (apex : KCone 0 Y) 1) = ∞) {r : ℝ} (hr : 0 < r) :
    μHE[n] (ball (apex : KCone κ Y) r) = ∞ := by
  obtain ⟨δ, hδ, H⟩ := exists_forall_curvatureSine_bounds κ one_half_pos
  obtain ⟨a, ha, haδ, har, haπ⟩ : ∃ a > 0, a ≤ δ ∧ a ≤ r ∧ √κ * a ≤ π := by
    refine ⟨min (min δ r) (π / (√κ + 1)), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_⟩
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (sqrt_nonneg _)).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [pi_pos]
  have h1 := measure_ball_apex_le (Y := Y) (κ := 0) (κ' := κ) n (r := a) two_pos haπ
    (fun t ht => by
      rw [curvatureSine_zero_left]
      linarith [(H t ⟨ht.1, ht.2.trans haδ⟩).1]) (by simp [pi_pos.le])
  rw [measure_ball_apex_zero n ha, hv,
    ENNReal.mul_top (ENNReal.ofReal_pos.2 (pow_pos ha n)).ne', top_le_iff] at h1
  have h2 := (ENNReal.mul_eq_top.1 h1).elim (fun h => h.2) fun h => absurd h.1 ENNReal.ofReal_ne_top
  exact top_le_iff.1 (h2.ge.trans (measure_mono (ball_subset_ball har)))

private theorem measure_ball_apex_of_lt [Nonempty Y] (hn : n ≠ 0) {r : ℝ} (hr : 0 ≤ r)
    (hrπ : √κ * r < π) : μHE[n] (ball (apex : KCone κ Y) r) =
      ENNReal.ofReal (n * radialVolume κ n r) * μHE[n] (ball (apex : KCone 0 Y) 1) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hW := mul_pos hn0 (radialVolume_pos (κ := κ) (n := n) hr)
  by_cases hv : μHE[n] (ball (apex : KCone 0 Y) 1) = ∞
  · rw [measure_ball_apex_eq_top hv hr, hv, ENNReal.mul_top (ENNReal.ofReal_pos.2 hW).ne']
  · obtain ⟨h1, h2⟩ := measureReal_ball_apex hn hv hr hrπ
    rw [← ofReal_measureReal h1, h2, ENNReal.ofReal_mul hW.le, ofReal_measureReal hv]

/-- The volume of the ball of radius `π / √κ` is the supremum of the volumes of the smaller ones,
and the other pole is a null set. -/
private theorem measure_ball_apex_of_pi_le [Nonempty Y] (hn : n ≠ 0) (hκ : 0 < κ) {r : ℝ}
    (hrπ : π ≤ √κ * r) : μHE[n] (ball (apex : KCone κ Y) r) =
      ENNReal.ofReal (n * radialVolume κ n r) * μHE[n] (ball (apex : KCone 0 Y) 1) := by
  have hs := sqrt_pos.2 hκ
  have hπr : π / √κ ≤ r := by rwa [div_le_iff₀ hs, mul_comm]
  have hϖ : 0 < π / √κ := by positivity
  have := nullSingletonClass_euclideanHausdorffMeasure (X := KCone κ Y) hn
  have h1 : μHE[n] (ball (apex : KCone κ Y) r) = μHE[n] (ball (apex : KCone κ Y) (π / √κ)) := by
    refine le_antisymm ?_ (measure_mono (ball_subset_ball hπr))
    have h2 : ball (apex : KCone κ Y) r ⊆ ball apex (π / √κ) ∪ {coapex} := fun p _ => by
      rw [mem_union, mem_ball', dist_apex_left, mem_singleton_iff, ← radius_eq_pi_div_iff]
      exact ((sqrt_mul_le_iff hκ).1 p.sqrt_mul_radius_le).lt_or_eq
    exact (measure_mono h2).trans ((measure_union_le _ _).trans (by simp))
  have hW {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ π / √κ) :
      ENNReal.ofReal (n * radialVolume κ n t) ≤ ENNReal.ofReal (n * radialVolume κ n (π / √κ)) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (radialVolume_mono ht ht')
      (Nat.cast_nonneg n))
  have hlt {t : ℝ} (ht : t < π / √κ) : √κ * t < π := by rwa [mul_comm, ← lt_div_iff₀ hs]
  rw [h1, radialVolume_of_pi_le hκ hrπ]
  refine le_antisymm ?_ ?_
  · rw [measure_ball_eq_iSup]
    refine iSup_le fun k => ?_
    have h3 : π / √κ - 1 / (k + 1) < π / √κ := by
      have : (0 : ℝ) < 1 / (k + 1) := by positivity
      linarith
    rcases le_or_gt (π / √κ - 1 / (k + 1)) 0 with h4 | h4
    · rw [ball_eq_empty.2 h4, measure_empty]; exact bot_le
    · rw [measure_ball_apex_of_lt hn h4.le (hlt h3)]
      exact mul_le_mul_left (hW h4.le h3.le) _
  · by_cases hv : μHE[n] (ball (apex : KCone 0 Y) 1) = ∞
    · rw [measure_ball_apex_eq_top hv hϖ]; exact le_top
    have hlim : Tendsto (fun t => ENNReal.ofReal (n * radialVolume κ n t) *
        μHE[n] (ball (apex : KCone 0 Y) 1)) (𝓝[<] (π / √κ))
        (𝓝 (ENNReal.ofReal (n * radialVolume κ n (π / √κ)) *
          μHE[n] (ball (apex : KCone 0 Y) 1))) :=
      ENNReal.Tendsto.mul_const (((ENNReal.continuous_ofReal.comp
        (continuous_const.mul (continuous_radialVolume κ n))).tendsto _).mono_left
        nhdsWithin_le_nhds) (.inr hv)
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hϖ] with t ht
    rw [← measure_ball_apex_of_lt hn ht.1.le (hlt ht.2)]
    exact measure_mono (ball_subset_ball ht.2.le)

/-- In a cone over the empty space every set has measure zero. -/
private theorem measure_of_isEmpty [IsEmpty Y] (hn : n ≠ 0) (s : Set (KCone κ Y)) :
    μHE[n] s = 0 := by
  have := nullSingletonClass_euclideanHausdorffMeasure (X := KCone κ Y) hn
  refine measure_mono_null (t := {apex} ∪ {coapex}) (fun p _ => ?_) (by
    rw [measure_union_null_iff]; simp)
  rcases p.eq_apex_or_eq_coapex_or_exists with h | h | ⟨-, x, -⟩
  · exact .inl h
  · exact .inr h
  · exact isEmptyElim x

/-- **The volume of balls about the apex of a cone.** Let `Y` be any metric space. The
`n`-dimensional volume of the ball of radius `r` about the apex of the cone of curvature `κ` over
`Y` is the integral of `sn_κ(t) ^ (n - 1)` over the possible radii `t ≤ r`, multiplied by `n` and by
the volume of the unit ball of the Euclidean cone over `Y`. The volumes may be infinite. -/
theorem _root_.TopComb.MetricCones.KCone.measure_ball_apex (κ : ℝ) (hn : n ≠ 0) {r : ℝ}
    (hr : 0 ≤ r) : μHE[n] (ball (apex : KCone κ Y) r) =
      ENNReal.ofReal (n * radialVolume κ n r) * μHE[n] (ball (apex : KCone 0 Y) 1) := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · rw [measure_of_isEmpty hn, measure_of_isEmpty hn, mul_zero]
  rcases lt_or_ge (√κ * r) π with h | h
  · exact measure_ball_apex_of_lt hn hr h
  · refine measure_ball_apex_of_pi_le hn ?_ h
    by_contra! h0
    rw [sqrt_eq_zero_of_nonpos h0, zero_mul] at h
    linarith [pi_pos]

/-! ### Spaces of constant curvature -/

section SpaceForms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The unit ball of the Euclidean cone over the unit sphere of `E` has the volume of the unit ball
of `E`. -/
theorem measure_ball_apex_angSphere_zero (hn : Module.finrank ℝ E = n) :
    μHE[n] (ball (apex : KCone 0 (AngSphere E)) 1) = volume (ball (0 : E) 1) := by
  subst hn
  rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume,
    ← (euclideanEquiv E).isometry.euclideanHausdorffMeasure_image, IsometryEquiv.image_ball,
    euclideanEquiv_apex]

/-- **The volume of balls in the spaces of constant curvature.** In the space of constant curvature
`κ` and dimension `n`, the cone of curvature `κ` over the unit sphere of an `n`-dimensional
Euclidean space `E`, the ball of radius `r` has the volume `n ω_n ∫ sn_κ(t) ^ (n - 1)`, where `ω_n`
is the volume of the unit ball of `E`. -/
theorem measure_ball_apex_angSphere (κ : ℝ) (hE : Module.finrank ℝ E = n) (hn : n ≠ 0) {r : ℝ}
    (hr : 0 ≤ r) : μHE[n] (ball (apex : KCone κ (AngSphere E)) r) =
      ENNReal.ofReal (n * radialVolume κ n r) * volume (ball (0 : E) 1) := by
  rw [KCone.measure_ball_apex κ hn hr, measure_ball_apex_angSphere_zero hE]

/-- The volume of a ball of radius `r` in the `n`-dimensional space of constant curvature `κ`. This
space is the cone of curvature `κ` over the unit sphere of `ℝⁿ`: it is `ℝⁿ` for `κ = 0`, the sphere
of radius `1 / √κ` for `κ > 0`, and a hyperbolic space for `κ < 0`; see `KCone.euclideanEquiv`,
`KCone.scaledSphereEquiv` and `KCone.scaledHyperbolicEquiv`. For `n = 1` and `κ > 0` it is the
circle of length `2π / √κ`. -/
def modelVolume (κ : ℝ) (n : ℕ) (r : ℝ) : ℝ≥0∞ :=
  μHE[n] (ball (apex : KCone κ (AngSphere (EuclideanSpace ℝ (Fin n)))) r)

/-- The volume of balls in the model space as an integral. -/
theorem modelVolume_eq (κ : ℝ) (hn : n ≠ 0) {r : ℝ} (hr : 0 ≤ r) : modelVolume κ n r =
    ENNReal.ofReal (n * radialVolume κ n r) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  measure_ball_apex_angSphere κ (by simp) hn hr

/-- The volume of balls in the model space for `√κ * r ≤ π`, with the gamma function. -/
theorem modelVolume_eq_integral (hn : n ≠ 0) {r : ℝ} (hr : 0 ≤ r) (hr' : √κ * r ≤ π) :
    modelVolume κ n r = ENNReal.ofReal ((n * ∫ t in (0 : ℝ)..r, curvatureSine κ t ^ (n - 1)) *
      (√π ^ n / Gamma (n / 2 + 1))) := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  rw [modelVolume_eq κ hn hr, EuclideanSpace.volume_ball, ← radialVolume_eq_integral hr hr',
    ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg n) (radialVolume_nonneg hr))]
  simp

/-- The formula for the volume of balls in a space that is isometric to the model space. -/
theorem measure_ball_eq_modelVolume {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (hE : Module.finrank ℝ E = n) (hn : n ≠ 0) (e : KCone κ (AngSphere E) ≃ᵢ Z) {r : ℝ}
    (hr : 0 ≤ r) : μHE[n] (ball (e apex) r) = modelVolume κ n r := by
  rw [← e.image_ball, e.isometry.euclideanHausdorffMeasure_image,
    measure_ball_apex_angSphere κ hE hn hr, modelVolume_eq κ hn hr]
  subst hE
  congr 1
  have h := (stdOrthonormalBasis ℝ E).measurePreserving_repr
  rw [← h.measure_preimage measurableSet_ball.nullMeasurableSet]
  congr 1
  ext x
  simp

theorem modelVolume_ne_zero (κ : ℝ) (hn : n ≠ 0) {r : ℝ} (hr : 0 < r) : modelVolume κ n r ≠ 0 := by
  rw [modelVolume_eq κ hn hr.le]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  exact mul_ne_zero (ENNReal.ofReal_pos.2 (mul_pos hn0 (radialVolume_pos hr))).ne'
    (measure_ball_pos _ _ one_pos).ne'

theorem modelVolume_ne_top (κ : ℝ) (hn : n ≠ 0) {r : ℝ} (hr : 0 ≤ r) : modelVolume κ n r ≠ ∞ := by
  rw [modelVolume_eq κ hn hr]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne

/-- For `κ > 0` the volume of balls in the model space does not change for `r ≥ π / √κ`: a ball of
such a radius is the whole space, up to a point. -/
theorem modelVolume_of_pi_le (hκ : 0 < κ) (hn : n ≠ 0) {r : ℝ} (hr : π ≤ √κ * r) :
    modelVolume κ n r = modelVolume κ n (π / √κ) := by
  have hr0 : 0 ≤ r := by
    by_contra! h
    nlinarith [sqrt_nonneg κ, pi_pos]
  rw [modelVolume_eq κ hn hr0, modelVolume_eq κ hn (by positivity), radialVolume_of_pi_le hκ hr]

/-- For `κ = 0` the model volume is that of Euclidean balls. -/
theorem modelVolume_zero_curvature (hn : n ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    modelVolume 0 n r = volume (ball (0 : EuclideanSpace ℝ (Fin n)) r) := by
  rw [← measure_ball_eq_modelVolume (E := EuclideanSpace ℝ (Fin n)) (by simp) hn
    (euclideanEquiv _) hr, euclideanEquiv_apex, EuclideanSpace.euclideanHausdorffMeasure_eq_volume]

end SpaceForms

/-! ### The inequality of Bishop and Gromov with the model space -/

section BishopGromov

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [h : IsAlexandrov κ X]

variable (κ) in
include h in
/-- **The inequality of Bishop and Gromov**, for a closed ball of radius `R` and the concentric open
ball of radius `r ≤ R`, with the volumes of the balls in the `n`-dimensional space of constant
curvature `κ`. (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Theorem 10.6.6.) -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.measure_closedBall_mul_modelVolume_le
    (hn : n ≠ 0) (p : X) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    μHE[n] (closedBall p R) * modelVolume κ n r ≤ μHE[n] (ball p r) * modelVolume κ n R := by
  have h1 := h.measure_closedBall_mul_le κ hn p hr hrR
  rw [modelVolume_eq κ hn hr.le, modelVolume_eq κ hn (hr.le.trans hrR),
    ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_mul (Nat.cast_nonneg n)]
  calc _ = μHE[n] (closedBall p R) * ENNReal.ofReal (radialVolume κ n r) *
        (ENNReal.ofReal n * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by ring
    _ ≤ _ := mul_le_mul_left h1 _
    _ = _ := by ring

variable (κ) in
include h in
/-- **The inequality of Bishop and Gromov**: the volume of the ball of radius `r` about a point of
an Alexandrov space of curvature at least `κ`, divided by the volume of a ball of radius `r` in the
`n`-dimensional space of constant curvature `κ`, does not increase with `r`. The volumes are
Hausdorff measures of dimension `n ≥ 1`, with values in `[0, ∞]`; no assumption on them and no local
compactness is needed. (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Theorem 10.6.6.) -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.antitoneOn_measure_ball_div_model (hn : n ≠ 0)
    (p : X) : AntitoneOn (fun r => μHE[n] (ball p r) / modelVolume κ n r) (Ioi 0) :=
    fun r hr R _ hrR => by
  have hr : 0 < r := hr
  have hR := hr.trans_le hrR
  change _ / _ ≤ _ / _
  rw [ENNReal.div_le_iff_le_mul (.inl (modelVolume_ne_zero κ hn hR))
      (.inl (modelVolume_ne_top κ hn hR.le)), ← ENNReal.mul_div_right_comm,
    ENNReal.le_div_iff_mul_le (.inl (modelVolume_ne_zero κ hn hr))
      (.inl (modelVolume_ne_top κ hn hr.le))]
  exact (mul_le_mul_left (measure_mono ball_subset_closedBall) _).trans
    (h.measure_closedBall_mul_modelVolume_le κ hn p hr hrR)

end BishopGromov

end TopComb.AlexandrovVolume
