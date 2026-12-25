module

public import TopComb.TransformationGroups.CompactNonprincipalTube.DistanceIntegral
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A smooth function comparable to a power of the distance

Let `Z` be a closed subset of a Euclidean space `V` of dimension `n`, `d` the distance to `Z` and
`0 < η ≤ 1/2`. The function

  `f(x) = ∫ d(w) T(|x - w|² / d(w)²) dw` (`regDist`),

with a smooth decreasing function `T` which is `1` near `0` and `0` on `[η², ∞)`, lies between
multiples of `dⁿ⁺¹`, is smooth off `Z`, and its derivatives of order `k` are bounded by multiples of
`d^(n + 1 - k)`. It is invariant under the linear isometries that preserve `Z`. If `d` increases in
a direction `u` at the rate `κ` uniformly near `x`, the logarithmic derivative of `f` in this
direction is at least `κ / (2 d(x))` (`le_fderiv_regDist`), since the integrand increases with
`d(w)`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Metric MeasureTheory Module TopComb.NonprincipalTube
open scoped ContDiff

namespace TopComb.CompactNonprincipalTube

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A smooth function which is `1` near `0`, vanishes for `|u| ≥ η` and decreases with `|u|`. -/
def radialBump (η : ℝ) (u : V) : ℝ := Real.smoothTransition (2 - 2 * ‖u‖ ^ 2 / η ^ 2)

variable {η : ℝ} {Z : Set V}

theorem contDiff_radialBump : ContDiff ℝ ∞ (radialBump η : V → ℝ) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_const.mul (contDiff_norm_sq ℝ)).div_const _))

omit [InnerProductSpace ℝ V] in
theorem radialBump_nonneg (u : V) : 0 ≤ radialBump η u := Real.smoothTransition.nonneg _

omit [InnerProductSpace ℝ V] in
theorem radialBump_eq_zero (hη : 0 < η) {u : V} (hu : η ≤ ‖u‖) : radialBump η u = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  rw [sub_nonpos, le_div_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη.le hu 2) zero_le_two

omit [InnerProductSpace ℝ V] in
theorem radialBump_eq_one (hη : 0 < η) {u : V} (hu : ‖u‖ ≤ η / 2) : radialBump η u = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have h1 := pow_le_pow_left₀ (norm_nonneg u) hu 2
  have h2 : 2 * ‖u‖ ^ 2 / η ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  linarith

omit [InnerProductSpace ℝ V] in
theorem radialBump_le_of_norm_le {u v : V} (h : ‖u‖ ≤ ‖v‖) :
    radialBump η v ≤ radialBump η u := by
  refine Real.smoothTransition.monotone ?_
  gcongr

omit [InnerProductSpace ℝ V] in
theorem radialBump_support (hη : 0 < η) (hη' : η ≤ 1 / 2) (u : V) (hu : 1 / 2 < ‖u‖) :
    radialBump η u = 0 := radialBump_eq_zero hη (hη'.trans hu.le)

theorem distKernel_radialBump_nonneg (m : ℤ) (x w : V) :
    0 ≤ distKernel Z (radialBump η) m x w :=
  mul_nonneg (zpow_nonneg infDist_nonneg _) (radialBump_nonneg _)

theorem distKernel_one (x w : V) : distKernel Z (radialBump η) 1 x w =
    infDist w Z * radialBump η ((infDist w Z)⁻¹ • (x - w)) := by
  rw [distKernel, zpow_one, smul_eq_mul]

theorem lt_of_distKernel_ne_zero (hη : 0 < η) {x w : V}
    (h : distKernel Z (radialBump η) 1 x w ≠ 0) :
    0 < infDist w Z ∧ ‖x - w‖ < η * infDist w Z := by
  rw [distKernel_one] at h
  have h1 : 0 < infDist w Z := infDist_nonneg.lt_of_ne' (left_ne_zero_of_mul h)
  refine ⟨h1, ?_⟩
  by_contra! h2
  refine right_ne_zero_of_mul h (radialBump_eq_zero hη ?_)
  rw [norm_smul, norm_inv, Real.norm_of_nonneg h1.le, le_inv_mul_iff₀ h1, mul_comm]
  exact h2

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The regularized power of the distance. -/
def regDist (Z : Set V) (η : ℝ) : V → ℝ := distIntegral Z (radialBump η) 1

theorem regDist_eq (x : V) :
    regDist Z η x = ∫ w, distKernel Z (radialBump η) 1 x w := by
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_
  rw [distKernel_one, infDist_zero_of_mem (not_notMem.mp hw), zero_mul]

theorem regDist_nonneg (x : V) : 0 ≤ regDist Z η x :=
  integral_nonneg fun _ => distKernel_radialBump_nonneg _ _ _

theorem regDist_eq_zero (hη : 0 < η) (hη' : η ≤ 1 / 2) {x : V} (hx : x ∈ Z) :
    regDist Z η x = 0 := by
  rw [regDist_eq]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun w => ?_)
  by_contra h
  obtain ⟨h1, h2⟩ := lt_of_distKernel_ne_zero hη h
  have h3 := infDist_le_dist_of_mem (x := w) hx
  rw [dist_comm, dist_eq_norm] at h3
  nlinarith

variable (hZ : IsClosed Z) (hne : Z.Nonempty) (hη : 0 < η) (hη' : η ≤ 1 / 2)

include hZ hne hη hη'

theorem contDiffOn_regDist : ContDiffOn ℝ ∞ (regDist Z η) Zᶜ :=
  contDiffOn_distIntegral hZ hne contDiff_radialBump (radialBump_support hη hη')

theorem weightedBound_regDist (n : ℕ) :
    WeightedBound Zᶜ (fun x => infDist x Z) n (finrank ℝ V + 1 : ℕ) (regDist Z η) := by
  have h := weightedBound_distIntegral (m := 1) hZ hne contDiff_radialBump
    (radialBump_support hη hη') n
  rwa [show (1 : ℤ) + (finrank ℝ V : ℤ) = ((finrank ℝ V + 1 : ℕ) : ℤ) by push_cast; ring] at h

theorem exists_regDist_le :
    ∃ C, 0 ≤ C ∧ ∀ x, regDist Z η x ≤ C * infDist x Z ^ (finrank ℝ V + 1) := by
  obtain ⟨C, hC, h⟩ := (weightedBound_regDist hZ hne hη hη' 0).norm_le
  refine ⟨C, hC, fun x => ?_⟩
  by_cases hx : x ∈ Z
  · rw [regDist_eq_zero hη hη' hx]
    exact mul_nonneg hC (pow_nonneg infDist_nonneg _)
  · have h1 := h x hx
    rw [zpow_natCast] at h1
    exact (le_abs_self _).trans h1

theorem exists_le_regDist :
    ∃ c, 0 < c ∧ ∀ x, c * infDist x Z ^ (finrank ℝ V + 1) ≤ regDist Z η x := by
  set b := (volume : Measure V).real (ball 0 1) with hbdef
  have hb : 0 < b :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  refine ⟨2⁻¹ * (η / 4) ^ finrank ℝ V * b, by positivity, fun x => ?_⟩
  by_cases hx : x ∈ Z
  · rw [infDist_zero_of_mem hx, zero_pow (Nat.succ_ne_zero _), mul_zero]
    exact regDist_nonneg x
  have hd := infDist_pos_of_notMem hZ hne hx
  set D := infDist x Z with hD
  have h1 : ∀ w ∈ Zᶜ, (closedBall x (η / 4 * D)).indicator (fun _ => D / 2) w ≤
      distKernel Z (radialBump η) 1 x w := by
    intro w hw
    by_cases hwx : w ∈ closedBall x (η / 4 * D)
    · rw [indicator_of_mem hwx, distKernel_one]
      rw [mem_closedBall, dist_comm] at hwx
      have h2 := infDist_le_infDist_add_dist (s := Z) (x := x) (y := w)
      have h3 : D / 2 ≤ infDist w Z := by nlinarith
      have h4 : 0 < infDist w Z := infDist_pos_of_notMem hZ hne hw
      rw [radialBump_eq_one hη, mul_one]
      · exact h3
      · rw [norm_smul, norm_inv, Real.norm_of_nonneg h4.le, inv_mul_le_iff₀ h4, ← dist_eq_norm]
        nlinarith
    · rw [indicator_of_notMem hwx]
      exact distKernel_radialBump_nonneg _ _ _
  have h2 := setIntegral_mono_on (integrable_indicator_closedBall x (η / 4 * D) (D / 2) _)
    (integrable_distKernel (x := x) (m := 1) hZ hne (contDiff_radialBump (η := η)).continuous
      (radialBump_support hη hη')) hZ.isOpen_compl.measurableSet h1
  have hsub : closedBall x (η / 4 * D) ⊆ Zᶜ := by
    intro w hw hwZ
    rw [mem_closedBall, dist_comm] at hw
    have h3 := infDist_le_dist_of_mem (x := x) hwZ
    nlinarith
  refine le_of_eq_of_le ?_ h2
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    fun w hw => indicator_of_notMem (fun h => hw (hsub h)) _,
    integral_indicator measurableSet_closedBall, setIntegral_const,
    Measure.addHaar_real_closedBall _ _ (by positivity), smul_eq_mul, mul_pow, pow_succ]
  ring

theorem regDist_pos_iff {x : V} : 0 < regDist Z η x ↔ x ∉ Z := by
  refine ⟨fun h hx => h.ne' (regDist_eq_zero hη hη' hx), fun hx => ?_⟩
  obtain ⟨c, hc, h⟩ := exists_le_regDist hZ hne hη hη'
  exact (mul_pos hc (pow_pos (infDist_pos_of_notMem hZ hne hx) _)).trans_le (h x)

theorem continuous_regDist : Continuous (regDist Z η) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ Z
  · obtain ⟨C, hC, h⟩ := exists_regDist_le hZ hne hη hη'
    rw [ContinuousAt, regDist_eq_zero hη hη' hx]
    have h1 : Tendsto (fun y => C * infDist y Z ^ (finrank ℝ V + 1)) (𝓝 x) (𝓝 0) := by
      have h2 : Continuous fun y => C * infDist y Z ^ (finrank ℝ V + 1) :=
        continuous_const.mul ((continuous_infDist_pt Z).pow _)
      have h3 := h2.tendsto x
      rwa [infDist_zero_of_mem hx, zero_pow (Nat.succ_ne_zero _), mul_zero] at h3
    exact squeeze_zero regDist_nonneg h h1
  · exact (contDiffOn_regDist hZ hne hη hη').continuousOn.continuousAt
      (hZ.isOpen_compl.mem_nhds hx)

omit hZ hne hη hη' in
/-- Linear isometries that preserve `Z` preserve the function. -/
theorem regDist_map (L : V ≃ₗᵢ[ℝ] V) (hL : L '' Z = Z) (x : V) :
    regDist Z η (L x) = regDist Z η x := by
  rw [regDist_eq, regDist_eq,
    ← L.measurePreserving.integral_comp L.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  have h1 : infDist (L w) Z = infDist w Z := by
    conv_lhs => rw [← hL]
    exact infDist_image L.isometry
  simp only [distKernel_one, h1, radialBump, ← map_sub, norm_smul, L.norm_map]

/-- **The derivative in a direction of increase.** If the distance `d` to `Z` increases in the
direction `u` at the rate `κ`, uniformly near `x`, then the derivative of the function in the
direction `u` is at least `κ / (2 d(x))` times its value. -/
theorem le_fderiv_regDist {x u : V} {κ δ : ℝ} (hκ : 0 ≤ κ) (hδ : 2 * η ≤ δ) (hx : x ∉ Z)
    (h : ∀ w, ‖w - x‖ ≤ δ * infDist x Z → ∀ s, 0 ≤ s → s ≤ δ * infDist x Z →
      infDist w Z + κ * s ≤ infDist (w + s • u) Z) :
    κ / (2 * infDist x Z) * regDist Z η x ≤ fderiv ℝ (regDist Z η) x u := by
  have hd := infDist_pos_of_notMem hZ hne hx
  set D := infDist x Z with hD
  have hδ0 : 0 < δ := by linarith
  have hsupp := radialBump_support (V := V) hη hη'
  have hcont := (contDiff_radialBump (V := V) (η := η)).continuous
  have hint : ∀ y, Integrable (distKernel Z (radialBump η) 1 y) := fun y => by
    refine (integrableOn_iff_integrable_of_support_subset fun w hw => ?_).mp
      (integrable_distKernel (x := y) (m := 1) hZ hne hcont hsupp)
    intro hwZ
    exact (lt_of_distKernel_ne_zero hη hw).1.ne' (infDist_zero_of_mem hwZ)
  -- the integrand increases
  have hinc : ∀ s, 0 ≤ s → s ≤ δ * D →
      (1 + κ / (2 * D) * s) * regDist Z η x ≤ regDist Z η (x + s • u) := by
    intro s hs hsD
    have h1 : regDist Z η (x + s • u) =
        ∫ w, distKernel Z (radialBump η) 1 (x + s • u) (w + s • u) := by
      rw [regDist_eq]
      exact (integral_add_right_eq_self
        (fun w => distKernel Z (radialBump η) 1 (x + s • u) w) (s • u)).symm
    rw [h1, regDist_eq, ← integral_const_mul]
    refine integral_mono ((hint x).const_mul _) ((hint _).comp_add_right (s • u)) fun w => ?_
    by_cases h0 : distKernel Z (radialBump η) 1 x w = 0
    · simp only [h0, mul_zero]
      exact distKernel_radialBump_nonneg _ _ _
    obtain ⟨hw0, hw⟩ := lt_of_distKernel_ne_zero hη h0
    obtain ⟨-, h2, h3⟩ := of_distKernel_ne_zero hsupp hw0 h0
    have h4 := h w (by rw [norm_sub_rev]; nlinarith) s hs hsD
    have h5 : (1 + κ / (2 * D) * s) * infDist w Z ≤ infDist (w + s • u) Z := by
      refine le_trans ?_ h4
      have h6 : κ / (2 * D) * s * infDist w Z ≤ κ / (2 * D) * s * (2 * D) := by
        gcongr
      have h7 : κ / (2 * D) * s * (2 * D) = κ * s := by
        field_simp
      linarith
    have h8 : infDist w Z ≤ infDist (w + s • u) Z :=
      (le_add_of_nonneg_right (mul_nonneg hκ hs)).trans h4
    simp only [distKernel_one]
    rw [← mul_assoc, add_sub_add_right_eq_sub]
    refine mul_le_mul h5 (radialBump_le_of_norm_le ?_) (radialBump_nonneg _) infDist_nonneg
    rw [norm_smul, norm_smul, norm_inv, norm_inv, Real.norm_of_nonneg infDist_nonneg,
      Real.norm_of_nonneg infDist_nonneg]
    gcongr
  -- the derivative
  have h1 : HasDerivAt (fun s : ℝ => regDist Z η (x + s • u)) (fderiv ℝ (regDist Z η) x u) 0 := by
    have h2 : HasDerivAt (fun s : ℝ => x + s • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
    have h3 : HasFDerivAt (regDist Z η) (fderiv ℝ (regDist Z η) x) (x + (0 : ℝ) • u) := by
      rw [zero_smul, add_zero]
      exact (((contDiffOn_regDist hZ hne hη hη').contDiffAt
        (hZ.isOpen_compl.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    exact h3.comp_hasDerivAt (0 : ℝ) h2
  refine ge_of_tendsto (h1.tendsto_slope_zero_right) ?_
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < δ * D by positivity)] with s hs
  rw [zero_add, zero_smul, add_zero, smul_eq_mul, le_inv_mul_iff₀ hs.1]
  linarith [hinc s hs.1.le hs.2]

end TopComb.CompactNonprincipalTube
