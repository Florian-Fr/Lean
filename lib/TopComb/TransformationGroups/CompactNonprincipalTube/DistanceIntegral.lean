module

public import TopComb.TransformationGroups.NonprincipalTube.SymbolBounds
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Integrals with the distance to a closed set as scale

Let `Z` be a closed subset of a Euclidean space `V` of dimension `n`, and let `d` be the distance to
`Z`. For a smooth function `Θ` on `V` that vanishes outside the ball of radius `1/2` and an integer
`m` the function

  `x ↦ ∫ d(w)ᵐ Θ((x - w) / d(w)) dw` (`distIntegral`), where `w` runs over the complement of `Z`,

is smooth off `Z`, and its derivatives of order `k` are bounded by multiples of `d^(m + n - k)`
(`contDiffOn_distIntegral`, `weightedBound_distIntegral`): the derivative is an integral of the same
kind, with the derivative of `Θ` and `m - 1` in the place of `Θ` and `m`. Such regularized distances
are used in E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, VI.2,
with another construction.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Metric MeasureTheory Module TopComb.NonprincipalTube
open scoped ContDiff

namespace TopComb.CompactNonprincipalTube

theorem zpow_le_of_le_two_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h1 : a ≤ 2 * b)
    (h2 : b ≤ 2 * a) (m : ℤ) : a ^ m ≤ 2 ^ m.natAbs * b ^ m := by
  obtain ⟨k, rfl | rfl⟩ := m.eq_nat_or_neg
  · rw [Int.natAbs_natCast, zpow_natCast, zpow_natCast, ← mul_pow]
    exact pow_le_pow_left₀ ha.le h1 k
  · rw [Int.natAbs_neg, Int.natAbs_natCast, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
      ← div_eq_mul_inv, ← div_pow, ← inv_pow]
    refine pow_le_pow_left₀ (inv_nonneg.mpr ha.le) ?_ k
    rw [inv_eq_one_div, div_le_div_iff₀ ha hb]
    linarith

variable {V F : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The integrand `d(w)ᵐ Θ((x - w) / d(w))`. -/
def distKernel (Z : Set V) (Θ : V → F) (m : ℤ) (x w : V) : F :=
  infDist w Z ^ m • Θ ((infDist w Z)⁻¹ • (x - w))

/-- The integral of `d(w)ᵐ Θ((x - w) / d(w))` over the complement of `Z`. -/
def distIntegral [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] (Z : Set V) (Θ : V → F)
    (m : ℤ) (x : V) : F := ∫ w in Zᶜ, distKernel Z Θ m x w

variable {Z : Set V} {Θ : V → F} {m : ℤ} {x w : V}

omit [InnerProductSpace ℝ V] in
theorem infDist_pos_of_notMem (hZ : IsClosed Z) (hne : Z.Nonempty) (hw : w ∉ Z) :
    0 < infDist w Z := (hZ.notMem_iff_infDist_pos hne).mp hw

/-- Where the integrand is not zero the scales at `x` and `w` are comparable. -/
theorem of_distKernel_ne_zero (hΘ : ∀ u, 1 / 2 < ‖u‖ → Θ u = 0) (hw : 0 < infDist w Z)
    (h : distKernel Z Θ m x w ≠ 0) :
    ‖x - w‖ ≤ infDist w Z / 2 ∧ infDist x Z ≤ 2 * infDist w Z ∧
      infDist w Z ≤ 2 * infDist x Z := by
  have h1 : ‖(infDist w Z)⁻¹ • (x - w)‖ ≤ 1 / 2 := by
    by_contra! h2
    exact h (by rw [distKernel, hΘ _ h2, smul_zero])
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hw.le, inv_mul_le_iff₀ hw] at h1
  have h2 := infDist_le_infDist_add_dist (s := Z) (x := x) (y := w)
  have h3 := infDist_le_infDist_add_dist (s := Z) (x := w) (y := x)
  rw [dist_eq_norm] at h2 h3
  rw [norm_sub_rev] at h3
  exact ⟨by linarith, by linarith, by linarith⟩

theorem norm_distKernel_le (hΘ : ∀ u, 1 / 2 < ‖u‖ → Θ u = 0) {C : ℝ} (hC : ∀ u, ‖Θ u‖ ≤ C)
    (hw : 0 < infDist w Z) :
    ‖distKernel Z Θ m x w‖ ≤
      (closedBall x (infDist x Z)).indicator (fun _ => 2 ^ m.natAbs * C * infDist x Z ^ m) w := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  by_cases h : distKernel Z Θ m x w = 0
  · rw [h, norm_zero]
    exact indicator_nonneg (fun _ _ => by have := infDist_nonneg (x := x) (s := Z); positivity) _
  · obtain ⟨h1, h2, h3⟩ := of_distKernel_ne_zero hΘ hw h
    rw [indicator_of_mem (by rw [mem_closedBall, dist_comm, dist_eq_norm]; linarith), distKernel,
      norm_smul, norm_zpow, Real.norm_of_nonneg hw.le, mul_right_comm]
    exact mul_le_mul (zpow_le_of_le_two_mul hw (by linarith) h3 h2 m) (hC _) (norm_nonneg _)
      (by have := infDist_nonneg (x := x) (s := Z); positivity)

theorem continuousOn_distKernel (hZ : IsClosed Z) (hne : Z.Nonempty) (hc : Continuous Θ) :
    ContinuousOn (distKernel Z Θ m x) Zᶜ := by
  have h1 : ContinuousOn (fun w => infDist w Z) Zᶜ := (continuous_infDist_pt Z).continuousOn
  have h2 : ∀ w ∈ Zᶜ, infDist w Z ≠ 0 := fun w hw => (infDist_pos_of_notMem hZ hne hw).ne'
  exact (h1.zpow₀ m fun w hw => Or.inl (h2 w hw)).smul
    (hc.comp_continuousOn ((h1.inv₀ h2).smul (continuous_const.sub continuous_id).continuousOn))

theorem hasFDerivAt_distKernel (hw : infDist w Z ≠ 0) (hd : Differentiable ℝ Θ) (x : V) :
    HasFDerivAt (fun x => distKernel Z Θ m x w) (distKernel Z (fderiv ℝ Θ) (m - 1) x w) x := by
  have h1 : HasFDerivAt (fun x : V => (infDist w Z)⁻¹ • (x - w))
      ((infDist w Z)⁻¹ • ContinuousLinearMap.id ℝ V) x :=
    ((hasFDerivAt_id x).sub_const w).const_smul _
  refine (((hd _).hasFDerivAt.comp x h1).const_smul (infDist w Z ^ m)).congr_fderiv ?_
  rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, smul_smul, ← zpow_sub_one₀ hw]
  rfl

theorem fderiv_eq_zero_of_support {u : V} (hΘ : ∀ u, 1 / 2 < ‖u‖ → Θ u = 0) (hu : 1 / 2 < ‖u‖) :
    fderiv ℝ Θ u = 0 := by
  have h1 : Θ =ᶠ[𝓝 u] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hu] with v hv
      using hΘ v hv
  rw [h1.fderiv_eq, fderiv_fun_const]
  rfl

variable [FiniteDimensional ℝ V]

omit [NormedSpace ℝ F] in
theorem exists_norm_le_of_support (hc : Continuous Θ) (hΘ : ∀ u, 1 / 2 < ‖u‖ → Θ u = 0) :
    ∃ C, ∀ u, ‖Θ u‖ ≤ C :=
  hc.bounded_above_of_compact_support (.of_support_subset_isCompact (isCompact_closedBall 0 (1 / 2))
    fun u hu => mem_closedBall_zero_iff.mpr (not_lt.mp fun h => hu (hΘ u h)))

variable [MeasurableSpace V] [BorelSpace V]

theorem integrable_indicator_closedBall (x : V) (r C : ℝ) (μ : Measure V)
    [IsFiniteMeasureOnCompacts μ] :
    Integrable ((closedBall x r).indicator fun _ => C) μ :=
  (integrable_indicator_iff measurableSet_closedBall).mpr
    (integrableOn_const (isCompact_closedBall x r).measure_lt_top.ne)

theorem aestronglyMeasurable_distKernel (hZ : IsClosed Z) (hne : Z.Nonempty) (hc : Continuous Θ) :
    AEStronglyMeasurable (distKernel Z Θ m x) (volume.restrict Zᶜ) :=
  (continuousOn_distKernel hZ hne hc).aestronglyMeasurable hZ.isOpen_compl.measurableSet

theorem ae_infDist_pos (hZ : IsClosed Z) (hne : Z.Nonempty) :
    ∀ᵐ w ∂(volume.restrict Zᶜ : Measure V), 0 < infDist w Z :=
  (ae_restrict_mem hZ.isOpen_compl.measurableSet).mono fun _ hw => infDist_pos_of_notMem hZ hne hw

theorem integrable_distKernel (hZ : IsClosed Z) (hne : Z.Nonempty) (hc : Continuous Θ)
    (hΘ : ∀ u, 1 / 2 < ‖u‖ → Θ u = 0) :
    IntegrableOn (distKernel Z Θ m x) Zᶜ := by
  obtain ⟨C, hC⟩ := exists_norm_le_of_support hc hΘ
  exact (integrable_indicator_closedBall x _ _ _).mono'
    (aestronglyMeasurable_distKernel hZ hne hc)
    ((ae_infDist_pos hZ hne).mono fun w hw => norm_distKernel_le hΘ hC hw)

/-- **The derivative of the integral** is an integral of the same kind. -/
theorem hasFDerivAt_distIntegral (hZ : IsClosed Z) (hne : Z.Nonempty) (hc : ContDiff ℝ ∞ Θ)
    (hΘ : ∀ u, 1 / 2 < ‖u‖ → Θ u = 0) (hx : x ∉ Z) :
    HasFDerivAt (distIntegral Z Θ m) (distIntegral Z (fderiv ℝ Θ) (m - 1) x) x := by
  have hd := infDist_pos_of_notMem hZ hne hx
  set D := infDist x Z with hD
  have hc' : Continuous (fderiv ℝ Θ) := hc.continuous_fderiv (by simp)
  have hΘ' : ∀ u, 1 / 2 < ‖u‖ → fderiv ℝ Θ u = 0 := fun u hu => fderiv_eq_zero_of_support hΘ hu
  obtain ⟨C, hC⟩ := exists_norm_le_of_support hc' hΘ'
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set M := 2 ^ (m - 1).natAbs * C * (2 ^ (m - 1).natAbs * D ^ (m - 1)) with hM
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (s := ball x (D / 4))
    (bound := (closedBall x (2 * D)).indicator fun _ => M)
    (ball_mem_nhds x (by positivity))
    (Eventually.of_forall fun y => aestronglyMeasurable_distKernel hZ hne hc.continuous)
    (integrable_distKernel hZ hne hc.continuous hΘ) (aestronglyMeasurable_distKernel hZ hne hc')
    ?_ (integrable_indicator_closedBall x _ _ _)
    ((ae_infDist_pos hZ hne).mono fun w hw y _ =>
      hasFDerivAt_distKernel hw.ne' (hc.differentiable (by simp)) y)
  refine (ae_infDist_pos hZ hne).mono fun w hw y hy => ?_
  refine (norm_distKernel_le hΘ' hC hw).trans ?_
  rw [mem_ball] at hy
  have h1 := infDist_le_infDist_add_dist (s := Z) (x := x) (y := y)
  have h2 := infDist_le_infDist_add_dist (s := Z) (x := y) (y := x)
  rw [dist_comm] at h1
  have hy0 : 0 < infDist y Z := by linarith
  by_cases hwy : w ∈ closedBall y (infDist y Z)
  · rw [indicator_of_mem hwy,
      indicator_of_mem (closedBall_subset_closedBall' (by linarith) hwy)]
    exact mul_le_mul_of_nonneg_left (zpow_le_of_le_two_mul hy0 hd (by linarith) (by linarith) _)
      (by positivity)
  · rw [indicator_of_notMem hwy]
    exact indicator_nonneg (fun _ _ => by positivity) w

theorem contDiffOn_distIntegral (hZ : IsClosed Z) (hne : Z.Nonempty) (hc : ContDiff ℝ ∞ Θ)
    (hΘ : ∀ u, 1 / 2 < ‖u‖ → Θ u = 0) : ContDiffOn ℝ ∞ (distIntegral Z Θ m) Zᶜ := by
  rw [contDiffOn_infty]
  intro k
  induction k generalizing F m with
  | zero =>
    exact contDiffOn_zero.mpr fun x hx =>
      (hasFDerivAt_distIntegral hZ hne hc hΘ hx).continuousAt.continuousWithinAt
  | succ k ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hZ.isOpen_compl]
    refine ⟨fun x hx => (hasFDerivAt_distIntegral hZ hne hc hΘ
      hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    refine (ih (hc.fderiv_right (by simp)) (fun u hu => fderiv_eq_zero_of_support hΘ hu)).congr
      fun x hx => (hasFDerivAt_distIntegral hZ hne hc hΘ hx).fderiv

theorem exists_norm_distIntegral_le (hZ : IsClosed Z) (hne : Z.Nonempty) (hc : Continuous Θ)
    (hΘ : ∀ u, 1 / 2 < ‖u‖ → Θ u = 0) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ Zᶜ,
      ‖distIntegral Z Θ m x‖ ≤ C * infDist x Z ^ (m + (finrank ℝ V : ℤ)) := by
  obtain ⟨C, hC⟩ := exists_norm_le_of_support hc hΘ
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set b := (volume : Measure V).real (ball 0 1)
  have hb : 0 ≤ b := measureReal_nonneg
  refine ⟨2 ^ m.natAbs * C * b, by positivity, fun x hx => ?_⟩
  have hd := infDist_pos_of_notMem hZ hne hx
  refine (norm_integral_le_of_norm_le (integrable_indicator_closedBall x (infDist x Z)
    (2 ^ m.natAbs * C * infDist x Z ^ m) _)
    ((ae_infDist_pos hZ hne).mono fun w hw => norm_distKernel_le hΘ hC hw)).trans ?_
  refine (setIntegral_le_integral (integrable_indicator_closedBall x _ _ _)
    (Eventually.of_forall fun w => indicator_nonneg (fun _ _ => by positivity) w)).trans_eq ?_
  rw [integral_indicator measurableSet_closedBall, setIntegral_const,
    Measure.addHaar_real_closedBall _ _ hd.le, zpow_add₀ hd.ne', zpow_natCast, smul_eq_mul]
  ring

/-- **The order of the integral.** -/
theorem weightedBound_distIntegral (hZ : IsClosed Z) (hne : Z.Nonempty) (hc : ContDiff ℝ ∞ Θ)
    (hΘ : ∀ u, 1 / 2 < ‖u‖ → Θ u = 0) (n : ℕ) :
    WeightedBound Zᶜ (fun x => infDist x Z) n (m + (finrank ℝ V : ℤ)) (distIntegral Z Θ m) := by
  induction n generalizing F m with
  | zero =>
    obtain ⟨C, hC, h⟩ := exists_norm_distIntegral_le (m := m) hZ hne hc.continuous hΘ
    exact weightedBound_zero hC h
  | succ n ih =>
    obtain ⟨C, hC, h⟩ := exists_norm_distIntegral_le (m := m) hZ hne hc.continuous hΘ
    refine weightedBound_succ hC h ?_
    have h1 := ih (m := m - 1) (hc.fderiv_right (m := ∞) (by simp))
      (fun u hu => fderiv_eq_zero_of_support hΘ hu)
    rw [show m - 1 + (finrank ℝ V : ℤ) = m + (finrank ℝ V : ℤ) - 1 by ring] at h1
    exact h1.congr hZ.isOpen_compl Subset.rfl
      fun x hx => (hasFDerivAt_distIntegral hZ hne hc hΘ hx).fderiv

end TopComb.CompactNonprincipalTube
