module

public import TopComb.CarnotCaratheodory.Distance
import TopComb.HeisenbergGroup.Holonomy
import TopComb.MetricCurves.FinslerLength
import TopComb.CarnotCaratheodory.HorizontalCurves
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The lower estimate in the ball-box theorem

Let `F(x, v)` be the length of a velocity vector `v` at the point `x` of a normed space `E`, and
consider the paths that start at `a`. A path of length at most `r` stays in the ball of radius `M r`
about `a` if `‖v‖ ≤ M F(x, v)` near `a` (`norm_sub_le_of_lintegral_lt`). For a linear map `P` let

`‖P v‖ ≤ A ρ F(x, v)` for `‖x - a‖ ≤ ρ`.

Then the integration of `P γ'` along the path gives `‖P(γ - a)‖ ≤ A M r²`
(`exists_forall_norm_le`).

The hypothesis on `P` holds for the control norm of fields `V i` if `P` vanishes on the vectors
`V i a` (`exists_enorm_clm_le_mul_controlNorm`). The theorem on the quotient map `E → E ⧸ H`, where
`H` is the span of these vectors, is one half of the ball-box theorem.
-/

@[expose] public section

open Set Filter MeasureTheory Asymptotics TopComb.LengthStructures TopComb.CarnotCaratheodory
open LengthStructure
open scoped Topology ENNReal NNReal

namespace TopComb.BallBox

variable {E E' ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {F : E → E → ℝ≥0∞} {hF : ∀ x (k : ℝ) v, F x (k • v) = ‖k‖ₑ * F x v} {a : E}

/-! ### Paths of small length -/

/-- **A short path stays near its initial point.** If `‖v‖ ≤ M F(x, v)` for the points `x` of the
ball of radius `R` about `a`, and the length of a path from `a` is less than `r` with `M r < R`,
then the path stays in the closed ball of radius `M r`. -/
theorem norm_sub_le_of_lintegral_lt {M R r : ℝ} (hM : 0 ≤ M) (hr : 0 ≤ r) (hMr : M * r < R)
    (h : ∀ x ∈ Metric.ball a R, ∀ v, ‖v‖ₑ ≤ .ofReal M * F x v) {γ : ℝ → E} {α β : ℝ}
    (hγ : IsPiecewiseC1 γ α β) (ha : γ α = a)
    (hlen : ∫⁻ t in Ioc α β, F (γ t) (deriv γ t) < .ofReal r) :
    ∀ t ∈ Icc α β, ‖γ t - a‖ ≤ M * r := by
  intro t₁ ht₁
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨ρ, hρ, hρ'⟩ := exists_between (lt_min hMr hlt)
  have hcont : ContinuousOn (fun t => ‖γ t - a‖) (Icc α β) :=
    (hγ.continuousOn.sub continuousOn_const).norm
  -- The first parameter `T` for which the path is at distance `ρ` from `a`.
  have hS : IsCompact (Icc α β ∩ (fun t => ‖γ t - a‖) ⁻¹' Ici ρ) :=
    isCompact_Icc.of_isClosed_subset
      (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨T, ⟨hT, hTρ⟩, hmin⟩ := hS.exists_isLeast
    ⟨t₁, ht₁, (hρ'.trans_le (min_le_right _ _)).le⟩
  have hγT := isPathClass_isPiecewiseC1.mono hγ le_rfl hT.1 hT.2
  have h1 : ENNReal.ofReal ρ ≤ ENNReal.ofReal (M * r) := by
    calc ENNReal.ofReal ρ ≤ edist (γ T) (γ α) := by
          rw [edist_dist, dist_eq_norm, ha]
          exact ENNReal.ofReal_le_ofReal hTρ
      _ ≤ eVariationOn γ (Icc α T) :=
          eVariationOn.edist_le γ (right_mem_Icc.2 hT.1) (left_mem_Icc.2 hT.1)
      _ = ∫⁻ t in Ioc α T, ‖deriv γ t‖ₑ := hγT.eVariationOn_eq
      _ ≤ ∫⁻ t in Ioc α T, .ofReal M * F (γ t) (deriv γ t) := by
          refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioc).2 ?_)
          filter_upwards [volume.ae_ne T] with t htT ht
          refine h _ ?_ _
          rw [Metric.mem_ball, dist_eq_norm]
          by_contra hge
          refine htT (le_antisymm ht.2 (hmin ⟨⟨ht.1.le, ht.2.trans hT.2⟩, ?_⟩))
          exact (hρ'.trans_le (min_le_left _ _)).le.trans (not_lt.1 hge)
      _ = .ofReal M * ∫⁻ t in Ioc α T, F (γ t) (deriv γ t) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ .ofReal M * .ofReal r := by
          gcongr
          exact (lintegral_mono_set (Ioc_subset_Ioc_right hT.2)).trans hlen.le
      _ = .ofReal (M * r) := (ENNReal.ofReal_mul hM).symm
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  exact hρ.not_ge h1

/-- **Integration along a path.** If `‖P v‖ ≤ K F(x, v)` at the points of a path, then `P` changes
by at most `K` times the length of the path. -/
theorem enorm_clm_sub_le {K : ℝ≥0∞} (hK : K ≠ ∞) (P : E →L[ℝ] E') {γ : ℝ → E} {α β : ℝ}
    (hγ : IsPiecewiseC1 γ α β) (h : ∀ t ∈ Icc α β, ∀ v, ‖P v‖ₑ ≤ K * F (γ t) v) :
    ‖P (γ β - γ α)‖ₑ ≤ K * ∫⁻ t in Ioc α β, F (γ t) (deriv γ t) := by
  have h1 := hγ.clm_comp P
  calc ‖P (γ β - γ α)‖ₑ = edist (P (γ β)) (P (γ α)) := by rw [eDist_eq_eNorm_sub, map_sub]
    _ ≤ eVariationOn (fun t => P (γ t)) (Icc α β) :=
        eVariationOn.edist_le (fun t => P (γ t)) (right_mem_Icc.2 hγ.le) (left_mem_Icc.2 hγ.le)
    _ = ∫⁻ t in Ioc α β, ‖deriv (fun t => P (γ t)) t‖ₑ := h1.eVariationOn_eq
    _ ≤ ∫⁻ t in Ioc α β, K * F (γ t) (deriv γ t) := by
        refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioc).2 ?_)
        filter_upwards [HeisenbergGroup.ae_hasDerivAt_of_isPiecewiseC1 hγ] with t h2 ht
        have h3 : HasDerivAt (fun t => P (γ t)) (P (deriv γ t)) t :=
          P.hasFDerivAt.comp_hasDerivAt t (h2 ht)
        rw [h3.deriv]
        exact h t (Ioc_subset_Icc_self ht) _
    _ = K * ∫⁻ t in Ioc α β, F (γ t) (deriv γ t) := lintegral_const_mul' _ _ hK

/-- **The lower estimate.** Suppose that `‖v‖ ≤ M F(x, v)` for `x` near `a`, and that the linear map
`P` satisfies `‖P v‖ ≤ A ρ F(x, v)` for `‖x - a‖ ≤ ρ` and all small `ρ > 0`. If the distance of `x`
from `a` is less than the small number `r`, then `‖x - a‖ ≤ M r` and `‖P (x - a)‖ ≤ A M r²`. -/
theorem exists_forall_norm_le {Ω : Set E} (ha : a ∈ Ω) {M A : ℝ} (hM : 0 < M) (hA : 0 ≤ A)
    (h : ∀ᶠ x in 𝓝 a, ∀ v, ‖v‖ₑ ≤ .ofReal M * F x v) (P : E →L[ℝ] E')
    (hP : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ x ∈ Metric.closedBall a ρ, ∀ v,
      ‖P v‖ₑ ≤ .ofReal (A * ρ) * F x v) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x : Ω, (finslerOn F hF Ω).pathEDist ⟨a, ha⟩ x < .ofReal r →
      ‖(x : E) - a‖ ≤ M * r ∧ ‖P (x - a)‖ ≤ A * M * r ^ 2 := by
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.1 h
  have ht : Tendsto (fun r : ℝ => M * r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : Continuous fun r : ℝ => M * r := by fun_prop
      simpa using (h1.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos hM hr
  filter_upwards [ht.eventually hP, (ht.mono_right nhdsWithin_le_nhds).eventually_lt_const hR,
    self_mem_nhdsWithin] with r h1 h2 (hr : 0 < r) x hx
  obtain ⟨γ, α, β, hγ, -, hγα, hγβ, hlen⟩ := pathEDist_finslerOn_lt_iff.1 hx
  have h3 := norm_sub_le_of_lintegral_lt hM.le hr.le h2 hball hγ hγα hlen
  refine ⟨hγβ ▸ h3 β (right_mem_Icc.2 hγ.le), ?_⟩
  have h4 := enorm_clm_sub_le (F := F) ENNReal.ofReal_ne_top P hγ fun t ht => h1 (γ t) (by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact h3 t ht)
  rw [hγα, hγβ] at h4
  have h5 : ‖P (x - a)‖ₑ ≤ .ofReal (A * M * r ^ 2) := by
    refine h4.trans ?_
    calc ENNReal.ofReal (A * (M * r)) * ∫⁻ t in Ioc α β, F (γ t) (deriv γ t)
        ≤ .ofReal (A * (M * r)) * .ofReal r := by gcongr
      _ = .ofReal (A * M * r ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
  rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h5

/-! ### The control norm near a point -/

section Control

variable [Fintype ι] {V : ι → E → E}

/-- Near a point where the fields are continuous, the norm is at most a constant multiple of the
control norm. -/
theorem exists_enorm_le_mul_controlNorm (hV : ∀ i, ContinuousAt (V i) a) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ x in 𝓝 a, ∀ v, ‖v‖ₑ ≤ .ofReal M * controlNorm V x v := by
  have hc : ContinuousAt (fun x => ∑ i, ‖V i x‖) a :=
    tendsto_finsetSum _ fun i _ => (hV i).norm
  have h0 : 0 ≤ ∑ i, ‖V i a‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  refine ⟨∑ i, ‖V i a‖ + 1, by positivity, ?_⟩
  filter_upwards [hc.eventually_lt_const (lt_add_one _)] with x hx
  refine enorm_le_mul_controlNorm_of_le (ENNReal.ofReal_pos.2 (by positivity)).ne' ?_
  simp only [← ofReal_norm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => norm_nonneg _]
  exact ENNReal.ofReal_le_ofReal hx.le

/-- If the linear map `P` vanishes on the vectors `V i a`, then `‖P v‖ ≤ A ρ |v|` for the control
norm `|v|` at a point `x` with `‖x - a‖ ≤ ρ`. -/
theorem exists_enorm_clm_le_mul_controlNorm (hV : ∀ i, ContDiffAt ℝ 1 (V i) a) (P : E →L[ℝ] E')
    (hP : ∀ i, P (V i a) = 0) : ∃ A : ℝ, 0 < A ∧ ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      ∀ x ∈ Metric.closedBall a ρ, ∀ v, ‖P v‖ₑ ≤ .ofReal (A * ρ) * controlNorm V x v := by
  have h1 (i : ι) : (fun x => P (V i x)) =O[𝓝 a] fun x => x - a := by
    have h2 := (P.differentiableAt.comp a ((hV i).differentiableAt one_ne_zero)).isBigO_sub
    simpa [Function.comp_def, hP i] using h2
  have h3 : (fun x => ∑ i, ‖P (V i x)‖) =O[𝓝 a] fun x => x - a :=
    IsBigO.fun_sum fun i _ => (h1 i).norm_left
  obtain ⟨A, hA, h4⟩ := h3.exists_pos
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.1 h4.bound
  refine ⟨A, hA, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR)]
    with ρ (hρ : 0 < ρ) (hρR : ρ < R) x hx v
  by_cases hv : controlNorm V x v = ∞
  · rw [hv, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  obtain ⟨u, hu, hu'⟩ := exists_enorm_eq_controlNorm hv
  rw [← hu', ← hu]
  have h5 := enorm_controlMap_apply_le (fun i (_ : E') => P (V i x)) 0 u
  rw [controlMap_apply] at h5
  simp only [map_sum, map_smul]
  refine h5.trans ?_
  gcongr
  simp only [← ofReal_norm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => norm_nonneg _]
  refine ENNReal.ofReal_le_ofReal ?_
  have h6 := hball x (Metric.closedBall_subset_ball hρR hx)
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  refine ((le_abs_self _).trans h6).trans ?_
  gcongr

/-- **Distributions of constant rank.** If the vectors `V i a` are linearly independent, then near
`a` the control norm on the span of the vectors `V i x` is at most a constant multiple of the norm.
-/
theorem exists_controlNorm_le_mul_enorm
    (hV : ∀ i, ContinuousAt (V i) a) (hli : LinearIndependent ℝ fun i => V i a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 a, ∀ v ∈ Submodule.span ℝ (range fun i => V i x),
      controlNorm V x v ≤ .ofReal C * ‖v‖ₑ := by
  have hc : ContinuousAt (controlMap V) a := by
    refine tendsto_finsetSum _ fun k _ => ?_
    exact ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ ι) E
      (EuclideanSpace.proj k)).continuous.tendsto _).comp (hV k)
  have hinj : Function.Injective (controlMap V a) := by
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    rw [controlMap_apply] at hu
    ext i
    exact Fintype.linearIndependent_iff.1 hli _ hu i
  obtain ⟨K, hK, hKa⟩ := (controlMap V a).exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 hinj)
  have hK' : (0 : ℝ) < K := hK
  have h1 : ∀ᶠ x in 𝓝 a, ‖controlMap V x - controlMap V a‖ < (2 * K : ℝ)⁻¹ := by
    have h2 : Tendsto (fun x => ‖controlMap V x - controlMap V a‖) (𝓝 a) (𝓝 0) := by
      have h3 := (hc.tendsto.sub_const (controlMap V a)).norm
      rwa [sub_self, norm_zero] at h3
    exact h2.eventually_lt_const (by positivity)
  refine ⟨2 * K, by positivity, ?_⟩
  filter_upwards [h1] with x hx v hv
  rw [← range_controlMap] at hv
  obtain ⟨u, rfl⟩ := hv
  refine (controlNorm_le (u := u) (by simp)).trans ?_
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : ‖u‖ ≤ K * ‖controlMap V a u‖ := by
    simpa [dist_eq_norm] using hKa.le_mul_dist u 0
  have h4 : ‖controlMap V a u‖ ≤ ‖controlMap V x u‖ + (2 * K : ℝ)⁻¹ * ‖u‖ := by
    have h5 : ‖(controlMap V x - controlMap V a) u‖ ≤ (2 * K : ℝ)⁻¹ * ‖u‖ :=
      ((controlMap V x - controlMap V a).le_opNorm u).trans (by gcongr)
    have h6 := norm_sub_norm_le (controlMap V a u) (controlMap V x u)
    rw [sub_apply, norm_sub_rev] at h5
    linarith
  have h7 : (K : ℝ) * ((2 * K : ℝ)⁻¹ * ‖u‖) = ‖u‖ / 2 := by field_simp
  have h8 := mul_le_mul_of_nonneg_left h4 hK'.le
  rw [mul_add, h7] at h8
  change ‖u‖ ≤ 2 * K * ‖controlMap V x u‖
  linarith

end Control

end TopComb.BallBox
