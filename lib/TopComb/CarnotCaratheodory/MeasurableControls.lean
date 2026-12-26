module

public import TopComb.CarnotCaratheodory.Plaques
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Curves with measurable controls

Let `V i` be finitely many vector fields of class `C²` on an open set `U`, and let `σ` be an
absolutely continuous curve in `U` with `σ' = Σ uᵢ Vᵢ(σ)` at almost all times, where the control `u`
is measurable and bounded. The curve need not be piecewise continuously differentiable. Its length
is nevertheless an upper bound for the distance that is defined by piecewise continuously
differentiable paths (`eventually_pathEDist_le_lintegral`).

For the proof, one replaces `u` by continuous controls that converge to `u` almost everywhere. The
corresponding curves converge uniformly to `σ`, but their ends are different from the end of `σ`. By
`exists_plaque` the control distance of the ends tends to `0`. No condition on the brackets of the
fields is needed.
-/

@[expose] public section

open Set Filter MeasureTheory TopComb.LengthStructures LengthStructure
open scoped Topology ENNReal NNReal

namespace TopComb.CarnotCaratheodory

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Continuous approximation of a bounded measurable function -/

/-- A bounded measurable function on a set of finite measure is the limit almost everywhere of
continuous functions with the same bound. -/
theorem exists_continuous_tendsto_ae {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {u : ℝ → W} {s : Set ℝ} {K : ℝ} (hK : 0 < K) (hs : volume s ≠ ∞)
    (hu : AEStronglyMeasurable u (volume.restrict s)) (hb : ∀ t, ‖u t‖ ≤ K) :
    ∃ w : ℕ → ℝ → W, (∀ n, Continuous (w n)) ∧ (∀ n t, ‖w n t‖ ≤ K) ∧
      ∀ᵐ t ∂volume.restrict s, Tendsto (fun n => w n t) atTop (𝓝 (u t)) := by
  have : IsFiniteMeasure (volume.restrict s) := ⟨by simpa using hs.lt_top⟩
  have hu1 : MemLp u 1 (volume.restrict s) := .of_bound hu K (.of_forall hb)
  choose g _ hg hgc _ using fun n : ℕ => hu1.exists_hasCompactSupport_eLpNorm_sub_le
    ENNReal.one_ne_top (ε := ((n : ℝ≥0∞) + 1)⁻¹) (by simp)
  have h0 : Tendsto (fun n => eLpNorm (g n - u) 1 (volume.restrict s)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((ENNReal.tendsto_inv_nat_nhds_zero).comp (tendsto_add_atTop_nat 1)) (fun _ => zero_le)
      fun n => ?_
    rw [eLpNorm_sub_comm]
    simpa using hg n
  obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
    h0).exists_seq_tendsto_ae
  -- The radial retraction onto the ball of radius `K`.
  let ρ : W → W := fun x => (K / max K ‖x‖) • x
  have hm (x : W) : 0 < max K ‖x‖ := hK.trans_le (le_max_left _ _)
  have hρ : Continuous ρ :=
    (continuous_const.div (continuous_const.max continuous_norm) fun x => (hm x).ne').smul
      continuous_id
  have hρb (x : W) : ‖ρ x‖ ≤ K := by
    rw [norm_smul, Real.norm_of_nonneg (div_pos hK (hm x)).le, div_mul_eq_mul_div,
      div_le_iff₀ (hm x)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hK.le
  have hρi (x : W) (hx : ‖x‖ ≤ K) : ρ x = x := by
    simp only [ρ, max_eq_left hx, div_self hK.ne', one_smul]
  refine ⟨fun n t => ρ (g (φ n) t), fun n => hρ.comp (hgc _), fun n t => hρb _, ?_⟩
  filter_upwards [hφ] with t ht
  simpa only [Function.comp_def, hρi _ (hb t)] using (hρ.tendsto (u t)).comp ht

/-! ### Curves with continuous controls -/

/-- The local bounds for the control map of fields of class `C¹`. -/
theorem exists_lipschitz_controlMap [Fintype ι] {V : ι → E → E} {U : Set E} (hU : IsOpen U)
    (hV : ∀ i, ContDiffOn ℝ 1 (V i) U) {q : E} (hq : q ∈ U) :
    ∃ L : ℝ≥0, ∀ᶠ r in 𝓝[>] (0 : ℝ), LipschitzOnWith L (controlMap V) (Metric.closedBall q r) ∧
      ∀ x ∈ Metric.closedBall q r, ‖controlMap V x‖ ≤ L := by
  have h1 : ContDiffAt ℝ 1 (controlMap V) q := by
    have h2 : ContDiffAt ℝ 1 (fun x => ∑ i, ContinuousLinearMap.smulRightL ℝ
        (EuclideanSpace ℝ ι) E (EuclideanSpace.proj i) (V i x)) q :=
      ContDiffAt.sum fun i _ => (ContinuousLinearMap.contDiff _).contDiffAt.comp q
        ((hV i).contDiffAt (hU.mem_nhds hq))
    exact h2
  obtain ⟨L, B, hB, hL⟩ := h1.exists_lipschitzOnWith
  have h2 : ∀ᶠ x in 𝓝 q, ‖controlMap V x‖ < ‖controlMap V q‖ + 1 :=
    h1.continuousAt.norm.eventually_lt_const (by linarith)
  obtain ⟨r₀, hr₀, hr₀'⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem hB h2)
  refine ⟨max L (‖controlMap V q‖₊ + 1), ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hr₀] with r hr
  have h3 := (Metric.closedBall_subset_closedBall hr.2).trans hr₀'
  refine ⟨(hL.mono fun x hx => (h3 hx).1).weaken (le_max_left _ _), fun x hx => ?_⟩
  refine (h3 hx).2.le.trans ?_
  push_cast
  exact le_max_right _ _

/-- **Curves with a continuous control.** Near a point `q` of `U` the equation `γ' = Σ wᵢ Vᵢ(γ)` has
a solution on an interval whose length depends only on the bound `K` of the control `w`. -/
theorem exists_curve_of_continuous_control [Fintype ι] [FiniteDimensional ℝ E] {V : ι → E → E}
    {q : E} {r : ℝ} {K L : ℝ≥0} (hr : 0 < r)
    (hLip : LipschitzOnWith L (controlMap V) (Metric.closedBall q r))
    (hbd : ∀ x ∈ Metric.closedBall q r, ‖controlMap V x‖ ≤ L) :
    ∃ τ > 0, ∀ w : ℝ → EuclideanSpace ℝ ι, Continuous w → (∀ t, ‖w t‖ ≤ K) → ∀ (t₁ : ℝ),
      ∀ x ∈ Metric.closedBall q (r / 2), ∃ γ : ℝ → E, γ t₁ = x ∧ ∀ t, |t - t₁| < τ →
        HasDerivAt γ (controlMap V (γ t) (w t)) t ∧ γ t ∈ Metric.closedBall q r := by
  have := FiniteDimensional.completeSpace ℝ E
  set τ : ℝ := r / 2 / (L * K + 1)
  have hLK : (0 : ℝ) < L * K + 1 := by positivity
  have hτ : 0 < τ := by positivity
  refine ⟨τ, hτ, fun w hw hwK t₁ x hx => ?_⟩
  have ht₁ : t₁ ∈ Icc (t₁ - τ) (t₁ + τ) := ⟨by linarith, by linarith⟩
  have hsub : Metric.closedBall x (r / 2) ⊆ Metric.closedBall q r := by
    refine Metric.closedBall_subset_closedBall' ?_
    rw [Metric.mem_closedBall] at hx
    linarith
  have hP : IsPicardLindelof (fun t y => controlMap V y (w t)) (⟨t₁, ht₁⟩ : Icc (t₁ - τ) (t₁ + τ))
      x ⟨r / 2, by positivity⟩ 0 (L * K) (L * K) := by
    refine ⟨fun t _ => ?_, fun y _ => ?_, fun t _ y hy => ?_, ?_⟩
    · refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
      have h1 := hLip.dist_le_mul y (hsub hy) z (hsub hz)
      rw [dist_eq_norm, ← sub_apply]
      calc ‖(controlMap V y - controlMap V z) (w t)‖
          ≤ ‖controlMap V y - controlMap V z‖ * ‖w t‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (L * dist y z) * K := by
            rw [← dist_eq_norm]
            exact mul_le_mul h1 (hwK t) (norm_nonneg _) (by positivity)
        _ = (L * K : ℝ≥0) * dist y z := by
            push_cast
            ring
    · exact ((controlMap V y).continuous.comp hw).continuousOn
    · calc ‖controlMap V y (w t)‖ ≤ ‖controlMap V y‖ * ‖w t‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ L * K := mul_le_mul (hbd y (hsub hy)) (hwK t) (norm_nonneg _) (NNReal.coe_nonneg _)
    · simp only [add_sub_cancel_left, sub_sub_cancel, max_self, NNReal.coe_zero,
        sub_zero]
      change ((L * K : ℝ≥0) : ℝ) * (r / 2 / (L * K + 1)) ≤ r / 2
      rw [mul_div_assoc', div_le_iff₀ hLK]
      push_cast
      nlinarith
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hP (Metric.mem_closedBall_self le_rfl)
  have hα₁ : α.compProj t₁ = x := by
    have h1 := α.mem_closedBall₀
    rw [← ODE.FunSpace.compProj_val] at h1
    simpa using h1
  refine ⟨α.compProj, hα₁, fun t ht => ?_⟩
  have htI : t ∈ Ioo (t₁ - τ) (t₁ + τ) := by
    rw [abs_lt] at ht
    constructor <;> linarith
  have htI' := Ioo_subset_Icc_self htI
  refine ⟨?_, hsub (α.compProj_mem_closedBall hP.mul_max_le)⟩
  have h1 := ODE.hasDerivWithinAt_picard_Icc ht₁ hP.continuousOn_uncurry
    α.continuous_compProj.continuousOn
    (fun _ _ => α.compProj_mem_closedBall hP.mul_max_le) x htI'
  refine (h1.congr_of_mem (fun t' ht' => ?_) htI').hasDerivAt (Icc_mem_nhds htI.1 htI.2)
  nth_rw 1 [← hα]
  rw [ODE.FunSpace.compProj_of_mem ht']
  exact ODE.FunSpace.next_apply hP (Metric.mem_closedBall_self le_rfl) α

/-- **Convergence of the curves.** Let the controls `w n` with a common bound `K` converge to `u`
almost everywhere, and let `γ n` and `σ` be curves with these controls in a ball on which the
control map is Lipschitz and bounded with the constant `L`. If they have the same value at `t₁` and
the interval is short, then `γ n` converges to `σ`. -/
theorem tendsto_curve_of_tendsto_control [Fintype ι] [FiniteDimensional ℝ E] {V : ι → E → E}
    {q : E} {r c d t₁ : ℝ} {K L : ℝ≥0} (hcd : c ≤ d) (ht₁ : t₁ ∈ Icc c d)
    (hcdL : (L * K : ℝ≥0∞) * volume (Icc c d) ≤ 2⁻¹)
    (hLip : LipschitzOnWith L (controlMap V) (Metric.closedBall q r))
    (hbd : ∀ x ∈ Metric.closedBall q r, ‖controlMap V x‖ ≤ L)
    {σ : ℝ → E} {u : ℝ → EuclideanSpace ℝ ι} (hσb : ∀ s ∈ Icc c d, σ s ∈ Metric.closedBall q r)
    (hσJ : AbsolutelyContinuousOnInterval σ c d)
    (hdJ : ∀ᵐ s, s ∈ Icc c d → deriv σ s = controlMap V (σ s) (u s))
    (huJ : AEStronglyMeasurable u (volume.restrict (Icc c d))) (hb : ∀ t, ‖u t‖ ≤ K)
    {γ : ℕ → ℝ → E} {w : ℕ → ℝ → EuclideanSpace ℝ ι}
    (hγb : ∀ n, ∀ s ∈ Icc c d, γ n s ∈ Metric.closedBall q r)
    (hγac : ∀ n, AbsolutelyContinuousOnInterval (γ n) c d)
    (hγd : ∀ n, ∀ s ∈ Icc c d, HasDerivAt (γ n) (controlMap V (γ n s) (w n s)) s)
    (hγt : ∀ n, γ n t₁ = σ t₁) (hwc : ∀ n, Continuous (w n)) (hwK : ∀ n t, ‖w n t‖ ≤ K)
    (hw : ∀ᵐ t ∂volume.restrict (Icc c d), Tendsto (fun n => w n t) atTop (𝓝 (u t))) :
    ∀ s ∈ Icc c d, Tendsto (fun n => γ n s) atTop (𝓝 (σ s)) := by
  have hvol' : volume (Icc c d) ≠ ∞ := by simp
  have hKe {v : EuclideanSpace ℝ ι} (hv : ‖v‖ ≤ K) : ‖v‖ₑ ≤ K := by
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hv
  have hwu : Tendsto (fun n => ∫⁻ s in Icc c d, L * ‖w n s - u s‖ₑ) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n => ∫⁻ s in Icc c d, L * ‖w n s - u s‖ₑ) atTop
        (𝓝 (∫⁻ _ in Icc c d, 0)) := by
      refine tendsto_lintegral_of_dominated_convergence' (fun _ => L * (K + K))
        (fun n => (((hwc n).aestronglyMeasurable.sub huJ).eNorm).const_mul _)
        (fun n => .of_forall fun s => ?_) ?_ ?_
      · beta_reduce
        gcongr
        exact eNorm_sub_le.trans (add_le_add (hKe (hwK n s)) (hKe (hb s)))
      · rw [setLIntegral_const]
        exact ENNReal.mul_ne_top (by finiteness) hvol'
      · filter_upwards [hw] with s hs
        have h3 := (hs.sub_const (u s)).eNorm
        rw [sub_self, eNorm_zero] at h3
        simpa using ENNReal.Tendsto.const_mul (a := (L : ℝ≥0∞)) h3 (.inr ENNReal.coe_ne_top)
    simpa using h2
  intro s hs
  rw [tendsto_iff_edist_tendsto_0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ENNReal.Tendsto.const_mul (a := 2) hwu (.inr ENNReal.ofNat_ne_top))
    (fun _ => zero_le) fun n => ?_
  beta_reduce
  rw [eDist_eq_eNorm_sub]
  refine enorm_le_two_mul_lintegral (w := fun s => γ n s - σ s) (t₀ := t₁)
    (g := fun _ => L * K) hcd ((hγac n).sub hσJ) ht₁ (by simp [hγt]) aemeasurable_const ?_ ?_ s hs
  · filter_upwards [hdJ, ae_differentiableAt_of_absolutelyContinuous hσJ] with x hx hx' hxJ
    have hx' := hx' (by rwa [uIcc_of_le hcd])
    have h3 : deriv (fun s => γ n s - σ s) x =
        (controlMap V (γ n x) - controlMap V (σ x)) (w n x) +
          controlMap V (σ x) (w n x - u x) := by
      rw [((hγd n x hxJ).fun_sub hx'.hasDerivAt).deriv, hx hxJ, map_sub, sub_apply]
      abel
    have h4 := hLip.dist_le_mul _ (hγb n x hxJ) _ (hσb x hxJ)
    rw [dist_eq_norm, dist_eq_norm] at h4
    have h5 : ‖(controlMap V (γ n x) - controlMap V (σ x)) (w n x) +
        controlMap V (σ x) (w n x - u x)‖ ≤
          L * K * ‖γ n x - σ x‖ + L * ‖w n x - u x‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul h4 (hwK n x)
          (norm_nonneg _) (by positivity)).trans_eq (by ring))
      · exact (controlMap V (σ x)).le_of_opNorm_le (hbd _ (hσb x hxJ)) _
    rw [h3, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal h5).trans_eq ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
  · rwa [setLIntegral_const]

/-! ### The length of a curve with a measurable control -/

section Main

variable {F : E → E → ℝ≥0∞} {hF : ∀ x (k : ℝ) v, F x (k • v) = ‖k‖ₑ * F x v} {Ω : Set E}

/-- The distance of the ends of a continuously differentiable path, where the order of the two
parameters is arbitrary. -/
theorem pathEDist_finslerOn_le_uIoc {γ g : ℝ → E} {s t : ℝ}
    (h : ∀ x ∈ uIcc s t, HasDerivAt γ (g x) x) (hg : ContinuousOn g (uIcc s t))
    (hΩ : MapsTo γ (uIcc s t) Ω) :
    (finslerOn F hF Ω).pathEDist ⟨γ s, hΩ left_mem_uIcc⟩ ⟨γ t, hΩ right_mem_uIcc⟩ ≤
      ∫⁻ x in uIoc s t, F (γ x) (g x) := by
  have key (c d : ℝ) (hcd : c ≤ d) (h : ∀ x ∈ Icc c d, HasDerivAt γ (g x) x)
      (hg : ContinuousOn g (Icc c d)) (hΩ : MapsTo γ (Icc c d) Ω) :
      (finslerOn F hF Ω).pathEDist ⟨γ c, hΩ (left_mem_Icc.2 hcd)⟩ ⟨γ d, hΩ (right_mem_Icc.2 hcd)⟩ ≤
        ∫⁻ x in Ioc c d, F (γ x) (g x) := by
    refine (pathEDist_finslerOn_le (.of hcd (contDiffOn_one_of_hasDerivAt_continuousOn h hg)) hΩ rfl
      rfl).trans_eq (setLIntegral_congr_fun measurableSet_Ioc fun x hx => ?_)
    rw [(h x (Ioc_subset_Icc_self hx)).deriv]
  rcases le_total s t with hst | hst
  · simp only [uIcc_of_le hst] at h hg hΩ
    rw [uIoc_of_le hst]
    exact key s t hst h hg hΩ
  · simp only [uIcc_of_ge hst] at h hg hΩ
    rw [uIoc_of_ge hst, pathEDist_comm]
    exact key t s hst h hg hΩ

/-- A bound of `F` by the control norm gives a bound of the distances. -/
theorem pathEDist_finslerOn_le_mul_controlDistance [Fintype ι] {V : ι → E → E} {U : Set E}
    (hUΩ : U ⊆ Ω) {C : ℝ≥0∞} (hC : C ≠ ∞) (hC0 : C ≠ 0)
    (h : ∀ x ∈ U, ∀ u, F x (controlMap V x u) ≤ C * ‖u‖ₑ) (x y : U) :
    (finslerOn F hF Ω).pathEDist ⟨x, hUΩ x.2⟩ ⟨y, hUΩ y.2⟩ ≤ C * controlDistance V U x y := by
  rw [← ENNReal.div_le_iff' hC0 hC]
  refine le_of_forall_gt fun r hr => ?_
  obtain ⟨γ, a, b, hγ, hγU, hx, hy, hlen⟩ := pathEDist_finslerOn_lt_iff.1 hr
  refine lt_of_le_of_lt ?_ hlen
  rw [ENNReal.div_le_iff' hC0 hC, ← lintegral_const_mul' _ _ hC]
  refine (pathEDist_finslerOn_le hγ (hγU.mono_right hUΩ) hx hy).trans
    (setLIntegral_mono' measurableSet_Ioc fun t ht => ?_)
  rcases eq_or_ne (controlNorm V (γ t) (deriv γ t)) ∞ with h1 | h1
  · rw [h1, ENNReal.mul_top hC0]
    exact le_top
  · obtain ⟨u, hu, hu'⟩ := exists_enorm_eq_controlNorm h1
    rw [← hu', ← hu, ← controlMap_apply]
    exact h _ (hγU (Ioc_subset_Icc_self ht)) u

/-- A continuous function is bounded on the product of closed balls. -/
theorem exists_bound_closedBall [Fintype ι] [FiniteDimensional ℝ E] {U : Set E} {q : E} {r : ℝ}
    (hrU : Metric.closedBall q r ⊆ U) {Ψ : E → EuclideanSpace ℝ ι → ℝ}
    (hΨ : ContinuousOn (fun p : E × EuclideanSpace ℝ ι => Ψ p.1 p.2) (U ×ˢ univ)) (R : ℝ) :
    ∃ C : ℝ, ∀ x ∈ Metric.closedBall q r, ∀ v : EuclideanSpace ℝ ι, ‖v‖ ≤ R → Ψ x v ≤ C := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨C, hC⟩ := ((isCompact_closedBall q r).prod
    (isCompact_closedBall (0 : EuclideanSpace ℝ ι) R)).bddAbove_image
      (hΨ.mono (prod_mono hrU (subset_univ _)))
  exact ⟨C, fun x hx v hv => hC ⟨(x, v), ⟨hx, mem_closedBall_zero_iff.2 hv⟩, rfl⟩⟩

include hF in
/-- A function `F` that is bounded by a continuous function of the control is bounded by a multiple
of the norm of the control on a closed ball. -/
theorem exists_le_mul_enorm [Fintype ι] [FiniteDimensional ℝ E] {V : ι → E → E} {U : Set E} {q : E}
    {r : ℝ} (hrU : Metric.closedBall q r ⊆ U) {Ψ : E → EuclideanSpace ℝ ι → ℝ}
    (hΨ : ContinuousOn (fun p : E × EuclideanSpace ℝ ι => Ψ p.1 p.2) (U ×ˢ univ))
    (hFΨ : ∀ x ∈ U, ∀ u, F x (controlMap V x u) ≤ ENNReal.ofReal (Ψ x u)) :
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ∞ ∧
      ∀ x ∈ Metric.closedBall q r, ∀ v, F x (controlMap V x v) ≤ C * ‖v‖ₑ := by
  obtain ⟨C₁, hC₁⟩ := exists_bound_closedBall hrU hΨ 1
  refine ⟨ENNReal.ofReal C₁ + 1, by simp, by simp, fun x hx v => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · have h1 := hF x 0 0
    rw [map_zero]
    simp only [smul_zero, eNorm_zero, zero_mul] at h1
    simp [h1]
  · have h1 : v = ‖v‖ • (‖v‖⁻¹ • v) := by
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_smul]
    have h2 : ‖‖v‖⁻¹ • v‖ ≤ 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
    nth_rw 1 [h1]
    rw [map_smul, hF, eNorm_norm, mul_comm]
    gcongr
    exact ((hFΨ x (hrU hx) _).trans (ENNReal.ofReal_le_ofReal (hC₁ x hx _ h2))).trans le_self_add

/-- The lengths of the curves of `tendsto_curve_of_tendsto_control` converge. -/
theorem tendsto_lintegral_of_tendsto_control [Fintype ι] [FiniteDimensional ℝ E] {U : Set E}
    (hU : IsOpen U) {q : E} {r c d s₀ s₁ : ℝ} {K : ℝ≥0} (hrU : Metric.closedBall q r ⊆ U)
    {Ψ : E → EuclideanSpace ℝ ι → ℝ}
    (hΨ : ContinuousOn (fun p : E × EuclideanSpace ℝ ι => Ψ p.1 p.2) (U ×ˢ univ))
    (hJI : uIoc s₀ s₁ ⊆ Icc c d) {σ : ℝ → E} {u : ℝ → EuclideanSpace ℝ ι}
    (hσb : ∀ s ∈ Icc c d, σ s ∈ Metric.closedBall q r)
    {γ : ℕ → ℝ → E} {w : ℕ → ℝ → EuclideanSpace ℝ ι}
    (hγb : ∀ n, ∀ s ∈ Icc c d, γ n s ∈ Metric.closedBall q r)
    (hγc : ∀ n, ContinuousOn (γ n) (Icc c d))
    (hγσ : ∀ s ∈ Icc c d, Tendsto (fun n => γ n s) atTop (𝓝 (σ s)))
    (hwc : ∀ n, Continuous (w n)) (hwK : ∀ n t, ‖w n t‖ ≤ K)
    (hw : ∀ᵐ t ∂volume.restrict (Icc c d), Tendsto (fun n => w n t) atTop (𝓝 (u t))) :
    Tendsto (fun n => ∫⁻ s in uIoc s₀ s₁, ENNReal.ofReal (Ψ (γ n s) (w n s))) atTop
      (𝓝 (∫⁻ s in uIoc s₀ s₁, ENNReal.ofReal (Ψ (σ s) (u s)))) := by
  obtain ⟨C, hC⟩ := exists_bound_closedBall hrU hΨ K
  refine tendsto_lintegral_of_dominated_convergence' (fun _ => ENNReal.ofReal C) (fun n => ?_)
    (fun n => (ae_restrict_iff' measurableSet_uIoc).2 (.of_forall fun s hs => ?_)) ?_ ?_
  · refine ENNReal.measurable_ofReal.comp_aemeasurable
      (ContinuousOn.aemeasurable ?_ measurableSet_uIoc)
    exact (hΨ.comp ((hγc n).prodMk (hwc n).continuousOn)
      fun s hs => ⟨hrU (hγb n s hs), mem_univ _⟩).mono hJI
  · exact ENNReal.ofReal_le_ofReal (hC _ (hγb n s (hJI hs)) _ (hwK n s))
  · rw [setLIntegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp [uIoc])
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset hJI hw,
      ae_restrict_mem measurableSet_uIoc] with s hs hsJ
    have h2 : ContinuousAt (fun p : E × EuclideanSpace ℝ ι => Ψ p.1 p.2) (σ s, u s) :=
      hΨ.continuousAt ((hU.prod isOpen_univ).mem_nhds ⟨hrU (hσb s (hJI hsJ)), mem_univ _⟩)
    exact (ENNReal.continuous_ofReal.tendsto _).comp
      (h2.tendsto.comp ((hγσ s (hJI hsJ)).prodMk_nhds hs))

/-- The integral of a constant over a short interval is small. -/
theorem eventually_mul_ofReal_abs_sub_lt {c ε : ℝ≥0∞} (hc : c ≠ ∞) (hε : 0 < ε) (t₀ : ℝ) :
    ∀ᶠ t in 𝓝 t₀, c * ENNReal.ofReal |t - t₀| < ε := by
  have h1 : Continuous fun t => |t - t₀| := by fun_prop
  have h2 : Tendsto (fun t => c * ENNReal.ofReal |t - t₀|) (𝓝 t₀) (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul
      ((ENNReal.continuous_ofReal.comp h1).tendsto t₀) (.inr hc)
  exact h2.eventually_lt_const hε

/-- The estimate for one time `t`. Here `P` is a plaque through `σ(t₀)`, and the hypothesis `hinv`
says that the curves with a small integral of the control norm and the end `σ(t)` lead to `P`. -/
theorem pathEDist_le_lintegral_of_plaque [Fintype ι] [FiniteDimensional ℝ E] {V : ι → E → E}
    {U W P : Set E} {q : E} {r c d t₀ t : ℝ} {K L : ℝ≥0} {C η : ℝ≥0∞} (hU : IsOpen U)
    (hUΩ : U ⊆ Ω) (hWU : W ⊆ U) (hBW : Metric.closedBall q r ⊆ W)
    (hVc : ContinuousOn (controlMap V) U)
    (hLip : LipschitzOnWith L (controlMap V) (Metric.closedBall q r))
    (hbd : ∀ x ∈ Metric.closedBall q r, ‖controlMap V x‖ ≤ L)
    {Ψ : E → EuclideanSpace ℝ ι → ℝ}
    (hΨ : ContinuousOn (fun p : E × EuclideanSpace ℝ ι => Ψ p.1 p.2) (U ×ˢ univ))
    (hFΨ : ∀ x ∈ U, ∀ u, F x (controlMap V x u) ≤ ENNReal.ofReal (Ψ x u))
    (hC0 : C ≠ 0) (hC : C ≠ ∞) (hFC : ∀ x ∈ W, ∀ v, F x (controlMap V x v) ≤ C * ‖v‖ₑ)
    {σ : ℝ → E} {u : ℝ → EuclideanSpace ℝ ι} (hcd : c ≤ d) (ht₀J : t₀ ∈ Icc c d)
    (htJ : t ∈ Icc c d) (hσb : ∀ s ∈ Icc c d, σ s ∈ Metric.closedBall q r)
    (hσJ : AbsolutelyContinuousOnInterval σ c d)
    (hdJ : ∀ᵐ s, s ∈ Icc c d → deriv σ s = controlMap V (σ s) (u s))
    (huJ : AEStronglyMeasurable u (volume.restrict (Icc c d))) (hK : 0 < K) (hb : ∀ t, ‖u t‖ ≤ K)
    (h0W : σ t₀ ∈ W)
    (hP : ∀ ε > 0, ∀ᶠ x in 𝓝[P] (σ t₀), ∀ hx : x ∈ W, controlDistance V W ⟨σ t₀, h0W⟩ ⟨x, hx⟩ < ε)
    (hinv : ∀ γ : ℝ → E, AbsolutelyContinuousOnInterval γ c d → MapsTo γ (Icc c d) W →
      γ t = σ t → ∫⁻ s in Icc c d, controlNorm V (γ s) (deriv γ s) < η → γ t₀ ∈ P)
    (htη : K * volume (Icc c d) < η) (htL : (L * K : ℝ≥0∞) * volume (Icc c d) ≤ 2⁻¹)
    (hsol : ∀ w : ℝ → EuclideanSpace ℝ ι, Continuous w → (∀ t, ‖w t‖ ≤ K) → ∃ γ : ℝ → E,
      γ t = σ t ∧ ∀ s ∈ Icc c d, HasDerivAt γ (controlMap V (γ s) (w s)) s ∧
        γ s ∈ Metric.closedBall q r) (h0 : σ t₀ ∈ Ω) (h1 : σ t ∈ Ω) :
    (finslerOn F hF Ω).pathEDist ⟨σ t₀, h0⟩ ⟨σ t, h1⟩ ≤
      ∫⁻ s in uIoc t₀ t, ENNReal.ofReal (Ψ (σ s) (u s)) := by
  have hrU := hBW.trans hWU
  have hIJ : uIcc t₀ t ⊆ Icc c d := uIcc_subset_Icc ht₀J htJ
  have hJI : uIoc t₀ t ⊆ Icc c d := uIoc_subset_uIcc.trans hIJ
  have hKe {v : EuclideanSpace ℝ ι} (hv : ‖v‖ ≤ K) : ‖v‖ₑ ≤ K := by
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hv
  -- The approximating curves.
  obtain ⟨w, hwc, hwK, hw⟩ := exists_continuous_tendsto_ae (K := K) hK (by simp) huJ hb
  choose γ hγt hγ using fun n => hsol (w n) (hwc n) (hwK n)
  have hγd (n : ℕ) : ∀ s ∈ Icc c d, HasDerivAt (γ n) (controlMap V (γ n s) (w n s)) s :=
    fun s hs => (hγ n s hs).1
  have hγb (n : ℕ) : ∀ s ∈ Icc c d, γ n s ∈ Metric.closedBall q r :=
    fun s hs => (hγ n s hs).2
  have hγc (n : ℕ) : ContinuousOn (γ n) (Icc c d) :=
    fun s hs => (hγd n s hs).continuousAt.continuousWithinAt
  have hγg (n : ℕ) : ContinuousOn (fun s => controlMap V (γ n s) (w n s)) (Icc c d) :=
    (hVc.comp (hγc n) fun s hs => hrU (hγb n s hs)).clm_apply (hwc n).continuousOn
  have hγac (n : ℕ) : AbsolutelyContinuousOnInterval (γ n) c d := by
    refine ContDiffOn.absolutelyContinuousOnInterval ?_
    rw [uIcc_of_le hcd]
    exact contDiffOn_one_of_hasDerivAt_continuousOn (hγd n) (hγg n)
  -- They converge to the given curve.
  have hγσ : ∀ s ∈ Icc c d, Tendsto (fun n => γ n s) atTop (𝓝 (σ s)) :=
    tendsto_curve_of_tendsto_control hcd htJ htL hLip hbd
      hσb hσJ hdJ huJ hb hγb hγac hγd
      hγt hwc hwK hw
  -- Their ends are close to `q` for the distance.
  have hγP (n : ℕ) : γ n t₀ ∈ P := by
    refine hinv (γ n) (hγac n) (fun s hs => hBW (hγb n s hs)) (hγt n) (lt_of_le_of_lt
      (setLIntegral_mono' measurableSet_Icc fun s hs => ?_)
      ((setLIntegral_const _ _).trans_lt htη))
    exact (controlNorm_le (by rw [(hγd n s hs).deriv, controlMap_apply])).trans (hKe (hwK n s))
  have hball0 (n : ℕ) : γ n t₀ ∈ W := hBW (hγb n t₀ ht₀J)
  have hD : Tendsto (fun n => C * controlDistance V W
      ⟨σ t₀, h0W⟩ ⟨γ n t₀, hball0 n⟩) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n => controlDistance V W
        ⟨σ t₀, h0W⟩ ⟨γ n t₀, hball0 n⟩) atTop (𝓝 0) := by
      refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
      have h3 : Tendsto (fun n => γ n t₀) atTop (𝓝[P] (σ t₀)) :=
        tendsto_nhdsWithin_iff.2 ⟨hγσ t₀ ht₀J, .of_forall hγP⟩
      exact (h3.eventually (hP ε hε)).mono fun n hn => (hn (hball0 n)).le
    simpa using ENNReal.Tendsto.const_mul h2 (.inr hC)
  -- Their lengths converge.
  have hlen : Tendsto (fun n => ∫⁻ s in uIoc t₀ t, ENNReal.ofReal (Ψ (γ n s) (w n s))) atTop
      (𝓝 (∫⁻ s in uIoc t₀ t, ENNReal.ofReal (Ψ (σ s) (u s)))) :=
    tendsto_lintegral_of_tendsto_control hU hrU hΨ hJI
      hσb hγb hγc hγσ hwc hwK hw
  -- The conclusion.
  have hsum := hD.add hlen
  rw [zero_add] at hsum
  refine ge_of_tendsto' hsum fun n => ?_
  have hγU : MapsTo (γ n) (uIcc t₀ t) Ω := fun s hs => hUΩ (hrU (hγb n s (hIJ hs)))
  have h2 := pathEDist_finslerOn_le_uIoc (F := F) (hF := hF) (fun s hs => hγd n s (hIJ hs))
    ((hγg n).mono hIJ) hγU
  have h3 : (⟨γ n t, hγU right_mem_uIcc⟩ : Ω) = ⟨σ t, h1⟩ := Subtype.ext (hγt n)
  rw [h3] at h2
  have h4 : ∫⁻ s in uIoc t₀ t, F (γ n s) (controlMap V (γ n s) (w n s)) ≤
      ∫⁻ s in uIoc t₀ t, ENNReal.ofReal (Ψ (γ n s) (w n s)) :=
    setLIntegral_mono' measurableSet_uIoc fun s hs => hFΨ _ (hrU (hγb n s (hJI hs))) _
  have h5 := pathEDist_finslerOn_le_mul_controlDistance (hF := hF) (hWU.trans hUΩ) hC hC0 hFC
    ⟨σ t₀, h0W⟩ ⟨γ n t₀, hball0 n⟩
  have h6 := (finslerOn F hF Ω).pathEDist_triangle ⟨σ t₀, h0⟩ ⟨γ n t₀, hγU left_mem_uIcc⟩
    ⟨σ t, h1⟩
  exact h6.trans (add_le_add h5 (h2.trans h4))

/-- **The local estimate for a measurable control.** Let the fields `V i` be of class `C²` on the
open set `U`, and let `F(x, Σ uᵢ Vᵢ(x)) ≤ Ψ(x, u)` with a continuous function `Ψ`. Let `σ` be an
absolutely continuous curve with `σ' = Σ uᵢ Vᵢ(σ)` at almost all times at which it is in `U`, where
`u` is measurable and bounded. If `σ(t₀)` is in `U`, then the distance from `σ(t₀)` to `σ(t)` is at
most the integral of `Ψ(σ, u)`, for all `t` near `t₀`. The distance is that of piecewise
continuously differentiable paths. -/
theorem eventually_pathEDist_le_lintegral [Fintype ι] [FiniteDimensional ℝ E] {V : ι → E → E}
    {U : Set E} (hU : IsOpen U) (hUΩ : U ⊆ Ω) (hV : ∀ i, ContDiffOn ℝ 2 (V i) U)
    {Ψ : E → EuclideanSpace ℝ ι → ℝ}
    (hΨ : ContinuousOn (fun p : E × EuclideanSpace ℝ ι => Ψ p.1 p.2) (U ×ˢ univ))
    (hFΨ : ∀ x ∈ U, ∀ u, F x (controlMap V x u) ≤ ENNReal.ofReal (Ψ x u))
    {σ : ℝ → E} {u : ℝ → EuclideanSpace ℝ ι} {a b t₀ : ℝ} {K : ℝ≥0} (hab : a ≤ b)
    (hσ : AbsolutelyContinuousOnInterval σ a b) (ht₀ : t₀ ∈ Icc a b) (hq : σ t₀ ∈ U)
    (hu : AEStronglyMeasurable u (volume.restrict (Icc a b))) (hb : ∀ t, ‖u t‖ ≤ K)
    (hd : ∀ᵐ t, t ∈ Icc a b → σ t ∈ U → deriv σ t = controlMap V (σ t) (u t)) :
    ∀ᶠ t in 𝓝[Icc a b] t₀, ∀ (h0 : σ t₀ ∈ Ω) (h1 : σ t ∈ Ω),
      (finslerOn F hF Ω).pathEDist ⟨σ t₀, h0⟩ ⟨σ t, h1⟩ ≤
        ∫⁻ s in uIoc t₀ t, ENNReal.ofReal (Ψ (σ s) (u s)) := by
  -- The bound is taken to be positive.
  obtain ⟨K, hK, hb⟩ : ∃ K' : ℝ≥0, 0 < K' ∧ ∀ t, ‖u t‖ ≤ K' :=
    ⟨K + 1, by positivity, fun t => (hb t).trans (by push_cast; linarith)⟩
  have hcont : ContinuousOn σ (Icc a b) := by simpa [uIcc_of_le hab] using hσ.continuousOn
  set q := σ t₀
  -- A small ball about the point.
  obtain ⟨L, hL⟩ := exists_lipschitz_controlMap hU (fun i => (hV i).of_le one_le_two) hq
  have hU' : ∀ᶠ r in 𝓝[>] (0 : ℝ), Metric.closedBall q r ⊆ U := by
    obtain ⟨r₀, hr₀, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hq)
    filter_upwards [Ioc_mem_nhdsGT hr₀] with r hr
      using (Metric.closedBall_subset_closedBall hr.2).trans h
  obtain ⟨r, ⟨⟨hLip, hbd⟩, hrU⟩, hr⟩ := ((hL.and hU').and self_mem_nhdsWithin).exists
  have hr : 0 < r := hr
  have hballU : Metric.ball q r ⊆ U := Metric.ball_subset_closedBall.trans hrU
  -- The function `F` is bounded by the control norm on the ball.
  obtain ⟨C, hC0, hC, hFC⟩ := exists_le_mul_enorm (hF := hF) hrU hΨ hFΨ
  replace hFC := fun x hx => hFC x (Metric.ball_subset_closedBall hx)
  -- The plaque through `q` for the fields on the ball.
  obtain ⟨P, hqP, ⟨N, hN, η, hη, hinv⟩, hP⟩ := exists_plaque Metric.isOpen_ball
    (fun i => (hV i).mono hballU) ⟨q, Metric.mem_ball_self hr⟩
  simp only at hqP hN hP
  -- The solutions of the equation with continuous controls.
  have hr2 : 0 < r / 2 := half_pos hr
  have hsub2 : Metric.closedBall q (r / 2) ⊆ Metric.closedBall q r :=
    Metric.closedBall_subset_closedBall (by linarith)
  have hsub2' : Metric.closedBall q (r / 2) ⊆ Metric.ball q r :=
    Metric.closedBall_subset_ball (by linarith)
  obtain ⟨τ, hτ, hsol⟩ := exists_curve_of_continuous_control (K := K) hr2 (hLip.mono hsub2)
    fun x hx => hbd x (hsub2 hx)
  -- The times.
  have hnear : ∀ᶠ t in 𝓝[Icc a b] t₀, σ t ∈ Metric.closedBall q (r / 2 / 2) ∩ N :=
    (hcont t₀ ht₀).eventually
      (inter_mem (Metric.closedBall_mem_nhds _ (half_pos hr2)) hN)
  have hsmall : ∀ᶠ t in 𝓝 t₀, |t - t₀| < τ ∧ (K : ℝ≥0∞) * ENNReal.ofReal |t - t₀| < η ∧
      (L * K : ℝ≥0∞) * ENNReal.ofReal |t - t₀| < 2⁻¹ := by
    have h1 : ∀ᶠ t in 𝓝 t₀, |t - t₀| < τ := by
      filter_upwards [Metric.ball_mem_nhds t₀ hτ] with t ht
      rwa [← Real.dist_eq]
    exact h1.and ((eventually_mul_ofReal_abs_sub_lt ENNReal.coe_ne_top hη t₀).and
      (eventually_mul_ofReal_abs_sub_lt (by finiteness) (by simp) t₀))
  obtain ⟨δ, hδ, hδN⟩ := Metric.mem_nhdsWithin_iff.1 hnear
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t₀ hδ),
    mem_nhdsWithin_of_mem_nhds hsmall] with t ht htδ ⟨htτ, htη, htL⟩ h0 h1
  -- The interval between the two times.
  set c := min t₀ t
  set d := max t₀ t
  have hcd : c ≤ d := min_le_max
  have hJ : uIcc t₀ t = Icc c d := rfl
  have ht₀J : t₀ ∈ Icc c d := left_mem_uIcc
  have htJ : t ∈ Icc c d := right_mem_uIcc
  have hJab : Icc c d ⊆ Icc a b := uIcc_subset_Icc ht₀ ht
  have hvol : volume (Icc c d) = ENNReal.ofReal |t - t₀| := by
    rw [← hJ, Real.volume_interval]
  have hJσ : ∀ s ∈ Icc c d, σ s ∈ Metric.closedBall q (r / 2 / 2) ∩ N := fun s hs =>
    hδN ⟨by
      rw [Metric.mem_ball, Real.dist_eq] at htδ ⊢
      exact (abs_sub_left_of_mem_uIcc hs).trans_lt htδ, hJab hs⟩
  have hJσ2 : ∀ s ∈ Icc c d, σ s ∈ Metric.closedBall q (r / 2) := fun s hs =>
    Metric.closedBall_subset_closedBall (by linarith) (hJσ s hs).1
  have hσJ : AbsolutelyContinuousOnInterval σ c d :=
    hσ.mono (by rwa [uIcc_of_le hab, uIcc_of_le hcd])
  have hconstK : ∫⁻ _ in Icc c d, (K : ℝ≥0∞) < η := by
    rwa [setLIntegral_const, hvol]
  have hKe {v : EuclideanSpace ℝ ι} (hv : ‖v‖ ≤ K) : ‖v‖ₑ ≤ K := by
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hv
  -- The end of the curve is on the plaque.
  have hdJ : ∀ᵐ s, s ∈ Icc c d → deriv σ s = controlMap V (σ s) (u s) :=
    hd.mono fun s hs hsJ => hs (hJab hsJ) (hballU (hsub2' (hJσ2 s hsJ)))
  have htP : σ t ∈ P := by
    refine hinv σ c d t₀ hcd hσJ (fun s hs => hsub2' (hJσ2 s hs)) ht₀J (mem_of_mem_nhds hN) hqP
      (lt_of_le_of_lt (setLIntegral_mono_ae' measurableSet_Icc ?_) hconstK) t htJ
    filter_upwards [hdJ] with s hs hsJ
    exact (controlNorm_le (by rw [hs hsJ, controlMap_apply])).trans (hKe (hb s))
  refine pathEDist_le_lintegral_of_plaque (W := Metric.ball q r) (r := r / 2) (η := η) hU hUΩ
    hballU hsub2' (continuousOn_controlMap fun i => (hV i).continuousOn) (hLip.mono hsub2)
    (fun x hx => hbd x (hsub2 hx)) hΨ hFΨ hC0 hC hFC hcd ht₀J htJ hJσ2 hσJ hdJ
    (hu.mono_measure (Measure.restrict_mono hJab le_rfl)) hK hb (Metric.mem_ball_self hr) hP
    (fun γ h2 h3 h4 h5 => hinv γ c d t hcd h2 h3 htJ (h4 ▸ (hJσ t htJ).2) (h4 ▸ htP) h5 t₀ ht₀J)
    (by rwa [hvol]) (by rw [hvol]; exact htL.le) (fun w hw hwK => ?_) h0 h1
  obtain ⟨γ, h2, h3⟩ := hsol w hw hwK t (σ t) (hJσ t htJ).1
  refine ⟨γ, h2, fun s hs => h3 s (lt_of_le_of_lt ?_ htτ)⟩
  rw [abs_sub_comm s]
  exact abs_sub_right_of_mem_uIcc hs

end Main

end TopComb.CarnotCaratheodory
