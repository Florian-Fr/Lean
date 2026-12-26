module

public import TopComb.CarnotCaratheodory.ControlNorm
public import TopComb.LengthStructures.Finsler
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Absolutely continuous curves and measurability of the control norm

Preparations for curves whose velocity is a combination of given vector fields at almost all times.

* `edist_le_lintegral_deriv`: for an absolutely continuous curve `σ` in a finite-dimensional space
  the distance of `σ(a)` and `σ(b)` is at most the integral of `‖σ'‖`.
* `exists_lipschitzOnWith_of_isPiecewiseC1`: piecewise continuously differentiable curves are
  Lipschitz.
* `measurable_combinationNorm`: the norm of the smallest coefficients depends measurably on the
  vectors.
-/

@[expose] public section

open Set Filter MeasureTheory TopComb.LengthStructures
open scoped Topology ENNReal NNReal

namespace TopComb.CarnotCaratheodory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Absolutely continuous curves -/

/-- An absolutely continuous curve in a finite-dimensional space is differentiable at almost all
times. -/
theorem ae_differentiableAt_of_absolutelyContinuous [FiniteDimensional ℝ E] {σ : ℝ → E} {a b : ℝ}
    (h : AbsolutelyContinuousOnInterval σ a b) :
    ∀ᵐ t, t ∈ uIcc a b → DifferentiableAt ℝ σ t :=
  h.boundedVariationOn.ae_differentiableAt_of_mem_uIcc

/-- The distance of the ends of an absolutely continuous curve is at most the integral of the norm
of the derivative. -/
theorem edist_le_lintegral_deriv [FiniteDimensional ℝ E] {σ : ℝ → E} {a b : ℝ}
    (h : AbsolutelyContinuousOnInterval σ a b) :
    edist (σ a) (σ b) ≤ ∫⁻ t in uIoc a b, ‖deriv σ t‖ₑ := by
  obtain ⟨ℓ, hℓ, hℓ'⟩ := exists_dual_vector'' ℝ (σ b - σ a)
  have h1 : AbsolutelyContinuousOnInterval (ℓ ∘ σ) a b :=
    ℓ.lipschitzWith.comp_absolutelyContinuousOnInterval h
  have h2 := h1.integral_deriv_eq_sub
  have h3 : ‖∫ t in a..b, deriv (ℓ ∘ σ) t‖ₑ = edist (σ a) (σ b) := by
    rw [h2, Function.comp_apply, Function.comp_apply, ← map_sub, hℓ', edist_comm,
      eDist_eq_eNorm_sub]
    simp
  rw [← h3, ← ofReal_norm, intervalIntegral.norm_intervalIntegral_eq, ofReal_norm]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (setLIntegral_mono_ae' measurableSet_uIoc ?_)
  filter_upwards [ae_differentiableAt_of_absolutelyContinuous h] with t ht ht'
  have h4 : deriv (ℓ ∘ σ) t = ℓ (deriv σ t) :=
    (ℓ.hasFDerivAt.comp_hasDerivAt t (ht (uIoc_subset_uIcc ht')).hasDerivAt).deriv
  rw [h4]
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((ℓ.le_of_opNorm_le hℓ _).trans_eq (one_mul _))

/-- A piecewise continuously differentiable curve is Lipschitz. -/
theorem exists_lipschitzOnWith_of_isPiecewiseC1 {σ : ℝ → E} {a b : ℝ} (h : IsPiecewiseC1 σ a b) :
    ∃ K, LipschitzOnWith K σ (Icc a b) := by
  induction h with
  | of _ h => exact h.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  | @trans a c b h h' ih ih' =>
    obtain ⟨K, hK⟩ := ih
    obtain ⟨K', hK'⟩ := ih'
    refine ⟨max K K', ?_⟩
    have key (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
        dist (σ s) (σ t) ≤ (max K K' : ℝ≥0) * dist s t := by
      have hm1 : (K : ℝ) ≤ (max K K' : ℝ≥0) := by exact_mod_cast le_max_left _ _
      have hm2 : (K' : ℝ) ≤ (max K K' : ℝ≥0) := by exact_mod_cast le_max_right _ _
      rcases le_total t c with htc | htc
      · refine (hK.dist_le_mul s ⟨hs.1, hst.trans htc⟩ t ⟨ht.1, htc⟩).trans ?_
        gcongr
      rcases le_total c s with hcs | hcs
      · refine (hK'.dist_le_mul s ⟨hcs, hs.2⟩ t ⟨htc, ht.2⟩).trans ?_
        gcongr
      · have h1 := hK.dist_le_mul s ⟨hs.1, hcs⟩ c (right_mem_Icc.2 h.le)
        have h2 := hK'.dist_le_mul c (left_mem_Icc.2 h'.le) t ⟨htc, ht.2⟩
        have h3 : dist s t = dist s c + dist c t := by
          rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith),
            abs_sub_comm s, abs_of_nonneg (by linarith), abs_sub_comm, abs_of_nonneg (by linarith)]
          ring
        calc dist (σ s) (σ t) ≤ dist (σ s) (σ c) + dist (σ c) (σ t) := dist_triangle _ _ _
          _ ≤ K * dist s c + K' * dist c t := add_le_add h1 h2
          _ ≤ (max K K' : ℝ≥0) * dist s c + (max K K' : ℝ≥0) * dist c t := by gcongr
          _ = _ := by rw [h3, mul_add]
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    rcases le_total s t with hst | hst
    · exact key s t hs ht hst
    · rw [dist_comm, dist_comm s]
      exact key t s ht hs hst

theorem absolutelyContinuousOnInterval_of_isPiecewiseC1 {σ : ℝ → E} {a b : ℝ}
    (h : IsPiecewiseC1 σ a b) : AbsolutelyContinuousOnInterval σ a b := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_of_isPiecewiseC1 h
  rw [← uIcc_of_le h.le] at hK
  exact hK.absolutelyContinuousOnInterval

/-! ### Measurability of the control norm -/

/-- The norm of the smallest coefficients in `Σ uᵢ wᵢ = v` depends measurably on `w` and `v`. -/
theorem measurable_combinationNorm {ι T : Type*} [Fintype ι] [MeasurableSpace T]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {w : ι → T → E} {v : T → E}
    (hw : ∀ i, Measurable (w i)) (hv : Measurable v) :
    Measurable fun t => combinationNorm (fun i => w i t) (v t) := by
  refine measurable_of_Iic fun r => ?_
  rcases eq_or_ne r ∞ with rfl | hr
  · simp
  -- A countable dense subset of the ball of coefficients.
  let K : Set (EuclideanSpace ℝ ι) := Metric.closedBall 0 r.toReal
  obtain ⟨D, hD, hD'⟩ := TopologicalSpace.exists_countable_dense K
  have hK : IsCompact K := isCompact_closedBall _ _
  have hcont (t : T) : Continuous fun u : K => ∑ i, (u : EuclideanSpace ℝ ι) i • w i t := by
    fun_prop
  have hmem (u : EuclideanSpace ℝ ι) : u ∈ K ↔ ‖u‖ₑ ≤ r := by
    rw [mem_closedBall_zero_iff, ← ofReal_norm, ENNReal.ofReal_le_iff_le_toReal hr]
  have key : (fun t => combinationNorm (fun i => w i t) (v t)) ⁻¹' Iic r =
      ⋂ n : ℕ, ⋃ u ∈ D, {t | ‖∑ i, (u : EuclideanSpace ℝ ι) i • w i t - v t‖ < 1 / (n + 1)} := by
    ext t
    simp only [mem_preimage, mem_Iic, mem_iInter, mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · intro h n
      obtain ⟨u, hu, hu'⟩ := exists_enorm_eq_combinationNorm (ne_top_of_le_ne_top hr h)
      have huK : u ∈ K := (hmem u).2 (hu' ▸ h)
      have h1 : IsOpen {x : K | ‖∑ i, (x : EuclideanSpace ℝ ι) i • w i t - v t‖ < 1 / (n + 1)} :=
        isOpen_lt ((hcont t).sub continuous_const).norm continuous_const
      obtain ⟨x, hx, hxD⟩ := hD'.inter_open_nonempty _ h1 ⟨⟨u, huK⟩, by
        simp only [mem_ofPred_eq, hu, sub_self, norm_zero]
        positivity⟩
      exact ⟨x, hxD, hx⟩
    · intro h
      choose x hxD hx using h
      have : CompactSpace K := isCompact_iff_compactSpace.1 hK
      obtain ⟨u, -, φ, hφ, hu⟩ := isCompact_univ.tendsto_subseq fun n => mem_univ (x n)
      have h1 : Tendsto (fun n => ‖∑ i, (x (φ n) : EuclideanSpace ℝ ι) i • w i t - v t‖) atTop
          (𝓝 ‖∑ i, (u : EuclideanSpace ℝ ι) i • w i t - v t‖) :=
        (((hcont t).sub continuous_const).norm.tendsto u).comp hu
      have h2 : Tendsto (fun n => ‖∑ i, (x (φ n) : EuclideanSpace ℝ ι) i • w i t - v t‖) atTop
          (𝓝 0) :=
        squeeze_zero (fun _ => norm_nonneg _) (fun n => (hx (φ n)).le)
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
      have h3 := norm_eq_zero.1 (tendsto_nhds_unique h1 h2)
      exact (combinationNorm_le (sub_eq_zero.1 h3)).trans ((hmem _).1 u.2)
  rw [key]
  refine MeasurableSet.iInter fun n => .biUnion hD fun u _ => ?_
  exact measurableSet_lt ((Finset.measurable_sum _ fun i _ => (hw i).const_smul _).sub hv).norm
    measurable_const

/-- The control norm of a measurable vector along a continuous curve is measurable. -/
theorem aemeasurable_controlNorm {ι : Type*} [Fintype ι] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {V : ι → E → E} {U : Set E} (hV : ∀ i, ContinuousOn (V i) U)
    {σ v : ℝ → E} {s : Set ℝ} (hs : MeasurableSet s) (hσ : ContinuousOn σ s) (hσU : MapsTo σ s U)
    (hv : Measurable v) :
    AEMeasurable (fun t => controlNorm V (σ t) (v t)) (volume.restrict s) := by
  classical
  let w : ι → ℝ → E := fun i => s.piecewise (fun t => V i (σ t)) fun _ => 0
  have hw (i : ι) : Measurable (w i) :=
    ((hV i).comp hσ hσU).measurable_piecewise continuousOn_const hs
  refine ⟨_, measurable_combinationNorm hw hv, (ae_restrict_iff' hs).2 (.of_forall fun t ht => ?_)⟩
  simp only [controlNorm, w, piecewise_eq_of_mem _ _ _ ht]

end TopComb.CarnotCaratheodory
