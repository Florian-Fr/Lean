module

public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TopComb.ManyMeasures.FanSector

/-!
# The measure of the sectors about a subspace of codimension two

Let `μ` be a finite measure on a finite-dimensional inner product space that is absolutely
continuous with respect to a Haar measure, and let `e₁, e₂` be orthonormal vectors. For a point `x`
let `arg x` be the angle of the half-hyperplane through `x`. The function
`fanAngleFun μ θ = ∫ ⌊(θ - arg x) / 2π⌋ ∂μ` is monotone and continuous, increases by the total mass
over an interval of length `2π`, and its increments are the measures of the sectors.

* `measure_fanSide_eq_zero`: the hyperplanes that bound the sectors are null sets.
* `continuous_fanAngleFun`, `monotone_fanAngleFun`, `fanAngleFun_add_two_pi`.
* `measureReal_sector`: `μ (sector a e₁ e₂ α β) = fanAngleFun μ β - fanAngleFun μ α` if
  `0 < β - α ≤ π`.
-/

@[expose] public section

noncomputable section

open Set Real Filter MeasureTheory Module
open scoped RealInnerProductSpace Topology

namespace TopComb.ManyMeasures

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a e₁ e₂ x : E} {α β θ : ℝ}

/-- The angle in `(-π, π]` of a half-hyperplane that contains `x`. -/
def fanArg (a e₁ e₂ x : E) : ℝ := Complex.arg ⟨⟪x - a, e₁⟫, ⟪x - a, e₂⟫⟩

/-- The number of full turns between the angle of `x` and `θ`. -/
def fanTurn (a e₁ e₂ : E) (θ : ℝ) (x : E) : ℤ := ⌊(θ - fanArg a e₁ e₂ x) / (2 * π)⌋

theorem exists_fanArg (a e₁ e₂ x : E) : ∃ r : ℝ, 0 ≤ r ∧
    ⟪x - a, e₁⟫ = r * cos (fanArg a e₁ e₂ x) ∧ ⟪x - a, e₂⟫ = r * sin (fanArg a e₁ e₂ x) :=
  let z : ℂ := ⟨⟪x - a, e₁⟫, ⟪x - a, e₂⟫⟩
  ⟨‖z‖, norm_nonneg z, (Complex.norm_mul_cos_arg z).symm, (Complex.norm_mul_sin_arg z).symm⟩

theorem fanTurn_add_two_pi (a e₁ e₂ : E) (θ : ℝ) (x : E) :
    fanTurn a e₁ e₂ (θ + 2 * π) x = fanTurn a e₁ e₂ θ x + 1 := by
  rw [fanTurn, fanTurn, ← Int.floor_add_one]
  congr 1
  field_simp
  ring

theorem monotone_fanTurn (a e₁ e₂ x : E) : Monotone fun θ => fanTurn a e₁ e₂ θ x := by
  intro s t h
  refine Int.floor_le_floor ?_
  have := two_pi_pos
  gcongr

theorem abs_fanTurn_le (a e₁ e₂ : E) (θ : ℝ) (x : E) :
    |(fanTurn a e₁ e₂ θ x : ℝ)| ≤ |θ| / (2 * π) + 2 := by
  have h1 := Int.floor_le ((θ - fanArg a e₁ e₂ x) / (2 * π))
  have h2 := Int.lt_floor_add_one ((θ - fanArg a e₁ e₂ x) / (2 * π))
  have h3 : -π < fanArg a e₁ e₂ x := Complex.neg_pi_lt_arg _
  have h4 : fanArg a e₁ e₂ x ≤ π := Complex.arg_le_pi _
  have h5 : |fanArg a e₁ e₂ x / (2 * π)| ≤ 1 := by
    rw [abs_div, abs_of_pos two_pi_pos, div_le_one two_pi_pos]
    exact (abs_le.mpr ⟨h3.le, h4⟩).trans (by linarith [pi_pos])
  have h6 : |θ / (2 * π)| = |θ| / (2 * π) := by rw [abs_div, abs_of_pos two_pi_pos]
  rw [← h6]
  rw [sub_div] at h1 h2
  have h7 := abs_le.mp h5
  have h8 := neg_abs_le (θ / (2 * π))
  have h9 := le_abs_self (θ / (2 * π))
  rw [fanTurn, sub_div, abs_le]
  constructor <;> linarith

/-- Away from the hyperplane with angle `θ`, the number of turns is locally constant at `θ`. -/
theorem continuousAt_fanTurn (h : fanSide a e₁ e₂ θ x ≠ 0) :
    ContinuousAt (fun t => (fanTurn a e₁ e₂ t x : ℝ)) θ := by
  have h1 : (⌊(θ - fanArg a e₁ e₂ x) / (2 * π)⌋ : ℝ) ≠ (θ - fanArg a e₁ e₂ x) / (2 * π) := by
    intro h2
    apply h
    obtain ⟨r, -, hx, hy⟩ := exists_fanArg a e₁ e₂ x
    rw [eq_div_iff two_pi_pos.ne'] at h2
    rw [fanSide_eq hx hy, show fanArg a e₁ e₂ x - θ =
      0 - ⌊(θ - fanArg a e₁ e₂ x) / (2 * π)⌋ * (2 * π) by linarith, sin_sub_int_mul_two_pi,
      sin_zero, mul_zero]
  have h2 := (Int.floor_le _).lt_of_ne h1
  have h3 := Int.lt_floor_add_one ((θ - fanArg a e₁ e₂ x) / (2 * π))
  have hc : ContinuousAt (fun t => (t - fanArg a e₁ e₂ x) / (2 * π)) θ := by fun_prop
  refine ContinuousAt.congr (f := fun _ => (fanTurn a e₁ e₂ θ x : ℝ)) continuousAt_const ?_
  filter_upwards [hc.eventually (Ioo_mem_nhds h2 h3)] with t ht
  exact congrArg _ (Int.floor_eq_iff.mpr ⟨ht.1.le, ht.2⟩).symm

theorem indicator_sector (h0 : 0 < β - α) (hπ : β - α ≤ π) (hα : fanSide a e₁ e₂ α x ≠ 0) :
    (sector a e₁ e₂ α β).indicator (fun _ => (1 : ℝ)) x =
      fanTurn a e₁ e₂ β x - fanTurn a e₁ e₂ α x := by
  obtain ⟨r, hr, hx, hy⟩ := exists_fanArg a e₁ e₂ x
  have hr0 : 0 < r := by
    refine hr.lt_of_ne ?_
    rintro rfl
    rw [fanSide_eq hx hy, zero_mul] at hα
    exact hα rfl
  set s := fanArg a e₁ e₂ x with hs
  set k := fanTurn a e₁ e₂ β x with hk
  have hk1 : (k : ℝ) * (2 * π) ≤ β - s := (le_div_iff₀ two_pi_pos).mp (Int.floor_le _)
  have hk2 : β - s < (k + 1) * (2 * π) := (div_lt_iff₀ two_pi_pos).mp (Int.lt_floor_add_one _)
  by_cases h : α ≤ s + k * (2 * π)
  · have h1 : x ∈ sector a e₁ e₂ α β := by
      refine mem_sector.mpr ⟨s + k * (2 * π), ⟨h, by linarith⟩, r, hr, ?_, ?_⟩
      · rw [cos_add_int_mul_two_pi, hx]
      · rw [sin_add_int_mul_two_pi, hy]
    have h2 : α ≠ s + k * (2 * π) := by
      rintro rfl
      apply hα
      rw [fanSide_eq hx hy, show s - (s + k * (2 * π)) = 0 - k * (2 * π) by ring,
        sin_sub_int_mul_two_pi, sin_zero, mul_zero]
    have h3 : fanTurn a e₁ e₂ α x = k - 1 := by
      rw [fanTurn, Int.floor_eq_iff, le_div_iff₀ two_pi_pos, div_lt_iff₀ two_pi_pos, ← hs]
      push_cast
      have := h.lt_of_ne h2
      constructor <;> linarith [pi_pos]
    rw [indicator_of_mem h1, h3]
    push_cast
    ring
  · have h1 : x ∉ sector a e₁ e₂ α β := by
      rw [mem_sector]
      rintro ⟨t, ⟨ht1, ht2⟩, r', hr', hx', hy'⟩
      obtain ⟨l, hl⟩ := (cos_eq_one_iff _).mp
        (cos_sub_eq_one_of_polar_eq hr0 hr' (hx.symm.trans hx') (hy.symm.trans hy'))
      have h2 : l < k + 1 := by
        have : (l : ℝ) < k + 1 := lt_of_mul_lt_mul_right (by linarith) two_pi_pos.le
        exact_mod_cast this
      have h3 : (l : ℝ) ≤ k := by exact_mod_cast Int.lt_add_one_iff.mp h2
      have h4 := mul_le_mul_of_nonneg_right h3 two_pi_pos.le
      exact h (by linarith)
    have h3 : fanTurn a e₁ e₂ α x = k := by
      rw [fanTurn, Int.floor_eq_iff, le_div_iff₀ two_pi_pos, div_lt_iff₀ two_pi_pos, ← hs]
      constructor <;> linarith
    rw [indicator_of_notMem h1, h3, sub_self]

/-- The integral of the number of turns between the angle of a point and `θ`. -/
def fanAngleFun [MeasurableSpace E] (μ : Measure E) (a e₁ e₂ : E) (θ : ℝ) : ℝ :=
  ∫ x, (fanTurn a e₁ e₂ θ x : ℝ) ∂μ

variable [MeasurableSpace E] [BorelSpace E]

theorem measurable_fanTurn [SecondCountableTopology E] (a e₁ e₂ : E) (θ : ℝ) :
    Measurable fun x => (fanTurn a e₁ e₂ θ x : ℝ) := by
  have h1 : Measurable fun x => fanArg a e₁ e₂ x := by
    have h : Measurable fun x : E => (⟨⟪x - a, e₁⟫, ⟪x - a, e₂⟫⟩ : ℂ) :=
      Complex.measurableEquivRealProd.symm.measurable.comp
        (f := fun x : E => (⟪x - a, e₁⟫, ⟪x - a, e₂⟫)) (by fun_prop)
    exact Complex.measurable_arg.comp h
  exact measurable_from_top.comp (Int.measurable_floor.comp ((h1.const_sub θ).div_const _))

theorem integrable_fanTurn [SecondCountableTopology E] (μ : Measure E) [IsFiniteMeasure μ]
    (a e₁ e₂ : E) (θ : ℝ) : Integrable (fun x => (fanTurn a e₁ e₂ θ x : ℝ)) μ :=
  Integrable.of_bound (measurable_fanTurn a e₁ e₂ θ).aestronglyMeasurable _
    (ae_of_all _ fun x => abs_fanTurn_le a e₁ e₂ θ x)

theorem fanAngleFun_add_two_pi [SecondCountableTopology E] (μ : Measure E) [IsFiniteMeasure μ]
    (a e₁ e₂ : E) (θ : ℝ) :
    fanAngleFun μ a e₁ e₂ (θ + 2 * π) = fanAngleFun μ a e₁ e₂ θ + μ.real univ := by
  simp only [fanAngleFun, fanTurn_add_two_pi, Int.cast_add, Int.cast_one]
  rw [integral_add (integrable_fanTurn μ a e₁ e₂ θ) (integrable_const _)]
  simp

theorem monotone_fanAngleFun [SecondCountableTopology E] (μ : Measure E) [IsFiniteMeasure μ]
    (a e₁ e₂ : E) : Monotone (fanAngleFun μ a e₁ e₂) := fun s t h =>
  integral_mono (integrable_fanTurn μ a e₁ e₂ s) (integrable_fanTurn μ a e₁ e₂ t)
    fun x => Int.cast_le.mpr (monotone_fanTurn a e₁ e₂ x h)

variable [FiniteDimensional ℝ E]

/-- The hyperplane that contains a half-hyperplane of the fan is a null set. -/
theorem measure_fanSide_eq_zero (ν : Measure E) [ν.IsAddHaarMeasure]
    (he : Orthonormal ℝ ![e₁, e₂]) (a : E) (θ : ℝ) : ν {x | fanSide a e₁ e₂ θ x = 0} = 0 := by
  set w := cos θ • e₂ - sin θ • e₁ with hw
  have h1 : ⟪e₁, e₁⟫ = 1 := by simpa using inner_self_eq_one_of_norm_eq_one (𝕜 := ℝ) (he.1 0)
  have h2 : ⟪e₂, e₂⟫ = 1 := by simpa using inner_self_eq_one_of_norm_eq_one (𝕜 := ℝ) (he.1 1)
  have h3 : ⟪e₁, e₂⟫ = 0 := by simpa using he.2 (show (0 : Fin 2) ≠ 1 by decide)
  have h4 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm, h3]
  have hw0 : ⟪w, w⟫ = 1 := by
    simp only [hw, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      h1, h2, h3, h4]
    linear_combination sin_sq_add_cos_sq θ
  have h : {x | fanSide a e₁ e₂ θ x = 0} =
      (fun x => x - a) ⁻¹' ((ℝ ∙ w)ᗮ : Submodule ℝ E) := by
    ext x
    rw [mem_preimage, SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left,
      mem_ofPred_eq, fanSide, hw, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      mul_comm (cos θ), mul_comm (sin θ)]
  rw [h, (measurePreserving_sub_right ν a).measure_preimage
    (Submodule.isClosed_of_finiteDimensional _).measurableSet.nullMeasurableSet]
  refine Measure.addHaar_submodule ν _ fun ht => ?_
  have h5 : w ∈ (ℝ ∙ w)ᗮ := ht ▸ Submodule.mem_top
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left, hw0] at h5
  exact one_ne_zero h5

theorem ae_fanSide_ne_zero {μ : Measure E} (ν : Measure E) [ν.IsAddHaarMeasure] (hμ : μ ≪ ν)
    (he : Orthonormal ℝ ![e₁, e₂]) (a : E) (θ : ℝ) : ∀ᵐ x ∂μ, fanSide a e₁ e₂ θ x ≠ 0 := by
  rw [ae_iff]
  simpa only [not_not] using hμ (measure_fanSide_eq_zero ν he a θ)

theorem continuous_fanAngleFun {μ : Measure E} [IsFiniteMeasure μ] (ν : Measure E)
    [ν.IsAddHaarMeasure] (hμ : μ ≪ ν) (he : Orthonormal ℝ ![e₁, e₂]) (a : E) :
    Continuous (fanAngleFun μ a e₁ e₂) := by
  rw [continuous_iff_continuousAt]
  intro θ
  refine continuousAt_of_dominated (bound := fun _ => (|θ| + 1) / (2 * π) + 2)
    (Eventually.of_forall fun t => (measurable_fanTurn a e₁ e₂ t).aestronglyMeasurable) ?_
    (integrable_const _) ?_
  · filter_upwards [Metric.ball_mem_nhds θ one_pos] with t ht
    refine ae_of_all _ fun x => (abs_fanTurn_le a e₁ e₂ t x).trans ?_
    have h1 : |t| ≤ |θ| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at ht
      linarith [abs_sub_abs_le_abs_sub t θ]
    gcongr
  · filter_upwards [ae_fanSide_ne_zero ν hμ he a θ] with x hx using continuousAt_fanTurn hx

/-- The measure of a sector is the increment of `fanAngleFun`. -/
theorem measureReal_sector {μ : Measure E} [IsFiniteMeasure μ] (ν : Measure E)
    [ν.IsAddHaarMeasure] (hμ : μ ≪ ν) (he : Orthonormal ℝ ![e₁, e₂]) (a : E) (h0 : 0 < β - α)
    (hπ : β - α ≤ π) :
    μ.real (sector a e₁ e₂ α β) = fanAngleFun μ a e₁ e₂ β - fanAngleFun μ a e₁ e₂ α := by
  rw [fanAngleFun, fanAngleFun, ← integral_sub (integrable_fanTurn μ a e₁ e₂ β)
    (integrable_fanTurn μ a e₁ e₂ α),
    ← integral_indicator_one (isClosed_sector h0 hπ).measurableSet]
  refine integral_congr_ae ?_
  filter_upwards [ae_fanSide_ne_zero ν hμ he a α] with x hx using indicator_sector h0 hπ hx

end TopComb.ManyMeasures
