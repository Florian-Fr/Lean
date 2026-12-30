module

public import TopComb.MetricThickening.FiniteMeasure
public import TopComb.MetricThickening.Continuity
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

/-!
# Finite probability laws as points of the space of Borel probability measures

A finitely supported probability law on a metric space `X` is a point of the space
`ProbabilityMeasure X` of Borel probability measures with the topology of weak convergence.

* `TopComb.FiniteProbability.toProbabilityMeasure` is this map. It is injective, and it is
  continuous for the 1-Wasserstein metric (`continuous_toProbabilityMeasure`).
* `TopComb.FiniteProbability.integral_toMeasure`: the integral is the weighted finite sum.
* `TopComb.FiniteProbability.support_toMeasure`: the topological support of the measure is the
  finite support of the law.
* `TopComb.isOpen_setOf_measure_pos`: for an open set `U`, the measures with `0 < μ U` form an open
  set.
* `TopComb.isClosed_setOf_support_dist_le`: the measures whose support has diameter at most `r` form
  a closed set.
* `TopComb.continuous_integral_of_finiteDimensional`: on a compact space the integral of a
  continuous function with values in a finite-dimensional space is continuous in the measure.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace TopComb

namespace FiniteProbability

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]

theorem integrable_toMeasure {V : Type*} [NormedAddCommGroup V]
    (μ : FiniteProbability X) (f : X → V) : Integrable f μ.toMeasure := by
  classical
  refine ⟨μ.aestronglyMeasurable f, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_toMeasure]
  exact ENNReal.sum_lt_top.2 fun x _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top eNorm_lt_top

/-- The integral against a finite probability law is the weighted finite sum. -/
theorem integral_toMeasure {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (μ : FiniteProbability X) (f : X → V) :
    ∫ x, f x ∂μ.toMeasure = μ.weights.sum fun x t => t • f x := by
  classical
  rw [toMeasure, Finsupp.sum, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (μ.nonneg x)]
  · intro x _
    exact (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top

theorem integral_toMeasure_real (μ : FiniteProbability X) (f : X → ℝ) :
    ∫ x, f x ∂μ.toMeasure = μ.linearExt f :=
  integral_toMeasure μ f

/-- A finite probability law as a point of the space of probability measures. -/
def toProbabilityMeasure (μ : FiniteProbability X) : ProbabilityMeasure X :=
  ⟨μ.toMeasure, inferInstance⟩

omit [MeasurableSingletonClass X] in
@[simp] theorem coe_toProbabilityMeasure (μ : FiniteProbability X) :
    (μ.toProbabilityMeasure : Measure X) = μ.toMeasure := rfl

theorem toProbabilityMeasure_injective :
    Function.Injective (toProbabilityMeasure (X := X)) :=
  fun _ _ h => toMeasure_injective (congrArg Subtype.val h)

/-- The topological support of the measure of a finite law is its finite support. -/
theorem support_toMeasure [TopologicalSpace X] [T1Space X] (μ : FiniteProbability X) :
    μ.toMeasure.support = (μ.weights.support : Set X) := by
  ext x
  constructor
  · intro hx
    by_contra hn
    have hU : ((μ.weights.support : Set X))ᶜ ∈ 𝓝 x :=
      μ.weights.support.finite_toSet.isClosed.isOpen_compl.mem_nhds hn
    exact ((Measure.mem_support_iff_forall x).1 hx _ hU).ne'
      (mem_ae_iff.1 μ.ae_mem_support)
  · intro hx
    refine (Measure.mem_support_iff_forall x).2 fun U hU => ?_
    refine lt_of_lt_of_le ?_ (measure_mono (singleton_subset_iff.2 (mem_of_mem_nhds hU)))
    rw [toMeasure_singleton, ENNReal.ofReal_pos]
    exact lt_of_le_of_ne (μ.nonneg x) (Finsupp.mem_support_iff.1 hx).symm

end FiniteProbability

/-- The 1-Wasserstein metric on the finite probability laws is finer than the topology of weak
convergence of probability measures. -/
theorem FiniteProbability.continuous_toProbabilityMeasure {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] :
    Continuous (FiniteProbability.toProbabilityMeasure (X := X)) := by
  refine ProbabilityMeasure.continuous_iff_forall_continuous_integral.2 fun f => ?_
  simp only [FiniteProbability.coe_toProbabilityMeasure, FiniteProbability.integral_toMeasure_real]
  exact FiniteProbability.continuous_linearExt f.continuous
    ⟨‖f‖, fun x => f.norm_coe_le_norm x⟩

section Weak

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [HasOuterApproxClosed X]

/-- The probability measures which are positive on a given open set form an open set. -/
theorem isOpen_setOf_measure_pos {U : Set X} (hU : IsOpen U) :
    IsOpen {μ : ProbabilityMeasure X | 0 < (μ : Measure X) U} := by
  refine isOpen_iff_mem_nhds.2 fun μ hμ => ?_
  have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto (μs := id)
    (tendsto_id (x := 𝓝 μ)) hU
  exact eventually_lt_of_lt_liminf (lt_of_lt_of_le hμ h)

end Weak

/-- The probability measures whose support has diameter at most `r` form a closed set. -/
theorem isClosed_setOf_support_dist_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X] (r : ℝ) :
    IsClosed {μ : ProbabilityMeasure X |
      ∀ x ∈ (μ : Measure X).support, ∀ y ∈ (μ : Measure X).support, dist x y ≤ r} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro μ hμ
  simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_le] at hμ
  obtain ⟨x, hx, y, hy, hr⟩ := hμ
  have ho : IsOpen {p : X × X | r < dist p.1 p.2} := isOpen_lt continuous_const continuous_dist
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := isOpen_prod_iff.1 ho x y hr
  filter_upwards [(isOpen_setOf_measure_pos hU).mem_nhds
      ((Measure.mem_support_iff_forall x).1 hx U (hU.mem_nhds hxU)),
    (isOpen_setOf_measure_pos hV).mem_nhds
      ((Measure.mem_support_iff_forall y).1 hy V (hV.mem_nhds hyV))] with ν h1 h2 hν
  obtain ⟨x', hx', hx''⟩ := Measure.nonempty_inter_support_of_pos h1
  obtain ⟨y', hy', hy''⟩ := Measure.nonempty_inter_support_of_pos h2
  exact absurd (hν x' hx'' y' hy'') (not_le.2 (hUV (mk_mem_prod hx' hy')))

/-- On a compact space the integral of a continuous function with values in a finite-dimensional
space depends continuously on the probability measure. -/
theorem continuous_integral_of_finiteDimensional {X V : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {f : X → V} (hf : Continuous f) :
    Continuous fun μ : ProbabilityMeasure X => ∫ x, f x ∂(μ : Measure X) := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let b := (Module.finBasis ℝ V).equivFunL
  refine b.toHomeomorph.comp_continuous_iff.1 (continuous_pi fun i => ?_)
  have hi (μ : ProbabilityMeasure X) : Integrable f (μ : Measure X) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have h (μ : ProbabilityMeasure X) : (b (∫ x, f x ∂(μ : Measure X))) i =
      ∫ x, b (f x) i ∂(μ : Measure X) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i).comp
      b.toContinuousLinearMap).integral_comp_comm (hi μ) |>.symm
  change Continuous fun μ : ProbabilityMeasure X => (b (∫ x, f x ∂(μ : Measure X))) i
  simp only [h]
  exact ProbabilityMeasure.continuous_integral_continuousMap
    (⟨fun x => b (f x) i, by fun_prop⟩ : C(X, ℝ))

end TopComb
