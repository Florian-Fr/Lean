module

public import TopComb.MetricThickening.FiniteProbability
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

@[expose] public section

/-!
# Measures associated to finite probability laws

A finitely supported probability law determines the measure obtained by weighting its Dirac
masses. Measurable singletons identify each coefficient with the mass of its singleton, and
make this association injective. Every function is almost everywhere strongly measurable for
such a measure. These are the measure interpretations of the finite laws in the metric
thickenings of Section 2.3 of arXiv:2106.14677.
-/

noncomputable section

open MeasureTheory Set Finsupp Finset Classical TopologicalSpace
open scoped ENNReal

namespace TopComb.FiniteProbability

variable {X Y : Type*} [MeasurableSpace X]

/-- The probability measure of a finite probability law, as a weighted sum of Dirac masses. -/
def toMeasure (μ : FiniteProbability X) : Measure X :=
  μ.weights.sum fun x t => ENNReal.ofReal t • Measure.dirac x

theorem toMeasure_apply (μ : FiniteProbability X) {s : Set X} (hs : MeasurableSet s) :
    μ.toMeasure s = ENNReal.ofReal (μ.weights.sum fun x t => if x ∈ s then t else 0) := by
  classical
  rw [toMeasure, Finsupp.sum, _root_.sum_apply]
  rw [Finsupp.sum, ENNReal.ofReal_sum_of_nonneg (fun x _ => by
    split_ifs <;> simp [μ.nonneg])]
  apply Finset.sum_congr rfl
  intro x _
  rw [_root_.smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
  by_cases hx : x ∈ s <;> simp [hx]

@[simp] theorem toMeasure_univ (μ : FiniteProbability X) : μ.toMeasure univ = 1 := by
  rw [toMeasure_apply μ MeasurableSet.univ]
  simp only [mem_univ, ite_true, μ.total, ENNReal.ofReal_one]

instance (μ : FiniteProbability X) : IsProbabilityMeasure μ.toMeasure :=
  ⟨μ.toMeasure_univ⟩

@[simp] theorem toMeasure_dirac (x : X) : (dirac x).toMeasure = Measure.dirac x := by
  simp [toMeasure]

/-- Pushforward of finite laws agrees with pushforward of measures. -/
theorem toMeasure_map [MeasurableSpace Y] (μ : FiniteProbability X) (f : X → Y)
    (hf : Measurable f) : (map f μ).toMeasure = μ.toMeasure.map f := by
  classical
  ext s hs
  rw [Measure.map_apply hf hs, toMeasure_apply _ hs, toMeasure_apply _ (hf hs)]
  congr 1
  have h := linearExt_map (fun y => if y ∈ s then 1 else 0) f μ
  simpa only [linearExt, mul_ite, mul_one, mul_zero, Set.mem_preimage,
    Function.comp_apply] using h

variable [MeasurableSingletonClass X]

@[simp] theorem toMeasure_singleton (μ : FiniteProbability X) (x : X) :
    μ.toMeasure {x} = ENNReal.ofReal (μ.weights x) := by
  classical
  rw [toMeasure_apply μ (measurableSet_singleton x)]
  simp only [mem_singleton_iff, Finsupp.sum_ite_eq']
  by_cases hx : x ∈ μ.weights.support
  · simp [hx]
  · simp [hx, Finsupp.notMem_support_iff.mp hx]

/-- Distinct finite probability laws determine distinct measures when singletons are measurable. -/
theorem toMeasure_injective : Function.Injective (toMeasure (X := X)) := by
  intro μ ν h
  apply FiniteProbability.ext
  ext x
  have he := congrArg (fun P : Measure X => (P {x}).toReal) h
  simpa only [toMeasure_singleton, ENNReal.toReal_ofReal (μ.nonneg x),
    ENNReal.toReal_ofReal (ν.nonneg x)] using he

/-- The associated measure is carried by the finite support of the law. -/
theorem ae_mem_support (μ : FiniteProbability X) :
    ∀ᵐ x ∂μ.toMeasure, x ∈ μ.weights.support := by
  apply Measure.ae_mem_finset_iff.mpr
  simp only [toMeasure_singleton]
  rfl

/-- Every function is almost everywhere strongly measurable for a finite probability law. -/
theorem aestronglyMeasurable (μ : FiniteProbability X) {E : Type*} [TopologicalSpace E]
    [PseudoMetrizableSpace E] (f : X → E) : AEStronglyMeasurable f μ.toMeasure := by
  classical
  rw [toMeasure, Finsupp.sum]
  generalize μ.weights.support = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact (aestronglyMeasurable_dirac.smul_measure _).add_measure ih

/-- Integration against the associated measure is the weighted finite sum. -/
theorem lintegral_toMeasure (μ : FiniteProbability X) (f : X → ℝ≥0∞) :
    ∫⁻ x, f x ∂μ.toMeasure = μ.weights.sum fun x t => ENNReal.ofReal t * f x := by
  rw [toMeasure, Finsupp.sum, lintegral_finsetSum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  rfl

omit [MeasurableSingletonClass X] in
/-- Outside an almost sure finite carrier, singleton masses vanish. -/
theorem singleton_eq_zero_of_notMem {P : Measure X} {s : Finset X}
    (hs : ∀ᵐ x ∂P, x ∈ s) {x : X} (hx : x ∉ s) : P {x} = 0 :=
  measure_mono_null (by simpa using hx) (mem_ae_iff.mp hs)

/-- Recover a finite probability law from a probability measure carried by a finite set. -/
def ofMeasure (P : Measure X) [IsProbabilityMeasure P] (s : Finset X)
    (hs : ∀ᵐ x ∂P, x ∈ s) : FiniteProbability X where
  toStdSimplex :=
    { weights := Finsupp.onFinset s (fun x => (P {x}).toReal) (by
        intro x hx
        by_contra hnot
        exact hx (by rw [singleton_eq_zero_of_notMem hs hnot, ENNReal.toReal_zero]))
      nonneg x := ENNReal.toReal_nonneg
      total := by
        rw [Finsupp.sum_onFinset _ _ _ _ (by simp)]
        have hsum : ∑ x ∈ s, P {x} = 1 := by
          simpa using (congrArg (fun Q : Measure X => Q univ)
            (Measure.ae_mem_finset_iff.mp hs)).symm
        rw [← ENNReal.toReal_sum (fun x _ => measure_ne_top P {x}), hsum,
          ENNReal.toReal_one] }

@[simp] theorem weights_ofMeasure (P : Measure X) [IsProbabilityMeasure P] (s : Finset X)
    (hs : ∀ᵐ x ∂P, x ∈ s) (x : X) : (ofMeasure P s hs).weights x = (P {x}).toReal := rfl

/-- Recovering a finite law from its atomic masses preserves the measure. -/
@[simp] theorem toMeasure_ofMeasure (P : Measure X) [IsProbabilityMeasure P] (s : Finset X)
    (hs : ∀ᵐ x ∂P, x ∈ s) : (ofMeasure P s hs).toMeasure = P := by
  calc
    (ofMeasure P s hs).toMeasure =
        ∑ x ∈ s, ENNReal.ofReal (P {x}).toReal • Measure.dirac x := by
      simp only [toMeasure, weights, ofMeasure]
      rw [Finsupp.sum_onFinset _ _ _ _ (by simp)]
    _ = ∑ x ∈ s, P {x} • Measure.dirac x := by
      apply Finset.sum_congr rfl
      intro x _
      rw [ENNReal.ofReal_toReal (measure_ne_top P {x})]
    _ = P := (Measure.ae_mem_finset_iff.mp hs).symm

end TopComb.FiniteProbability
