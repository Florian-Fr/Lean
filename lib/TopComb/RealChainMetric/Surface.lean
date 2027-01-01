module

public import TopComb.RealChains.Results
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Surface measure in linear coordinates

Continuous linear equivalences preserve Hausdorff dimension and
preserve exactly the null sets of the corresponding surface measures.
In particular, the locus can be measured in Euclidean coordinates.
-/

@[expose] public section

noncomputable section

open Set Module TopComb.ChainOpt TopComb.RealChains Filter MeasureTheory MeasureTheory.Measure
open scoped MeasureTheory ENNReal NNReal Classical

namespace TopComb.RealChainMetric

variable {n : ℕ} {a r : ℕ → ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : Ambient n a ≃L[ℝ] E)

/-- A choice of Euclidean coordinates in dimension equal to the
number of real parameters in the sequence of matrices. -/
def coordinates (n : ℕ) (a : ℕ → ℕ) :
    Ambient n a ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ (Ambient n a))) :=
  ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm

theorem inverse_image (s : Set (Ambient n a)) : e.symm '' (e '' s) = s := by
  simp [Set.image_image]

theorem dimension_image (s : Set (Ambient n a)) : dimH (e '' s) = dimH s := by
  have hl := e.symm.toContinuousLinearMap.lipschitzWith.dimH_image_le (e '' s)
  change dimH (e.symm '' (e '' s)) ≤ _ at hl
  rw [inverse_image] at hl
  exact le_antisymm (e.toContinuousLinearMap.lipschitzWith.dimH_image_le s) hl

theorem image_locus : dimH (e '' locus n a) = top n a :=
  (dimension_image e _).trans (locus_dimension n a)

variable [MeasurableSpace E] [BorelSpace E]

/-- Hausdorff measure on the locus in the target coordinates. -/
def area := (μH[(top n a : ℝ)] : Measure E).restrict (e '' locus n a)

theorem area_apply (s : Set (Ambient n a)) :
    area e (e '' s) = μH[(top n a : ℝ)] (e '' (s ∩ locus n a)) := by
  have hc : MeasurableSet (e '' locus n a) := by
    rw [e.image_eq_preimage_symm]
    exact ((closed n a).preimage e.symm.continuous).measurableSet
  rw [area,restrict_apply' hc,image_inter e.injective]

variable [MeasurableSpace (Ambient n a)] [BorelSpace (Ambient n a)]

theorem image_null {t : ℝ} (ht : 0 ≤ t) (s : Set (Ambient n a)) :
    μH[t] (e '' s) = 0 ↔ μH[t] s = 0 := by
  constructor
  · intro h
    have hl := e.symm.toContinuousLinearMap.lipschitzWith.hausdorffMeasure_image_le ht (e '' s)
    change μH[t] (e.symm '' (e '' s)) ≤ _ at hl
    rw [inverse_image,h,mul_zero] at hl
    exact le_antisymm hl bot_le
  intro h
  have hl := e.toContinuousLinearMap.lipschitzWith.hausdorffMeasure_image_le ht s
  rw [h,mul_zero] at hl
  exact le_antisymm hl bot_le

/-- The norms give the same null sets, with no equality of measures required. -/
theorem area_null (s : Set (Ambient n a)) :
    area e (e '' s) = 0 ↔ surface n a s = 0 := by
  have ht : 0 ≤ (top n a : ℝ) := by positivity
  rw [area_apply,surface,restrict_apply' (closed n a).measurableSet,image_null e ht]

end TopComb.RealChainMetric
