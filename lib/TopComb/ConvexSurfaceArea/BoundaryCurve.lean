module

public import TopComb.ConvexSurfaceArea.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import TauCeti.Topology.EMetricSpace.CurveLength

/-!
# The perimeter is the length of the boundary curve

If the frontier of a set in a Euclidean plane is traversed once by a closed curve `γ`, then the
surface area of the set is the length of `γ`, the supremum of the lengths of inscribed polygons.
-/

@[expose] public section

open MeasureTheory Measure Module Set
open scoped ENNReal

namespace TopComb.ConvexSurfaceArea

/-- The length of a simple closed curve is the one-dimensional Hausdorff measure of its image. -/
theorem eVariationOn_eq_hausdorffMeasure_of_injOn_Ico {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {γ : ℝ → X} {a b : ℝ}
    (hγ : ContinuousOn γ (Icc a b)) (hinj : InjOn γ (Ico a b)) (hclosed : γ a = γ b) :
    eVariationOn γ (Icc a b) = μH[1] (γ '' Icc a b) := by
  have hm : MeasurableSet (γ '' Icc a b) := (isCompact_Icc.image_of_continuousOn hγ).measurableSet
  have h0 : μH[1] {γ a} = 0 := by
    have := Measure.nullSingletonClass_hausdorff X one_pos
    exact measure_singleton _
  rw [hγ.eVariationOn_eq_lintegral_encard, ← lintegral_indicator_one hm]
  refine lintegral_congr_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with y hy
  by_cases hyI : y ∈ γ '' Icc a b
  · obtain ⟨t, ht, rfl⟩ := hyI
    -- a parameter of a point other than `γ a = γ b` lies in the open interval
    have h1 : ∀ s ∈ Icc a b, γ s = γ t → s ∈ Ico a b := fun s hs h ↦
      ⟨hs.1, hs.2.lt_of_ne fun h2 ↦ hy (by rw [mem_singleton_iff, ← h, h2, hclosed])⟩
    have h2 : Icc a b ∩ γ ⁻¹' {γ t} = {t} := by
      ext s
      refine ⟨fun hs ↦ hinj (h1 s hs.1 hs.2) (h1 t ht rfl) hs.2, ?_⟩
      rintro rfl
      exact ⟨ht, rfl⟩
    rw [h2, encard_singleton, indicator_of_mem (mem_image_of_mem γ ht)]
    simp
  · have h2 : Icc a b ∩ γ ⁻¹' {y} = ∅ :=
      eq_empty_of_forall_notMem fun s hs ↦ hyI ⟨s, hs.1, hs.2⟩
    rw [h2, encard_empty, indicator_of_notMem hyI]
    simp

/-- **The perimeter is the length of the boundary curve.** If a closed curve `γ` on `[a, b]`
traverses the frontier of the plane set `C` once, then the surface area of `C` is the length
of `γ`. -/
theorem surfaceArea_eq_eVariationOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hE : finrank ℝ E = 2) {C : Set E} {γ : ℝ → E} {a b : ℝ}
    (hγ : ContinuousOn γ (Icc a b)) (hinj : InjOn γ (Ico a b)) (hclosed : γ a = γ b)
    (himage : γ '' Icc a b = frontier C) : surfaceArea C = eVariationOn γ (Icc a b) := by
  rw [surfaceArea_eq_hausdorffMeasure_one hE, ← himage,
    eVariationOn_eq_hausdorffMeasure_of_injOn_Ico hγ hinj hclosed]

end TopComb.ConvexSurfaceArea
