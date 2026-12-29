module

public import TopComb.WheelPartitions.Dual

/-!
# Symmetries and strict comparison for uniform disk measure
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

namespace TopComb.WheelPartitions.Cobweb

variable {μ : Measure Plane} {u : Idx → Plane} {b : Idx → ℝ}

/-- The open unit disk. -/
def disk : Set Plane := Metric.ball 0 1

/-- Normalized Lebesgue measure on the unit disk. -/
def uniform : Measure Plane := (volume disk)⁻¹ • volume.restrict disk

theorem disk_open : IsOpen disk := Metric.isOpen_ball

theorem center_mem : (0 : Plane) ∈ disk := Metric.mem_ball_self one_pos

theorem disk_pos : 0 < volume disk := disk_open.measure_pos volume ⟨0, center_mem⟩

theorem disk_lt_top : volume disk < ⊤ := measure_ball_lt_top

instance : IsProbabilityMeasure uniform where
  measure_univ := by
    rw [uniform, smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, ENNReal.inv_mul_cancel disk_pos.ne' disk_lt_top.ne]

theorem uniform_ac : uniform ≪ volume :=
  (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left _

theorem uniform_preserved (f : Plane ≃ₗᵢ[ℝ] Plane) {s : Set Plane} (hs : MeasurableSet s) :
    uniform.real (f ⁻¹' s) = uniform.real s := by
  have hd : f ⁻¹' disk = disk := by
    ext p
    simp [disk, Metric.mem_ball]
  unfold Measure.real uniform
  rw [smul_apply, smul_apply,
    Measure.restrict_apply (hs.preimage f.continuous.measurable), Measure.restrict_apply hs]
  have he := f.measurePreserving.measure_preimage
    (hs.inter disk_open.measurableSet).nullMeasurableSet
  rw [preimage_inter, hd] at he
  rw [he]

theorem uniform_pos {s : Set Plane} (hs : IsOpen s) (hp : (s ∩ disk).Nonempty) :
    0 < uniform.real s := by
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  rw [uniform, smul_apply, smul_eq_mul, Measure.restrict_apply hs.measurableSet]
  exact mul_ne_zero (ENNReal.inv_ne_zero.mpr disk_lt_top.ne)
    ((hs.inter disk_open).measure_pos volume hp).ne'

theorem uniform_strict {s t : Set Plane} (hst : s ⊆ t) (hs : IsClosed s) {p : Plane}
    (hd : p ∈ disk) (hp : p ∈ interior t) (hn : p ∉ s) :
    uniform.real s < uniform.real t := by
  let U := interior t \ s
  have ho : IsOpen U := isOpen_interior.sdiff hs
  have hu : s ∪ U ⊆ t := union_subset hst (sdiff_subset.trans interior_subset)
  have hmul := measureReal_mono (μ := uniform) hu
  have hdis : Disjoint s U := Set.disjoint_left.mpr fun _ h h' => h'.2 h
  rw [measureReal_union hdis ho.measurableSet] at hmul
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (uniform_pos ho ⟨p, ⟨hp, hn⟩, hd⟩)) hmul

end TopComb.WheelPartitions.Cobweb
