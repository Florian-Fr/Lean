module

public import TauCeti.MeasureTheory.Measure.Lebesgue.CubeSlice

/-!
# Chapter 13: Central sections of the cube

J. Matoušek, *Lectures on Discrete Geometry*, Section 13.2, bibliography, p. 320.
-/

public section

open MeasureTheory

namespace LecturesOnDiscreteGeometry

/-- **Vaaler's theorem** (p. 320). The section of the cube `[-1, 1]^N` by a linear subspace `V` of
dimension `n` has `n`-dimensional volume at least `2^n`. -/
theorem page_320_vaaler {n N : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (hV : Module.finrank ℝ V = n) :
    2 ^ n ≤ volume {x : V | ∀ i, (x : EuclideanSpace ℝ (Fin N)) i ∈ Set.Icc (-1 : ℝ) 1} := by
  have h := V.two_pow_finrank_le_volume_setOf_forall_abs_le_one
  rw [hV] at h
  simpa only [Set.mem_Icc, ← abs_le] using h

end LecturesOnDiscreteGeometry
