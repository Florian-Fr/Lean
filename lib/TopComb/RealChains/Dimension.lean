module

public import TopComb.RealChains.Charts

/-!
# Hausdorff dimension of the exact-rank locus

Ababneh and Kahle, Proposition 2.2. Graph coordinates give the upper
bound locally, and an open set of parameters gives the lower bound.
-/

@[expose] public section

noncomputable section

open Set Module TopComb.ChainOpt Filter MeasureTheory
open scoped Topology ENNReal Classical

namespace TopComb.RealChains

variable {n : ℕ} {a r : ℕ → ℕ}

open scoped MeasureTheory
open MeasureTheory.Measure

theorem upper (h : Feasible n a r) :
    dimH (stratum n a r) ≤ TopComb.ChainOpt.dim n a r := by
  by_contra! hg
  obtain ⟨d,hd,ht⟩ := exists_mem_nhdsWithin_lt_dimH_of_lt_dimH hg
  obtain ⟨e,j,hj⟩ := chart_at d hd
  have H := ht (stratum n a r ∩ regular e j) (inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds ((regular_open e j).mem_nhds hj)))
  have hs : stratum n a r ∩ regular e j ⊆ range (pack e) :=
    fun x hx => ⟨unpack e j x,right_inverse e j x hx.1 hx.2⟩
  have hh := (dimH_mono hs).trans (differentiable_pack e).dimH_range_le
  rw [count h] at hh
  exact H.not_ge hh

theorem dimension (h : Feasible n a r) :
    dimH (stratum n a r) = TopComb.ChainOpt.dim n a r := by
  refine le_antisymm (upper h) ?_
  obtain ⟨e,j,x,hx⟩ := parameter_exists h
  have hh := Real.dimH_of_mem_nhds ((parameter_open e j).mem_nhds hx)
  rw [count h] at hh
  rw [← hh]
  exact (dimH_mono (open_image e j h)).trans
    (((differentiable_unpack e j).mono inter_subset_right).dimH_image_le.trans
      (dimH_mono inter_subset_left))

/-- The Hausdorff measure at the dimension of a nonempty stratum is positive. -/
theorem positive [MeasurableSpace (Ambient n a)] [BorelSpace (Ambient n a)]
    (h : Feasible n a r) :
    μH[(TopComb.ChainOpt.dim n a r : ℝ)] (stratum n a r) ≠ 0 := by
  intro hn
  let := borel (Param n a r)
  have : BorelSpace (Param n a r) := ⟨rfl⟩
  obtain ⟨e,j,hne⟩ := parameter_exists h
  have hu : DifferentiableOn ℝ (unpack e j) (stratum n a r ∩ regular e j) :=
    (differentiable_unpack e j).mono inter_subset_right
  have hz := hu.hausdorffMeasure_image_eq_zero (by positivity)
      (measure_mono_null inter_subset_left hn)
  have hh := measure_mono_null (open_image e j h) hz
  rw [← count h] at hh
  exact ((parameter_open e j).measure_pos μH[(finrank ℝ (Param n a r) : ℝ)] hne).ne' hh

end TopComb.RealChains
