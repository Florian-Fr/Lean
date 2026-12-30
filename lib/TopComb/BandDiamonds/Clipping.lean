module

public import TopComb.BandDiamonds.Retraction

/-!
# Clipping at the two interior cuts

Clip from above at the right endpoint of the intersection, then from
below at the left endpoint. The two operations also apply when these
endpoints coincide.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory AlgebraicTopology
open scoped Classical ContinuousMap

universe u

namespace TopComb.BandDiamonds

open Filter Topology

variable {X : Type u} [TopologicalSpace X] {f : X → ℝ} {a d l r t : ℝ}

/-- Lowering the upper height bound preserves a further convex constraint. -/
theorem Chart.down (C : Chart f l r) (hf : Continuous f) (ht : t ∈ Ioo l r)
    (hw : t ∈ Icc a d) {W : Set ℝ} (hW : Convex ℝ W) (hc : t ∈ W) :
    Equivalent (part f a d (Iic t ∩ W)) (part f a d (Iio r ∩ W)) := by
  refine C.retract hf (inter_subset_inter ?_ (subset_refl W)) ((convex_Iio r).inter hW)
    (fun z => min z t) (continuous_id.min continuous_const) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    exact lt_of_le_of_lt hz ht.2
  · intro z hz
    exact ⟨lt_min hz.1 ht.1,(min_le_left _ _).trans_lt hz.2⟩
  · intro z hz
    exact min_eq_left hz.1
  · intro z hz ho
    have hzt : z < t := lt_of_le_of_lt (le_of_not_gt fun h => ho ⟨h,hz.1⟩) ht.1
    filter_upwards [gt_mem_nhds hzt] with x hx
    exact min_eq_left (le_of_lt hx)
  · intro z hz
    refine ⟨min_le_right _ _,?_⟩
    change min z t ∈ W
    rcases min_choice z t with h | h
    · rw [h]; exact hz.2
    rwa [h]
  intro z hz
  change min z t ∈ Icc a d
  rcases min_choice z t with h | h <;> rw [h] <;> assumption

/-- Raising the lower height bound preserves a further convex constraint. -/
theorem Chart.up (C : Chart f l r) (hf : Continuous f) (ht : t ∈ Ioo l r)
    (hw : t ∈ Icc a d) {W : Set ℝ} (hW : Convex ℝ W) (hc : t ∈ W) :
    Equivalent (part f a d (W ∩ Ici t)) (part f a d (W ∩ Ioi l)) := by
  refine C.retract hf (inter_subset_inter (subset_refl W) ?_) (hW.inter (convex_Ioi l))
    (fun z => max z t) (continuous_id.max continuous_const) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    exact lt_of_lt_of_le ht.1 hz
  · intro z hz
    exact ⟨hz.1.trans_le (le_max_left _ _),max_lt hz.2 ht.2⟩
  · intro z hz
    exact max_eq_left hz.2
  · intro z hz ho
    have hzt : t < z := ht.2.trans_le (le_of_not_gt fun h => ho ⟨hz.2,h⟩)
    filter_upwards [lt_mem_nhds hzt] with x hx
    exact max_eq_left (le_of_lt hx)
  · intro z hz
    refine ⟨?_,le_max_right _ _⟩
    change max z t ∈ W
    rcases max_choice z t with h | h
    · rw [h]; exact hz.1
    rwa [h]
  intro z hz
  change max z t ∈ Icc a d
  rcases max_choice z t with h | h <;> rw [h] <;> assumption

end TopComb.BandDiamonds
