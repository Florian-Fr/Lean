module

public import TopComb.PosetSorting.CorrelationRanks
public import TopComb.PosetSorting.OrderIntervalSlices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower bounds on the coordinates of an order polytope

In a simplex of the order polytope, the first coordinate controls the linear
term of a volume cut by several lower bounds. The second coordinate contributes
a quadratic correction. All further coordinates together cost at most a constant
times the cube of the scale of the cut.
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory
open scoped Classical Nat ENNReal

namespace TopComb.PosetSorting.Slice

variable {X : Type*} [Fintype X] {t : ℝ}

theorem volume_three (s : X → X → Prop) [IsLinearOrder X s]
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (Fintype.card X)! * volume.real {z ∈ orderPolytope s | 3 ≤ #(below t z)} ≤
      ((Fintype.card X).choose 3 : ℝ) * t^3 := by
  have he : {z ∈ orderPolytope s | 3 ≤ #(below t z)} =
      {z ∈ orderPolytope s | 3 ≤ #(univ.filter fun i => z i ∈ Set.Ico 0 t)} := by
    ext z
    simp only [Set.mem_ofPred_eq]
    apply and_congr_right
    intro hz
    have hh : below t z = univ.filter fun i => z i ∈ Set.Ico 0 t :=
      filter_congr fun i _ => ⟨fun h => ⟨(hz.1 i).1,h⟩, fun h => h.2⟩
    rw [hh]
  rw [he]
  simpa only [sub_zero] using volume_many_in_interval s 0 t le_rfl ht.1 ht.2 3

variable [Nonempty X]

theorem volume_first (s : X → X → Prop) [IsLinearOrder X s] (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (Fintype.card X)! * volume.real {z ∈ orderPolytope s | t ≤ z (rankAt s 1)} =
      (1-t)^(Fintype.card X) := by
  have he : {z ∈ orderPolytope s | t ≤ z (rankAt s 1)} = orderPolytope s ∩ part X t 0 := by
    ext z
    have hw (hz : z ∈ orderPolytope s) : t ≤ z (rankAt s 1) ↔ #(below t z) = 0 := by
      rw [rank_cut hz,position_rankAt (mem_Icc.mpr ⟨le_rfl,Fintype.card_pos⟩), Nat.lt_one_iff]
    exact ⟨fun h => ⟨h.1,⟨h.1.1,fun _ _ e => (congrArg z e).le⟩,(hw h.1).mp h.2⟩,
      fun h => ⟨h.1,(hw h.1).mpr h.2.2⟩⟩
  rw [he,volume_simplex_part s ht 0,mul_div_cancel₀ _ (by positivity)]
  simp

/-- Thresholds of the form t times the corresponding coordinate weight. -/
def lowerBounds (w : X → ℝ) (t : ℝ) : Set (X → ℝ) :=
  {z | ∀ a, t * w a ≤ z a}

omit [Nonempty X] in
theorem lowerBounds_measurable (w : X → ℝ) (t : ℝ) :
    MeasurableSet (lowerBounds w t) := by
  rw [show lowerBounds w t = ⋂ a, {z : X → ℝ | t*w a ≤ z a} by
    ext; simp [lowerBounds]]
  exact MeasurableSet.iInter fun a => measurableSet_le measurable_const (measurable_pi_apply _)

/-- A point satisfying the first lower bound either satisfies all of them,
has at least two coordinates in the interval between the first two lower
bounds, or has at least three coordinates below t. -/
theorem lowerBounds_cover (s : X → X → Prop) [IsLinearOrder X s] (_hn : 2 ≤ Fintype.card X)
    (w : X → ℝ) (hw : ∀ a, w a ≤ 1) (ht : 0 ≤ t) :
    {z ∈ orderPolytope s | t*w (rankAt s 1) ≤ z (rankAt s 1)} ⊆
      (orderPolytope s ∩ lowerBounds w t) ∪
      {z ∈ orderPolytope s | 2 ≤ #(univ.filter fun i => z i ∈
        Set.Ico (t*w (rankAt s 1)) (t * max (w (rankAt s 1)) (w (rankAt s 2))))} ∪
      {z ∈ orderPolytope s | 3 ≤ #(below t z)} := by
  rintro z ⟨hz,hx⟩
  by_cases h : z ∈ lowerBounds w t
  · exact .inl (.inl ⟨hz,h⟩)
  unfold lowerBounds at h
  simp only [Set.mem_ofPred_eq, not_forall, not_le] at h
  obtain ⟨a,ha⟩ := h
  have hat : z a < t :=
    ha.trans_le ((mul_le_mul_of_nonneg_left (hw a) ht).trans_eq (mul_one _))
  have hl : ∀ i, t*w (rankAt s 1) ≤ z i := by
    have hh := (rank_cut hz _ _).mp hx
    rw [position_rankAt (mem_Icc.mpr ⟨le_rfl,Fintype.card_pos⟩)] at hh
    exact fun i => (rank_cut hz _ _).mpr (hh.trans_le (mem_Icc.mp (position_mem_Icc _)).1)
  by_cases hk : 3 ≤ #(below t z)
  · exact .inr ⟨hz,hk⟩
  have hp : position s a ≤ #(below t z) := le_of_not_gt
    (fun h => hat.not_ge ((rank_cut hz _ _).mpr h))
  have ha' : position s a ≠ 1 := by
    intro h
    have he : rankAt s 1 = a := h ▸ rankAt_position (s := s) a
    rw [he] at hx
    exact ha.not_ge hx
  have hpos := (mem_Icc.mp (position_mem_Icc (s := s) a)).1
  have he : rankAt s 2 = a := by
    rw [← show position s a = 2 by omega,rankAt_position]
  refine .inl (.inr ⟨hz,?_⟩)
  let b := t * max (w (rankAt s 1)) (w (rankAt s 2))
  have he' : z a < b := by
    unfold b
    rw [he]
    exact ha.trans_le (mul_le_mul_of_nonneg_left (le_max_right _ _) ht)
  have hk' : 2 ≤ #(below b z) := by
    have h' : position s a ≤ #(below b z) :=
      le_of_not_gt (fun h => he'.not_ge ((rank_cut hz _ _).mpr h))
    omega
  refine hk'.trans (card_le_card fun i hi => (mem_filter_univ _).mpr ⟨hl i,?_⟩)
  simpa only [below, mem_filter_univ] using hi

/-- The part lost by imposing the second lower bound in an order simplex. -/
def penalty (w : X → ℝ) (s : X → X → Prop) : ℝ :=
  (max (w (rankAt s 1)) (w (rankAt s 2)) - w (rankAt s 1))^2

variable (s : X → X → Prop) [IsLinearOrder X s]
    (w : X → ℝ) (hw : ∀ a, w a ∈ Set.Icc (0:ℝ) 1)

include hw in
theorem simple_upper (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (Fintype.card X)! * volume.real (orderPolytope s ∩ lowerBounds w t) ≤
      (1-t*w (rankAt s 1))^(Fintype.card X) := by
  have h₁ := mul_nonneg ht.1 (hw (rankAt s 1)).1
  have h₂ := (mul_le_of_le_one_left (hw (rankAt s 1)).1 ht.2).trans (hw (rankAt s 1)).2
  rw [← volume_first s (t := t*w (rankAt s 1)) ⟨h₁,h₂⟩]
  exact mul_le_mul_of_nonneg_left (measureReal_mono (fun _ h => ⟨h.1,h.2 _⟩)
    (ne_top_of_le_ne_top (volume_orderPolytope_ne_top s) (measure_mono (Set.sep_subset _ _))))
    (by positivity)

include hw in
theorem simple_lower (hn : 2 ≤ Fintype.card X) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (1-t*w (rankAt s 1))^(Fintype.card X) -
        (Fintype.card X).choose 2 * penalty w s * t^2 -
        (Fintype.card X).choose 3 * t^3 ≤
      (Fintype.card X)! * volume.real (orderPolytope s ∩ lowerBounds w t) := by
  let x := w (rankAt s 1)
  let y := w (rankAt s 2)
  let a := t*x
  let b := t*max x y
  have ha : 0 ≤ a := mul_nonneg ht.1 (hw _).1
  have hab : a ≤ b := mul_le_mul_of_nonneg_left (le_max_left _ _) ht.1
  have hb : b ≤ 1 := (mul_le_mul_of_nonneg_left
    (max_le (hw _).2 (hw _).2) ht.1).trans (by rw [mul_one]; exact ht.2)
  have hsub := lowerBounds_cover s hn w (fun a => (hw a).2) ht.1
  have hm := measureReal_mono (μ := volume) hsub (ne_top_of_le_ne_top
    (volume_orderPolytope_ne_top s) (measure_mono
      (Set.union_subset (Set.union_subset Set.inter_subset_left (Set.sep_subset _ _))
        (Set.sep_subset _ _))))
  have h := hm.trans ((measureReal_union_le _ _).trans (add_le_add_left
    (measureReal_union_le _ _) _))
  have h' := mul_le_mul_of_nonneg_left h
    (show (0:ℝ) ≤ (Fintype.card X)! by positivity)
  rw [mul_add,mul_add,volume_first s (t := a) ⟨ha,hab.trans hb⟩] at h'
  have h₂ := volume_two_in_interval s a b ha hab hb
  have h₃ := volume_three s ht
  rw [show b-a = t*(max x y-x) by unfold a b; ring, mul_pow] at h₂
  change (1-a)^(Fintype.card X) - (Fintype.card X).choose 2 * (max x y-x)^2 * t^2 - _ ≤ _
  linarith only [h',h₂,h₃]

end TopComb.PosetSorting.Slice
