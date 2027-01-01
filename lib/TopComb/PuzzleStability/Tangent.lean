module

public import TopComb.PuzzleStability.Marked
public import TopComb.PuzzleStability.Segment

/-!
# Sliding the rightmost squares

For the marked squares, increase the common horizontal coordinate
to the rightmost possible value, keeping all other coordinates fixed.
-/

@[expose] public section

noncomputable section

open Finset unitInterval ContinuousMap

namespace TopComb.PuzzleStability

variable {n w h : ℕ}

variable {m : ℕ} (l : Fin m ↪ Fin n)

open scoped Classical

/-- The horizontal coordinate during the slide. -/
def pushX (t : I) (p : MarkedBoard l w h) (i : Fin n) :=
  let x := (p.val.val i).1
  if i ∈ Set.range l then blend t x (-(1/2)) else x

theorem pushX_in (t : I) (p : MarkedBoard l w h) (i : Fin n) :
    Inside w (pushX l t p i) := by
  obtain ⟨ha,hb⟩ := (p.val.property.1 i).1
  unfold pushX
  split
  · exact blend_inside t ⟨ha,hb⟩ ⟨ha.trans hb,le_rfl⟩
  exact ⟨ha,hb⟩

theorem pushX_le (t : I) (p : MarkedBoard l w h) (i : Fin n) :
    (p.val.val i).1 ≤ pushX l t p i := by
  by_cases hi : i ∈ Set.range l
  · simp only [pushX,hi,ite_true,blend]
    linarith [mul_le_mul_of_nonneg_left (p.val.property.1 i).1.2 t.property.1]
  simp [pushX,hi]

theorem pushX_step (t : I) (p : MarkedBoard l w h) (i j : Fin n)
    (he : 1 ≤ (p.val.val i).1 - (p.val.val j).1) :
    1 ≤ pushX l t p i - pushX l t p j := by
  have hn : j ∉ Set.range l := by
    rintro ⟨k,rfl⟩
    linarith [p.property.1 k i]
  have hj : pushX l t p j = (p.val.val j).1 := by simp [pushX,hn]
  rw [hj]
  linarith [pushX_le l t p i]

/-- Sliding a marked configuration toward the boundary. -/
def push (t : I) (p : MarkedBoard l w h) : MarkedBoard l w h := by
  refine ⟨⟨fun i => (pushX l t p i,(p.val.val i).2),fun i =>
    ⟨pushX_in l t p i,(p.val.property.1 i).2⟩,?_⟩,fun i j => ?_,p.property.2⟩
  · intro i j hij
    apply gap_iff.mpr
    rcases gap_iff.mp (p.val.property.2 i j hij) with he|he|he
    · exact .inl (pushX_step l t p i j he)
    · exact .inr (.inl (pushX_step l t p j i he))
    exact .inr (.inr he)
  change pushX l t p j ≤ pushX l t p (l i)
  by_cases hj : j ∈ Set.range l
  · obtain ⟨k,rfl⟩ := hj
    have hx := le_antisymm (p.property.1 i (l k)) (p.property.1 k (l i))
    simp [pushX,hx]
  have h₀ : pushX l t p j = (p.val.val j).1 := by simp [pushX,hj]
  rw [h₀]
  exact (p.property.1 i j).trans (pushX_le l t p _)

theorem push_continuous : Continuous (fun q : I × MarkedBoard l w h => push l q.1 q.2) := by
  have he (i : Fin n) : Continuous (fun q : I × MarkedBoard l w h => q.2.val.val i) :=
    (continuous_apply i).comp
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
  refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i =>
    Continuous.prodMk ?_ (he i).snd) _) _
  by_cases hi : i ∈ Set.range l
  · simp only [pushX,hi,ite_true,blend]
    have ht : Continuous (fun q : I × MarkedBoard l w h => q.1.val) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub ht).mul (he i).fst).add (ht.mul continuous_const)
  simp only [pushX,hi,ite_false]
  exact (he i).fst

/-- The subspace where the marked squares are tangent to the right side. -/
def Tangent (p : MarkedBoard l w h) := ∀ i, (p.val.val (l i)).1 = -(1/2 : ℝ)

/-- Proposition 2.11. The homotopy starts at the identity, ends in the
tangent subspace, and fixes that subspace pointwise. -/
theorem deform :
    Continuous (fun q : I × MarkedBoard l w h => push l q.1 q.2) ∧
    (∀ p : MarkedBoard l w h, push l 0 p = p) ∧
    (∀ p : MarkedBoard l w h, Tangent l (push l 1 p)) ∧
    (∀ t (p : MarkedBoard l w h), Tangent l p → push l t p = p) := by
  refine ⟨push_continuous l,fun p => ?_,fun p i => ?_,fun t p hp => ?_⟩
  · refine Subtype.ext (Subtype.ext (funext fun j => Prod.ext ?_ rfl))
    change pushX l 0 p j = _
    simp [pushX,blend]
  · change pushX l 1 p (l i) = _
    simp [pushX,blend]
  refine Subtype.ext (Subtype.ext (funext fun j => Prod.ext ?_ rfl))
  change pushX l t p j = _
  by_cases hj : j ∈ Set.range l
  · obtain ⟨i,rfl⟩ := hj
    simp [pushX,blend,hp i]
    ring
  simp [pushX,hj]

end TopComb.PuzzleStability
