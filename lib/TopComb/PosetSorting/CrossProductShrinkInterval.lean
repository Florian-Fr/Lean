module

public import TopComb.PosetSorting.CrossProductShrinkSlides

/-!
# Intervals crossed by a slide

A gap larger than the number of strict internal points in the order
interval contains a point outside that interval. If every point in
the gap lies above its left endpoint, then the final block crossed
by a rightward slide belongs to the interval.
-/

@[expose] public section

open Finset Function

namespace TopComb.PosetSorting.CrossProduct

variable {X : Type*} [Fintype X] {r s t : X → X → Prop} {x y : X} {d : ℕ}

private theorem rel_le [IsLinearOrder X s] (h : s x y) : position s x ≤ position s y := by
  by_cases he : x = y
  · exact le_of_eq (congrArg _ he)
  · exact Nat.le_of_succ_le (position_add_one_le h he)

/-- A gap with more than the required number of intermediate positions
contains a point outside the closed order interval. -/
theorem exists_escape [IsPartialOrder X r] (hs : s ∈ linearExtensions r) (hxy : r x y)
    (hgap : position s x + intervalSize r x y ≤ position s y) :
    ∃ u, position s x < position s u ∧ position s u < position s y ∧ ¬ (r x u ∧ r u y) := by
  classical
  obtain ⟨hlin, hsub⟩ := mem_linearExtensions.1 hs
  have h := intervalSize_linear (hsub x y hxy)
  by_contra he
  have hle : intervalSize s x y ≤ intervalSize r x y := by
    unfold intervalSize
    apply card_le_card
    intro a ha
    simp only [mem_filter_univ] at ha ⊢
    by_cases hx : x = a
    · subst a
      exact ⟨refl_of r _, hxy⟩
    by_cases hy : a = y
    · subst a
      exact ⟨hxy, refl_of r _⟩
    by_contra hno
    exact he ⟨a, position_add_one_le ha.1 hx, position_add_one_le ha.2 hy, hno⟩
  omega

/-- When the entire open gap follows `x` in the partial order, crossing
points from it past `y` moves at most the interval size minus one. -/
theorem RightStep.bound_interval [IsPartialOrder X r] (h : RightStep r s t y d)
    (hxy : r x y) (hd : position s x + d < position s y)
    (hgap : ∀ a, position s x < position s a → position s a < position s y → r x a) :
    d ≤ intervalSize r x y - 1 := by
  classical
  obtain ⟨hlin, _⟩ := mem_linearExtensions.1 h.hs
  obtain ⟨u, hu, _⟩ := h.witness
  have hpos := h.pos
  have hxu : s x u := (total_of s x u).resolve_right fun h => by have := rel_le h; omega
  have huy : s u y := (total_of s u y).resolve_right fun h => by have := rel_le h; omega
  let A := univ.filter fun a => s a y
  let B := univ.filter fun a => s a u
  let C := univ.filter fun a => r x a ∧ r a y
  have hba : B ⊆ A := by
    intro a ha
    simp only [A, B, mem_filter_univ] at ha ⊢
    exact trans_of s ha huy
  have hcard : #(A \ B) = d := by
    rw [card_sdiff_of_subset hba]
    change position s y - position s u = d
    omega
  have hlt : #(A \ B) < #C := by
    apply card_lt_card
    constructor
    · intro a ha
      simp only [A, B, C, mem_sdiff, mem_filter_univ] at ha ⊢
      have h₁ : position s u < position s a :=
        position_add_one_le ((total_of s a u).resolve_left ha.2)
          (by rintro rfl; exact ha.2 (refl_of s _))
      have h₂ := rel_le ha.1
      refine ⟨?_, h.covered (by omega) h₂⟩
      by_cases e : a = y
      · exact e.symm ▸ hxy
      · exact hgap a (by omega) (position_add_one_le ha.1 e)
    · intro he
      have hx : x ∈ C := (mem_filter_univ _).2 ⟨refl_of r _, hxy⟩
      exact (mem_sdiff.1 (he hx)).2 ((mem_filter_univ _).2 hxu)
  change d ≤ #C - 1
  omega

end TopComb.PosetSorting.CrossProduct
