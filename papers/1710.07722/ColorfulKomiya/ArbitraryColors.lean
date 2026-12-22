module

public import ColorfulKomiya.ColorfulCaratheodory
import Mathlib.Analysis.Convex.Caratheodory

/-!
# Colorful Carathéodory for arbitrary sets

Each color may be reduced independently to a finite set witnessing membership
of the target point in its convex hull. No closure of a hull is taken.
-/

@[expose] public section

open Set
open scoped Pointwise

namespace ColorfulKomiya

/-- Bárány's colorful Carathéodory theorem for arbitrary sets in Euclidean space. -/
theorem colorful_caratheodory_sets {d : ℕ} (X : Fin (d + 1) → Set (E d))
    {z : E d} (hX : ∀ i, z ∈ convexHull ℝ (X i)) :
    ∃ x : Fin (d + 1) → E d, (∀ i, x i ∈ X i) ∧ z ∈ convexHull ℝ (Set.range x) := by
  classical
  have h0 : ∀ i, (0 : E d) ∈ convexHull ℝ (-z +ᵥ X i) := by
    intro i
    rw [convexHull_vadd]
    exact ⟨z, hX i, by simp [vadd_eq_add]⟩
  have hfin : ∀ i, ∃ S : Finset (E d), ↑S ⊆ -z +ᵥ X i ∧ 0 ∈ convexHull ℝ (S : Set (E d)) := by
    intro i
    have h := h0 i
    rw [convexHull_eq_union_convexHull_finite_subsets] at h
    simpa only [mem_iUnion, exists_prop] using h
  choose S hS h0S using hfin
  obtain ⟨y, hy, hy0⟩ := theorem_3_1 S h0S
  choose x hx hxy using fun i => show ∃ p ∈ X i, -z +ᵥ p = y i from hS i (hy i)
  refine ⟨x, hx, ?_⟩
  have hr : Set.range y = -z +ᵥ Set.range x := by
    rw [← Set.image_vadd, ← Set.range_comp]
    exact congrArg Set.range (funext fun i => (hxy i).symm)
  rw [hr, convexHull_vadd] at hy0
  obtain ⟨p, hp, hpz⟩ := hy0
  have he : p = z := (neg_add_eq_zero.1 hpz).symm
  exact he ▸ hp

end ColorfulKomiya
