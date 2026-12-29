module

public import TopComb.QuantitativeDBS.Midpoints
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # A refined count in the parity class of an extreme interior point -/

@[expose] public section
noncomputable section
namespace TopComb.QuantitativeDBS
open Finset
open scoped Classical

variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem strict_fiber (p : E → I) {s t : Finset E} (hs : t ⊆ s) (ht : t.Nonempty)
    (hm : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → p x = p y → midpoint ℝ x y ∈ t) :
    ∃ i, 2 * #(s.filter fun x => p x = i) ≤ #t + 2 := by
  obtain ⟨f,hf⟩ := separating s
  obtain ⟨z,hz,hmin⟩ := exists_min_image t f ht
  let U := s.filter fun x => p x = p z
  have hle (x) (hx : x ∈ U) : f z ≤ f x := by
    by_cases he : x = z
    · exact le_of_eq (congrArg f he.symm)
    have ha := hm x (mem_filter.mp hx).1 z (hs hz) he (mem_filter.mp hx).2
    linarith only [mid_sum f x z,hmin _ ha]
  have hu (x) (hx : x ∈ U) (y) (hy : y ∈ U) (hne : x ≠ y) :
      midpoint ℝ x y ∈ t.erase z := by
    refine mem_erase.mpr ⟨?_,hm x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hne
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)⟩
    intro he
    have h := mid_sum f x y
    rw [he] at h
    exact hne (hf (mem_filter.mp hx).1 (mem_filter.mp hy).1
      (by linarith only [h,hle x hx,hle y hy]))
  have hb := mid_bound hu
  rw [card_erase_of_mem hz] at hb
  exact ⟨p z,by change 2 * #U ≤ _; have := card_pos.mpr ht; omega⟩

/-- The size of a set with all within-class midpoints in `t`. -/
theorem fiber_bound [Fintype I] (p : E → I) {s t : Finset E} (hs : t ⊆ s)
    (hm : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → p x = p y → midpoint ℝ x y ∈ t)
    (hc : 2 ≤ Fintype.card I) : #s ≤ (Fintype.card I - 2) * ((#t + 3) / 2) + 2 + #t := by
  let r := (#t + 3) / 2
  let a := fun i => #(s.filter fun x => p x = i)
  have ha (i : I) (_ : i ∈ univ) : a i ≤ r := by
    have hb : 2 * a i ≤ #t + 3 := mid_bound fun x hx y hy hne =>
      hm x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hne
        ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    unfold r
    omega
  have hsum : ∑ i, a i = #s := by
    symm
    exact card_eq_sum_card_fiberwise (t := univ) (f := p) (fun _ _ => mem_univ _)
  have he : (Fintype.card I - 2) * r + 2*r = Fintype.card I * r := by
    rw [← add_mul,Nat.sub_add_cancel hc]
  change #s ≤ (Fintype.card I - 2) * r + 2 + #t
  by_cases ht : #t % 2 = 0
  · have hb := sum_le_sum ha
    rw [hsum,sum_const,smul_eq_mul,card_univ] at hb
    have : 2*r ≤ #t + 2 := by unfold r; omega
    omega
  obtain ⟨i,hi⟩ := strict_fiber p hs (card_pos.mp (by omega)) hm
  have hlt : a i < r := by unfold a r; omega
  have hb := sum_lt_sum ha ⟨i,mem_univ _,hlt⟩
  rw [hsum,sum_const,smul_eq_mul,card_univ] at hb
  have : 2*r ≤ #t + 3 := by unfold r; omega
  omega

end TopComb.QuantitativeDBS
