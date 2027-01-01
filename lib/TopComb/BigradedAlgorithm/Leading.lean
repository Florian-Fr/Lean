module

public import TopComb.PresentationReduction.Basic
public import TopComb.BigradedReduction.Presentation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Extremal pivots in linear combinations -/

@[expose] public section

noncomputable section

open Matrix Finset TopComb.PresentationReduction TopComb.BigradedReduction
open scoped Classical

namespace TopComb.BigradedAlgorithm

universe u

variable {K : Type u} [Field K] {I J L : Type}

/-- An ordered column reduction routine, used at several different index types. -/
abbrev Reducer (K : Type u) [Field K] :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
    (A : Matrix I J K), Reduction A

variable [Fintype I] [Fintype J] {A : Matrix I J K} {x : J → K} {j : J} {i : I}

section Ordered

variable [LinearOrder I]

omit [Fintype J] in
theorem pivot_of_ne (ha : A.col j ≠ 0) : ∃ i, Pivot A i j := by
  have h : (univ.filter fun i => A i j ≠ 0).Nonempty := by
    by_contra hn
    apply ha
    funext i
    by_contra h
    exact hn ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩⟩
  obtain ⟨i, hi, hmax⟩ := exists_max_image _ id h
  exact ⟨i, (mem_filter.mp hi).2, fun l hl => by
    by_contra hh
    exact hl.not_ge (hmax l (mem_filter.mpr ⟨mem_univ _, hh⟩))⟩

omit [Fintype I] [Fintype J] in
theorem pivot_unique {i' : I} (hi : Pivot A i j) (hi' : Pivot A i' j) : i = i' :=
  le_antisymm (le_of_not_gt fun h => hi.1 (hi'.2 _ h))
    (le_of_not_gt fun h => hi'.1 (hi.2 _ h))

/-- Some nonzero output is at least as late as any participating pivot. -/
theorem last_survives (hr : Reduced A) (hi : Pivot A i j) (hx : x j ≠ 0) :
    ∃ r, i ≤ r ∧ (A *ᵥ x) r ≠ 0 := by
  let P (r : I) := ∃ l, Pivot A r l ∧ x l ≠ 0
  let U := univ.filter P
  have hm : i ∈ U := mem_filter.mpr ⟨mem_univ _, j, hi, hx⟩
  obtain ⟨r, hru, hmax⟩ := exists_max_image U id ⟨i, hm⟩
  obtain ⟨l, hl, hxl⟩ := (mem_filter.mp hru).2
  refine ⟨r, hmax _ hm, ?_⟩
  rw [mulVec, dotProduct, Fintype.sum_eq_single l]
  · exact mul_ne_zero hl.1 hxl
  intro k hk
  by_cases hxk : x k = 0
  · rw [hxk, mul_zero]
  by_cases he : A.col k = 0
  · exact mul_eq_zero_of_left (congrFun he r) _
  obtain ⟨s, hs⟩ := pivot_of_ne he
  have hsr : s < r := lt_of_le_of_ne
    (hmax s (mem_filter.mpr ⟨mem_univ _, k, hs, hxk⟩))
    (by rintro rfl; exact hk (hr _ _ _ hs hl))
  exact mul_eq_zero_of_left (hs.2 r hsr) _

theorem reduced_null (hr : Reduced A) (hx : A *ᵥ x = 0) (hj : A.col j ≠ 0) :
    x j = 0 := by
  by_contra hn
  obtain ⟨_, h⟩ := pivot_of_ne hj
  obtain ⟨r, _, hne⟩ := last_survives hr h hn
  exact hne (congrFun hx r)

theorem triangular_unit [DecidableEq I] {V : Matrix I I K}
    (hp : ∀ i, Pivot V i i) : IsUnit V := by
  have hr : Reduced V := fun i j k hj hk =>
    (pivot_unique (hp j) hj).trans (pivot_unique hk (hp k))
  apply mulVec_injective_iff_isUnit.mp
  intro x y he
  have hxy : V *ᵥ (x - y) = 0 := by rw [mulVec_sub, he, sub_self]
  exact sub_eq_zero.mp (funext fun i => reduced_null hr hxy
    (fun h => (hp i).1 (congrFun h i)))

end Ordered

variable [LinearOrder I] [LinearOrder J] (r : Reduction A)

omit [Fintype I] in
theorem reduction_pivot (j : J) : Pivot r.V j j :=
  ⟨(r.diag j).trans_ne one_ne_zero, fun _ h => r.upper _ _ h⟩

omit [Fintype I] in
theorem reduction_unit : IsUnit r.V := triangular_unit (reduction_pivot r)

end TopComb.BigradedAlgorithm
