module

public import TopComb.MatroidBorsuk.Basic
public import Mathlib.Data.Set.Card

/-! # Exchange distance and duality -/

@[expose] public section

namespace TopComb.MatroidBorsuk

open Set Matroid
open scoped Classical symmDiff

variable {α : Type*} [Fintype α] {M : Matroid α} {A B : Bases M}

theorem distance_add (A B : Bases M) :
    distance A B + 2 * (A.val ∩ B.val).ncard = 2 * rank M := by
  have ha := ncard_inter_add_ncard_sdiff_eq_ncard A.val B.val
  rw [card_base A] at ha
  have hb := A.property.ncard_sdiff_comm B.property
  have hdis : Disjoint (A.val \ B.val) (B.val \ A.val) :=
    Set.disjoint_left.mpr fun _ hx hy => hx.2 hy.1
  rw [distance, Set.symmDiff_def, ncard_union_eq hdis]
  omega

theorem distance_of_disjoint (hd : Disjoint A.val B.val) : distance A B = 2 * rank M := by
  simpa [disjoint_iff_inter_eq_empty.mp hd] using distance_add A B

theorem distance_lt_of_meet (h : (A.val ∩ B.val).Nonempty) : distance A B < 2 * rank M := by
  have := (ncard_pos (toFinite _)).mpr h
  have := distance_add A B
  omega

omit [Fintype α] in
theorem distance_self (A : Bases M) : distance A A = 0 := by
  simp [distance]

theorem distance_pos (hne : A ≠ B) : 0 < distance A B := by
  rw [distance, ncard_pos (toFinite _), nonempty_iff_ne_empty]
  exact fun h => hne (Subtype.ext (symmDiff_eq_bot.mp h))

/-- Exchanging bases for their complements exchanges the two matroids. -/
def complement (M : Matroid α) : Bases M ≃ Bases M✶ where
  toFun A := ⟨M.E \ A.val,A.property.compl_isBase_dual⟩
  invFun B := ⟨M.E \ B.val,B.property.compl_isBase_of_dual⟩
  left_inv A := Subtype.ext (sdiff_sdiff_cancel_left A.property.subset_ground)
  right_inv B := Subtype.ext (sdiff_sdiff_cancel_left B.property.subset_ground)

omit [Fintype α] in
theorem distance_complement (A B : Bases M) :
    distance (complement M A) (complement M B) = distance A B := by
  unfold distance
  congr 1
  ext x
  have ha : x ∈ A.val → x ∈ M.E := fun hx => A.property.subset_ground hx
  have hb : x ∈ B.val → x ∈ M.E := fun hx => B.property.subset_ground hx
  change x ∈ (M.E \ A.val) ∆ (M.E \ B.val) ↔ _
  simp only [Set.symmDiff_def, mem_union, mem_sdiff]
  tauto

omit [Fintype α] in
theorem split_of_dual {n : ℕ} (h : Split M✶ n) : Split M n := by
  obtain ⟨c,hc⟩ := h
  refine ⟨fun A => c (complement M A), fun A B he => ?_⟩
  obtain ⟨C,D,hlt⟩ := hc _ _ he
  obtain ⟨C,rfl⟩ := (complement M).surjective C
  obtain ⟨D,rfl⟩ := (complement M).surjective D
  rw [distance_complement, distance_complement] at hlt
  exact ⟨C,D,hlt⟩

end TopComb.MatroidBorsuk
