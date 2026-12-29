module

public import TopComb.HypergraphMatching.Deletion

/-! # Degree sums and forbidden vertices

Bounds for the number of edges hitting a specified set in arXiv:1107.5544,
including the case when some vertices have a larger degree bound.
-/

@[expose] public section
namespace TopComb.HypergraphMatching

open Finset

variable {α : Type*} [DecidableEq α]
  {V T : Finset α} {G : Finset (Finset α)} {k d r m : ℕ}

/-- Edges avoiding all points of `T`. -/
def avoid (T : Finset α) (G : Finset (Finset α)) :=
  G.filter fun e => Disjoint e T

/-- Points of degree strictly larger than `d`. -/
def large (V : Finset α) (G : Finset (Finset α)) (d : ℕ) :=
  V.filter fun v => d < #(link v G)

theorem degree_le (hu : Uniform V k G) (x : α) :
    #(link x G) ≤ (#V-1).choose (k-1) := by
  by_cases h : x ∈ V
  · simpa [card_erase_of_mem h] using (hu.link x).card_le
  have he : link x G = ∅ := by
    apply eq_empty_of_forall_notMem
    exact fun _ he => h ((hu _ (mem_link.mp he).2).1 (mem_insert_self _ _))
  simp [he]

theorem degree_sum (G : Finset (Finset α)) (T : Finset α) :
    #G ≤ #(avoid T G) + ∑ x ∈ T, #(link x G) := by
  let P (x : α) := G.filter fun e => x ∈ e
  have hs : G ⊆ avoid T G ∪ T.biUnion P := by
    intro e he
    by_cases h : Disjoint e T
    · exact mem_union_left _ (mem_filter.mpr ⟨he,h⟩)
    obtain ⟨x,hx,ht⟩ := not_disjoint_iff.mp h
    exact mem_union_right _ (mem_biUnion.mpr ⟨x,ht,mem_filter.mpr ⟨he,hx⟩⟩)
  refine (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  simp only [card_link]
  exact card_biUnion_le

theorem avoid_le (hu : Uniform V k G) (T : Finset α) :
    #G ≤ #(avoid T G) + #T * (#V-1).choose (k-1) := by
  refine (degree_sum G T).trans (Nat.add_le_add_left ?_ _)
  simpa using sum_le_sum (s := T) (fun x _ => degree_le hu x)

theorem avoid_nonempty (h : ∑ x ∈ T, #(link x G) < #G) : (avoid T G).Nonempty :=
  card_pos.mp (by have := degree_sum G T; omega)

theorem few_large (ht : T ⊆ V) (hc : #(large V G d) ≤ r)
    (hm : ∀ x ∈ V, #(link x G) ≤ m) :
    ∑ x ∈ T, #(link x G) ≤ r*m + #T*d := by
  have h (x : α) (hx : x ∈ T) :
      #(link x G) ≤ (if x ∈ large V G d then m else 0) + d := by
    have := hm x (ht hx)
    simp only [large,mem_filter,ht hx,true_and]
    split <;> omega
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _
    ((card_le_card fun _ h => (mem_filter.mp h).2).trans hc)) _

end TopComb.HypergraphMatching
