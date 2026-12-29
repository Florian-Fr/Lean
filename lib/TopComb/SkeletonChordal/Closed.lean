module

public import TopComb.SkeletonChordal.Interval

/-!
# Weakly-closed complexes

Corollary 41 of Benedetti and Pavelka, arXiv:2607.21166. A single
vertex exchange gives a neighboring face of the required size.
-/

@[expose] public section

open Finset

namespace TopComb.SkeletonChordal

variable {V : Type*} [DecidableEq V] {K : Set (Finset V)} {S : Finset V}
  {l : V → ℕ}

/-- Weakly-closed complexes, Definition 35 of arXiv:2607.21166. -/
def WeaklyClosed (K : Set (Finset V)) (S : Finset V) : Prop :=
  ∃ l : V → ℕ, Set.InjOn l S ∧
    ∀ F, Facet K S F → ∀ x ∈ S, x ∉ F →
      (∃ a ∈ F, ∃ b ∈ F, l a < l x ∧ l x < l b) →
      ∃ G ⊆ S, G ∈ K ∧ x ∈ G ∧ #G = #F ∧ #(F ∪ G) = #F + 1

theorem UnitLabel.under (h : UnitLabel K S l) : UnderLabel K S l := by
  rintro F hf G hg he hc ⟨a, ha, hm⟩
  obtain ⟨b, hb, hmax⟩ := F.exists_max_image l ⟨a, (mem_inter.mp ha).1⟩
  have hle := hc (l b)
  rw [filter_true_of_mem hmax, ← he] at hle
  have hsub := eq_of_subset_of_card_le (filter_subset _ _) hle
  refine h _ hf _ hg he fun x hx => ⟨a, (mem_inter.mp ha).1, b, hb,
    hm x (mem_union_right _ hx), ?_⟩
  exact (mem_filter.mp (hsub.symm ▸ hx : x ∈ G.filter (fun z => l z ≤ l b))).2

theorem UnitInterval.underclosed (h : UnitInterval K S) : Underclosed K S := by
  obtain ⟨l, hi, hl⟩ := h
  exact ⟨l, hi, hl.under⟩

/-- Corollary 41 of arXiv:2607.21166, with the original labels. -/
theorem Underclosed.weaklyClosed (h : Underclosed K S) (hK : IsLowerSet K) :
    WeaklyClosed K S := by
  obtain ⟨l, hi, hl⟩ := h
  refine ⟨l, hi, ?_⟩
  rintro F hf x hx hnx ⟨a, ha, b, hb, hlow, hhigh⟩
  refine ⟨insert x (F.erase b), insert_subset hx ((erase_subset _ _).trans hf.1.1),
    hl.lower hK hf.1.1 hf.1.2 ha hb hx hlow.le hhigh, mem_insert_self _ _, ?_, ?_⟩
  · rw [card_insert_of_notMem (notMem_mono (erase_subset _ _) hnx), card_erase_add_one hb]
  · rw [union_insert, union_eq_left.mpr (erase_subset _ _), card_insert_of_notMem hnx]

end TopComb.SkeletonChordal
