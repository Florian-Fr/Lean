module

public import TopComb.Leray.CollapsibilityNumber

/-!
# Complexes whose faces with `k` common vertices have a common coface

* `TopComb.Leray.isCollapsible_of_union_mem`: if the union of any two faces of a finite simplicial
  complex with at least `k` common vertices is a face, then the complex is `k`-collapsible.

For `k = 0` the complex is a simplex, and for `k = 1` it is a disjoint union of simplices. For
`k = 2` an example is the complex of the sets of points on the lines of a projective plane. The
proof is an induction with the deletion and the link of a vertex.

## References

* M. Tancer, *Non-representability of finite projective planes by convex sets*, arXiv:0908.4038,
  Section 3, for the lines of a projective plane.
-/

@[expose] public section

open Finset

namespace TopComb.Leray

variable {α : Type*} [DecidableEq α]

/-- **Faces with `k` common vertices**: if a finite simplicial complex contains with any two faces
that have at least `k` common vertices also their union, then it is `k`-collapsible. -/
theorem isCollapsible_of_union_mem {k : ℕ} {S : Set (Finset α)} (hS : IsLowerSet S)
    (hfin : S.Finite) (h : ∀ s ∈ S, ∀ t ∈ S, k ≤ #(s ∩ t) → s ∪ t ∈ S) : IsCollapsible k S := by
  induction k generalizing S with
  | zero =>
    -- the union of all faces is a face
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact isCollapsible_empty 0
    obtain ⟨τ, hτ, hmax⟩ := hfin.exists_maximalFor card S hne
    have h1 : S = {ρ | ρ ⊆ τ} := by
      ext ρ
      refine ⟨fun hρ => ?_, fun hρ => hS hρ hτ⟩
      have h2 := hmax (h ρ hρ τ hτ (Nat.zero_le _)) (card_le_card subset_union_right)
      have h3 := eq_of_subset_of_card_le (subset_union_right : τ ⊆ ρ ∪ τ) h2
      exact h3 ▸ subset_union_left
    rw [h1]
    exact isCollapsible_simplex 0 τ
  | succ k ihk =>
    induction hn : S.ncard using Nat.strong_induction_on generalizing S with
    | _ n ih =>
    by_cases hv : ∃ v, {v} ∈ S
    · obtain ⟨v, hv⟩ := hv
      refine IsCollapsible.of_vertexDeletion_of_link hS (v := v) le_rfl ?_ ?_
      · have hsub : vertexDeletion S v ⊂ S := by
          refine ⟨fun s hs => hs.1, fun h => ?_⟩
          exact (h hv).2 (mem_singleton_self v)
        refine ih _ (hn ▸ Set.ncard_lt_ncard hsub hfin) ?_ (hfin.subset hsub.1) ?_ rfl
        · exact fun s t hts hs => ⟨hS hts hs.1, fun h => hs.2 (hts h)⟩
        · intro s hs t ht hst
          exact ⟨h s hs.1 t ht.1 hst, fun h => (mem_union.1 h).elim hs.2 ht.2⟩
      · refine ihk (isLowerSet_link hS _) (hfin.subset (link_subset hS _)) ?_
        intro s hs t ht hst
        refine ⟨disjoint_union_left.2 ⟨hs.1, ht.1⟩, ?_⟩
        have h1 := h _ hs.2 _ ht.2 (by
          rw [← inter_union_distrib_right, card_union_of_disjoint
            (disjoint_of_subset_left inter_subset_left hs.1), card_singleton]
          omega)
        rwa [union_union_union_comm, union_self] at h1
    · refine isCollapsible_of_card_le hfin fun s hs => ?_
      rcases s.eq_empty_or_nonempty with rfl | ⟨v, hvs⟩
      · simp
      · exact (hv ⟨v, hS (singleton_subset_iff.2 hvs) hs⟩).elim

end TopComb.Leray
