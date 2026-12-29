module

public import TopComb.FlagPseudomanifolds.Heavy

/-! # The surviving faces at a light vertex

C. A. Athanasiadis, arXiv:0807.4369.
-/

@[expose] public section
noncomputable section
namespace TopComb.FlagPseudomanifolds

open Finset PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex
open scoped Classical

variable {ι : Type*} [DecidableEq ι] {m q : ℕ} {F : Finset (Finset ι)}
  {K : PreAbstractSimplicialComplex ι} {s t : Finset ι} {x y : ι}

variable {c : Finset ι → Prop}

theorem light_star (hm : 2 ≤ m) (hF : ∀ t ∈ F, #t = m)
    (he : Local K m F c) (hx : Light F m q x)
    (hno : NoCut (link K {x}) (m-1) q)
    (hs : Node K m F s) (hxs : x ∈ s) : Label K m F c x ↔ c s := by
  let G := (F.filter (x ∈ ·)).image (fun t => t.erase x)
  have hG (t) (ht : t ∈ G) : #t = m-1 := by
    obtain ⟨t,ht',rfl⟩ := mem_image.mp ht
    obtain ⟨ht,hxt⟩ := mem_filter.mp ht'
    rw [card_erase_of_mem hxt,hF t ht]
  have herase (t) (ht : Node K m F t) (hxt : x ∈ t) :
      Node (link K {x}) (m-1) G (t.erase x) := by
    have hcard : #(t.erase x) = m-1 := by rw [card_erase_of_mem hxt,ht.2.1]
    refine ⟨erase_mem_link_singleton ht.1 hxt (card_pos.mp (by omega)),hcard,?_⟩
    intro h
    obtain ⟨z,hz,hze⟩ := mem_image.mp h
    obtain ⟨hz,hxz⟩ := mem_filter.mp hz
    apply ht.2.2
    rwa [← insert_erase hxt,← hze,insert_erase hxz]
  have hins (t) (ht : Node (link K {x}) (m-1) G t) : Node K m F (insert x t) := by
    obtain ⟨ht,hct,hnt⟩ := ht
    have hxt := disjoint_singleton_right.mp (mem_link.mp ht).2.1
    refine ⟨by rw [insert_eq,union_comm]; exact (mem_link.mp ht).2.2,
      by rw [card_insert_of_notMem hxt]; omega,fun h => ?_⟩
    exact hnt (mem_image.mpr ⟨insert x t,mem_filter.mpr
      ⟨h,mem_insert_self _ _⟩,erase_insert hxt⟩)
  have hloc : Local (link K {x}) (m-1) G (fun t => c (insert x t)) := by
    intro t u ht hu htu hc
    apply he _ _ (hins t ht) (hins u hu)
    · have h' := (mem_link.mp htu).2.2
      rw [union_comm,← insert_eq] at h'
      simpa using h'
    · simpa using (show #(insert x (t ∪ u)) ≤ m+1 by
        rw [card_insert_of_notMem (disjoint_singleton_right.mp (mem_link.mp htu).2.1)]
        omega)
  refine ⟨?_,fun h => ⟨s,hs,hxs,h⟩⟩
  rintro ⟨t,ht,hxt,hct⟩
  have h := hno G hG (lt_of_le_of_lt card_image_le hx) _ hloc _ _
    (herase t ht hxt) (herase s hs hxs)
  rw [insert_erase hxt,insert_erase hxs] at h
  exact h.mp hct

variable [Fintype ι]

theorem escape (h : ClosedFlag K (m+q)) (hm : 2 ≤ m) {H : Finset ι} (hH : #H ≤ m+1)
    (hx : {x} ∈ K) (hxh : x ∈ H) (hl : Light F m q x) :
    ∃ s, Node K m F s ∧ x ∈ s ∧ ∃ y ∈ s, y ∉ H := by
  by_contra! hn
  let A := ((H.erase x).powersetCard (m-1)).image (insert x)
  have ha : #A ≤ m := calc
    _ ≤ #((H.erase x).powersetCard (m-1)) := card_image_le
    _ = (#(H.erase x)).choose (m-1) := card_powersetCard _ _
    _ ≤ m.choose (m-1) := Nat.choose_le_choose _ (by rw [card_erase_of_mem hxh]; omega)
    _ = _ := by rw [Nat.choose_symm (by omega : 1 ≤ m),Nat.choose_one_right]
  have hsub : supers K {x} m ⊆ F.filter (x ∈ ·) ∪ A := by
    intro s hs
    obtain ⟨hs,hxs,hc⟩ := (mem_supers_pos (by omega : 0 < m)).mp hs
    replace hxs := singleton_subset_iff.mp hxs
    by_cases he : s ∈ F
    · exact mem_union_left _ (mem_filter.mpr ⟨he,hxs⟩)
    have hsH : s ⊆ H := fun y hy => hn s ⟨hs,hc,he⟩ hxs y hy
    exact mem_union_right _ (mem_image.mpr ⟨s.erase x,mem_powersetCard.mpr
      ⟨erase_subset_erase x hsH,by rw [card_erase_of_mem hxs,hc]⟩,insert_erase hxs⟩)
  have hbound := (card_le_card hsub).trans (card_union_le _ _)
  have hlow := incidence_lower h (Or.inr hx) (m := m) (by simp; omega) (by omega)
  rw [card_singleton,Nat.add_sub_cancel_left,Nat.mul_add,Nat.mul_one] at hlow
  change #(F.filter (x ∈ ·)) < _ at hl
  omega

end TopComb.FlagPseudomanifolds
