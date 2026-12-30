module

public import TopComb.RelativeSqueezed.Gap

/-!
# Moving a consecutive block of dominoes to the left
-/

@[expose] public section

open Finset TopComb.ManyNeighborly

namespace TopComb.RelativeSqueezed

variable {n k : ℕ} {X Y Z T : Finset ℕ} {I J : Finset (Finset ℕ)}

/-- The last gap before an exposed endpoint allows a slide losing just that endpoint. -/
theorem slide (hx : Tag n k X) {x : ℕ} (hm : x ∈ X) (hgap : ∃ u < x, u ∉ tile X) :
    ∃ Z, Tag n k Z ∧ Below Z X ∧ weight Z < weight X ∧
      (tile X).erase (x+1) ⊆ tile Z := by
  let G := (range x).filter fun i => i ∉ tile X
  have hg : G.Nonempty := by
    obtain ⟨u,hu,ho⟩ := hgap
    exact ⟨u,mem_filter.mpr ⟨mem_range.mpr hu,ho⟩⟩
  let u := G.max' hg
  obtain ⟨ha,hb⟩ := mem_filter.mp (max'_mem G hg)
  have hu : u < x := mem_range.mp ha
  have hno : u ∉ tile X := hb
  let f (i : ℕ) := if u < i ∧ i ≤ x then i-1 else i
  have hle (i) : f i ≤ i := by unfold f; split <;> omega
  have hstrict (i j : ℕ) (hi : i ∈ X) (hj : j ∈ X) (hlt : i < j) : f i+1 < f j := by
    have h₁ : i+1 ≠ j := fun e => hx.spaced _ hi (e.symm ▸ hj)
    have h₂ : i ≠ u := fun e => hno (e ▸ (show i ∈ tile X from mem_union.mpr (.inl hi)))
    have h₃ : i+1 ≠ u := fun e =>
      hno (e ▸ (show i+1 ∈ tile X from mem_union.mpr (.inr (mem_up.mpr hi))))
    unfold f
    split_ifs <;> omega
  have hi : Set.InjOn f X := by
    intro i hi j hj he
    rcases lt_trichotomy i j with h|h|h
    · have := hstrict _ _ hi hj h
      omega
    · exact h
    have := hstrict _ _ hj hi h
    omega
  have hs : Spaced (X.image f) := by
    intro i hem hm'
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hem
    obtain ⟨v,hv,he⟩ := mem_image.mp hm'
    rcases lt_trichotomy w v with h|rfl|h
    · have := hstrict _ _ hw hv h
      omega
    · omega
    have := hstrict _ _ hv hw h
    omega
  have hfin : Tag n k (X.image f) := by
    refine ⟨(card_image_of_injOn hi).trans hx.card,hs,?_⟩
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact lt_of_le_of_lt (Nat.succ_le_succ (hle i)) (hx.lt i hi)
  refine ⟨_,hfin,?_,?_,?_⟩
  · intro a
    have hsub : tail (X.image f) a ⊆ (tail X a).image f := by
      intro v hv
      obtain ⟨hm,hl⟩ := mem_tail.mp hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
      exact mem_image.mpr ⟨i,mem_tail.mpr ⟨hi,hl.trans (hle _)⟩,rfl⟩
    exact (card_le_card hsub).trans card_image_le
  · unfold weight
    rw [sum_image hi]
    exact sum_lt_sum (fun i _ => hle i) ⟨x,hm,by simp [f,hu]; omega⟩
  intro z hz
  obtain ⟨hne,hz⟩ := mem_erase.mp hz
  have hpos (i : ℕ) (h : i ∈ X) : f i ∈ X.image f := mem_image_of_mem _ h
  rcases mem_union.mp hz with hz|hz
  · by_cases hf : u < z ∧ z ≤ x
    · have he : f z + 1 = z := by simp [f,hf]; omega
      exact mem_union.mpr (.inr (he ▸ mem_up.mpr (hpos _ hz)))
    exact mem_union.mpr (.inl (by simpa [f,hf] using hpos _ hz))
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
  by_cases hf : u < j ∧ j ≤ x
  · have hj' : j+1 ≠ x := fun he => hx.spaced j hj (he.symm ▸ hm)
    have hlt : j+2 ≤ x := by omega
    have hnext : j+2 ∈ tile X := by
      rcases hlt.eq_or_lt with eq|hl
      · exact mem_union.mpr (.inl (eq.symm ▸ hm))
      by_contra ho
      have hu' : j+2 ≤ u := le_max' G _ (mem_filter.mpr ⟨mem_range.mpr hl,ho⟩)
      omega
    have hn : j+2 ∈ X := (mem_union.mp hnext).resolve_right fun h =>
      hx.spaced j hj (mem_up.mp h)
    exact mem_union.mpr (.inl (by simpa [f,show u < j+2 by omega,hlt] using hpos _ hn))
  exact mem_union.mpr (.inr (mem_up.mpr (by simpa [f,hf] using hpos _ hj)))

end TopComb.RelativeSqueezed
