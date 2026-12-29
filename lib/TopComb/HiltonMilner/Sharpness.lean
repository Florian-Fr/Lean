module

public import TopComb.HiltonMilner.Uniqueness

/-! # Equality examples in arXiv:2411.02513 -/

@[expose] public section
namespace TopComb.HiltonMilner
open Finset

variable {V s t : Finset ℕ} {A B F : Family} {i j k m n q : ℕ}

/-- Equality in Theorem 2 of arXiv:2411.02513, for `k = m+1 ≥ 2`. -/
theorem cross_shadow_sharp (hm : 1 ≤ m) (hn : 2*m+1 ≤ V.card) :
    ∃ A B, Pair V m A B ∧
      A.card + B.card = V.card.choose m - (V.card-(m+1)).choose m + 1 := by
  obtain ⟨t,ht,he⟩ := exists_subset_card_eq (show m+1 ≤ V.card by omega)
  refine ⟨cap V m t, {t}, ⟨?_, ?_, ?_,singleton_nonempty _, ?_⟩,?_⟩
  · intro s hs
    exact ⟨(mem_cap.mp hs).1,(mem_cap.mp hs).2.1⟩
  · intro s hs
    rw [mem_singleton.mp hs]
    exact ⟨ht,he⟩
  · intro s hs u hu
    rw [mem_singleton.mp hu]
    exact (mem_cap.mp hs).2.2
  · intro s hs
    obtain ⟨u,hu,i,hi,rfl⟩ := mem_shadow_iff.mp hs
    obtain rfl := mem_singleton.mp hu
    have hh := card_erase_add_one hi
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (u.erase i).card by omega)
    exact mem_cap.mpr ⟨(erase_subset ..).trans ht, by omega,
      fun hd => disjoint_left.mp hd hj (mem_erase.mp hj).2⟩
  have h := card_cap ht m
  rw [he] at h
  rw [card_singleton]
  omega

/-- The equality construction for Theorem 1 of arXiv:2411.02513. -/
theorem model_properties (hi : i ∈ V) (ht : i ∉ t) (hs : t ⊆ V)
    (he : t.card = k) (hk : 2 ≤ k) (hn : 2*k ≤ V.card) :
    Uniform V k (model V k i t) ∧ PairwiseMeeting (model V k i t) ∧
      EmptyIntersection V (model V k i t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s h
    rcases (mem_model hi ht).mp h with rfl|⟨ha,hb,_⟩
    · exact ⟨hs,he⟩
    exact ⟨ha,hb⟩
  · intro s hs u hu e hd
    rcases (mem_model hi ht).mp hs with rfl|⟨_,_,ha,hb⟩ <;>
      rcases (mem_model hi ht).mp hu with rfl|⟨_,_,hc,hf⟩
    · exact e rfl
    · exact hf hd.symm
    · exact hb hd
    exact disjoint_left.mp hd ha hc
  intro x hx
  by_cases hxt : x ∈ t
  · obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (t.erase x).card from
      by rw [card_erase_of_mem hxt]; omega)
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    have hx' : ({i,j} : Finset ℕ) ⊆ V.erase x := by
      apply insert_subset (mem_erase.mpr ⟨(ne_of_mem_of_not_mem hxt ht).symm,hi⟩)
      exact singleton_subset_iff.mpr (mem_erase.mpr ⟨hne,hs hj⟩)
    obtain ⟨u,hu,hu',eu⟩ := exists_subsuperset_card_eq (n := k) hx' ((card_insert_le ..).trans
      (by rw [card_singleton]; exact hk)) (by rw [card_erase_of_mem hx]; omega)
    exact ⟨u,(mem_model hi ht).mpr (.inr ⟨hu'.trans (erase_subset ..),eu,hu (by simp),
      fun hd => disjoint_left.mp hd (hu (by simp)) hj⟩),fun h => notMem_erase _ _ (hu' h)⟩
  exact ⟨t,mem_insert_self ..,hxt⟩

/-- Attainment in Theorem 1 of arXiv:2411.02513 for all `2 ≤ k ≤ n/2`. -/
theorem hilton_milner_sharp (hk : 2 ≤ k) (hn : 2*k ≤ V.card) :
    ∃ F, Uniform V k F ∧ PairwiseMeeting F ∧ EmptyIntersection V F ∧
      F.card = hm V.card k := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < V.card by omega)
  obtain ⟨t,ht,he⟩ := exists_subset_card_eq (show k ≤ (V.erase i).card from
    by rw [card_erase_of_mem hi]; omega)
  have hne : i ∉ t := fun h => notMem_erase _ _ (ht h)
  have hs := ht.trans (erase_subset ..)
  obtain ⟨h₁,h₂,h₃⟩ := model_properties hi hne hs he hk hn
  exact ⟨_,h₁,h₂,h₃,card_model hi hne hs he⟩

end TopComb.HiltonMilner
