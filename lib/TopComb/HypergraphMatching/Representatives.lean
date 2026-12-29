module

public import TopComb.HypergraphMatching.Basic

/-! # Restoring distinguished vertices

Choose distinct representatives greedily, then adjoin them to their
assigned edges. This serves both Lemma 2.2 and the large-degree case in
Theorem 3.3 of arXiv:1107.5544.
-/

@[expose] public section
namespace TopComb.HypergraphMatching

open Finset

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
  {V : Finset α} {I J : Finset ι} {F : ι → Finset (Finset α)}

theorem representatives (x : α) (A : ι → Finset α)
    (ha : ∀ i ∈ I, #I ≤ #(A i)) :
    ∃ v : ι → α, (∀ i ∈ I, v i ∈ A i) ∧ Set.InjOn v I := by
  induction I using Finset.induction_on with
  | empty => exact ⟨fun _ => x,by simp,by simp⟩
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi] at ha
    obtain ⟨v,hv,hinj⟩ := ih (fun j hj => (Nat.le_succ _).trans (ha j (mem_insert_of_mem hj)))
    obtain ⟨y,hy,hne⟩ := exists_mem_notMem_of_card_lt_card
      (show #(I.image v) < #(A i) from (card_image_le.trans_lt
        (ha i (mem_insert_self _ _))))
    have hy' (j) (hj : j ∈ I) : v j ≠ y := fun he => hne (mem_image.mpr ⟨j,hj,he⟩)
    refine ⟨fun j => if j = i then y else v j,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · simpa using hy
      simpa [ne_of_mem_of_not_mem hj hi] using hv j hj
    intro a ha b hb he
    rcases mem_insert.mp ha with rfl|ha₁ <;> rcases mem_insert.mp hb with rfl|hb₁
    · rfl
    · exact (hy' _ hb₁ (by simpa [ne_of_mem_of_not_mem hb₁ hi] using he.symm)).elim
    · exact (hy' _ ha₁ (by simpa [ne_of_mem_of_not_mem ha₁ hi] using he)).elim
    exact hinj ha₁ hb₁ (by
      simpa [ne_of_mem_of_not_mem ha₁ hi,ne_of_mem_of_not_mem hb₁ hi] using he)

theorem restore {f : ι → Finset α} {v : ι → α} (hd : (I : Set ι).PairwiseDisjoint f)
    (hv : ∀ i ∈ J, v i ∉ I.biUnion f) (hinj : Set.InjOn v J)
    (ha : ∀ i ∈ I, i ∈ J → insert (v i) (f i) ∈ F i)
    (hb : ∀ i ∈ I, i ∉ J → f i ∈ F i) : Rainbow I F := by
  let g (i : ι) := if i ∈ J then insert (v i) (f i) else f i
  have hm (i : ι) (y : α) (h : y ∈ g i) : y ∈ f i ∨ (i ∈ J ∧ y = v i) := by
    unfold g at h
    split at h
    · rw [mem_insert] at h
      grind
    exact .inl h
  refine ⟨g,?_,?_⟩
  · intro i hi
    unfold g
    split
    · exact ha _ hi (by assumption)
    exact hb _ hi (by assumption)
  intro i hi j hj hne
  apply disjoint_left.mpr
  intro y hy hy'
  rcases hm _ _ hy with hi'|⟨hi',rfl⟩
  · rcases hm _ _ hy' with hj'|⟨hj',rfl⟩
    · exact disjoint_left.mp (hd hi hj hne) hi' hj'
    exact hv j hj' (mem_biUnion.mpr ⟨i,hi,hi'⟩)
  rcases hm _ _ hy' with hj'|⟨hj',he⟩
  · exact hv i hi' (mem_biUnion.mpr ⟨j,hj,hj'⟩)
  exact hne (hinj hi' hj' he)

end TopComb.HypergraphMatching
