module

public import TopComb.HypergraphMatching.Degrees
public import TopComb.HypergraphMatching.Rainbow

/-! # Rainbow matchings from large degrees

The colored version of Corollary 3.2 in the proof of Theorem 3.3 of
arXiv:1107.5544. Each selected vertex has high degree in its own color.
The links are restricted to the complement of all selected vertices.
-/

@[expose] public section
namespace TopComb.HypergraphMatching

open Finset

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι] {V : Finset α} {I : Finset ι}
  {F : ι → Finset (Finset α)} {v : ι → α} {k : ℕ}

private theorem restricted {S : Finset α} {G : Finset (Finset α)} {x : α}
    (hu : Uniform V k G) :
    Uniform (V \ S) (k-1) (avoid (S.erase x) (link x G)) := by
  intro e he
  obtain ⟨hl,hd⟩ := mem_filter.mp he
  obtain ⟨hs,hc⟩ := hu.link _ _ hl
  refine ⟨fun y hy => ?_,hc⟩
  obtain ⟨hne,hm⟩ := mem_erase.mp (hs hy)
  exact mem_sdiff.mpr ⟨hm,fun h => disjoint_left.mp hd hy (mem_erase.mpr ⟨hne,h⟩)⟩

/-- Corollary 3.2 of arXiv:1107.5544 with a separate family for each vertex,
as used in Theorem 3.3. A constant family gives the uncolored result. -/
theorem rainbow_of_degrees (hk : 1 ≤ k) (hn : k * #I ≤ #V)
    (hu : ∀ i ∈ I, Uniform V k (F i))
    (hv : ∀ i ∈ I, v i ∈ V) (hi : Set.InjOn v I)
    (h : ∀ i ∈ I, 2 * (#I-1) * (#V-2).choose (k-2) < #(link (v i) (F i))) :
    Rainbow I F := by
  let S := I.image v
  let G (i : ι) := avoid (S.erase (v i)) (link (v i) (F i))
  have hs : S ⊆ V := image_subset_iff.mpr hv
  have hc : #S = #I := card_image_iff.mpr hi
  have hj (i) (hi : i ∈ I) : v i ∈ S := mem_image_of_mem _ hi
  have hU (i) (hi : i ∈ I) : Uniform (V \ S) (k-1) (G i) := restricted (hu i hi)
  have hsum : ∑ _ ∈ I, (k-1) ≤ #(V \ S) := by
    rw [sum_const,Nat.nsmul_eq_mul,card_sdiff_of_subset hs,hc,mul_comm,Nat.sub_mul,one_mul]
    omega
  have hb (i) (hi : i ∈ I) :
      (#I-1) * (#(V \ S)-1).choose (k-1-1) < #(G i) := by
    have hm := avoid_le ((hu i hi).link (v i)) (S.erase (v i))
    rw [card_erase_of_mem (hj i hi),hc,card_erase_of_mem (hv i hi)] at hm
    have hc' : #(V \ S) ≤ #V - 1 := by
      rw [card_sdiff_of_subset hs,hc]
      have := card_pos.mpr ⟨i,hi⟩
      omega
    have h₁ := Nat.mul_le_mul_left (#I-1)
      (Nat.choose_le_choose (k-1-1) (Nat.sub_le_sub_right hc' 1))
    refine h₁.trans_lt ?_
    change _ < #(avoid _ _)
    have h₂ := h i hi
    rw [show #V-2 = #V-1-1 by omega,show k-2 = k-1-1 by omega,
      mul_assoc,two_mul] at h₂
    omega
  obtain ⟨f,hf,hd⟩ := rainbow_of_binomial hsum hU hb
  refine restore hd (v := v) ?_ hi ?_ (fun _ hi hn => (hn hi).elim)
  · intro i hi hm
    obtain ⟨j,hj',he⟩ := mem_biUnion.mp hm
    exact (mem_sdiff.mp ((hU _ hj' _ (hf _ hj')).1 he)).2 (hj _ hi)
  exact fun i hi _ => (mem_link.mp (mem_filter.mp (hf i hi)).1).2

end TopComb.HypergraphMatching
