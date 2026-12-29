module

public import TopComb.HypergraphMatching.LargeDegrees
public import TopComb.HypergraphMatching.Estimate

/-! # Covers from partial matchings

In Theorem 3.3 of arXiv:1107.5544 the other colors have a matching
avoiding any prescribed point. If that matching cannot be extended,
its vertices cover the remaining color. Applying this to a point of
large degree gives a uniform upper bound on the degrees.
-/

@[expose] public section
namespace TopComb.HypergraphMatching

open Finset

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι] {V T : Finset α}
  {I : Finset ι} {F : ι → Finset (Finset α)} {G : Finset (Finset α)} {k : ℕ}

theorem cover {i : ι} {v : α} (hi : i ∈ I)
    (hu : ∀ j ∈ I, Uniform V k (F j))
    (h : Rainbow (I.erase i) (fun j => del v (F j))) (hn : ¬Rainbow I F) :
    ∃ T ⊆ V, #T = (#I-1)*k ∧ v ∉ T ∧ ∀ e ∈ F i, ¬ Disjoint e T := by
  obtain ⟨f,hf,hd⟩ := h
  have hm j (hj : j ∈ I.erase i) : f j ∈ F j := (mem_del.mp (hf j hj)).1
  obtain ⟨hs,hc⟩ := union_size (V := V) (k := fun _ => k)
    (fun j hj => hu j (mem_erase.mp hj).2 _ (hm j hj)) hd
  refine ⟨_,hs,?_,?_,fun _ he hd' => hn (extend hi he hm hd hd')⟩
  · rwa [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem hi] at hc
  intro hv
  obtain ⟨j,hj,he⟩ := mem_biUnion.mp hv
  exact (mem_del.mp (hf j hj)).2 he

private theorem degree_bound {v : α} (hv : v ∈ V) (hu : Uniform V k G)
    (hn : v ∉ T) (ht : ∀ e ∈ G, ¬ Disjoint e T) :
    #(link v G) ≤ #T * (#V-2).choose (k-2) := by
  have he : avoid T (link v G) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e h
    obtain ⟨hm,hd⟩ := mem_filter.mp h
    exact ht _ (mem_link.mp hm).2 (disjoint_insert_left.mpr ⟨hn,hd⟩)
  have h := avoid_le (hu.link v) T
  rw [he,card_empty,zero_add,card_erase_of_mem hv,Nat.sub_sub,Nat.sub_sub] at h
  exact h

theorem many_large (hk : 2 ≤ k) (ht : 1 ≤ #I)
    (hn : 3 * k^2 * #I < #V)
    (hu : ∀ i ∈ I, Uniform V k (F i))
    (hb : ∀ i ∈ I, (#V).choose k - (#V-(#I-1)).choose k < #(F i))
    (he : ∀ i ∈ I, ∀ v ∈ V, Rainbow (I.erase i) (fun j => del v (F j)))
    (h : ¬Rainbow I F) (i : ι) (hi : i ∈ I) :
    #I ≤ #(large V (F i) (2 * (#I-1) * (#V-2).choose (k-2))) := by
  have hm (v : α) (hv : v ∈ V) :
      #(link v (F i)) ≤ k * (#I-1) * (#V-2).choose (k-2) := by
    obtain ⟨T,_,hc,hv',ht⟩ := cover hi hu (he i hi v hv) h
    rw [mul_comm k,← hc]
    exact degree_bound hv (hu i hi) hv' ht
  obtain ⟨v,hv⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt hn)
  obtain ⟨T,hs,hc,_,hc'⟩ := cover hi hu (he i hi v hv) h
  by_contra! hl
  have hsum := few_large hs (Nat.le_sub_one_of_lt hl) hm
  rw [hc] at hsum
  have h₁ := degree_estimate (r := #I-1) hk (by rwa [Nat.sub_add_cancel ht])
    (n := #V)
  obtain ⟨e,he⟩ := avoid_nonempty ((hsum.trans h₁).trans_lt (hb i hi))
  exact hc' e (mem_filter.mp he).1 (mem_filter.mp he).2

end TopComb.HypergraphMatching
