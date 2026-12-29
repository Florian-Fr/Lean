module

public import TopComb.HypergraphMatching.Deletion
public import TopComb.HypergraphMatching.Representatives
public import Mathlib.Tactic.Choose

/-! # The rainbow bound for unequal edge sizes

Lemma 3.1 of arXiv:1107.5544. Away from equality in the sum of edge
sizes, shifting allows induction on the size of the ground set.
-/

@[expose] public section
namespace TopComb.HypergraphMatching

open Finset

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
  {V : Finset α} {I : Finset ι} {F : ι → Finset (Finset α)} {k : ι → ℕ}

private theorem restore_smaller (x : α) {l : ι → ℕ} {f : ι → Finset α}
    (hs : ∑ i ∈ I, k i ≤ #V) (hl : ∀ i ∈ I, l i ≤ k i ∧ k i ≤ l i + 1)
    (hf : ∀ i ∈ I, f i ⊆ V ∧ #(f i) = l i)
    (hd : (I : Set ι).PairwiseDisjoint f)
    (ha : ∀ i ∈ I, l i = k i → f i ∈ F i)
    (hb : ∀ i ∈ I, l i < k i → ∀ y ∈ V, y ∉ f i → insert y (f i) ∈ F i) :
    Rainbow I F := by
  let J := I.filter fun i => l i < k i
  obtain ⟨hsub,hc⟩ := union_size hf hd
  have he : ∑ i ∈ I, k i = (∑ i ∈ I, l i) + #J := by
    have hj : #J = ∑ i ∈ I, if l i < k i then 1 else 0 := by simp [J]
    rw [hj,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have := hl i hi
    split <;> omega
  have hn : #J ≤ #(V \ I.biUnion f) := by
    rw [card_sdiff_of_subset hsub,hc]
    omega
  obtain ⟨v,hv,hinj⟩ := representatives x (fun _ => V \ I.biUnion f) (I := J) (fun _ _ => hn)
  apply restore hd (fun i hi => (mem_sdiff.mp (hv i hi)).2) hinj
  · intro i hi hj
    obtain ⟨hm,hn⟩ := mem_sdiff.mp (hv i hj)
    exact hb i hi (mem_filter.mp hj).2 _ hm (fun h => hn (mem_biUnion.mpr ⟨i,hi,h⟩))
  intro i hi hj
  exact ha i hi (le_antisymm (hl i hi).1 (le_of_not_gt fun h => hj (mem_filter.mpr ⟨hi,h⟩)))

theorem rainbow_star (hs : ∑ i ∈ I, k i ≤ #V)
    (hu : ∀ i ∈ I, Uniform V (k i) (F i))
    (h : ∀ i ∈ I, (#I-1) * star #V (k i) < #(F i)) :
    Rainbow I F := by
  induction V using Finset.strongInductionOn generalizing F k with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with rfl|hV
    · refine ⟨fun _ => ∅,?_,fun _ _ _ _ _ => disjoint_empty_left _⟩
      intro i hi
      obtain ⟨e,he⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt (h i hi))
      rwa [subset_empty.mp (hu i hi e he).1] at he
    rcases hs.eq_or_lt with he|ht
    · exact average (card_pos.mpr hV) he hu h
    obtain ⟨x,hx⟩ := hV
    obtain ⟨G,hG,hback⟩ := simultaneous x hu
    apply hback
    have red (i : ι) (hi : i ∈ I) :=
      reduce_color hx ((single_le_sum (f := k) (fun _ _ => Nat.zero_le _) hi).trans_lt ht)
        (hG i hi).1 (hG i hi).2.2 ((h i hi).trans_eq (hG i hi).2.1.symm)
    choose! l H hm using red
    have hsum : ∑ i ∈ I, l i ≤ #(V.erase x) := by
      rw [card_erase_of_mem hx]
      exact (sum_le_sum (fun i hi => (hm i hi).2.2.1)).trans (by omega)
    obtain ⟨f,hf,hd⟩ := ih _ (erase_ssubset hx) hsum
      (fun i hi => (hm i hi).1) (fun i hi => (hm i hi).2.1)
    refine restore_smaller x hs (fun i hi => ⟨(hm i hi).2.2.1,(hm i hi).2.2.2.1⟩)
      (fun i hi => ?_) hd (fun i hi he => (hm i hi).2.2.2.2.1 he (hf i hi))
      (fun i hi hl => (hm i hi).2.2.2.2.2 hl _ (hf i hi))
    exact ⟨((hm i hi).1 _ (hf i hi)).1.trans (erase_subset _ _),((hm i hi).1 _ (hf i hi)).2⟩

/-- Lemma 3.1 of arXiv:1107.5544. Each color may have its own edge size. -/
theorem rainbow_of_binomial (hs : ∑ i ∈ I, k i ≤ #V)
    (hu : ∀ i ∈ I, Uniform V (k i) (F i))
    (h : ∀ i ∈ I, (#I-1) * (#V-1).choose (k i-1) < #(F i)) :
    Rainbow I F := by
  apply rainbow_star hs hu
  intro i hi
  by_cases hz : k i = 0
  · simpa [star,hz] using (Nat.zero_le _ |>.trans_lt (h i hi))
  simpa [star,hz] using h i hi

end TopComb.HypergraphMatching
