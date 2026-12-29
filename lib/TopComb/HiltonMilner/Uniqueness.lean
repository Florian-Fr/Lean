module

public import TopComb.HiltonMilner.Bound

/-!
# The extremal Hilton–Milner family

The strengthened cross-intersection estimate forces a unique exception at
some point. Counting its intersecting star then forces the entire family.
-/

@[expose] public section
namespace TopComb.HiltonMilner
open Finset

variable {V s t : Finset ℕ} {A B F : Family} {i j k m n q : ℕ}

/-- One exceptional `k`-set and all `k`-sets through `i` meeting it. -/
def model (V : Finset ℕ) (k i : ℕ) (t : Finset ℕ) : Family :=
  insert t ((cap (V.erase i) (k-1) t).image (insert i))

theorem mem_model (hi : i ∈ V) (ht : i ∉ t) :
    s ∈ model V k i t ↔ s = t ∨ (s ⊆ V ∧ s.card = k ∧ i ∈ s ∧ ¬Disjoint s t) := by
  rw [model,mem_insert]
  refine or_congr_right ?_
  constructor
  · intro h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    obtain ⟨hu,he,hd⟩ := mem_cap.mp hu
    have hn : i ∉ u := fun h => notMem_erase _ _ (hu h)
    have hk : 0 < k := by
      by_contra! he'
      have hz := card_eq_zero.mp (show u.card = 0 by omega)
      exact hd (by simp [hz])
    refine ⟨insert_subset hi (hu.trans (erase_subset ..)), ?_, mem_insert_self ..,
      fun e => hd (disjoint_insert_left.mp e).2⟩
    rw [card_insert_of_notMem hn,he,Nat.sub_add_cancel hk]
  rintro ⟨hs,he,hi',hd⟩
  refine mem_image.mpr ⟨s.erase i,mem_cap.mpr ⟨erase_subset_erase _ hs,
    by rw [card_erase_of_mem hi',he], ?_⟩,insert_erase hi'⟩
  exact fun h => hd (by rw [← insert_erase hi']; exact disjoint_insert_left.mpr ⟨ht,h⟩)

theorem card_model (hi : i ∈ V) (ht : i ∉ t) (hs : t ⊆ V) (he : t.card = k) :
    (model V k i t).card = hm V.card k := by
  have hsub : t ⊆ V.erase i :=
    fun _ ha => mem_erase.mpr ⟨ne_of_mem_of_not_mem ha ht,hs ha⟩
  let C := cap (V.erase i) (k-1) t
  have hn : t ∉ C.image (insert i) := by
    intro h
    obtain ⟨s,_,rfl⟩ := mem_image.mp h
    exact ht (mem_insert_self ..)
  have hni (s) (h : s ∈ C) : i ∉ s := fun hem => notMem_erase _ _ ((mem_cap.mp h).1 hem)
  have hin : Set.InjOn (insert i : Finset ℕ → Finset ℕ) C := by
    intro a ha b hb h
    simpa only [erase_insert (hni a ha),erase_insert (hni b hb)] using congrArg (·.erase i) h
  rw [model,card_insert_of_notMem hn,card_image_of_injOn hin,hm]
  have hc := card_cap hsub (k-1)
  change C.card + ((V.erase i).card - t.card).choose (k-1) = _ at hc
  rw [card_erase_of_mem hi,he] at hc
  omega

/-- Theorem 5 of arXiv:2411.02513. When `4 ≤ k < n/2`, every extremal family has
the Hilton–Milner form. -/
theorem unique_hilton_milner (hf : Uniform V k F) (hc : PairwiseMeeting F)
    (hn : 2*k < V.card) (hk : 4 ≤ k) (he : EmptyIntersection V F)
    (hcard : F.card = hm V.card k) :
    ∃ i ∈ V, ∃ t ⊆ V, t.card = k ∧ i ∉ t ∧ F = model V k i t := by
  cases k with
  | zero => omega
  | succ m =>
    have h : ¬Avoid V 2 F := fun h => (strict hf (hc.cross hf) hn h (by omega)).ne hcard
    unfold Avoid at h
    push Not at h
    obtain ⟨i,hi,hl⟩ := h
    have := he.avoid _ hi
    obtain ⟨t, ht⟩ := card_eq_one.mp (show (del i F).card = 1 by omega)
    obtain ⟨ht', hne⟩ := mem_del.mp (show t ∈ del i F by rw [ht]; exact mem_singleton_self _)
    obtain ⟨hs,hu⟩ := hf t ht'
    refine ⟨i, hi, t, hs, hu, hne, eq_of_subset_of_card_le ?_
      ((card_model hi hne hs hu).trans_le hcard.symm.le)⟩
    intro s hsf
    rw [mem_model hi hne]
    by_cases hh : i ∈ s
    · exact .inr ⟨hf.sub hsf,hf.size hsf,hh,hc.cross hf _ hsf _ ht'⟩
    exact .inl (mem_singleton.mp (ht ▸ mem_del.mpr ⟨hsf,hh⟩))

end TopComb.HiltonMilner
