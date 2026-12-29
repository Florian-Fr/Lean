module

public import TopComb.HiltonMilner.Reduction
public import TopComb.HiltonMilner.Cross

/-!
# Hilton and Milner's inequality

Split the family by a point towards which it is stable. The shadow of the
avoiding layer is contained in the link, giving precisely the hypotheses of
Theorem 2 of arXiv:2411.02513. In the case of one or two exceptional sets
the required estimate follows by counting the sets meeting the exceptions.
-/

@[expose] public section
namespace TopComb.HiltonMilner
open Finset

variable {V s t : Finset ℕ} {A B F : Family} {i j k m n q : ℕ}

/-- The Hilton–Milner bound for `k`-sets on `n` points. -/
def hm (n k : ℕ) : ℕ := (n-1).choose (k-1) - (n-1-k).choose (k-1) + 1

/-- The members meet in pairs. -/
def PairwiseMeeting (F : Family) : Prop := ∀ s ∈ F, ∀ t ∈ F, s ≠ t → ¬Disjoint s t

/-- There is no common point. -/
def EmptyIntersection (V : Finset ℕ) (F : Family) := ∀ i ∈ V, ∃ s ∈ F, i ∉ s

theorem EmptyIntersection.avoid (h : EmptyIntersection V F) : Avoid V 1 F := by
  intro i hi
  obtain ⟨s,hs⟩ := h _ hi
  exact card_pos.mpr ⟨s, mem_del.mpr hs⟩

theorem PairwiseMeeting.cross (h : PairwiseMeeting F) (hf : Uniform V (m+1) F) : Cross F F := by
  intro s hs t ht
  by_cases he : s = t
  · subst t
    have hpos : 0 < s.card := by rw [hf.size hs]; omega
    obtain ⟨i,hi⟩ := card_pos.mp hpos
    exact fun h => disjoint_left.mp h hi hi
  exact h _ hs _ ht he

theorem pair_of_stable (hf : Uniform V (m+1) F) (hc : Cross F F)
    (he : (del i F).Nonempty) (hs : ∀ j ∈ V, Stable i j F) :
    Pair (V.erase i) m (link i F) (del i F) := by
  refine ⟨hf.link _,hf.del _,hc.link_del _,he,?_⟩
  intro s h
  obtain ⟨t,ht,j,hj,rfl⟩ := mem_shadow_iff.mp h
  obtain ⟨ht,hi⟩ := mem_del.mp ht
  exact mem_link.mpr ⟨fun h => hi (mem_erase.mp h).2,hs j (hf.sub ht hj) _ ht hi hj⟩

private theorem weak (hf : Uniform V (m+1) F) (hc : Cross F F)
    (hn : 2*(m+1) ≤ V.card) (he : Avoid V 1 F) : F.card ≤ hm V.card (m+1) := by
  obtain ⟨G,i,hi,hg,hd,hcard,hpos,h⟩ :=
    reduce_family hf hc (card_pos.mp (by omega)) (by decide) (by omega) he
  have hu := card_link_add_del i G
  have hsize := card_erase_of_mem hi
  unfold hm
  rw [Nat.add_sub_cancel]
  rcases h with h|h
  · have hh := bound_one (hg.link i) (hg.del i) (hd.link_del i) (card_pos.mp hpos)
    rw [hsize] at hh
    omega
  have hh := cross_shadow (pair_of_stable hg hd (card_pos.mp hpos) h) (by omega)
  rw [hsize] at hh
  omega

/-- Strict inequality if every point misses at least two members, as in the proof of
Theorem 5 of arXiv:2411.02513. -/
theorem strict (hf : Uniform V (m+1) F) (hc : Cross F F)
    (hn : 2*(m+1) < V.card) (he : Avoid V 2 F) (hk : 3 ≤ m) :
    F.card < hm V.card (m+1) := by
  obtain ⟨G,i,hi,hg,hd,hcard,hpos,h⟩ :=
    reduce_family hf hc (card_pos.mp (by omega)) (by decide) (by omega) he
  have hu := card_link_add_del i G
  have hsize := card_erase_of_mem hi
  unfold hm
  rw [Nat.add_sub_cancel]
  rcases h with h|h
  · cases m with
    | zero => omega
    | succ m =>
      have hh := bound_two (hg.link i) (hg.del i) (hd.link_del i) hpos
      rw [hsize] at hh
      have hh' := two_le_choose (show 0 < m by omega)
        (show m < V.card - 1 - (m+1+1) - 1 by omega)
      omega
  have hh := cross_shadow_strict (pair_of_stable hg hd (card_pos.mp (by omega)) h)
    (by omega) hk hpos
  rw [hsize] at hh
  omega

/-- Theorem 1 of arXiv:2411.02513 (Hilton and Milner). The size bound includes the
cases of singletons, pairs, and the middle layer `2*k = V.card`. -/
theorem hilton_milner (hf : Uniform V k F) (hc : PairwiseMeeting F)
    (hn : 2*k ≤ V.card) (he : EmptyIntersection V F) :
    F.card ≤ (V.card-1).choose (k-1) - (V.card-1-k).choose (k-1) + 1 := by
  cases k with
  | zero =>
    have hl : F.card ≤ 1 := card_le_one.mpr fun s hs t ht =>
      (card_eq_zero.mp (hf.size hs)).trans (card_eq_zero.mp (hf.size ht)).symm
    omega
  | succ m => exact weak hf (hc.cross hf) hn he.avoid

end TopComb.HiltonMilner
