module

public import TopComb.FlagDiameter.Basic

/-!
# Charging vertices in consecutive blocks of a facet path

If a walk starts at distance `i`, keep a set `L` of its vertices at distance at most `i`.
Together with the full set `U` they yield the second bound in `Layer`. On prepending the
previous block `A`, at most one vertex in `A` already belongs to `L`. This gives both
bounds at the next step, with the old `U` as the new `L`.
-/

@[expose] public section

open Finset TopComb.BannerComplexes TopComb.FacetPaths

namespace TopComb.FlagDiameter

variable {ι : Type*} [DecidableEq ι] {S : Set (Finset ι)} {m k : ℕ}
  {X Z U : Finset ι} {Y : Set ι} {finish : Prop}
  {l i r : ℕ} {A B F : Finset ι}

/-- Extra information for the induction on the distance to the target. -/
structure Layer (S : Set (Finset ι)) (m k : ℕ) (Y : Set ι) (i : ℕ)
    (X U : Finset ι) (l : ℕ) : Prop where
  near : ∀ u ∈ U, Near S Y (i + 1) u
  edge : k = 0 → ∀ u ∈ U, ¬ Near S Y i u → u ∈ X
  bound : ∃ L ⊆ U, (∀ u ∈ L, Near S Y i u) ∧
    l ≤ 2 ^ (k - 1) * (U.card + L.card - m - 1)

theorem overlap (A B L : Finset ι) (hL : L ⊆ B) (hv : (A ∩ L).card ≤ 1) :
    (A ∩ B).card + L.card ≤ B.card + 1 := by
  have h : (A ∩ B) ∪ L ⊆ B := union_subset inter_subset_right hL
  have hi : (A ∩ B) ∩ L ⊆ A ∩ L :=
    inter_subset_inter inter_subset_left (Subset.refl _)
  have := card_union_add_card_inter (A ∩ B) L
  have := card_le_card hi
  have := card_le_card h
  omega

theorem combine (hp : Route S m (k - 1) X Z A l) (hq : Route S m k Z F B r)
    (hB : Layer S m k Y i Z B r) (hm : 2 ≤ m) {w : ι} (hw : w ∈ Z)
    (hone : ∀ u ∈ A, Near S Y i u → u = w)
    (hnear : ∀ u ∈ A, Near S Y (i + 1 + 1) u)
    (hedge : k = 0 → ∀ u ∈ A, ¬ Near S Y (i + 1) u → u ∈ X) :
    Route S m k X F (A ∪ B) (l + r) ∧ Layer S m k Y (i + 1) X (A ∪ B) (l + r) := by
  have hAcard := card_le_card hp.right
  rw [hp.card] at hAcard
  have hBcard := card_le_card hq.right
  rw [hq.card] at hBcard
  have hUcard : B.card ≤ (A ∪ B).card := card_le_card subset_union_right
  have hAB := card_union_add_card_inter A B
  obtain ⟨L, hL, hi, hr⟩ := hB.bound
  have hov := overlap A B L hL (card_le_one.mpr fun a ha b hb =>
    (hone a (mem_inter.mp ha).1 (hi a (mem_inter.mp ha).2)).trans
      (hone b (mem_inter.mp hb).1 (hi b (mem_inter.mp hb).2)).symm)
  have hcost : l + r ≤ 2 ^ (k - 1) * ((A ∪ B).card + B.card - m - m) := by
    refine (Nat.add_le_add hp.cost hr).trans ?_
    rw [← Nat.mul_add]
    apply Nat.mul_le_mul_left
    have hI : (A ∩ B).card ≤ A.card := card_le_card inter_subset_left
    have hJ : (A ∩ B).card ≤ B.card := card_le_card inter_subset_right
    omega
  refine ⟨⟨?_, hq.facet, hq.card, hp.left.trans subset_union_left,
    hq.right.trans subset_union_right,
    ?_, ?_, by omega⟩, ?_, ?_, ⟨B, subset_union_right, hB.near, hcost.trans ?_⟩⟩
  · obtain ⟨p, rfl⟩ := hp.walk
    obtain ⟨q, rfl⟩ := hq.walk
    exact ⟨p.append q, SimpleGraph.Walk.length_append _ _⟩
  · intro u hu
    exact (mem_union.mp hu).elim (hp.verts u) (hq.verts u)
  · cases k with
    | zero =>
      have hsub : A ∩ B ⊆ Z := by
        intro u hu
        obtain ⟨ha, hb⟩ := mem_inter.mp hu
        by_cases h : Near S Y i u
        · rwa [hone u ha h]
        · exact hB.edge rfl u hb h
      have hcard := (card_le_card hsub).trans_eq hp.card
      have hl := hp.cost
      have hr' := hq.cost
      simp only [Nat.zero_sub, pow_zero, one_mul] at hl hr' ⊢
      omega
    | succ k =>
      rw [pow_succ, Nat.mul_assoc]
      refine hcost.trans ?_
      rw [Nat.add_sub_cancel]
      apply Nat.mul_le_mul_left
      omega
  · intro u hu
    exact (mem_union.mp hu).elim (hnear u) fun hb => (hB.near u hb).succ
  · intro hk u hu hn
    exact hedge hk u ((mem_union.mp hu).resolve_right fun h => hn (hB.near u h)) hn
  · apply Nat.mul_le_mul_left
    omega

end TopComb.FlagDiameter
