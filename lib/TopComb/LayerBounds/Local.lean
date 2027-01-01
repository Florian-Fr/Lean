module

public import TopComb.LayerBounds.Ridges

/-! # Local diameter and the three estimates in Equation (2) -/

@[expose] public section

open Finset TopComb.FacetPaths TopComb.BannerComplexes TopComb.FlagDiameter

namespace TopComb.LayerBounds

variable {ι : Type*} [DecidableEq ι] {S : Set (Finset ι)}
  {A B W T U : Finset ι} {d q p k : ℕ} {f : Finset ι → ℕ}

/-- Distances in the dual graphs of all `k`-dimensional links.
Each facet label retains the common face. -/
def distances (S : Set (Finset ι)) (d k : ℕ) : Set ℕ :=
  {n | ∃ T A B, T.card + k + 1 = d ∧ A ∈ star S T ∧ B ∈ star S T ∧
    (facetPathGraph (star S T) d).dist A B = n}

/-- The local diameter with the convention at rank one of Main Theorem A. -/
noncomputable def delta (S : Set (Finset ι)) (d k : ℕ) :=
  if k = 0 then 1 else sSup (distances S d k)

theorem distances_le (h : Pure S d W) (hn : QNormal S d 0) :
    2 ^ (k - 1) * (W.card - d) ∈ upperBounds (distances S d k) := by
  rintro _ ⟨T, A, B, ht, ha, hb, rfl⟩
  have hs := local_universal (h.star T) (hn.star (T := T) (Nat.zero_le _))
    (T := T) (Nat.zero_le _) (by omega) (distance_lipschitz _ _ A)
    ⟨ha, ha.2⟩ ⟨hb, hb.2⟩
  rwa [SimpleGraph.dist_self, zero_add, show d - T.card - 2 = k - 1 by omega] at hs

theorem local_step (h : Pure S d W) (hn : QNormal S d 0) (hf : Lipschitz S d f)
    (ha : A ∈ S) (hb : B ∈ S) (ht : T.card + k + 1 = d)
    (hta : T ⊆ A) (htb : T ⊆ B) :
    f B ≤ f A + delta S d k := by
  unfold delta
  split
  next he =>
    have := card_le_card (subset_inter hta htb)
    exact ridge_step h hf ha hb (by omega)
  next =>
    have hc := (hn.star (T := T) (Nat.zero_le _)) ∅ (Nat.zero_le _)
    have hr := hc.reachable (A := A) (B := B) ⟨ha, hta⟩ ⟨hb, htb⟩
      (empty_subset _) (empty_subset _)
    exact ((hf.star T).le_dist hr).trans (Nat.add_le_add_left
      (le_csSup ⟨_, distances_le h hn⟩ ⟨T, A, B, ht, ⟨ha, hta⟩, ⟨hb, htb⟩, rfl⟩) _)

/-- Equation (2), with the extra subtraction of one in the binomial estimate. -/
theorem delta_le (h : Pure S d W) (hn : QNormal S d 0) (hk : 1 ≤ k) :
    delta S d k ≤ min (((W.card - d + k + 1).choose k - (k + 1)) / k)
      (min (2 ^ (k - 1) * (W.card - d))
        ((W.card - d + 1) * factor (W.card - d + 1) k - 1)) := by
  rw [delta, ite_eq_right (by omega : k ≠ 0)]
  refine le_min (csSup_le' ?_) (le_min (csSup_le' (distances_le h hn)) (csSup_le' ?_))
  · rintro _ ⟨T, A, B, ht, ha, hb, rfl⟩
    have hc := hn.star (T := T) (Nat.zero_le _)
    have hs := ridge_count (h.star T) (distance_lipschitz _ _ A) (hc T (Nat.zero_le _))
      ht ha ha.2 hb hb.2 (by simp)
    have hn' := card_le_card (h A ha.1).1
    rw [(h _ ha.1).2] at hn'
    rw [SimpleGraph.dist_self, Nat.sub_zero, show W.card - T.card = W.card - d + k + 1
      by omega] at hs
    exact (Nat.le_div_iff_mul_le hk).mpr (by omega)
  · rintro _ ⟨T, A, B, ht, ha, hb, rfl⟩
    have hs := (hn.star (T := T) (Nat.zero_le _)).segment (h.star T)
      (distance_lipschitz _ _ A) (Nat.zero_le _) ha hb ha.2 hb.2 (by simp)
    have hl := hs.kleitman
    rw [SimpleGraph.dist_self, Nat.sub_zero, show d - T.card - 1 = k by omega] at hl
    exact Nat.le_sub_one_of_lt hl

end TopComb.LayerBounds
