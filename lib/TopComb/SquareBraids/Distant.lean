module

public import TopComb.SquareBraids.Suffix

/-!
# Equivalence of commutator systems

Reversing one exceptional suffix changes just one commutator in
each relevant row. Cancelling consecutive suffixes gives the
separated commutators of Proposition 7.1.
-/

@[expose] public section

noncomputable section

open scoped Classical

universe u

namespace TopComb.SquareBraids

variable {A : Type u} [Group A] {m φ i j : ℕ} {g h : ℕ → A}

theorem Raw.distant (hr : Raw φ m g) : Distant m g (decode φ g) := by
  rintro i (_|j) hi hij hj
  · omega
  by_cases hs : Special φ i j
  · apply (special_iff hr.ordinary hi hj hs).mp
    simpa only [ite_eq_left hs] using hr i j hi (by omega) hj
  have hd := ordinary_delta hr.ordinary hi (by omega) hj hs
  by_cases ht : SwapAt φ j
  · have h : i < j-1 := by
      have hne : j ≠ i+1 := fun h => hs ⟨h,ht⟩
      omega
    have hc := ordinary_delta hr.ordinary hi h (by omega) (by
      unfold Special SwapAt at *
      omega)
    rw [swapped ht,conj_iff hc]
    exact hd
  rwa [plain (by omega) ht]

theorem Distant.ordinary (hd : Distant m g (decode φ g)) : Ordinary φ m g := by
  intro i j hi hij hj hs
  induction hj using Nat.decreasingInduction with
  | self => rw [inv_mul_cancel]; exact Commute.one_right _
  | of_succ j hj ih =>
    have ha := ih (by omega) (by unfold Special; omega)
    have hb := hd i (j+1) hi (by omega) hj
    have hc : Commute (g i) (delta g j) := by
      by_cases ht : SwapAt φ j
      · have hne : j ≠ i+1 := fun h => hs ⟨h,ht⟩
        have h : i+2 ≤ j := by omega
        have hu := hd i j hi h hj.le
        rw [before_swap ht] at hu
        rwa [swapped ht,conj_iff hu] at hb
      rwa [plain (by omega) ht] at hb
    rw [delta,pre,ite_eq_left (show 2 ≤ j by omega)] at hc
    simpa only [mul_assoc,mul_inv_cancel_left] using hc.mul_right ha

theorem raw_iff : Raw φ m g ↔ Distant m g (decode φ g) := by
  refine ⟨Raw.distant,?_⟩
  intro hd i j hi hij hj
  split
  · rename_i hs
    exact (special_iff hd.ordinary hi hj hs).mpr (hd i (j+1) hi (by omega) hj)
  exact hd.ordinary i j hi hij hj.le (by assumption)

theorem Distant.decode_first (hd : Distant m g h) : Distant m (decode φ g) h := by
  intro i j hi hij hj
  have hp (k : ℕ) (hk : k ≤ i) : Commute (pre g k) (h j) := by
    unfold pre
    split
    · exact hd _ _ (by omega) (by omega) hj
    exact Commute.one_left _
  have ht (k : ℕ) (hk : k < i) : Commute (delta g k) (h j) :=
    (hp k hk.le).inv_left.mul_left (hd _ _ (by omega) (by omega) hj)
  unfold decode
  split
  · exact hd i j hi hij hj
  split
  · exact ((ht _ (by omega)).mul_left (ht _ (by omega))).mul_left (ht _ (by omega)).inv_left
  exact ht _ (by omega)

end TopComb.SquareBraids
