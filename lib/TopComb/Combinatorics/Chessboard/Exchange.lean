module

public import TopComb.Combinatorics.Chessboard.Order
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Exchanges in the first levels of the chessboard order

When the first columns differ, a colexicographically smaller column supplies either a direct
move in that column or a move that decreases the least unused label. A smaller least unused
label also supplies a move directly. These are the first cases of the shelling exchange for
arXiv:1412.0386, Theorem 4.4, and arXiv:1702.05466, Theorem 3.1.
-/

@[expose] public section

open Finset Colex

namespace TopComb.Chessboard

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- A single-rook move to an earlier placement, removing a vertex absent from `A`. -/
def HasEarlierMove (U : Finset α) (A B : Fin n → Finset α) : Prop :=
  ∃ (s : Fin n) (a c : α), a ∈ B s ∧ a ∉ A s ∧ c ∈ holes U B ∧
    shellingKey U (moveRows B s a c) < shellingKey U B

theorem pos_tail_of_key_lt_of_first_eq {U : Finset α}
    {A B : Fin (n + 1) → Finset α} (hfirst : A 0 = B 0)
    (hlt : shellingKey U A < shellingKey U B) : 0 < n := by
  by_contra hn
  have hn0 : n = 0 := by omega
  subst n
  have hAB : A = B := by
    funext i
    have hi : i = 0 := Fin.ext (by omega)
    simpa only [hi] using hfirst
  exact (lt_irrefl _ (hAB ▸ hlt)).elim

theorem colex_move_lt {B : Fin n → Finset α} {s : Fin n} {a c : α}
    (ha : a ∈ B s) (hc : c ∉ B s) (hlt : c < a) :
    toColex (moveRows B s a c s) < toColex (B s) := by
  rw [moveRows_apply_self]
  have h := (Finset.Colex.insert_lt_insert
    (fun h => hc (mem_of_mem_erase h)) (notMem_erase a (B s))).mpr hlt
  simpa only [insert_erase ha] using h

/-- A colexicographically smaller first column yields a shelling exchange. -/
theorem hasEarlierMove_of_first_lt {U : Finset α} {k : Fin (n + 1) → ℕ}
    (A B : Placement U k) (hslack : (∑ i, k i) + (n + 1) ≤ U.card + 1)
    (hlt : toColex (A 0) < toColex (B 0)) : HasEarlierMove U A B := by
  obtain ⟨b, hbB, hbA, hbmax⟩ :=
    Finset.Colex.toColex_lt_toColex_iff_exists_forall_lt.mp hlt
  have hnsub : ¬ A 0 ⊆ B 0 := by
    intro hsub
    have heq : A 0 = B 0 := eq_of_subset_of_card_le hsub (by simp)
    exact hbA (heq.symm ▸ hbB)
  obtain ⟨a, haA, haB⟩ := not_subset.mp hnsub
  have hab : a < b := hbmax a haA haB
  by_cases hearly : ∃ c ∈ holes U B, c < b
  · obtain ⟨c, hc, hcb⟩ := hearly
    refine ⟨0, b, c, hbB, hbA, hc, ?_⟩
    exact shellingKey_lt_of_first_lt
      (colex_move_lt hbB ((mem_holes.mp hc).2 0) hcb)
  · have haocc : a ∈ support B := by
      by_contra haocc
      exact hearly ⟨a, mem_holes.mpr ⟨A.subset_ground 0 haA,
        fun i hai => haocc (mem_support.mpr ⟨i, hai⟩)⟩, hab⟩
    obtain ⟨s, has⟩ := mem_support.mp haocc
    have hs : s ≠ 0 := by
      rintro rfl
      exact haB has
    have hn : 0 < n := by
      by_contra hn
      have hn0 : n = 0 := by omega
      subst n
      exact hs (Fin.ext (by omega))
    have hcap : (∑ i, k i) < U.card := by omega
    obtain ⟨c, hc⟩ := B.holes_nonempty hcap
    have halt : (a : WithTop α) < firstHole U B := by
      obtain ⟨h, hh⟩ := B.exists_firstHole hcap
      rw [hh]
      apply WithTop.coe_lt_coe.mpr
      have hbh : b ≤ h := by
        by_contra hbh
        exact hearly ⟨h, firstHole_mem hh, lt_of_not_ge hbh⟩
      exact hab.trans_le hbh
    refine ⟨s, a, c, has, ?_, hc, ?_⟩
    · exact fun ha => disjoint_left.mp (A.disjoint hs) ha haA
    · apply shellingKey_lt_of_hole_lt
      · exact moveRows_apply_ne B a c (Ne.symm hs)
      · exact firstHole_move_lt B.property has hc halt

/-- A smaller least unused label yields a shelling exchange when the first columns agree. -/
theorem hasEarlierMove_of_hole_lt {U : Finset α} {k : Fin (n + 1) → ℕ}
    (A B : Placement U k) (hcap : (∑ i, k i) < U.card)
    (hfirst : A 0 = B 0) (hhole : firstHole U A < firstHole U B) :
    HasEarlierMove U A B := by
  obtain ⟨a, ha⟩ := A.exists_firstHole hcap
  obtain ⟨c, hc⟩ := B.holes_nonempty hcap
  have hahole := firstHole_mem ha
  have halt : (a : WithTop α) < firstHole U B := by rwa [ha] at hhole
  obtain ⟨s, has⟩ := mem_support.mp
    (mem_support_of_lt_firstHole (mem_holes.mp hahole).1 halt)
  have hna : ∀ i, a ∉ A i := (mem_holes.mp hahole).2
  have hs : s ≠ 0 := by
    rintro rfl
    exact hna 0 (hfirst.symm ▸ has)
  refine ⟨s, a, c, has, hna s, hc, ?_⟩
  apply shellingKey_lt_of_hole_lt
  · exact moveRows_apply_ne B a c (Ne.symm hs)
  · exact firstHole_move_lt B.property has hc halt

end TopComb.Chessboard
