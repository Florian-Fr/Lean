module

public import TopComb.Combinatorics.Chessboard.Order

@[expose] public section

/-!
# Moves and the recursive chessboard order

Moves above the least unoccupied label preserve the first level of the ordering data.
Distinct prefix assignments provide a rook whose move creates an earlier unoccupied label.
These comparisons are used in the shelling criterion of Theorem 3.1 of arXiv:1702.05466.
-/

open Finset

namespace TopComb.Chessboard

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- Moving between two labels above the first hole preserves that first hole. -/
theorem firstHole_move_eq_of_above (U : Finset α) (A : Fin n → Finset α)
    (s : Fin n) (a c : α)
    (ha : firstHole U A < (a : WithTop α))
    (hc : firstHole U A < (c : WithTop α)) :
    firstHole U (moveRows A s a c) = firstHole U A := by
  obtain ⟨h, hh, _⟩ := WithTop.lt_iff_exists_coe.mp ha
  have hmem : h ∈ holes U A := firstHole_mem hh
  have hnew : h ∈ holes U (moveRows A s a c) := by
    refine mem_holes.mpr ⟨(mem_holes.mp hmem).1, fun i hi ↦ ?_⟩
    by_cases his : i = s
    · subst i
      rw [moveRows_apply_self, mem_insert] at hi
      rcases hi with hhc | hi
      · simp [hh, hhc] at hc
      · exact (mem_holes.mp hmem).2 s (mem_of_mem_erase hi)
    · rw [moveRows_apply_ne A a c his] at hi
      exact (mem_holes.mp hmem).2 i hi
  refine le_antisymm ?_ ?_
  · rw [hh]
    exact firstHole_le_coe hnew
  · apply Finset.le_min
    intro b hb
    rcases mem_insert.mp (holes_moveRows_subset U A s a c hb) with hba | hb'
    · exact hba ▸ ha.le
    · exact firstHole_le_coe hb'

/-- A move between labels above a cut leaves every prefix row unchanged. -/
theorem prefixRows_move_of_above (h : WithTop α) (A : Fin (n + 1) → Finset α)
    (s : Fin (n + 1)) (a c : α) (ha : h < (a : WithTop α))
    (hc : h < (c : WithTop α)) :
    prefixRows h (moveRows A s a c) = prefixRows h A := by
  funext i
  ext x
  simp only [mem_prefixRows]
  by_cases his : i.succ = s
  · rw [his, moveRows_apply_self]
    constructor
    · rintro ⟨hx, hxh⟩
      rcases mem_insert.mp hx with rfl | hx
      · exact (lt_asymm hc hxh).elim
      · exact ⟨mem_of_mem_erase hx, hxh⟩
    · rintro ⟨hx, hxh⟩
      refine ⟨mem_insert_of_mem (mem_erase.mpr ⟨?_, hx⟩), hxh⟩
      intro hxa
      exact lt_asymm ha (hxa ▸ hxh)
  · rw [moveRows_apply_ne A a c his]

/-- A move in a remaining column above the first hole preserves the shelling head. -/
theorem shellingHead_move_eq_of_above (U : Finset α) (A : Fin (n + 1) → Finset α)
    (s : Fin n) (a c : α)
    (ha : firstHole U A < (a : WithTop α))
    (hc : firstHole U A < (c : WithTop α)) :
    shellingHead U (moveRows A s.succ a c) = shellingHead U A := by
  have hhole := firstHole_move_eq_of_above U A s.succ a c ha hc
  refine shellingHead_eq_iff.mpr ⟨?_, hhole, ?_⟩
  · exact moveRows_apply_ne A a c s.succ_ne_zero.symm
  · rw [hhole]
    exact prefixRows_move_of_above (firstHole U A) A s.succ a c ha hc

/-- Unequal prefix assignments with the same first column contain a prefix rook of the
second placement that is absent from the first placement. -/
theorem exists_prefix_vertex_not_mem {U : Finset α} {k : Fin (n + 1) → ℕ}
    (A B : Placement U k) (hfirst : A 0 = B 0)
    (hprefix : prefixRows (firstHole U B) A ≠ prefixRows (firstHole U B) B) :
    ∃ (i : Fin n) (a : α),
      a ∈ prefixRows (firstHole U B) B i ∧ a ∉ A i.succ := by
  by_contra hnot
  have hsub : ∀ i, prefixRows (firstHole U B) B i ⊆ A i.succ := by
    intro i a ha
    by_contra hna
    exact hnot ⟨i, a, ha, hna⟩
  apply hprefix
  funext i
  apply Finset.Subset.antisymm
  · intro a ha
    obtain ⟨ha, hlt⟩ := mem_prefixRows.mp ha
    obtain ⟨j, hj⟩ := exists_mem_row_of_lt_firstHole (A.subset_ground i.succ ha) hlt
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨t, rfl⟩
    · have ha₀ : a ∈ A 0 := hfirst.symm ▸ hj
      exact (disjoint_left.mp (A.disjoint i.succ_ne_zero) ha ha₀).elim
    · have hat : a ∈ A t.succ := hsub t (mem_prefixRows.mpr ⟨hj, hlt⟩)
      have hti : t = i := by
        by_contra hti
        exact disjoint_left.mp
          (A.disjoint (fun h ↦ hti (Fin.succ_injective n h))) hat ha
      subst t
      exact mem_prefixRows.mpr ⟨hj, hlt⟩
  · intro a ha
    exact mem_prefixRows.mpr ⟨hsub i ha, (mem_prefixRows.mp ha).2⟩

end TopComb.Chessboard
