module

public import TopComb.Combinatorics.Chessboard.Basic
public import Mathlib.Data.Finset.Max

@[expose] public section

/-!
# Unoccupied labels of multiple chessboard placements

The least unoccupied ground label provides one of the comparisons in the shelling order for
Theorem 3.1 of arXiv:1702.05466. Moving a rook from below this label to an unoccupied label
makes its former position the least unoccupied label.
-/

open Finset

namespace TopComb.Chessboard

variable {α : Type*} [DecidableEq α] {n : ℕ}

/-- The ground labels occupied by a family of columns. -/
def support (A : Fin n → Finset α) : Finset α := univ.biUnion A

@[simp]
theorem mem_support {A : Fin n → Finset α} {a : α} :
    a ∈ support A ↔ ∃ i, a ∈ A i := by
  simp [support]

/-- The ground labels left unoccupied by a family of columns. -/
def holes (U : Finset α) (A : Fin n → Finset α) : Finset α := U \ support A

@[simp]
theorem mem_holes {U : Finset α} {A : Fin n → Finset α} {a : α} :
    a ∈ holes U A ↔ a ∈ U ∧ ∀ i, a ∉ A i := by
  simp [holes]

theorem Placement.support_subset_ground {U : Finset α} {k : Fin n → ℕ}
    (A : Placement U k) : support A ⊆ U := by
  intro a ha
  obtain ⟨i, hi⟩ := mem_support.mp ha
  exact A.subset_ground i hi

/-- A full placement occupies as many ground labels as its total capacity. -/
theorem Placement.card_support {U : Finset α} {k : Fin n → ℕ} (A : Placement U k) :
    (support A).card = ∑ i, k i := by
  rw [support, card_biUnion]
  · simp
  · intro i _ j _ hij
    exact A.disjoint hij

theorem Placement.card_holes {U : Finset α} {k : Fin n → ℕ} (A : Placement U k) :
    (holes U A).card = U.card - ∑ i, k i := by
  rw [holes, card_sdiff_of_subset A.support_subset_ground, A.card_support]

theorem Placement.holes_nonempty {U : Finset α} {k : Fin n → ℕ}
    (A : Placement U k) (hcap : ∑ i, k i < U.card) : (holes U A).Nonempty := by
  apply card_pos.mp
  rw [A.card_holes]
  exact Nat.sub_pos_of_lt hcap

/-- Moving one rook can create an unoccupied label only at the rook's former position. -/
theorem holes_moveRows_subset (U : Finset α) (A : Fin n → Finset α)
    (s : Fin n) (a c : α) : holes U (moveRows A s a c) ⊆ insert a (holes U A) := by
  intro x hx
  by_cases hxa : x = a
  · exact mem_insert.mpr (Or.inl hxa)
  · apply mem_insert_of_mem
    refine mem_holes.mpr ⟨(mem_holes.mp hx).1, fun i hxi ↦ ?_⟩
    apply (mem_holes.mp hx).2 i
    by_cases hi : i = s
    · subst i
      rw [moveRows_apply_self]
      exact mem_insert_of_mem (mem_erase.mpr ⟨hxa, hxi⟩)
    · rwa [moveRows_apply_ne A a c hi]

/-- The former position of a rook becomes unoccupied after a move to an unoccupied label. -/
theorem IsPlacement.source_mem_holes_moveRows
    {U : Finset α} {k : Fin n → ℕ} {A : Fin n → Finset α}
    (hA : IsPlacement U k A) {s : Fin n} {a c : α}
    (ha : a ∈ A s) (hc : c ∈ holes U A) :
    a ∈ holes U (Chessboard.moveRows A s a c) := by
  refine mem_holes.mpr ⟨hA.1 s ha, fun i hi ↦ ?_⟩
  by_cases his : i = s
  · subst i
    rw [moveRows_apply_self, mem_insert] at hi
    rcases hi with hac | hbad
    · exact (mem_holes.mp hc).2 s (hac ▸ ha)
    · exact notMem_erase a (A s) hbad
  · rw [moveRows_apply_ne A a c his] at hi
    exact disjoint_left.mp (hA.2.2 his) hi ha

section LinearOrder

variable [LinearOrder α]

/-- The least unoccupied ground label, or `⊤` when every ground label is occupied. -/
def firstHole (U : Finset α) (A : Fin n → Finset α) : WithTop α := (holes U A).min

theorem firstHole_le_coe {U : Finset α} {A : Fin n → Finset α} {a : α}
    (ha : a ∈ holes U A) : firstHole U A ≤ (a : WithTop α) :=
  Finset.min_le ha

theorem firstHole_mem {U : Finset α} {A : Fin n → Finset α} {a : α}
    (ha : firstHole U A = (a : WithTop α)) : a ∈ holes U A :=
  Finset.mem_of_min ha

theorem coe_ne_firstHole_of_mem_row {U : Finset α} {A : Fin n → Finset α}
    {i : Fin n} {a : α} (ha : a ∈ A i) : (a : WithTop α) ≠ firstHole U A := by
  intro heq
  exact (mem_holes.mp (firstHole_mem heq.symm)).2 i ha

/-- A finite value of the first hole belongs to the board and to none of its columns. -/
theorem firstHole_eq_coe_iff {U : Finset α} {A : Fin n → Finset α} {a : α} :
    firstHole U A = (a : WithTop α) ↔
      a ∈ holes U A ∧ ∀ b ∈ holes U A, a ≤ b := by
  constructor
  · intro ha
    refine ⟨firstHole_mem ha, fun b hb ↦ ?_⟩
    exact WithTop.coe_le_coe.mp (ha ▸ firstHole_le_coe hb)
  · rintro ⟨ha, hmin⟩
    exact le_antisymm (firstHole_le_coe ha)
      (Finset.le_min fun b hb ↦ WithTop.coe_le_coe.mpr (hmin b hb))

/-- Every ground label below the first hole is occupied. -/
theorem mem_support_of_lt_firstHole {U : Finset α} {A : Fin n → Finset α} {a : α}
    (ha : a ∈ U) (hlt : (a : WithTop α) < firstHole U A) : a ∈ support A := by
  by_contra hnot
  exact (not_le_of_gt hlt) (firstHole_le_coe (mem_sdiff.mpr ⟨ha, hnot⟩))

theorem exists_mem_row_of_lt_firstHole {U : Finset α} {A : Fin n → Finset α} {a : α}
    (ha : a ∈ U) (hlt : (a : WithTop α) < firstHole U A) : ∃ i, a ∈ A i :=
  mem_support.mp (mem_support_of_lt_firstHole ha hlt)

theorem Placement.firstHole_ne_top {U : Finset α} {k : Fin n → ℕ}
    (A : Placement U k) (hcap : ∑ i, k i < U.card) : firstHole U A ≠ ⊤ := by
  intro htop
  exact (A.holes_nonempty hcap).ne_empty (Finset.min_eq_top.mp htop)

theorem Placement.exists_firstHole {U : Finset α} {k : Fin n → ℕ}
    (A : Placement U k) (hcap : ∑ i, k i < U.card) :
    ∃ a : α, firstHole U A = (a : WithTop α) :=
  Finset.min_of_nonempty (A.holes_nonempty hcap)

/-- A rook moved from below the first hole leaves that position as the first hole.
This is the exchange comparison used in Theorem 3.1 of arXiv:1702.05466. -/
theorem firstHole_move_eq
    {U : Finset α} {k : Fin n → ℕ} {A : Fin n → Finset α}
    (hA : IsPlacement U k A) {s : Fin n} {a c : α}
    (ha : a ∈ A s) (hc : c ∈ holes U A)
    (hlt : (a : WithTop α) < firstHole U A) :
    firstHole U (moveRows A s a c) = (a : WithTop α) := by
  refine firstHole_eq_coe_iff.mpr ⟨hA.source_mem_holes_moveRows ha hc, fun b hb ↦ ?_⟩
  rcases mem_insert.mp (holes_moveRows_subset U A s a c hb) with hba | hb'
  · exact le_of_eq hba.symm
  · exact WithTop.coe_le_coe.mp (hlt.le.trans (firstHole_le_coe hb'))

/-- Moving a rook below the first hole to an unoccupied label decreases the first hole. -/
theorem firstHole_move_lt
    {U : Finset α} {k : Fin n → ℕ} {A : Fin n → Finset α}
    (hA : IsPlacement U k A) {s : Fin n} {a c : α}
    (ha : a ∈ A s) (hc : c ∈ holes U A)
    (hlt : (a : WithTop α) < firstHole U A) :
    firstHole U (moveRows A s a c) < firstHole U A := by
  rw [firstHole_move_eq hA ha hc hlt]
  exact hlt

end LinearOrder

end TopComb.Chessboard
