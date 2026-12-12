module

public import TopComb.Combinatorics.Chessboard.SymmetricBasic
public import Mathlib.Logic.Equiv.Basic

@[expose] public section

/-!
# Transfers between columns of symmetric chessboard placements

If one column has one more rook than another, transferring a rook from the larger column
to the smaller column exchanges their capacities. The transferred placement therefore has
the same multiset of column capacities. This is the exchange between capacity classes in
the shelling of Theorem 3.2 of arXiv:1702.05466.
-/

open Finset

namespace TopComb.Chessboard

variable {α : Type*} [DecidableEq α] {n : ℕ}

/-- Transfer the rook at ground label `a` from column `j` to column `i`. -/
def transferRows (A : Fin n → Finset α) (i j : Fin n) (a : α) : Fin n → Finset α :=
  Function.update (Function.update A j ((A j).erase a)) i (insert a (A i))

@[simp]
theorem transferRows_apply_target (A : Fin n → Finset α) (i j : Fin n) (a : α) :
    transferRows A i j a i = insert a (A i) := by
  simp [transferRows]

theorem transferRows_apply_source (A : Fin n → Finset α) {i j : Fin n} (a : α)
    (hij : i ≠ j) : transferRows A i j a j = (A j).erase a := by
  simp [transferRows, hij.symm]

theorem transferRows_apply_of_ne (A : Fin n → Finset α) {i j l : Fin n} (a : α)
    (hli : l ≠ i) (hlj : l ≠ j) : transferRows A i j a l = A l := by
  simp [transferRows, hli, hlj]

theorem transferRows_subset_of_ne_target (A : Fin n → Finset α) {i j l : Fin n}
    (a : α) (hli : l ≠ i) : transferRows A i j a l ⊆ A l := by
  by_cases hlj : l = j
  · subst l
    rw [transferRows_apply_source A a hli.symm]
    exact erase_subset _ _
  · rw [transferRows_apply_of_ne A a hli hlj]

/-- Transferring a rook between columns whose capacities differ by one swaps the capacities. -/
theorem IsPlacement.transferRows {U : Finset α} {k : Fin n → ℕ}
    {A : Fin n → Finset α} (hA : IsPlacement U k A) {i j : Fin n} {a : α}
    (hij : i ≠ j) (ha : a ∈ A j) (hcard : k j = k i + 1) :
    IsPlacement U (fun l ↦ k (Equiv.swap i j l)) (Chessboard.transferRows A i j a) := by
  have hai : a ∉ A i := fun h ↦ disjoint_left.mp (hA.2.2 hij) h ha
  have hnot : ∀ l, l ≠ i → a ∉ Chessboard.transferRows A i j a l := by
    intro l hli
    by_cases hlj : l = j
    · subst l
      rw [transferRows_apply_source A a hij]
      exact notMem_erase _ _
    · rw [transferRows_apply_of_ne A a hli hlj]
      exact fun hal ↦ disjoint_left.mp (hA.2.2 hlj) hal ha
  refine ⟨?_, ?_, ?_⟩
  · intro l
    by_cases hli : l = i
    · subst l
      rw [transferRows_apply_target]
      exact insert_subset (hA.1 j ha) (hA.1 i)
    · exact (transferRows_subset_of_ne_target A a hli).trans (hA.1 l)
  · intro l
    change (Chessboard.transferRows A i j a l).card = k (Equiv.swap i j l)
    by_cases hli : l = i
    · subst l
      rw [transferRows_apply_target, card_insert_of_notMem hai, hA.2.1,
        Equiv.swap_apply_left, hcard]
    · by_cases hlj : l = j
      · subst l
        rw [transferRows_apply_source A a hij, card_erase_of_mem ha, hA.2.1,
          Equiv.swap_apply_right, hcard]
        omega
      · rw [transferRows_apply_of_ne A a hli hlj, Equiv.swap_apply_of_ne_of_ne hli hlj]
        exact hA.2.1 l
  · intro l r hlr
    by_cases hli : l = i
    · subst l
      rw [transferRows_apply_target]
      apply disjoint_left.mpr
      intro x hx hyr
      rcases mem_insert.mp hx with rfl | hx
      · exact hnot r hlr.symm hyr
      · exact disjoint_left.mp (hA.2.2 hlr) hx
          (transferRows_subset_of_ne_target A a hlr.symm hyr)
    · by_cases hri : r = i
      · subst r
        rw [transferRows_apply_target]
        apply disjoint_left.mpr
        intro x hxl hx
        rcases mem_insert.mp hx with rfl | hx
        · exact hnot l hli hxl
        · exact disjoint_left.mp (hA.2.2 hlr)
            (transferRows_subset_of_ne_target A a hli hxl) hx
      · exact (hA.2.2 hlr).mono
          (transferRows_subset_of_ne_target A a hli)
          (transferRows_subset_of_ne_target A a hri)

/-- A transfer shares exactly the original squares other than its source square. -/
theorem vertices_transferRows_inter (A : Fin n → Finset α) (i j : Fin n) (a : α)
    (hij : i ≠ j) :
    vertices (transferRows A i j a) ∩ vertices A = (vertices A).erase (a, j) := by
  ext ⟨b, l⟩
  by_cases hlj : l = j
  · subst l
    simp [mem_inter, transferRows_apply_source A a hij, mem_erase]
  · by_cases hli : l = i
    · subst l
      simp [mem_inter, transferRows_apply_target, mem_erase, hij]
      exact fun hb ↦ Or.inr hb
    · simp [mem_inter, transferRows_apply_of_ne A a hli hlj, mem_erase, hlj]

/-- A symmetric full placement obtained by transferring one rook to a column of capacity
one less than its source column. -/
def SymmetricPlacement.transfer {U : Finset α} {k : Fin n → ℕ}
    (A : SymmetricPlacement U k) (i j : Fin n) (a : α)
    (hij : i ≠ j) (ha : a ∈ A j) (hcard : (A j).card = (A i).card + 1) :
    SymmetricPlacement U k :=
  A.ofPermutedCapacity (Equiv.swap i j)
    ⟨transferRows A i j a, A.toPlacement.property.transferRows hij ha hcard⟩

theorem SymmetricPlacement.capacity_transfer {U : Finset α} {k : Fin n → ℕ}
    (A : SymmetricPlacement U k) (i j : Fin n) (a : α)
    (hij : i ≠ j) (ha : a ∈ A j) (hcard : (A j).card = (A i).card + 1) (l : Fin n) :
    (A.transfer i j a hij ha hcard).capacity l = A.capacity (Equiv.swap i j l) :=
  (A.toPlacement.property.transferRows hij ha hcard).2.1 l

theorem SymmetricPlacement.capacity_transfer_target {U : Finset α} {k : Fin n → ℕ}
    (A : SymmetricPlacement U k) (i j : Fin n) (a : α)
    (hij : i ≠ j) (ha : a ∈ A j) (hcard : (A j).card = (A i).card + 1) :
    (A.transfer i j a hij ha hcard).capacity i = A.capacity i + 1 := by
  rw [A.capacity_transfer i j a hij ha hcard, Equiv.swap_apply_left]
  exact hcard

theorem SymmetricPlacement.capacity_transfer_source {U : Finset α} {k : Fin n → ℕ}
    (A : SymmetricPlacement U k) (i j : Fin n) (a : α)
    (hij : i ≠ j) (ha : a ∈ A j) (hcard : (A j).card = (A i).card + 1) :
    (A.transfer i j a hij ha hcard).capacity j = A.capacity j - 1 := by
  rw [A.capacity_transfer i j a hij ha hcard, Equiv.swap_apply_right]
  change (A i).card = (A j).card - 1
  omega

theorem SymmetricPlacement.capacity_transfer_of_ne {U : Finset α} {k : Fin n → ℕ}
    (A : SymmetricPlacement U k) (i j : Fin n) (a : α)
    (hij : i ≠ j) (ha : a ∈ A j) (hcard : (A j).card = (A i).card + 1)
    {l : Fin n} (hli : l ≠ i) (hlj : l ≠ j) :
    (A.transfer i j a hij ha hcard).capacity l = A.capacity l := by
  rw [A.capacity_transfer i j a hij ha hcard, Equiv.swap_apply_of_ne_of_ne hli hlj]

/-- Transferring a rook between adjacent capacity classes gives a one-vertex exchange,
as used in Theorem 3.2 of arXiv:1702.05466. -/
theorem SymmetricPlacement.vertices_transfer_inter {U : Finset α} {k : Fin n → ℕ}
    (A : SymmetricPlacement U k) (i j : Fin n) (a : α)
    (hij : i ≠ j) (ha : a ∈ A j) (hcard : (A j).card = (A i).card + 1) :
    vertices (A.transfer i j a hij ha hcard) ∩ vertices A =
      (vertices A).erase (a, j) :=
  vertices_transferRows_inter A i j a hij

end TopComb.Chessboard
