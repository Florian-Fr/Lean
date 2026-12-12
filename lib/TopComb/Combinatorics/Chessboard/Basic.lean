module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi

/-!
# Finite multiple chessboard placements

A full placement on a finite ground set `U` consists of pairwise disjoint sets `A i`, one for
each column, with prescribed cardinalities `k i`. Its vertices are the occupied squares `(a, i)`.
Zero capacities are allowed, and the ambient type need not be finite.

These are the facets used for the multiple chessboard complexes in Jojić--Vrećica--Živaljević,
arXiv:1412.0386, Theorem 4.4, and Frick, arXiv:1702.05466, Theorem 3.1.
-/

@[expose] public section

open Finset

namespace TopComb.Chessboard

variable {α : Type*} [DecidableEq α] {n : ℕ}

/-- A full multiple chessboard placement with ground set `U` and column capacities `k`. -/
def IsPlacement (U : Finset α) (k : Fin n → ℕ) (A : Fin n → Finset α) : Prop :=
  (∀ i, A i ⊆ U) ∧ (∀ i, (A i).card = k i) ∧ Pairwise (fun i j => Disjoint (A i) (A j))

/-- Full placements with prescribed column capacities. -/
def Placement (U : Finset α) (k : Fin n → ℕ) :=
  {A : Fin n → Finset α // IsPlacement U k A}

instance {U : Finset α} {k : Fin n → ℕ} :
    CoeFun (Placement U k) (fun _ => Fin n → Finset α) := ⟨Subtype.val⟩

/-- The squares occupied by a family of column sets. -/
def vertices (A : Fin n → Finset α) : Finset (α × Fin n) :=
  univ.biUnion fun i => (A i).product {i}

@[simp]
theorem mem_vertices {A : Fin n → Finset α} {a : α} {i : Fin n} :
    (a, i) ∈ vertices A ↔ a ∈ A i := by
  simp [vertices]

/-- The occupied squares determine every column set. -/
theorem vertices_injective : Function.Injective (vertices (α := α) (n := n)) := by
  intro A B h
  funext i
  ext a
  exact (mem_vertices (A := A)).symm.trans ((congrArg (fun s => (a, i) ∈ s) h).to_iff.trans
    (mem_vertices (A := B)))

/-- Columns have disjoint square sets, regardless of whether their ground labels overlap. -/
theorem card_vertices (A : Fin n → Finset α) :
    (vertices A).card = ∑ i, (A i).card := by
  rw [vertices, card_biUnion]
  · simp
  · intro i _ j _ hij
    apply disjoint_left.mpr
    intro x hxi hxj
    exact hij ((mem_singleton.mp (mem_product.mp hxi).2).symm.trans
      (mem_singleton.mp (mem_product.mp hxj).2))

namespace Placement

variable {U : Finset α} {k : Fin n → ℕ}

omit [DecidableEq α] in
@[ext]
theorem ext {A B : Placement U k} (h : ∀ i, A i = B i) : A = B :=
  Subtype.ext (funext h)

omit [DecidableEq α] in
theorem subset_ground (A : Placement U k) (i : Fin n) : A i ⊆ U := A.property.1 i

omit [DecidableEq α] in
@[simp]
theorem card (A : Placement U k) (i : Fin n) : (A i).card = k i := A.property.2.1 i

omit [DecidableEq α] in
theorem disjoint (A : Placement U k) {i j : Fin n} (hij : i ≠ j) :
    Disjoint (A i) (A j) := A.property.2.2 hij

@[simp]
theorem card_vertices (A : Placement U k) : (vertices A).card = ∑ i, k i := by
  simp [Chessboard.card_vertices]

theorem vertices_subset_board (A : Placement U k) :
    vertices A ⊆ U.product (univ : Finset (Fin n)) := by
  rintro ⟨a, i⟩ h
  exact mem_product.mpr ⟨A.subset_ground i (mem_vertices.mp h), mem_univ _⟩

/-- A finite board has finitely many full placements, even in an infinite ambient type. -/
instance finite : Finite (Placement U k) := by
  let f : Placement U k → {s : Finset (α × Fin n) // s ∈ (U.product univ).powerset} :=
    fun A => ⟨vertices A, mem_powerset.mpr A.vertices_subset_board⟩
  apply Finite.of_injective f
  intro A B h
  exact Subtype.ext (vertices_injective (congrArg Subtype.val h))

omit [DecidableEq α] in
theorem eq_empty_of_capacity_eq_zero (A : Placement U k) {i : Fin n} (hi : k i = 0) :
    A i = ∅ := by
  apply card_eq_zero.mp
  rw [A.card, hi]

end Placement

/-- Move one rook in column `s` from ground label `a` to ground label `c`. -/
def moveRows (A : Fin n → Finset α) (s : Fin n) (a c : α) : Fin n → Finset α :=
  Function.update A s (insert c ((A s).erase a))

@[simp]
theorem moveRows_apply_self (A : Fin n → Finset α) (s : Fin n) (a c : α) :
    moveRows A s a c s = insert c ((A s).erase a) := by
  simp [moveRows]

theorem moveRows_apply_ne (A : Fin n → Finset α) {s i : Fin n} (a c : α) (hi : i ≠ s) :
    moveRows A s a c i = A i := by
  simp [moveRows, hi]

/-- Moving a rook to a previously unused ground label preserves full placements. -/
theorem IsPlacement.moveRows {U : Finset α} {k : Fin n → ℕ} {A : Fin n → Finset α}
    (hA : IsPlacement U k A) {s : Fin n} {a c : α} (ha : a ∈ A s) (hc : c ∈ U)
    (hfresh : ∀ i, c ∉ A i) : IsPlacement U k (moveRows A s a c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = s
    · subst i
      rw [moveRows_apply_self]
      exact insert_subset hc ((erase_subset _ _).trans (hA.1 s))
    · rw [moveRows_apply_ne A a c hi]
      exact hA.1 i
  · intro i
    by_cases hi : i = s
    · subst i
      rw [moveRows_apply_self, card_insert_of_notMem, card_erase_of_mem ha, hA.2.1]
      · have := card_pos.mpr ⟨a, ha⟩
        rw [hA.2.1] at this
        omega
      · exact fun h => hfresh s (mem_of_mem_erase h)
    · rw [moveRows_apply_ne A a c hi]
      exact hA.2.1 i
  · intro i j hij
    apply disjoint_left.mpr
    intro x hxi hxj
    by_cases hi : i = s
    · subst i
      rw [moveRows_apply_self] at hxi
      rw [moveRows_apply_ne A a c (Ne.symm hij)] at hxj
      rcases mem_insert.mp hxi with rfl | hx
      · exact hfresh j hxj
      · exact disjoint_left.mp (hA.2.2 hij) (mem_of_mem_erase hx) hxj
    · rw [moveRows_apply_ne A a c hi] at hxi
      by_cases hj : j = s
      · subst j
        rw [moveRows_apply_self] at hxj
        rcases mem_insert.mp hxj with rfl | hx
        · exact hfresh i hxi
        · exact disjoint_left.mp (hA.2.2 hij) hxi (mem_of_mem_erase hx)
      · rw [moveRows_apply_ne A a c hj] at hxj
        exact disjoint_left.mp (hA.2.2 hij) hxi hxj

/-- A full placement obtained by moving one rook to an unused ground label. -/
def Placement.move {U : Finset α} {k : Fin n → ℕ} (A : Placement U k)
    (s : Fin n) (a c : α) (ha : a ∈ A s) (hc : c ∈ U) (hfresh : ∀ i, c ∉ A i) :
    Placement U k :=
  ⟨moveRows A s a c, A.property.moveRows ha hc hfresh⟩

/-- The moved placement shares precisely the squares other than the moved rook. -/
theorem vertices_moveRows_inter (A : Fin n → Finset α) (s : Fin n) (a c : α)
    (hfresh : ∀ i, c ∉ A i) :
    vertices (moveRows A s a c) ∩ vertices A = (vertices A).erase (a, s) := by
  ext ⟨b, i⟩
  by_cases hi : i = s
  · subst i
    simp only [mem_inter, mem_vertices, moveRows_apply_self, mem_insert, mem_erase]
    constructor
    · rintro ⟨rfl | hb, hbA⟩
      · exact (hfresh s hbA).elim
      · exact ⟨fun h => hb.1 (congrArg Prod.fst h), hb.2⟩
    · exact fun hb => ⟨Or.inr ⟨fun h => hb.1 (by rw [h]), hb.2⟩, hb.2⟩
  · simp [moveRows_apply_ne A a c hi, hi]

theorem Placement.vertices_move_inter {U : Finset α} {k : Fin n → ℕ}
    (A : Placement U k) (s : Fin n) (a c : α) (ha : a ∈ A s) (hc : c ∈ U)
    (hfresh : ∀ i, c ∉ A i) :
    vertices (A.move s a c ha hc hfresh) ∩ vertices A = (vertices A).erase (a, s) :=
  vertices_moveRows_inter A s a c hfresh

end TopComb.Chessboard
