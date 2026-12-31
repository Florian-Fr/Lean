module

public import TopComb.TowerAncestry.Charges

/-!
# Reduce on the principal matrices of the supplied Hasse diagram

The order and adjacency table are reused from the first line of
PiRep. Form all principal matrices in quadratic work in the number
of generators times the cube of the Hasse size. The ordered elimination
has the same cubic per-grade bound as the span-based formulation.
-/

@[expose] public section

noncomputable section

open Finset TopComb.TowerScatter TopComb.TowerWork TopComb.TowerOrder
open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open TopComb.TowerBases TopComb.ForestResolution TopComb.TowerAlgorithm
open scoped Classical

universe u

namespace TopComb.TowerAncestry

variable {P : Type u} [PartialOrder P] [Fintype P] {k : Type} [Field k]
    {X : Diagram P k} (D : Hasse P) (A : Presentation X) (s : P)

variable {N : ℕ}

/-- Reduce step 1 across every grade, including the ancestry table,
ordering the columns by blocks, sparse expansion and all restrictions. -/
theorem work_bound (hn : 1 ≤ N) (hg : generators A.basis ≤ N) :
    work D A ≤ 32 * N^2 * (size P)^3 := by
  have h₁ := setup_le D A hn hg
  have h₂ := sum_le_sum (s := univ) fun x _ => restrict_le D A x hn hg
  rw [sum_const, card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card] at h₂
  have ht : Nat.card P ≤ size P := Nat.le_add_right _ _
  refine (Nat.add_le_add h₁ (h₂.trans (Nat.mul_le_mul_right _ ht))).trans ?_
  have hp' : (size P)^2 ≤ (size P)^3 := by
    by_cases he : size P = 0
    · simp [he]
    exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero he) (by decide)
  linarith only [Nat.mul_le_mul_left (N^2) hp']

/-- Arithmetic work of the two calls to ordered elimination. -/
def eliminate := (pivots D A s).work + (current D A s).work

theorem eliminate_at (hn : 1 ≤ N) (hg : generators A.basis ≤ N) :
    eliminate D A s ≤ 6 * (N * size P)^3 := by
  have : Nonempty P := ⟨s⟩
  have := A.R.rel.finite
  obtain ⟨hr,hc⟩ := widths A hg
  have hr' : Nat.card (Elimination.RowIndex A s) ≤ N * size P :=
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans hr
  have hc' : (inherited D A s).length + (A.F.cycleList s).length ≤ N * size P := by
    rw [(inherited_perm D A s).length_eq]
    exact (Elimination.column_count A s).trans hc
  exact Elimination.two_calls (A.R.rel.columns.basis s) ((incl A.R.p).app s).hom _ _
    (Nat.mul_pos hn (Nat.card_pos.trans_le (Nat.le_add_right _ _))) hr' hc'

theorem eliminate_bound (hn : 1 ≤ N) (hg : generators A.basis ≤ N) :
    ∑ x, eliminate D A x ≤ 6 * N^3 * (size P)^4 := by
  refine (sum_le_sum fun x _ => eliminate_at D A x hn hg).trans ?_
  rw [sum_const, card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  have ht : Nat.card P ≤ size P := Nat.le_add_right _ _
  exact (Nat.mul_le_mul_right _ ht).trans_eq (by ring)

/-- Both stages of Reduce on the Hasse-selected matrices. -/
theorem reduce_spec (hn : 1 ≤ N) (hg : generators A.basis ≤ N) :
    (∀ x, matrix D A x =
      ((inherited D A x).reverse ++ (A.F.cycleList x).reverse).map (coords D A x)) ∧
    (∀ x, (current D A x).kept = Set.range (A.F.reduce.value x)) ∧
    work D A ≤ 32 * N^2 * (size P)^3 ∧
    ∑ x, eliminate D A x ≤ 6 * N^3 * (size P)^4 :=
  ⟨matrix_eq D A, selected D A, work_bound D A hn hg, eliminate_bound D A hn hg⟩

end TopComb.TowerAncestry
