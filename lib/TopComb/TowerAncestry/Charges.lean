module

public import TopComb.TowerAncestry.Entries

/-!
# Costs of the selection and entry copies

Count the graded representation once. The per-grade restriction reads
the shared ancestry and coefficient tables. Selecting a row needs
its label and two table reads. Selecting a column also compares the
birth and distinguishes the final block.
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

/-- Per global column, read the column pointer, initialize the dense
buffer and scatter the sparse records. -/
def loadCost :=
  have := A.F.grade.finite
  let _ := Fintype.ofFinite A.F.grade.Labels
  ∑ i, (1 + Nat.card A.R.rel.Labels + (expand (sparse A i)).2)

/-- Reverse the grade list, read a block pointer per grade and read and
store one identifier per column. Prepare the two shared tables. -/
def setup := prep D + 3 * Fintype.card P + 2 * (labels D A).length + loadCost A

/-- One header, the scans and output cells of the two filters, then two
pointers per selected column and one row identifier, load and store per
dense entry. The row list is used unchanged for all columns of a grade. -/
def restrictCost :=
  1 + 3 * Nat.card A.R.rel.Labels + (active D A s).length +
    5 * (labels D A).length + (columns D A s).length +
    (columns D A s).length * (2 + 3 * (active D A s).length)

/-- Total work of Reduce step 1 given the sorted Hasse table. -/
def work := setup D A + ∑ x, restrictCost D A x

variable {N : ℕ}

theorem widths (hg : generators A.basis ≤ N) :
    Nat.card A.R.rel.Labels ≤ N * size P ∧ Nat.card A.F.grade.Labels ≤ N * size P :=
  ⟨A.bounds.1.trans (Nat.mul_le_mul hg (Nat.le_add_right _ _)),
   A.bounds.2.trans (Nat.mul_le_mul hg (Nat.le_add_left _ _))⟩

theorem load_le (hg : generators A.basis ≤ N) : loadCost A ≤ 4 * (N * size P)^2 := by
  have := A.F.grade.finite
  let _ := Fintype.ofFinite A.F.grade.Labels
  obtain ⟨hr,hc⟩ := widths A hg
  let m := N * size P
  have hi (i : A.F.grade.Labels) :
      1 + Nat.card A.R.rel.Labels + (expand (sparse A i)).2 ≤ 1 + 3 * m := by
    rw [expand_count]
    have hs := sparse_length A i
    unfold m
    omega
  refine (sum_le_sum (s := univ) fun i _ => hi i).trans ?_
  rw [sum_const, card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  refine (Nat.mul_le_mul_right _ hc).trans ?_
  change m * (1 + 3 * m) ≤ 4 * m^2
  nlinarith [Nat.le_self_pow (show 2 ≠ 0 by decide) m]

theorem setup_le (hn : 1 ≤ N) (hg : generators A.basis ≤ N) :
    setup D A ≤ 16 * (N * size P)^2 := by
  let m := N * size P
  have ht : size P ≤ m := Nat.le_mul_of_pos_left _ hn
  have hv : Nat.card P ≤ size P := Nat.le_add_right _ _
  have hprep : prep D ≤ 7 * m^2 := by
    rw [prep_eq]
    refine (Nat.mul_le_mul (hv.trans ht)
      (Nat.add_le_add_left (Nat.mul_le_mul_left 4 ht) 3)).trans ?_
    nlinarith [Nat.le_self_pow (show 2 ≠ 0 by decide) m]
  rw [setup, ← Nat.card_eq_fintype_card, labels_length]
  have hl := load_le A hg
  have hc := (widths A hg).2
  have hm := Nat.le_self_pow (show 2 ≠ 0 by decide) m
  unfold m at *
  omega

theorem restrict_le (hn : 1 ≤ N) (hg : generators A.basis ≤ N) :
    restrictCost D A s ≤ 16 * (N * size P)^2 := by
  have := A.R.rel.finite
  let m := N * size P
  obtain ⟨hr,hc⟩ := widths A hg
  have ha : (active D A s).length ≤ m :=
    (List.length_filter_le _ _).trans (Elimination.rows_length.trans_le hr)
  have hb : (columns D A s).length ≤ m :=
    (List.length_filter_le _ _).trans ((labels_length D A).trans_le hc)
  have hv : 1 ≤ m := by
    have : Nonempty P := ⟨s⟩
    exact Nat.mul_pos hn (Nat.card_pos.trans_le (Nat.le_add_right _ _))
  have hcopy : (columns D A s).length * (2 + 3 * (active D A s).length) ≤ 5 * m^2 := by
    refine (Nat.mul_le_mul hb (Nat.add_le_add_left (Nat.mul_le_mul_left 3 ha) 2)).trans ?_
    nlinarith [Nat.le_self_pow (show 2 ≠ 0 by decide) m]
  rw [restrictCost, labels_length]
  have hm := Nat.le_self_pow (show 2 ≠ 0 by decide) m
  unfold m at *
  omega

end TopComb.TowerAncestry
