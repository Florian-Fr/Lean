module

public import TopComb.TowerAncestry.Reach
public import TopComb.TowerAlgorithm.Principal

/-!
# Selecting the principal matrix indices

Each chord at a grade contributes a column, in the order of the
fundamental cycles. Emit these blocks in topological order and filter
the list using the bit table. The result contains precisely the earlier
columns followed by those born at the current grade.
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
    {X : Diagram P k} (D : Hasse P) (A : Presentation X)

theorem enumerated {α : Type u} [Finite α] {L : List α} (hn : L.Nodup) (h : ∀ i, i ∈ L) :
    L.Perm (Elimination.rows α) := by
  let _ := Fintype.ofFinite α
  apply (List.perm_ext_iff_of_nodup hn (show (Elimination.rows α).Nodup by
    simp [Elimination.rows, nodup_toList])).mpr
  intro i
  simp [h, Elimination.rows]

/-- Scan relation labels and keep the active rows. -/
def active (s : P) : List A.R.rel.Labels :=
  have := A.R.rel.finite
  (Elimination.rows A.R.rel.Labels).filter fun i => reach D (A.R.rel.birth i) s

theorem mem_active (s : P) (i : A.R.rel.Labels) :
    i ∈ active D A s ↔ A.R.rel.birth i ≤ s := by
  have := A.R.rel.finite
  simp [active, Elimination.rows, reach_iff]

/-- Selected rows as indices of Reduce. Subtype proofs store no data. -/
def rowIds (s : P) : List (Elimination.RowIndex A s) :=
  (active D A s).attachWith _ (fun i h => (mem_active D A s i).mp h)

theorem row_perm (s : P) :
    have := A.R.rel.finite
    (rowIds D A s).Perm (Elimination.rows (Elimination.RowIndex A s)) := by
  have := A.R.rel.finite
  refine enumerated ?_ ?_
  · rw [rowIds, List.nodup_attachWith]
    exact (show (Elimination.rows A.R.rel.Labels).Nodup by
      simp [Elimination.rows, nodup_toList]).filter _
  intro i
  rw [rowIds, List.mem_attachWith, mem_active]
  exact i.property

/-- Labels of the cycle columns at one grade in the visit order of Reduce.
The pivot routine visits the tail of `cycleList` first. -/
def block (s : P) : List A.F.grade.Labels :=
  have := A.R.rel.finite
  (Elimination.rows (A.F.chords s)).reverse.map (fun e => ⟨s,e⟩)

theorem mem_block (s : P) (i : A.F.grade.Labels) :
    i ∈ block A s ↔ A.F.grade.birth i = s := by
  have := A.R.rel.finite
  obtain ⟨t,e⟩ := i
  change _ ↔ t = s
  rw [block]
  refine List.mem_map.trans ?_
  constructor
  · rintro ⟨j,_,h⟩
    exact (Sigma.mk.inj h).1.symm
  rintro rfl
  exact ⟨e, by simp [Elimination.rows], rfl⟩

theorem block_unique (s : P) : (block A s).Nodup := by
  have := A.R.rel.finite
  apply List.Nodup.map _ (show (Elimination.rows (A.F.chords s)).reverse.Nodup by
    simp [Elimination.rows, nodup_toList])
  exact fun _ _ h => eq_of_heq (Sigma.mk.inj h).2

/-- All RelRel labels in the linear extension used by PiRep. -/
def labels : List A.F.grade.Labels :=
  (TowerOrder.sort D).1.reverse.flatMap (block A)

theorem mem_labels (i : A.F.grade.Labels) : i ∈ labels D A :=
  List.mem_flatMap.mpr ⟨_, (linear_extension D).1 _, (mem_block A _ i).mpr rfl⟩

theorem labels_unique : (labels D A).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun x _ => block_unique A x, ?_⟩
  refine (linear_extension D).2.imp ?_
  intro x y h
  refine List.disjoint_iff_ne.mpr ?_
  rintro i hi _ hj rfl
  exact h (le_of_eq (((mem_block A y _).mp hj).symm.trans ((mem_block A x _).mp hi)))

theorem labels_length : (labels D A).length = Nat.card A.F.grade.Labels := by
  have := A.F.grade.finite
  exact (enumerated (labels_unique D A) (mem_labels D A)).length_eq.trans
    (Elimination.rows_length)

variable (s : P)

/-- Restrict the principal columns to strictly earlier births. -/
def prior : List A.F.grade.Labels :=
  (labels D A).filter fun e => reach D (A.F.grade.birth e) s && decide (A.F.grade.birth e ≠ s)

theorem mem_prior (e : A.F.grade.Labels) : e ∈ prior D A s ↔ A.F.grade.birth e < s := by
  simp [prior, mem_labels, reach_iff, lt_iff_le_and_ne]

/-- Selected earlier columns as indices of Reduce. -/
def colIds : List (Elimination.Earlier A.F.grade s) :=
  (prior D A s).attachWith _ (fun i h => (mem_prior D A s i).mp h)

theorem col_perm :
    have := A.F.grade.finite
    (colIds D A s).Perm (Elimination.rows (Elimination.Earlier A.F.grade s)) := by
  have := A.F.grade.finite
  refine enumerated ?_ ?_
  · rw [colIds, List.nodup_attachWith]
    exact (labels_unique D A).filter _
  intro i
  rw [colIds, List.mem_attachWith, mem_prior]
  exact i.property

end TopComb.TowerAncestry
