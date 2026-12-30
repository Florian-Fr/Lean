module

public import TopComb.TowerAlgorithm.Older

/-!
# Reduction of the actual principal matrices

A column of RelRel is a vector in the kernel of the first differential.
Row operations use the original graded relation coordinates. No basis
of the kernel has to be computed.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open TopComb.TowerBases TopComb.ForestResolution TopComb.TowerWork
open TopComb.TowerScatter TopComb.TowerTraversal TopComb.TowerEvents
open scoped Classical

universe u

namespace TopComb.TowerAlgorithm

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X : Diagram P k}

namespace Elimination

variable [Finite P] (A : Presentation X) (s : P)

/-- Relation coordinates used to reduce the second matrix. -/
abbrev RowIndex := {e // s ∈ Set.Ici (A.R.rel.birth e)}

/-- Pivots obtained by processing the earlier columns. -/
def inherited :=
  have := A.R.rel.finite
  run (A.R.rel.columns.basis s) [] ((incl A.R.p).app s).hom
    (older A.F.grade A.F.relRel s)

/-- Process the current columns after the inherited ones. -/
def current :=
  have := A.R.rel.finite
  run (A.R.rel.columns.basis s) (inherited A s).pivots ((incl A.R.p).app s).hom
    (A.F.cycleList s)

/-- The retained columns index exactly the minimal second differential. -/
theorem selected :
    (current A s).kept = Set.range (A.F.reduce.value s) := by
  have := A.R.rel.finite
  have h := retained (A.R.rel.columns.basis s) ((incl A.R.p).app s).hom
    Subtype.val_injective _ (A.F.cycleList s) (older_span A.F.grade A.F.relRel s A.F.onto)
  refine h.trans ?_
  ext x
  constructor
  · intro hx
    exact ⟨⟨x,hx⟩,rfl⟩
  rintro ⟨⟨y,hy⟩,rfl⟩
  exact hy

/-- All old and new columns together fit in the unreduced matrix. -/
theorem column_count :
    (older A.F.grade A.F.relRel s).length + (A.F.cycleList s).length ≤
      Nat.card A.raw.syz.Labels := by
  have := A.R.rel.finite
  have := A.F.grade.finite
  let _ := Fintype.ofFinite (A.F.chords s)
  rw [older_length,Forest.cycleList,List.length_map,Finset.length_toList,
    Finset.card_univ,← Nat.card_eq_fintype_card,← Nat.card_sum]
  let f : Earlier A.F.grade s ⊕ A.F.chords s → A.F.grade.Labels :=
    Sum.elim Subtype.val (fun e => ⟨s,e⟩)
  change _ ≤ Nat.card A.F.grade.Labels
  refine Nat.card_le_card_of_injective f ?_
  rintro (x|x) (y|y) h
  · exact congrArg Sum.inl (Subtype.ext h)
  · exact ((show A.F.grade.birth x.val ≠ s from x.property.ne)
      (congrArg A.F.grade.birth h)).elim
  · exact ((show A.F.grade.birth y.val ≠ s from y.property.ne)
      (congrArg A.F.grade.birth h.symm)).elim
  exact congrArg Sum.inr (eq_of_heq (Sigma.mk.inj h).2)

/-- Cost of both pivot lists at a grade. -/
def workAt := (inherited A s).work + (current A s).work

theorem step_bound {N : ℕ} (hn : 1 ≤ N) (hg : generators A.basis ≤ N) :
    workAt A s ≤ 6*(N * size P)^3 := by
  have : Nonempty P := ⟨s⟩
  have := A.R.rel.finite
  have hP : 1 ≤ size P := Nat.card_pos.trans_le (Nat.le_add_right _ _)
  have hr : Nat.card (RowIndex A s) ≤ N * size P :=
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
      (A.bounds.1.trans (Nat.mul_le_mul hg (Nat.le_add_right _ _)))
  have hc := (column_count A s).trans (A.bounds.2.trans
    (Nat.mul_le_mul hg (show TowerSize.edges P ≤ size P from Nat.le_add_left _ _)))
  exact two_calls (A.R.rel.columns.basis s) ((incl A.R.p).app s).hom _ _
    (Nat.mul_pos hn hP) hr hc

end Elimination

end TopComb.TowerAlgorithm
