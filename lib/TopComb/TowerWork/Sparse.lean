module

public import TopComb.TowerWork.InputSize

/-!
# Nonzero entries of graded matrices

Each column is stored only at its own birth. Entries are indexed by
global row labels. A first relation has at most two nonzero entries.
A forest solution has at most one per tree edge, and the column of
RelRel has at most one additional entry for its chord.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open scoped Classical

universe u

namespace TopComb.TowerWork

open TopComb.TowerBases TopComb.ForestResolution

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X Y Z : Diagram P k}

/-- Nonzero graded rows at a specified grade. -/
def rows (B : Grading Y) (s : P) (x : Y.obj s) : Set B.Labels :=
  {j | B.columns.coord s j x ≠ 0}

/-- The total number of nonzero entries in the graded matrix of a morphism. -/
def nnz (A : Grading X) (B : Grading Y) (f : X ⟶ Y) :=
  have := A.finite
  let _ := Fintype.ofFinite A.Labels
  ∑ i, (rows B (A.birth i) ((f.app _).hom (initial A i))).ncard

theorem per_column (A : Grading X) (B : Grading Y) (f : X ⟶ Y)
    {c : ℕ} (hc : ∀ i, (rows B (A.birth i) ((f.app _).hom (initial A i))).ncard ≤ c) :
    nnz A B f ≤ Nat.card A.Labels * c := by
  have := A.finite
  let _ := Fintype.ofFinite A.Labels
  refine (Finset.sum_le_sum fun i _ => hc i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

theorem dense (A : Grading X) (B : Grading Y) (f : X ⟶ Y) :
    nnz A B f ≤ Nat.card A.Labels * Nat.card B.Labels := by
  have := B.finite
  exact per_column A B f fun _ => Set.ncard_le_card _

theorem off_row (B : Grading Y) (s : P) (i : {l // s ∈ Set.Ici (B.birth l)})
    (j : B.Labels) (hne : j ≠ i.val) :
    B.columns.coord s j (B.columns.basis s i) = 0 := by
  by_cases h : B.birth j ≤ s
  · rw [B.columns.coord_of_mem h]
    rw [Basis.coord_apply, Basis.repr_self,Finsupp.single_apply]
    split
    · rename_i he
      exact (hne (congrArg Subtype.val he).symm).elim
    rfl
  rw [B.columns.coord_of_notMem h,LinearMap.zero_apply]

theorem first_entries (A : Presentation X) :
    nnz A.R.rel A.R.graded A.R.p ≤ Nat.card A.R.rel.Labels * 2 := by
  have := A.R.graded.finite
  apply per_column
  intro i
  have he : Edge (A.R.graded.columns.basis (A.R.rel.birth i))
      ((A.R.p.app _).hom (initial A.R.rel i)) := A.graphic.2.2 i
  rcases he with ⟨a,ha⟩ | ⟨a,b,_,hab⟩
  · rw [ha]
    refine (Set.ncard_le_ncard (t := {a.val}) ?_).trans (by simp)
    intro j hj
    exact by_contra fun h => hj (off_row _ _ _ j h)
  rw [hab]
  refine (Set.ncard_le_ncard (t := {a.val,b.val}) ?_).trans
    ((Set.ncard_insert_le _ _).trans (by simp))
  intro j hj
  by_contra h
  have hn : j ≠ a.val ∧ j ≠ b.val := by simpa using h
  apply hj
  rw [map_sub,off_row _ _ _ j hn.1,off_row _ _ _ j hn.2,sub_zero]

variable [Finite P] (A : Presentation X)

theorem solve_entries (s : P) (b : A.R.G.obj s) :
    (rows A.R.rel s (A.F.solve s b)).ncard ≤ generators A.basis := by
  have := A.R.rel.finite
  rw [generators_eq A.graphic]
  refine (Set.ncard_le_ncard (t := A.F.tree s) ?_).trans ?_
  · intro j hj
    exact by_contra fun h => hj (A.F.coefficient_zero h b)
  rw [← Nat.card_coe_set_eq]
  exact A.F.size A.R.graded s

theorem second_entries :
    nnz A.raw.syz A.raw.rel A.raw.q ≤ Nat.card A.raw.syz.Labels * (generators A.basis + 1) := by
  have := A.R.rel.finite
  apply per_column
  rintro ⟨s,e⟩
  change (rows A.R.rel s ((A.F.relRel.app s).hom
    (A.F.grade.columns.basis s ⟨⟨s,e⟩,le_rfl⟩)).val).ncard ≤ _
  rw [A.F.relRel_column]
  refine (Set.ncard_le_ncard (t := insert e.val (A.F.tree s)) ?_).trans
    ((Set.ncard_insert_le _ _).trans ?_)
  · intro j hj
    exact by_contra fun h => hj (A.F.support_cycle s e j h)
  rw [← Nat.card_coe_set_eq,generators_eq A.graphic]
  exact Nat.add_le_add_right (A.F.size A.R.graded s) _

theorem solved_entries (B : Grading Y) (f : Y ⟶ A.R.G) :
    nnz B A.R.rel (liftColumn B f A.F.solve) ≤ Nat.card B.Labels * generators A.basis := by
  apply per_column
  intro i
  rw [lift_initial]
  exact solve_entries A _ _

end TopComb.TowerWork
