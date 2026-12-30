module

public import TopComb.TowerWork.Visits
public import TopComb.TowerBases.TreeSolve

/-!
# Charging the forest systems used in RelRel and Lift

The same leaf order works for all right hand sides at a grade. This
identifies the solver used in the block matrices with the leaf algorithm
on its required domain, the image of the first differential.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open scoped Classical

universe u

namespace TopComb.TowerWork

open TopComb.TowerBases TopComb.ForestResolution

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X : Diagram P k}
variable [Finite P] (A : Presentation X)

open TopComb.TowerBases.Leaf

/-- A row pivot and a retained edge label at the given grade. -/
abbrev Pivot (s : P) := Available A.R.toGenerators s × A.F.tree s

/-- The local incidence columns of the selected forest. -/
def matrix (s : P) (e : A.F.tree s) := column A.R.rel A.R.p s e.val

/-- Operation count for the degree queue and leaf substitutions. -/
def cost (s : P) (L : List (Pivot A s)) :=
  have := A.R.graded.finite
  have := A.R.rel.finite
  let _ := Fintype.ofFinite {a // s ∈ Set.Ici (A.R.graded.birth a)}
  let _ := Fintype.ofFinite (A.F.tree s)
  Leaf.work (A.R.graded.columns.basis s) (matrix A s) L

/-- Correctness for all the right hand sides used at this grade. -/
def Solves (s : P) (L : List (Pivot A s)) :=
  have := A.R.rel.finite
  let _ := Fintype.ofFinite (A.F.tree s)
  Schedule (A.R.graded.columns.basis s) (matrix A s) Finset.univ L ∧
    ∀ b ∈ LinearMap.range (A.R.p.app s).hom,
      A.F.solve s b = Finsupp.linearCombination k
        (fun e : A.F.tree s => ForestResolution.unit A.R.rel s e.val)
        (Leaf.solve (A.R.graded.columns.basis s) (matrix A s) L b)

theorem tree_solver (s : P) :
    ∃ L, Solves A s L ∧ cost A s L ≤ 10 * generators A.basis := by
  have := A.R.graded.finite
  have := A.R.rel.finite
  let _ := Fintype.ofFinite {a // s ∈ Set.Ici (A.R.graded.birth a)}
  let _ := Fintype.ofFinite (A.F.tree s)
  have hi : LinearIndependent k (matrix A s) := A.F.indep s
  have he (e : A.F.tree s) : Edge (A.R.graded.columns.basis s) (matrix A s e) := by
    rw [matrix,column,unit_eq _ (A.F.tree_present e.property)]
    exact edge_at_grade A.graphic.2.2 _
  obtain ⟨L,hL,hc,hs⟩ := tree_coordinates _ _ hi he (A.F.solve s)
    (fun e => ForestResolution.unit A.R.rel s e.val) (fun e => A.F.solve_column e.property)
  refine ⟨L,⟨hL,fun b hb => hs b ?_⟩,hc.trans ?_⟩
  · have hh := A.F.full s hb
    rw [Set.image_eq_range] at hh
    exact hh
  · rw [generators_eq A.graphic,← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]
    have h₁ : Nat.card {a // s ∈ Set.Ici (A.R.graded.birth a)} ≤ Nat.card A.R.graded.Labels :=
      Nat.card_le_card_of_injective _ Subtype.val_injective
    have h₂ := A.F.size A.R.graded s
    omega

end TopComb.TowerWork
