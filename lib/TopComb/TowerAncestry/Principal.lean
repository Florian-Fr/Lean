module

public import TopComb.TowerAncestry.Labels

/-!
# The columns in extension order

The columns selected by the reflexive reachability test have the
strictly earlier block as a prefix, followed by the current cycles.
Thus the list used at each vertex is precisely the restriction of
one common column ordering.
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

/-- Keep the columns whose birth can reach the target. -/
def columns : List A.F.grade.Labels :=
  (labels D A).filter fun i => reach D (A.F.grade.birth i) s

theorem mem_columns (i : A.F.grade.Labels) : i ∈ columns D A s ↔ A.F.grade.birth i ≤ s := by
  simp [columns, mem_labels, reach_iff]

theorem columns_split : columns D A s = prior D A s ++ block A s := by
  let p := fun i : A.F.grade.Labels => reach D (A.F.grade.birth i) s
  let q := fun i : A.F.grade.Labels => p i && decide (A.F.grade.birth i ≠ s)
  obtain ⟨hm,hp⟩ := linear_extension D
  obtain ⟨L,R,he⟩ := List.append_of_mem (hm s)
  rw [he] at hp
  have hL : (L.flatMap (block A)).filter p = (L.flatMap (block A)).filter q := by
    apply List.filter_congr
    intro i hi
    obtain ⟨x,hx,hi⟩ := List.mem_flatMap.mp hi
    have hn : A.F.grade.birth i ≠ s := fun e =>
      hp.rel_of_mem_append hx List.mem_cons_self
        (le_of_eq (e.symm.trans ((mem_block A x i).mp hi)))
    simp [q, hn]
  have hR (i) (hi : i ∈ R.flatMap (block A)) : ¬p i := by
    obtain ⟨x,hx,hi⟩ := List.mem_flatMap.mp hi
    have hn := (List.pairwise_cons.mp (List.pairwise_append.mp hp).2.1).1 x hx
    simpa [p, reach_iff, (mem_block A x i).mp hi] using hn
  have hR₁ := List.filter_eq_nil_iff.mpr hR
  have hR₂ : (R.flatMap (block A)).filter q = [] := by
    refine List.filter_eq_nil_iff.mpr ?_
    exact fun i hi he => hR i hi (Bool.and_eq_true_iff.mp he).1
  have hb₁ : (block A s).filter p = block A s := by
    apply List.filter_eq_self.mpr
    intro i hi
    simp [p, reach_iff, (mem_block A s i).mp hi]
  have hb₂ : (block A s).filter q = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi
    simp [q, (mem_block A s i).mp hi]
  change (labels D A).filter p = (labels D A).filter q ++ block A s
  simp only [labels, he, List.flatMap_append, List.flatMap_cons, List.filter_append, hL,
    hR₁, hR₂, hb₁, hb₂, List.append_nil]

/-- Store inherited columns in reverse order for the tail-first reducer. -/
def inherited : List ((ker A.R.p).obj s) :=
  ((colIds D A s).map (Elimination.value A.F.grade A.F.relRel s)).reverse

theorem inherited_perm :
    (inherited D A s).Perm (Elimination.older A.F.grade A.F.relRel s) :=
  List.reverse_perm _ |>.trans ((col_perm D A s).map _)

theorem inherited_span :
    Submodule.span k {x | x ∈ inherited D A s} = rad (ker A.R.p) s := by
  rw [show {x | x ∈ inherited D A s} =
      {x | x ∈ Elimination.older A.F.grade A.F.relRel s} from
        Set.ext fun x => (inherited_perm D A s).mem_iff]
  exact Elimination.older_span A.F.grade A.F.relRel s A.F.onto

/-- Pivots of the extension-ordered inherited columns. -/
def pivots :=
  have := A.R.rel.finite
  Elimination.run (A.R.rel.columns.basis s) [] ((incl A.R.p).app s).hom (inherited D A s)

/-- Reduce the last block using the inherited pivots. -/
def current :=
  have := A.R.rel.finite
  Elimination.run (A.R.rel.columns.basis s) (pivots D A s).pivots ((incl A.R.p).app s).hom
    (A.F.cycleList s)

theorem selected :
    (current D A s).kept = Set.range (A.F.reduce.value s) := by
  have := A.R.rel.finite
  refine (Elimination.retained (A.R.rel.columns.basis s) ((incl A.R.p).app s).hom
    Subtype.val_injective _ (A.F.cycleList s) (inherited_span D A s)).trans ?_
  rw [← Elimination.selected]
  exact (Elimination.retained (A.R.rel.columns.basis s) ((incl A.R.p).app s).hom
    Subtype.val_injective _ _ (Elimination.older_span A.F.grade A.F.relRel s A.F.onto)).symm

end TopComb.TowerAncestry
