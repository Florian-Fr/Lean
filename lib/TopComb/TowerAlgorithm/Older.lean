module

public import TopComb.TowerAlgorithm.Cubic

/-!
# Columns strictly below a grade

The span of the earlier columns equals the radical of the target of a
graded surjection. This gives the first pass in Reduce, where columns
born at the current grade come after all strictly earlier columns.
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

variable {Y : Diagram P k} (A : Grading X) (f : X ⟶ Y) (s : P)

/-- Labels of the inherited columns. -/
abbrev Earlier := {e // A.birth e < s}

/-- A column of the matrix at s whose grade lies strictly below s. -/
def value (i : Earlier A s) :=
  (f.app s).hom (A.columns.basis s ⟨i.val,i.property.le⟩)

/-- Earlier columns in any fixed row enumeration. -/
def older : List (Y.obj s) :=
  have := A.finite
  (rows (Earlier A s)).map (value A f s)

theorem older_length : (older A f s).length = Nat.card (Earlier A s) := by
  have := A.finite
  rw [older,List.length_map,rows_length]

theorem older_span (hf : Onto f) :
    Submodule.span k {x | x ∈ older A f s} = rad Y s := by
  have := A.finite
  let _ := Fintype.ofFinite (Earlier A s)
  have he : {x | x ∈ older A f s} = Set.range (value A f s) := by
    ext x
    simp [older,rows,Set.mem_range]
  rw [he,← map_rad hf s,rad_eq A,Submodule.map_iSup]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (le_iSup (fun i : Earlier A s =>
      (k ∙ A.columns.basis s ⟨i.val,i.property.le⟩).map (f.app s).hom) i)
      (Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self _))
  apply iSup_le
  intro i
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro y hy
  have he : y = A.columns.basis s ⟨i.val,i.property.le⟩ := hy
  subst y
  exact Submodule.subset_span ⟨i,rfl⟩

variable {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {ι : Type u} [Finite ι] (B : Basis ι k W)

/-- Computing pivots for the inherited span before processing the new
columns selects exactly the greedy basis modulo this span. -/
theorem retained (ι₀ : V →ₗ[k] W) (hinj : Function.Injective ι₀)
    (L K : List V) {M : Submodule k V} (h : Submodule.span k {x | x ∈ L} = M) :
    (run B (run B [] ι₀ L).pivots ι₀ K).kept = greedy M K := by
  rw [(invariant B _ _ _).2,final_kernel,h,action,LinearMap.id_comp,
    LinearMap.ker_eq_bot.mpr hinj,bot_sup_eq]

end Elimination

end TopComb.TowerAlgorithm
