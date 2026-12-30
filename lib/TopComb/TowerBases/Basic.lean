module

public import TopComb.PosetTowers.Resolution

/-!
# Radicals of graded projective modules

Definitions 14 and 15 of Dey–Russold, arXiv:2505.08755. At a given grade the
radical of a projective module is precisely the span of the columns born
strictly below that grade.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open scoped Classical

universe u

namespace TopComb.TowerBases

variable {P : Type u} [PartialOrder P] {k : Type} [Field k]
variable {X Y Z : Diagram P k}

/-- Sum of the images from all strictly smaller grades. -/
def rad (X : Diagram P k) (s : P) : Submodule k (X.obj s) :=
  ⨆ (t : P) (h : t < s), LinearMap.range (structureMap X h.le)

/-- Cover condition on a morphism with graded projective source. -/
def Cover (f : X ⟶ Y) := Onto f ∧ ∀ s, LinearMap.ker (f.app s).hom ≤ rad X s

/-- Minimality through the second term, expressed by the cover criterion. -/
def Minimal (R : Resolution X) :=
  (∀ s, LinearMap.ker (R.α.app s).hom ≤ rad R.G s) ∧
  (∀ s, LinearMap.ker (R.p.app s).hom ≤ rad R.R s) ∧
  (∀ s, LinearMap.ker (R.q.app s).hom ≤ rad R.RR s)

theorem from_below {s t : P} (h : t < s) (x : X.obj t) :
    structureMap X h.le x ∈ rad X s :=
  (show LinearMap.range (structureMap X h.le) ≤ rad X s by
    unfold rad
    exact le_iSup_of_le t (le_iSup_of_le h le_rfl)) ⟨x,rfl⟩

theorem rad_le {s : P} {U : Submodule k (X.obj s)} :
    rad X s ≤ U ↔ ∀ (t : P) (h : t < s) (x : X.obj t), structureMap X h.le x ∈ U := by
  refine ⟨fun H t h x => H (from_below h x), fun H => ?_⟩
  refine iSup₂_le fun t h => ?_
  rintro _ ⟨x,rfl⟩
  exact H t h x

theorem grade_count (A : Grading X) (s : P) :
    finrank k (X.obj s) = Nat.card {i // A.birth i ≤ s} :=
  Module.finrank_eq_nat_card_basis (A.columns.basis s)

theorem rad_eq (A : Grading X) (s : P) :
    rad X s = ⨆ i : {i // A.birth i < s}, k ∙ (A.columns.basis s ⟨i.val,i.property.le⟩) := by
  apply le_antisymm
  · refine rad_le.mpr fun t h x => A.columns.mem_of_gen_mem fun i hi => ?_
    have hs : A.birth i ≤ s := A.columns.mem_of_coord_ne_zero hi
    rw [A.columns.coord_structureMap h.le hs] at hi
    have ht : A.birth i ≤ t := A.columns.mem_of_coord_ne_zero hi
    rw [A.columns.gen_of_mem hs]
    exact (le_iSup (fun j : {i // A.birth i < s} =>
      k ∙ (A.columns.basis s ⟨j.val,j.property.le⟩)) ⟨i,ht.trans_lt h⟩ :
      k ∙ (A.columns.basis s ⟨i,hs⟩) ≤ _) (Submodule.mem_span_singleton_self _)
  · refine iSup_le fun ⟨i,hi⟩ => Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
    change A.columns.basis s ⟨i,hi.le⟩ ∈ _
    rw [← A.columns.map_basis_of_mem hi.le i le_rfl hi.le]
    exact from_below hi _

theorem coord_rad (A : Grading X) {s : P} (i : A.Labels) (hi : A.birth i = s) :
    rad X s ≤ LinearMap.ker (A.columns.coord s i) := by
  refine rad_le.mpr fun t h x => LinearMap.mem_ker.mpr ?_
  rw [A.columns.coord_structureMap h.le hi.le, A.columns.coord_of_notMem, LinearMap.zero_apply]
  exact show ¬ A.birth i ≤ t from hi ▸ h.not_ge

end TopComb.TowerBases
