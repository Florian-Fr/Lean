module

public import TopComb.TowerStorage.Representatives

/-!
# Indexed retrieval for the Boundary routine

Each deleted face addresses a resident slot at the birth grade.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open TopComb.TowerBases TopComb.ForestResolution TopComb.TowerWork
open TopComb.TowerScatter TopComb.TowerEvents
open scoped Classical

universe u v w

namespace TopComb.TowerStorage

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X Y Z : Diagram P k}

namespace Cells

open TauCeti AbstractSimplicialComplex

variable {α : Type v} {V : P → Type u} [∀ x, LinearOrder (V x)] [∀ x, Finite (V x)]
    [Finite P] (T : Tower V) (lab : ∀ x, V x ↪ α) (s : P) (d : ℕ)

variable {T d} [CharP k 2] {A : Generators (T.chains k d)}
    (R : Representative (simplices k T d) A) (h : Vector ℕ (space T lab))

/-- One read of the active table for every deleted face. -/
def boundary (c : RealizationCell (T.K s) (d+1)) :=
  (Finset.univ : Finset (Fin (d+2))).toList.map (fun i => fetch lab s R h (c.face i))

theorem boundary_size (c : RealizationCell (T.K s) (d+1)) :
    (boundary lab s R h c).length ≤ width (encode T lab) := by
  rw [boundary,List.length_map,Finset.length_toList,Finset.card_univ,Fintype.card_fin]
  exact c.property ▸ card_le_width T lab s c.val.property

theorem boundary_value (c : RealizationCell (T.K s) (d+1)) :
    value A.graded s (boundary lab s R h c) =
      R.sectionMap s (((T.boundary k d).app s).hom (Finsupp.single c 1)) := by
  have hb : ((T.boundary k d).app s).hom (Finsupp.single c 1) =
      (((Finset.univ : Finset (Fin (d+2))).toList.map c.face).map
        ((simplices k T d).basis s)).sum := by
    change OrderedSimplicialChain.boundary k d (K := T.K s) (Finsupp.single c 1) =
      (((Finset.univ : Finset (Fin (d+2))).toList.map c.face).map
        (Finsupp.basisSingleOne (R := k))).sum
    rw [List.map_map,Finset.sum_map_toList,OrderedSimplicialChain.boundary_single]
    simp only [Function.comp_apply,CharTwo.neg_one_eq_one,one_pow,one_smul]
    rfl
  rw [hb,map_list_sum,value,boundary,List.map_map]
  erw [List.map_map,List.map_map]
  congr 2
  funext i
  simp only [Function.comp_apply,fetch_eq]
  exact (R.section_basis s (c.face i)).symm

end Cells

end TopComb.TowerStorage
