module

public import TopComb.TowerScatter.System
public import TopComb.TowerScatter.Scatter

/-!
# From scattered rows to the solved columns

Apply a leaf order on the retained forest directly to each register.
The result equals the column of the relation lift or correction used in
(16). The extra entry is redundant for the forest with its graveyard
row deleted.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open TopComb.TowerBases TopComb.ForestResolution TopComb.TowerWork
open scoped Classical

universe u

namespace TopComb.TowerScatter

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X Y Z : Diagram P k}

variable [Finite P] {S : Segment P k} {U : Presentation S.R} {M : Presentation S.C}
    {W : Presentation S.L} {a b : ℕ}

/-- The vector produced by running the leaf solver on one register. -/
def readout (A : Presentation X) (s : P) (L : List (Pivot A s))
    (r : Register A.R.graded) : A.R.R.obj s :=
  Finsupp.linearCombination k
    (fun e : A.F.tree s => ForestResolution.unit A.R.rel s e.val)
    (Leaf.solve (A.R.graded.columns.basis s) (matrix A s) L (vector A.R.graded s r))

namespace Tables

variable (H : Tables S U M W a b)

theorem demand_relation (i : M.R.rel.Labels) :
    vector W.R.graded (M.R.rel.birth i) (H.first.demand H.outgoing i) =
      (W.R.p.app _).hom (((lifts S U M W).r.app _).hom (initial M.R.rel i)) := by
  erw [Table.demand_vector,comp_val]
  exact ((lifts S U M W).lift_r _ _).symm

theorem demand_correction (i : U.R.graded.Labels) :
    vector W.R.graded (U.R.graded.birth i) (H.incoming.demand H.outgoing i) =
      (W.R.p.app _).hom (((corrected S U M W).θ.app _).hom (initial U.R.graded i)) := by
  erw [Table.demand_vector,comp_val]
  exact ((corrected S U M W).homotopy _ _).symm

/-- Lift 1(a–b) using the sparse product of the first relations and
the outgoing generator matrix. -/
theorem lift_relation (i : M.R.rel.Labels) (L : List (Pivot W (M.R.rel.birth i)))
    (hL : Solves W (M.R.rel.birth i) L) :
    readout W _ L (H.first.demand H.outgoing i) =
      ((lifts S U M W).r.app _).hom (initial M.R.rel i) := by
  have he := hL.2 _ ⟨_,(H.demand_relation i).symm⟩
  refine he.symm.trans ?_
  erw [Table.demand_vector]
  exact (lift_initial M.R.rel (M.R.p ≫ (lifts S U M W).e) W.F.solve i).symm

/-- Lift 2(a–b) using the sparse product of the two generator matrices. -/
theorem lift_correction (i : U.R.graded.Labels) (L : List (Pivot W (U.R.graded.birth i)))
    (hL : Solves W (U.R.graded.birth i) L) :
    readout W _ L (H.incoming.demand H.outgoing i) =
      ((corrected S U M W).θ.app _).hom (initial U.R.graded i) := by
  have he := hL.2 _ ⟨_,(H.demand_correction i).symm⟩
  refine he.symm.trans ?_
  erw [Table.demand_vector]
  exact (lift_initial U.R.graded ((lifts S U M W).d ≫ (lifts S U M W).e) W.F.solve i).symm

end Tables

end TopComb.TowerScatter
