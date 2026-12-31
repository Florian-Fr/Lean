module

public import TopComb.TowerStorage.Columns

/-!
# Reading both lifts from indexed scatter

The interpretation of a buffer takes each coordinate at the corresponding
global row number. With this interpretation the leaf solves read the actual
relation lift and the correction, for the same forest and edge order.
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

/-- Interpret the indexed buffer back in labelled coordinates. -/
def digest (A : Grading X) (u : Buffer k (Nat.card A.Labels)) : Register A :=
  have := A.finite
  ⟨Finsupp.equivFunOnFinite.symm (fun j => u.data[(number A j).val]),u.extra,
    (u.ticks - (Nat.card A.Labels + 2)) / 2⟩

theorem digest_eq (A : Grading X) (u : Buffer k (Nat.card A.Labels)) (r : Register A)
    (h : Buffer.Represents A u r) : digest A u = r := by
  have := A.finite
  obtain ⟨hc,he,hw⟩ := h
  have hq : Finsupp.equivFunOnFinite.symm (fun j => u.data[(number A j).val]) = r.coeff := by
    ext j
    exact hc j
  have ht : (u.ticks - (Nat.card A.Labels + 2)) / 2 = r.steps := by omega
  rw [digest,hq,he,ht]

namespace Columns

variable {A : Grading X} {B : Grading Y} {C : Grading Z}
    {f : X ⟶ Y} {g : Y ⟶ Z} {a b : ℕ}
    (D : Table A B f a) (E : Table B C g b)

/-- The demand read from the computed buffer. -/
def result (i : A.Labels) := digest C (column k (store D) (store E) (number A i))

theorem result_eq (i : A.Labels) : result D E i = D.demand E i :=
  digest_eq _ _ _ (column_spec D E i)

theorem extra_eq (i : A.Labels) :
    (column k (store D) (store E) (number A i)).extra =
      (D.demand E i).coeff.sum (fun _ x => x) :=
  (column_spec D E i).2.1.trans (D.demand_balanced E i)

variable [Finite P] {S : Segment P k} {U : Presentation S.R}
    {M : Presentation S.C} {W : Presentation S.L} (H : Tables S U M W a b)

theorem relation (i : M.R.rel.Labels) (L : List (Pivot W (M.R.rel.birth i)))
    (hL : Solves W (M.R.rel.birth i) L) :
    readout W _ L (result H.first H.outgoing i) =
      ((lifts S U M W).r.app _).hom (initial M.R.rel i) := by
  erw [result_eq]
  exact H.lift_relation i L hL

theorem correction (i : U.R.graded.Labels) (L : List (Pivot W (U.R.graded.birth i)))
    (hL : Solves W (U.R.graded.birth i) L) :
    readout W _ L (result H.incoming H.outgoing i) =
      ((corrected S U M W).θ.app _).hom (initial U.R.graded i) := by
  erw [result_eq]
  exact H.lift_correction i L hL

end Columns

end TopComb.TowerStorage
