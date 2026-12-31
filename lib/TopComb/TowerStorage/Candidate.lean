module

public import TopComb.TowerStorage.Arrival

/-!
# Computing candidate endpoints by address

The resident row of a live image is read using its packed integer key.
An image with repeated vertices uses the graveyard. The two row numbers
give the candidate column in the presentation scan.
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

variable {T s d} {t : P} [CharP k 2] {A : Generators (T.chains k d)}
    (R : Representative (simplices k T d) A) (h : Vector ℕ (space T lab))
    (e : s ⋖ t) (i : RealizationCell (T.K s) d)

/-- Look up the target by the address calculated from the collapse record. -/
def destination (t : P) : Option (Available A t) :=
  if (record T lab i t).live then
    let z := (Key.encodeList (imageIds T lab i t)).1
    if hz : z < space T lab then (active lab t R h).get ⟨z,hz⟩ else none
  else none

theorem destination_live (j : RealizationCell (T.K t) d)
    (he : structureMap (T.chains k d) e.le (Finsupp.single i 1) = Finsupp.single j 1) :
    destination lab R h i t = some (R.rep t j) := by
  have hl : (record T lab i t).live = true := by
    rw [← Bool.not_eq_false,record,Events.update_zero k T lab e i,he]
    exact ((simplices k T d).basis t).ne_zero j
  unfold destination
  rw [ite_eq_left hl]
  have ha := (image_id k T lab e i j he).1
  have hx : (Key.encodeList (imageIds T lab i t)).1 < space T lab :=
    ha.trans_lt (addr T lab t d j).isLt
  rw [dite_eq_left hx,show (⟨_,hx⟩ : Fin (space T lab)) = addr T lab t d j from Fin.ext ha]
  exact active_read lab t R h j

/-- Lift the source row number to the target grade, with zero denoting
the missing basis column for the graveyard endpoint. -/
def candidate (e : s ⋖ t) (i : RealizationCell (T.K s) d) : A.G.obj t :=
  A.graded.columns.basis t ⟨(R.rep s i).val,(R.rep s i).property.trans e.le⟩ -
    ((destination lab R h i t).map (A.graded.columns.basis t)).getD 0

theorem candidate_eq :
    candidate lab R h e i = (R.incoming e i).val := by
  rcases (simplices k T d).transition e.le i with hz | ⟨j,he⟩
  · have hn : (record T lab i t).live = false := (Events.update_zero k T lab e i).mpr hz
    have ha : destination lab R h i t = none := by
      simp [destination,hn]
    rw [candidate,ha,R.collapse e i hz,R.propagated e.le i]
    exact sub_zero _
  rw [candidate,destination_live lab R h e i j he,R.identify e i j he,R.propagated e.le i]
  rfl

end Cells

end TopComb.TowerStorage
