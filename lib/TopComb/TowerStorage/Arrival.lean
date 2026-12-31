module

public import TopComb.TowerStorage.Costs

/-!
# From a collapse record to an indexed target row

An image list is already expressed in the common vertex numbering.
For every live image, the computed integer address therefore retrieves
the representative of the simplex in the transition column.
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

variable {s d} {t : P} (e : s ⋖ t) (i : RealizationCell (T.K s) d)

/-- The record produced by vertex substitution, before any target lookup. -/
def record (t : P) := Events.update (encode T lab) s t (i.val.val.image (lab s))

/-- IDs of the substituted vertices. -/
def imageIds (t : P) := (record T lab i t).labels.map (Dictionary.index T lab)

theorem length_ids (t : P) : (imageIds T lab i t).length = d+1 := by
  rw [imageIds,List.length_map,record,Events.update,Events.replace_labels,
    List.length_map,Finset.length_toList,Finset.card_image_of_injective _ (lab s).injective]
  exact i.property

variable (k) [CharP k 2] (j : RealizationCell (T.K t) d)

theorem matching
    (he : structureMap (T.chains k d) e.le (Finsupp.single i 1) = Finsupp.single j 1) :
    (imageIds T lab i t).toFinset = digits T lab t d j := by
  rw [← (same T lab k e i j).mpr he,← arrival T lab e i,
    imageIds,record,Events.update,Events.replace_labels]
  ext z
  simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,Finset.mem_toList]

theorem image_id
    (he : structureMap (T.chains k d) e.le (Finsupp.single i 1) = Finsupp.single j 1) :
    (Key.encodeList (imageIds T lab i t)).1 = (addr T lab t d j).val ∧
      (Key.encodeList (imageIds T lab i t)).2 ≤
        width (encode T lab)^2 + 4 * width (encode T lab) := by
  let L := imageIds T lab i t
  have h := matching k T lab e i j he
  refine input T lab t d j _ ?_ h
  have hh : L.toFinset.card = L.length := by
    unfold L
    rw [h,digits,Finset.card_image_of_injective _ (vertex T lab t).injective,length_ids]
    exact j.property
  exact (Multiset.toFinset_card_eq_card_iff_nodup
    (m := (⟦L⟧ : Multiset (Fin ((encode T lab).size + 1))))).mp hh

end Cells

end TopComb.TowerStorage
