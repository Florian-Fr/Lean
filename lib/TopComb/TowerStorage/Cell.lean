module

public import TopComb.TowerStorage.Batch
public import TopComb.TowerStorage.Addresses

/-!
# Simplex addresses at each grade

Using the same vertex IDs in all grades gives a unique address for
each simplex. A surviving arrival and the resident cell have the same
address exactly when the chain column is the indicated unit vector.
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

/-- The ID of a vertex in a single grade. -/
def vertex : V s ↪ Fin ((encode T lab).size + 1) where
  toFun v := Dictionary.index T lab (lab s v)
  inj' := fun x y h => (lab s).injective (Dictionary.index_inj T lab
    (Set.mem_iUnion.mpr ⟨s,x,rfl⟩) (Set.mem_iUnion.mpr ⟨s,y,rfl⟩) h)

/-- Address range for simplices of every dimension. -/
def space := ((encode T lab).size + 2) ^ width (encode T lab)

/-- The labeled vertex set written with integer IDs. -/
def digits (i : RealizationCell (T.K s) d) := i.val.val.image (vertex T lab s)

theorem fits (i : RealizationCell (T.K s) d) :
    (digits T lab s d i).card ≤ width (encode T lab) := by
  rw [digits,Finset.card_image_of_injective _ (vertex T lab s).injective]
  exact card_le_width T lab s i.val.property

/-- A collision-free address for each cell in a fixed grade. -/
def addr : RealizationCell (T.K s) d ↪ Fin (space T lab) where
  toFun i := Key.address _ (fits T lab s d i)
  inj' := by
    intro i j he
    exact Subtype.ext (Subtype.ext <| Finset.image_injective (vertex T lab s).injective
      ((Key.address_eq (fits T lab s d i) (fits T lab s d j)).mp he))

theorem input (i : RealizationCell (T.K s) d) (L : List (Fin ((encode T lab).size + 1)))
    (h : L.Nodup) (he : L.toFinset = digits T lab s d i) :
    (Key.encodeList L).1 = (addr T lab s d i).val ∧
      (Key.encodeList L).2 ≤ width (encode T lab)^2 + 4 * width (encode T lab) := by
  have hb := fits T lab s d i
  rw [← he,List.toFinset_card_of_nodup h] at hb
  obtain ⟨hp,hc⟩ := Key.encodeList_spec L h hb
  refine ⟨hp.trans ?_,hc⟩
  change Key.pack (L.toFinset.sort (· ≤ ·)) = Key.pack ((digits T lab s d i).sort (· ≤ ·))
  rw [he]

variable {s d} {t : P}

/-- Addresses of two cells agree across a covering edge after vertex replacement. -/
theorem arrival (h : s ⋖ t) (i : RealizationCell (T.K s) d) :
    ((i.val.val.image (lab s)).image (Events.lookup s t (encode T lab))).image
      (Dictionary.index T lab) = (i.val.val.image (T.transition h.le)).image (vertex T lab t) := by
  rw [Events.lookup_face T lab h,arrive_eq T lab h.le,Finset.image_image]
  rfl

theorem same (k : Type) [Field k] [CharP k 2] (h : s ⋖ t)
    (i : RealizationCell (T.K s) d) (j : RealizationCell (T.K t) d) :
    (i.val.val.image (T.transition h.le)).image (vertex T lab t) = digits T lab t d j ↔
      structureMap (T.chains k d) h.le (Finsupp.single i 1) = Finsupp.single j 1 := by
  rw [digits,Finset.image_injective (vertex T lab t).injective |>.eq_iff,
    ← Events.update_column k T lab h i j,Events.update,Events.replace_set,
    Events.lookup_face T lab h,arrive_eq T lab h.le]
  exact ((Finset.image_injective (lab t).injective).eq_iff).symm

end Cells

end TopComb.TowerStorage
