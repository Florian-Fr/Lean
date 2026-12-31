module

public import TopComb.TowerStorage.Boundary
import TauCeti.Data.Finset.Sort

/-!
# All boundary addresses in quadratic time in the simplex width

Sort the parent once. Each face is then obtained by deleting the specified
vertex ID. The remaining list is in canonical order even when the vertex
IDs were assigned in an order unrelated to the orientation.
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

/-- Erase one digit of the sorted parent list. -/
def erased (c : RealizationCell (T.K s) (d+1)) (i : Fin (d+2)) :=
  ((digits T lab s (d+1) c).sort (· ≤ ·)).erase (vertex T lab s (c.vertexEmbedding i))

theorem erased_eq (c : RealizationCell (T.K s) (d+1)) (i : Fin (d+2)) :
    erased T lab s d c i = (digits T lab s d (c.face i)).sort (· ≤ ·) := by
  rw [erased,digits,digits,RealizationCell.face_val,
    Finset.image_erase (vertex T lab s).injective,Finset.sort_erase]

theorem packed_face (c : RealizationCell (T.K s) (d+1)) (i : Fin (d+2)) :
    Key.pack (erased T lab s d c i) = (addr T lab s d (c.face i)).val := by
  rw [erased_eq]
  rfl

/-- A face address calculated from the parent. -/
def faceId (c : RealizationCell (T.K s) (d+1)) (i : Fin (d+2)) : Fin (space T lab) :=
  ⟨Key.pack (erased T lab s d c i),by
    rw [packed_face]
    exact Fin.isLt _⟩

variable {T d} [CharP k 2] {A : Generators (T.chains k d)}
    (R : Representative (simplices k T d) A) (h : Vector ℕ (space T lab))

theorem face_read (c : RealizationCell (T.K s) (d+1)) (i : Fin (d+2)) :
    (active lab s R h).get (faceId T lab s d c i) = some (R.rep s (c.face i)) := by
  have he : faceId T lab s d c i = addr T lab s d (c.face i) :=
    Fin.ext (packed_face T lab s d c i)
  rw [he,active_read]

/-- Sort once. For each face charge a scan with copying, radix packing and probing. -/
def faceCharge (c : RealizationCell (T.K s) (d+1)) :=
  let L := (digits T lab s (d+1) c).toList
  (Key.order L).2 + ∑ i : Fin (d+2),
    (3 * L.length + 4 * (erased T lab s d c i).length +
      (active lab s R h).probes (faceId T lab s d c i))

theorem face_charge_le (c : RealizationCell (T.K s) (d+1)) :
    let b := width (encode T lab)
    faceCharge lab s R h c ≤ 8 * b^2 + 5*b := by
  intro b
  let L := (digits T lab s (d+1) c).toList
  have hl : L.length ≤ b := by
    rw [Finset.length_toList]
    exact fits T lab s _ c
  have hd : d+2 ≤ b := by
    rw [← c.property]
    exact card_le_width T lab s c.val.property
  have hc (i : Fin (d+2)) (_ : i ∈ Finset.univ) :
      3 * L.length + 4 * (erased T lab s d c i).length +
          (active lab s R h).probes (faceId T lab s d c i) ≤ 7*b + 5 := by
    rw [erased_eq,Finset.length_sort]
    have ha : (digits T lab s d (c.face i)).card ≤ b := fits T lab s _ _
    have hp := (active lab s R h).probes_le (faceId T lab s d c i)
    omega
  have hw := Finset.sum_le_sum hc
  rw [Finset.sum_const,smul_eq_mul,Finset.card_univ,Fintype.card_fin] at hw
  exact (Nat.add_le_add ((Key.order_spec L).2.trans (Nat.pow_le_pow_left hl 2))
    (hw.trans (Nat.mul_le_mul_right _ hd))).trans_eq (by ring)

end Cells

end TopComb.TowerStorage
