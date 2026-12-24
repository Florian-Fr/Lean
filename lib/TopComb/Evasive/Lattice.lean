module

public import TopComb.Evasive.MonotoneMap
public import Mathlib.Order.BoundedOrder.Lattice

/-!
# Noncomplemented lattices are nonevasive

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 13.3.2, pp. 240–242.

Let `L` be a finite lattice, `x` an element different from `⊥` and `⊤`, and `B` a set of elements
that contains all complements of `x` and only elements `y` with `x ⊔ y = ⊤`. The poset
`L ∖ (B ∪ {⊥, ⊤})` is the disjoint union of `U = {y | x ⊔ y ≠ ⊤}` and
`W = {y | x ⊔ y = ⊤, x ⊓ y ≠ ⊥}` (intersected with it).

* The points of `W` can be removed in increasing order. When `w` is removed, the remaining points
  below `w` are the points of `U` below `w`. This set is closed under the increasing map
  `y ↦ y ⊔ (x ⊓ w)` and contains `x ⊓ w`, so its order complex is nonevasive.
* `U` is closed under the increasing map `y ↦ y ⊔ x` and contains `x`, so its order complex is
  nonevasive.

This gives `TopComb.Nerve.isNonevasive_fullSub_of_sup_eq_top`; the dual statement is
`TopComb.Nerve.isNonevasive_fullSub_of_inf_eq_bot`. No induction over lattices is needed.
-/

@[expose] public section

open PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TopComb

namespace TopComb.Nerve

variable {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] {x : L} {B : Set L}

private theorem isNonevasive_fullSub_sup_ne_top_lt {w : L} (hw : x ⊔ w = ⊤) (hxw : x ⊓ w ≠ ⊥)
    (hx : x ≠ ⊤) : IsNonevasive (fullSub (orderComplex L).toPreAbstractSimplicialComplex
      {y | (y ≠ ⊥ ∧ x ⊔ y ≠ ⊤) ∧ y < w}) := by
  have hbot : ∀ y, y ⊔ x ⊓ w ≠ ⊥ := fun y h => hxw (sup_eq_bot_iff.1 h).2
  have hsup : ∀ y, x ⊔ (y ⊔ x ⊓ w) = x ⊔ y := fun y => by
    rw [sup_comm y, ← sup_assoc, sup_inf_self]
  have hlt : ∀ y ≤ w, x ⊔ y ≠ ⊤ → y < w := fun y hy h =>
    lt_of_le_of_ne hy fun e => h (e ▸ hw)
  refine isNonevasive_fullSub_of_increasing (Set.toFinite _) (ψ := fun y => y ⊔ x ⊓ w)
    (fun a _ b _ h => sup_le_sup_right h _) ?_ (fun y _ => le_sup_left) (c := x ⊓ w) ?_
    fun y _ => le_sup_right
  · rintro y ⟨⟨-, hy⟩, hyw⟩
    have hy' : x ⊔ (y ⊔ x ⊓ w) ≠ ⊤ := (hsup y).trans_ne hy
    exact ⟨⟨hbot y, hy'⟩, hlt _ (sup_le hyw.le inf_le_right) hy'⟩
  · have h : x ⊔ x ⊓ w ≠ ⊤ := by rwa [sup_inf_self]
    exact ⟨⟨hxw, h⟩, hlt _ inf_le_right h⟩

/-- **Lattices without the complements of an element.** Let `x` be an element of the finite lattice
`L`, different from `⊥` and `⊤`, and let `B` contain all complements of `x` and consist of elements
`y` with `x ⊔ y = ⊤`. Then the order complex of `L ∖ (B ∪ {⊥, ⊤})` is nonevasive. -/
theorem isNonevasive_fullSub_of_sup_eq_top (hbot : x ≠ ⊥) (htop : x ≠ ⊤)
    (hB : ∀ y, IsCompl x y → y ∈ B) (hB' : ∀ y ∈ B, x ⊔ y = ⊤) :
    IsNonevasive (fullSub (orderComplex L).toPreAbstractSimplicialComplex
      {y | y ≠ ⊥ ∧ y ≠ ⊤ ∧ y ∉ B}) := by
  have hU : IsNonevasive (fullSub (orderComplex L).toPreAbstractSimplicialComplex
      {y | y ≠ ⊥ ∧ x ⊔ y ≠ ⊤}) := by
    refine isNonevasive_fullSub_of_increasing (Set.toFinite _) (ψ := fun y => y ⊔ x)
      (fun a _ b _ h => sup_le_sup_right h _) ?_ (fun y _ => le_sup_left) (c := x)
      ⟨hbot, by rwa [sup_idem]⟩ fun y _ => le_sup_right
    rintro y ⟨-, hy⟩
    refine ⟨fun h => hbot (sup_eq_bot_iff.1 h).2, ?_⟩
    change x ⊔ (y ⊔ x) ≠ ⊤
    rwa [sup_comm y, ← sup_assoc, sup_idem]
  refine NEReducesTo.isNonevasive ?_ hU
  refine neReducesTo_fullSub_of_isNonevasive_lt_target ?_ (Set.toFinite _)
    (fun _ _ => Set.toFinite _) ?_
  · rintro y ⟨hy, hxy⟩
    exact ⟨hy, fun e => hxy (e ▸ sup_top_eq x), fun h => hxy (hB' y h)⟩
  · rintro w ⟨⟨hw, -, hwB⟩, hwU⟩
    have hw' : x ⊔ w = ⊤ := by_contra fun h => hwU ⟨hw, h⟩
    exact isNonevasive_fullSub_sup_ne_top_lt hw'
      (fun h => hwB (hB w (IsCompl.of_eq h hw'))) htop

/-- The dual statement: if `B` contains all complements of `x` and consists of elements `y` with
`x ⊓ y = ⊥`, the order complex of `L ∖ (B ∪ {⊥, ⊤})` is nonevasive. -/
theorem isNonevasive_fullSub_of_inf_eq_bot (hbot : x ≠ ⊥) (htop : x ≠ ⊤)
    (hB : ∀ y, IsCompl x y → y ∈ B) (hB' : ∀ y ∈ B, x ⊓ y = ⊥) :
    IsNonevasive (fullSub (orderComplex L).toPreAbstractSimplicialComplex
      {y | y ≠ ⊥ ∧ y ≠ ⊤ ∧ y ∉ B}) := by
  have h := isNonevasive_fullSub_of_sup_eq_top (L := Lᵒᵈ) (x := OrderDual.toDual x)
    (B := OrderDual.ofDual ⁻¹' B) htop hbot (fun y hy => hB _ hy.ofDual) fun y hy => hB' _ hy
  rw [← isNonevasive_fullSub_orderDual_iff]
  convert h using 2
  ext y
  exact and_left_comm

/-- If the element `x` of a finite lattice, different from `⊥` and `⊤`, has no complement, the order
complex of the lattice without `⊥` and `⊤` is nonevasive. -/
theorem isNonevasive_fullSub_of_forall_not_isCompl (hbot : x ≠ ⊥) (htop : x ≠ ⊤)
    (h : ∀ y, ¬ IsCompl x y) :
    IsNonevasive (fullSub (orderComplex L).toPreAbstractSimplicialComplex
      {y | y ≠ ⊥ ∧ y ≠ ⊤}) := by
  have h := isNonevasive_fullSub_of_sup_eq_top (B := ∅) hbot htop (fun y hy => (h y hy).elim)
    fun y hy => hy.elim
  simpa only [Set.mem_empty_iff_false, not_false_eq_true, and_true] using h

end TopComb.Nerve
