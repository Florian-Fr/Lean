module

public import TopComb.FiniteSpaces.FreeFaces
public import TauCeti.AlgebraicTopology.SimplicialComplex.BingsHouse
public import TauCeti.AlgebraicTopology.SimplicialComplex.DunceHat
import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Cylinder.Endpoint

/-!
# Homotopically trivial finite spaces that are not contractible

For finite spaces, a weak homotopy equivalence need not be a homotopy equivalence. The examples of
Barmak and Minian are:

* `TopComb.FiniteSpaces.Wallet`: *the Wallet*, a space with 11 points. It collapses to a point
  (`weakCollapsesTo_wallet`), hence is homotopically trivial, but it has no beat points, and is not
  contractible (`not_contractibleSpace_wallet`).
* The spaces of faces of the dunce hat and of Bing's house with two rooms. These complexes are
  contractible and have no free faces. Hence their spaces of faces are homotopically trivial, not
  contractible, and do not even have weak points (`forall_not_isWeakPoint_faces_dunceHat`,
  `forall_not_isWeakPoint_faces_bingsHouse`). Nevertheless they are simply equivalent to a point
  (`simplyEquivalent_face_dunceHat`, `simplyEquivalent_face_bingsHouse`), so a sequence of
  additions and removals of weak points that leads to a point has to begin with an addition.

The complexes are `TauCeti.dunceHat`, with 8 vertices, and `TauCeti.bingsHouse`, with 11 vertices.
That the dunce hat is simply equivalent to a point uses that the product of the dunce hat with an
interval is collapsible (`TauCeti.collapsible_orderedCylinder_dunceHat`).

The Wallet is given by a table of its order relation, and its beat points and its weak point are
computed by the kernel.

## References

* J. A. Barmak and E. G. Minian, *Simple homotopy types and finite spaces*, arXiv:math/0611158,
  Example 3.3 and Section 3.
-/

@[expose] public section

open Set TauCeti TauCeti.PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
  AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.SetLike

namespace TopComb.FiniteSpaces

/-! ### Certificates for the removal of beat points -/

section Certificates

variable {X : Type*} [PartialOrder X] [DecidableEq X] [DecidableLE X] [DecidableLT X]

/-- A decidable form of the definition of beat points of finite sets. -/
def IsBeatPointIn (S : Finset X) (x : X) : Prop :=
  x ∈ S ∧ ((∃ a ∈ S, a < x ∧ ∀ y ∈ S, y < x → y ≤ a) ∨ ∃ a ∈ S, x < a ∧ ∀ y ∈ S, x < y → a ≤ y)

instance (S : Finset X) (x : X) : Decidable (IsBeatPointIn S x) :=
  inferInstanceAs (Decidable (_ ∧ _))

omit [DecidableEq X] [DecidableLE X] [DecidableLT X] in
theorem isBeatPointIn_iff {S : Finset X} {x : X} :
    IsBeatPointIn S x ↔ IsBeatPoint (S : Set X) x := by
  constructor
  · rintro ⟨hx, ⟨a, ha, hax, h⟩ | ⟨a, ha, hax, h⟩⟩
    · exact Or.inl ⟨hx, a, ⟨ha, hax⟩, fun y hy => h y hy.1 hy.2⟩
    · exact Or.inr ⟨hx, a, ⟨ha, hax⟩, fun y hy => h y hy.1 hy.2⟩
  · rintro (⟨hx, a, ⟨ha, hax⟩, h⟩ | ⟨hx, a, ⟨ha, hax⟩, h⟩)
    · exact ⟨hx, Or.inl ⟨a, ha, hax, fun y hy hyx => h ⟨hy, hyx⟩⟩⟩
    · exact ⟨hx, Or.inr ⟨a, ha, hax, fun y hy hyx => h ⟨hy, hyx⟩⟩⟩

/-- The elements of the list can be removed from `S`, one after the other, as beat points. -/
def IsBeatOrder : Finset X → List X → Prop
  | _, [] => True
  | S, x :: l => IsBeatPointIn S x ∧ IsBeatOrder (S.erase x) l

instance decidableIsBeatOrder : ∀ (S : Finset X) (l : List X), Decidable (IsBeatOrder S l)
  | _, [] => inferInstanceAs (Decidable True)
  | S, x :: l =>
    have := decidableIsBeatOrder (S.erase x) l
    inferInstanceAs (Decidable (_ ∧ _))

omit [DecidableLE X] [DecidableLT X] in
/-- A list of beat points gives a strong collapse. -/
theorem IsBeatOrder.strongCollapsesTo {S : Finset X} {l : List X} (h : IsBeatOrder S l) :
    StrongCollapsesTo (S : Set X) ((l.foldl Finset.erase S : Finset X) : Set X) := by
  induction l generalizing S with
  | nil => exact .refl _
  | cons x l ih =>
    refine (StrongCollapsesTo.single (isBeatPointIn_iff.1 h.1)).trans ?_
    rw [← Finset.coe_erase]
    exact ih h.2

end Certificates

/-! ### The Wallet -/

/-- **The Wallet** of Barmak and Minian (arXiv:math/0611158, Example 3.3), a poset with 11 elements:
three minimal elements `0, 1, 2`, four elements `3, 4, 5, 6` in the middle, and four maximal
elements `7, 8, 9, 10`. -/
def Wallet : Type := Fin 11

namespace Wallet

instance : DecidableEq Wallet := inferInstanceAs (DecidableEq (Fin 11))

instance : Fintype Wallet := inferInstanceAs (Fintype (Fin 11))

/-- The set of the elements that are at most `i`. -/
def lower : Fin 11 → List (Fin 11) :=
  ![[0], [1], [2], [3, 0, 1], [4, 0, 1], [5, 1, 2], [6, 1, 2],
    [7, 3, 4, 0, 1], [8, 3, 5, 0, 1, 2], [9, 4, 6, 0, 1, 2], [10, 5, 6, 1, 2]]

instance : PartialOrder Wallet where
  le x y := x ∈ lower y
  le_refl := by
    change ∀ x : Fin 11, x ∈ lower x
    decide
  le_trans := by
    change ∀ x y z : Fin 11, x ∈ lower y → y ∈ lower z → x ∈ lower z
    decide +kernel
  le_antisymm := by
    change ∀ x y : Fin 11, x ∈ lower y → y ∈ lower x → x = y
    decide

instance : DecidableLE Wallet := inferInstanceAs (∀ x y : Fin 11, Decidable (x ∈ lower y))

instance : DecidableLT Wallet := decidableLTOfDecidableLE

/-- The Wallet as a finite `T₀` space: the open sets are the lower sets. -/
instance : TopologicalSpace Wallet := Topology.lowerSet Wallet

instance : Topology.IsLowerSet Wallet := ⟨rfl⟩

/-- The element with the number `i`. -/
def pt (i : Fin 11) : Wallet := i

end Wallet

open Wallet

/-- The Wallet has no beat points. -/
theorem not_isBeatPoint_wallet (x : Wallet) : ¬ IsBeatPoint univ x := by
  have h : ∀ x : Wallet, ¬ IsBeatPointIn Finset.univ x := by decide +kernel
  rw [← Finset.coe_univ, ← isBeatPointIn_iff]
  exact h x

/-- The maximal element `9` is a weak point of the Wallet: the elements below it form a contractible
space. -/
theorem isWeakPoint_wallet : IsWeakPoint univ (pt 9) := by
  refine Or.inl ⟨mem_univ _, pt 1, ?_⟩
  have h : IsBeatOrder (Finset.univ.filter (· < pt 9)) [pt 0, pt 2, pt 4, pt 6] := by decide +kernel
  have h' : [pt 0, pt 2, pt 4, pt 6].foldl Finset.erase
      (Finset.univ.filter (· < pt 9)) = {pt 1} := by decide +kernel
  have := h.strongCollapsesTo
  rw [h'] at this
  simpa using this

/-- **The Wallet collapses to a point**: remove the weak point `9`, and then beat points. -/
theorem weakCollapsesTo_wallet : WeakCollapsesTo univ {pt 1} := by
  refine (WeakCollapsesTo.single isWeakPoint_wallet).trans ?_
  have h : IsBeatOrder (Finset.univ.erase (pt 9))
      [pt 4, pt 7, pt 0, pt 3, pt 6, pt 10, pt 2, pt 5, pt 8] := by decide +kernel
  have h' : [pt 4, pt 7, pt 0, pt 3, pt 6, pt 10, pt 2, pt 5, pt 8].foldl Finset.erase
      (Finset.univ.erase (pt 9)) = {pt 1} := by decide +kernel
  have := h.strongCollapsesTo
  rw [h', Finset.coe_erase, Finset.coe_univ, Finset.coe_singleton] at this
  exact this.weakCollapsesTo (toFinite _)

/-- **The Wallet is not contractible** (arXiv:math/0611158, Example 3.3). -/
theorem not_contractibleSpace_wallet : ¬ ContractibleSpace Wallet := by
  intro hc
  have h : ContractibleSpace (univ : Set Wallet) := (Homeomorph.Set.univ _).contractibleSpace
  obtain ⟨x, hx⟩ := exists_isBeatPoint_of_contractibleSpace (toFinite univ) h
    ⟨pt 0, mem_univ _, pt 1, mem_univ _, by decide⟩
  exact not_isBeatPoint_wallet x hx

/-- **The Wallet is homotopically trivial** (arXiv:math/0611158, Example 3.3): the map to a point is
a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_const_wallet :
    (ContinuousMap.const Wallet PUnit.unit.{1}).IsWeakHomotopyEquivalence :=
  weakCollapsesTo_wallet.isWeakHomotopyEquivalence_const

/-- **There is a finite `T₀` space that is homotopically trivial and not contractible.** So weakly
homotopy equivalent finite spaces need not be homotopy equivalent. -/
theorem exists_not_contractibleSpace : ∃ (X : Type) (_ : TopologicalSpace X), Finite X ∧ T0Space X ∧
    (ContinuousMap.const X PUnit.unit.{1}).IsWeakHomotopyEquivalence ∧ ¬ ContractibleSpace X :=
  ⟨Wallet, inferInstance, inferInstance, t0Space_of_partialOrder,
    isWeakHomotopyEquivalence_const_wallet, not_contractibleSpace_wallet⟩

/-! ### The dunce hat and Bing's house -/

/-- The space of faces of the dunce hat has no weak points. -/
theorem forall_not_isWeakPoint_faces_dunceHat (σ : Finset (Fin 8)) :
    ¬ IsWeakPoint dunceHat.toPreAbstractSimplicialComplex.faces σ := fun h =>
  let ⟨_, _, h'⟩ := exists_isFreePair_of_isWeakPoint finite_faces_dunceHat h
  not_isFreePair_dunceHat _ _ h'

/-- The space of faces of Bing's house has no weak points. -/
theorem forall_not_isWeakPoint_faces_bingsHouse (σ : Finset (Fin 11)) :
    ¬ IsWeakPoint bingsHouse.toPreAbstractSimplicialComplex.faces σ := fun h =>
  let ⟨_, _, h'⟩ := exists_isFreePair_of_isWeakPoint finite_faces_bingsHouse h
  not_isFreePair_bingsHouse _ _ h'

/-- A complex with two vertices has at least two faces. -/
theorem nontrivial_face {ι : Type*} (K : AbstractSimplicialComplex ι) [Nontrivial ι] :
    Nontrivial (Face K.toPreAbstractSimplicialComplex) := by
  obtain ⟨v, w, h⟩ := exists_pair_ne ι
  exact ⟨⟨{v}, K.singleton_mem v⟩, ⟨{w}, K.singleton_mem w⟩, fun e =>
    h (Finset.singleton_injective (congrArg Subtype.val e))⟩

/-- **The space of faces of the dunce hat is homotopically trivial and not contractible**, in the
topology whose open sets are the lower sets. -/
theorem face_dunceHat :
    let _ : TopologicalSpace (Face dunceHat.toPreAbstractSimplicialComplex) := Topology.lowerSet _
    (ContinuousMap.const (Face dunceHat.toPreAbstractSimplicialComplex)
      PUnit.unit.{1}).IsWeakHomotopyEquivalence ∧
      ¬ ContractibleSpace (Face dunceHat.toPreAbstractSimplicialComplex) := by
  intro t
  have : Topology.IsLowerSet (Face dunceHat.toPreAbstractSimplicialComplex) := ⟨rfl⟩
  have := contractibleSpace_realization_dunceHat
  have := nontrivial_face dunceHat
  exact ⟨isWeakHomotopyEquivalence_const_face finite_faces_dunceHat,
    not_contractibleSpace_face finite_faces_dunceHat not_isFreePair_dunceHat⟩

/-- **The space of faces of Bing's house is homotopically trivial and not contractible**, in the
topology whose open sets are the lower sets. -/
theorem face_bingsHouse :
    let _ : TopologicalSpace (Face bingsHouse.toPreAbstractSimplicialComplex) := Topology.lowerSet _
    (ContinuousMap.const (Face bingsHouse.toPreAbstractSimplicialComplex)
      PUnit.unit.{1}).IsWeakHomotopyEquivalence ∧
      ¬ ContractibleSpace (Face bingsHouse.toPreAbstractSimplicialComplex) := by
  intro t
  have : Topology.IsLowerSet (Face bingsHouse.toPreAbstractSimplicialComplex) := ⟨rfl⟩
  have := contractibleSpace_realization_bingsHouse
  have := nontrivial_face bingsHouse
  exact ⟨isWeakHomotopyEquivalence_const_face finite_faces_bingsHouse,
    not_contractibleSpace_face finite_faces_bingsHouse not_isFreePair_bingsHouse⟩

/-- A complex whose cylinder is collapsible has the simple homotopy type of a point. -/
theorem sameSimpleHomotopyType_point_of_collapsible_orderedCylinder {ι : Type*} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (hK : K.faces.Finite)
    (h : Collapsible K.orderedCylinder.toPreAbstractSimplicialComplex) (v : ι) :
    SameSimpleHomotopyType K.toPreAbstractSimplicialComplex (point v) :=
  ((SameSimpleHomotopyType.map hK (Prod.mk_left_injective (1 : Fin 2))).trans
    (SameSimpleHomotopyType.of_collapsesTo h.finite_faces
      (K.collapsesTo_orderedCylinder_one hK)).symm).trans (.of_collapsible h (.point v))

/-- The space of faces of a point is a point. -/
theorem simplyEquivalent_face_point {ι : Type*} (v : ι) :
    SimplyEquivalent (Face (point v)) PUnit := by
  have : Unique (Face (point v)) :=
    ⟨⟨⟨{v}, mem_point.2 rfl⟩⟩, fun σ => Subtype.ext (mem_point.1 σ.2)⟩
  exact .of_orderIso (OrderIso.ofUnique _ _)

/-- **The space of faces of the dunce hat is simply equivalent to a point**, although it has no weak
points. -/
theorem simplyEquivalent_face_dunceHat :
    SimplyEquivalent (Face dunceHat.toPreAbstractSimplicialComplex) PUnit :=
  (simplyEquivalent_face_of_sameSimpleHomotopyType
    (sameSimpleHomotopyType_point_of_collapsible_orderedCylinder dunceHat finite_faces_dunceHat
      collapsible_orderedCylinder_dunceHat 0)).trans (simplyEquivalent_face_point 0)

/-- **The space of faces of Bing's house is simply equivalent to a point**, although it has no weak
points. -/
theorem simplyEquivalent_face_bingsHouse :
    SimplyEquivalent (Face bingsHouse.toPreAbstractSimplicialComplex) PUnit := by
  obtain ⟨K, hK, h⟩ := exists_collapsible_collapsesTo_bingsHouse
  exact (simplyEquivalent_face_of_sameSimpleHomotopyType
    ((SameSimpleHomotopyType.of_collapsesTo hK.finite_faces h).symm.trans
      (.of_collapsible hK (.point 0)))).trans (simplyEquivalent_face_point 0)

end TopComb.FiniteSpaces
