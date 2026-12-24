module

public import TopComb.Nerve.FiberLemma
public import TopComb.Nerve.OrderComplex

/-!
# The fiber lemma for upper fibers

`TopComb.Nerve.exists_homotopyEquiv_orderComplexMap_of_ge`: an order-preserving map `f : P →o Q` to
a finite poset induces a homotopy equivalence of order complexes if the order complexes of the upper
fibers `{x | y ≤ f x}` are contractible. It follows from the lemma for the lower fibers
`{x | f x ≤ y}` (`TopComb.Nerve.exists_homotopyEquiv_orderComplexMap`), applied to the dual posets;
`orderComplexDualHomeomorph` is the homeomorphism between the realizations of the order complexes of
a poset and of its dual.

## References

* D. Quillen, *Homotopy properties of the poset of nontrivial p-subgroups of a group*, Adv. Math. 28
  (1978), Proposition 1.6.
-/

@[expose] public section

open AbstractSimplicialComplex PreAbstractSimplicialComplex
open TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap

namespace TopComb.Nerve

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

/-- The simplicial map of order complexes that is the identity map of `P` to its dual. -/
def orderComplexToDual (P : Type*) [PartialOrder P] [DecidableEq P] :
    SimplicialMap (orderComplex P).toPreAbstractSimplicialComplex
      (orderComplex Pᵒᵈ).toPreAbstractSimplicialComplex :=
  PaperLib.AbstractSimplicialComplex.orderComplexMapOfAntitone (OrderDual.toDual : P → Pᵒᵈ)
    (show Antitone (OrderDual.toDual : P → Pᵒᵈ) from fun _ _ h => h)

theorem coe_orderComplexToDual [DecidableEq P] :
    ⇑(orderComplexToDual P) = (OrderDual.toDual : P → Pᵒᵈ) :=
  PaperLib.AbstractSimplicialComplex.coe_orderComplexMapOfAntitone _ _

/-- The realizations of the order complexes of a poset and of its dual are homeomorphic, by the
identity on vertices. -/
noncomputable def orderComplexDualHomeomorph (P : Type*) [PartialOrder P] [DecidableEq P] :
    (orderComplex P).Realization ≃ₜ (orderComplex Pᵒᵈ).Realization where
  toFun := (orderComplexToDual P).realizationMap
  invFun := (PaperLib.AbstractSimplicialComplex.orderComplexMapOfAntitone
    (OrderDual.ofDual : Pᵒᵈ → P)
      (show Antitone (OrderDual.ofDual : Pᵒᵈ → P) from fun _ _ h => h)).realizationMap
  left_inv := realizationMap_orderComplexMapOfAntitone_comp _ _ _ _ fun _ => rfl
  right_inv := realizationMap_orderComplexMapOfAntitone_comp _ _ _ _ fun _ => rfl

/-- **The fiber lemma for upper fibers.** If the order complex of `{x | y ≤ f x}` is contractible
for every `y` in the finite poset `Q`, then the order-preserving map `f : P →o Q` induces a homotopy
equivalence of order complexes. -/
theorem exists_homotopyEquiv_orderComplexMap_of_ge [Finite Q] [DecidableEq P] [DecidableEq Q]
    (f : P →o Q) (hf : ∀ y : Q, ContractibleSpace (orderComplex {x : P // y ≤ f x}).Realization) :
    ∃ e : (orderComplex P).Realization ≃ₕ (orderComplex Q).Realization,
      e.toFun = (orderComplexMap f).realizationMap := by
  classical
  obtain ⟨e, he⟩ := exists_homotopyEquiv_orderComplexMap f.dual fun y => by
    let i : {x : P // OrderDual.ofDual y ≤ f x}ᵒᵈ ≃o {x : Pᵒᵈ // f.dual x ≤ y} :=
      { toFun := fun x => ⟨OrderDual.toDual (OrderDual.ofDual x).1, (OrderDual.ofDual x).2⟩
        invFun := fun x => OrderDual.toDual ⟨OrderDual.ofDual x.1, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    have := hf (OrderDual.ofDual y)
    exact ((orderComplexDualHomeomorph _).trans
      (orderComplexHomeomorphOfOrderIso i)).symm.contractibleSpace
  refine ⟨(orderComplexDualHomeomorph P).toHomotopyEquiv.trans
    (e.trans (orderComplexDualHomeomorph Q).symm.toHomotopyEquiv), ContinuousMap.ext fun x => ?_⟩
  change (orderComplexDualHomeomorph Q).symm (e.toFun (orderComplexDualHomeomorph P x)) = _
  rw [Homeomorph.symm_apply_eq, he]
  have key : (orderComplexMap f.dual).comp (orderComplexToDual P) =
      (orderComplexToDual Q).comp (orderComplexMap f) := by
    apply DFunLike.coe_injective
    simp only [PreAbstractSimplicialComplex.SimplicialMap.coe_comp, coe_orderComplexMap,
      coe_orderComplexToDual]
    rfl
  have h := congrArg (fun φ => PreAbstractSimplicialComplex.SimplicialMap.realizationMap φ x) key
  simp only [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp] at h
  exact h

end TopComb.Nerve
