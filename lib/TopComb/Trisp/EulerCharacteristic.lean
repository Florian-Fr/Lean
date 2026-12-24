module

public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex
public import TopComb.AcyclicCat.Nerve

/-!
# The Euler characteristic of a trisp

The combinatorial Euler characteristic of a simplicial set with finitely many nondegenerate
simplices is the alternating sum `∑ (-1) ^ dim σ` over the nondegenerate simplices `σ`, and the
reduced Euler characteristic is `χ - 1`; it is `-1` for the empty simplicial set.

## Main definitions and results

* `TopComb.trispEulerChar`, `TopComb.reducedTrispEulerChar`;
* `TopComb.trispEulerChar_eq_of_iso`: isomorphic simplicial sets have the same Euler characteristic;
* `TopComb.trispEulerChar_nerve`: for a poset `P`, the Euler characteristic of the nerve is that of
  the order complex of `P`.
-/

@[expose] public noncomputable section

open CategoryTheory SSet AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex

universe u

namespace TopComb

/-- The **Euler characteristic** of a simplicial set: the alternating sum `∑ (-1) ^ dim σ` over the
nondegenerate simplices. It is `0` by convention if there are infinitely many of them. -/
def trispEulerChar (X : SSet.{u}) : ℤ := ∑ᶠ σ : X.N, (-1) ^ σ.dim

/-- The **reduced Euler characteristic** `χ - 1` of a simplicial set, where the empty simplex
contributes `-1`. -/
def reducedTrispEulerChar (X : SSet.{u}) : ℤ := trispEulerChar X - 1

theorem trispEulerChar_of_isEmpty (X : SSet.{u}) [IsEmpty X.N] : trispEulerChar X = 0 :=
  finsum_of_isEmpty _

/-- Isomorphic simplicial sets have the same Euler characteristic. -/
theorem trispEulerChar_eq_of_iso {X Y : SSet.{u}} (e : X ≅ Y) :
    trispEulerChar X = trispEulerChar Y :=
  finsum_eq_of_bijective _ (N.orderIsoOfIso e).bijective fun _ => rfl

/-- The nondegenerate simplices of the nerve of a poset are the faces of its order complex. -/
def nerveNEquivFace (P : Type u) [PartialOrder P] : (nerve P).N ≃
    TauCeti.SetLike.Face (orderComplex P).toPreAbstractSimplicialComplex :=
  (AcyclicCat.nerveNOrderIsoChains P).toEquiv.trans
    { toFun := fun s => ⟨s.2.2.1.toFinset, mem_orderComplex_iff.2
        ⟨by simpa using s.2.1, by simpa using s.2.2.2⟩⟩
      invFun := fun σ => ⟨σ.1, by simpa using (mem_orderComplex_iff.1 σ.2).1, σ.1.finite_toSet,
        (mem_orderComplex_iff.1 σ.2).2⟩
      left_inv := fun s => by simp
      right_inv := fun σ => by simp }

theorem coe_nerveNEquivFace {P : Type u} [PartialOrder P] (σ : (nerve P).N) :
    ((nerveNEquivFace P σ).1 : Set P) = Set.range σ.simplex.obj :=
  Set.Finite.coe_toFinset _

/-- A nondegenerate simplex of dimension `n` corresponds to a face with `n + 1` elements. -/
theorem card_nerveNEquivFace {P : Type u} [PartialOrder P] (σ : (nerve P).N) :
    (nerveNEquivFace P σ).1.card = σ.dim + 1 := by
  rw [← Set.ncard_coe_finset, coe_nerveNEquivFace, ← Set.image_univ, Set.ncard_image_of_injective _
    ((AcyclicCat.mem_nonDegenerate_iff_injective σ.simplex).1 σ.nonDegenerate),
    Set.ncard_univ, Nat.card_fin]

/-- The Euler characteristic of the nerve of a poset is the Euler characteristic of the order
complex. -/
theorem trispEulerChar_nerve (P : Type u) [PartialOrder P] :
    trispEulerChar (nerve P) = (orderComplex P).eulerChar := by
  rw [AbstractSimplicialComplex.eulerChar_def, PreAbstractSimplicialComplex.eulerChar_def]
  refine finsum_eq_of_bijective (nerveNEquivFace P) (nerveNEquivFace P).bijective fun σ => ?_
  rw [card_nerveNEquivFace, pow_succ, pow_succ]
  ring

theorem reducedTrispEulerChar_nerve (P : Type u) [PartialOrder P] :
    reducedTrispEulerChar (nerve P) = (orderComplex P).reducedEulerChar := by
  rw [reducedTrispEulerChar, trispEulerChar_nerve, reducedEulerChar_eq_sub_one]

end TopComb
