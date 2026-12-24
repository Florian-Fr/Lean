module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Extension.Linear
public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Product.Homeomorph

/-!
# The order complex of a product of two posets

For finite posets `P` and `Q` the two projections of `P × Q` induce a homeomorphism from the
realization of the order complex of `P × Q` to the product of the realizations of the order
complexes of `P` and `Q` (`TopComb.Nerve.orderComplexProdHomeomorph`).

If the vertices of the order complexes are ordered by linear extensions of `P` and `Q`, then the
order complex of `P × Q` is the ordered product (staircase triangulation) of the two order
complexes, so the statement follows from the theorem on ordered products of simplicial complexes.

## References

* J. W. Walker, *Homotopy type and Euler characteristic of partially ordered sets*, European J.
  Combin. 2 (1981), 373–384.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex

namespace TopComb.Nerve

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

/-- Two comparable elements of a poset are in the same order in every linear extension. -/
theorem le_of_toLinearExtension_le {p q : P} (h : p ≤ q ∨ q ≤ p)
    (h' : toLinearExtension p ≤ toLinearExtension q) : p ≤ q := by
  rcases h with h | h
  · exact h
  · have : toLinearExtension p = toLinearExtension q :=
      le_antisymm h' (toLinearExtension.monotone h)
    exact le_of_eq this

/-- The order complex of a product of two posets is the ordered product of the two order
complexes, for linear extensions of the two posets. -/
theorem orderedProd_orderComplex :
    @AbstractSimplicialComplex.orderedProd (LinearExtension P) (LinearExtension Q) _ _
      (orderComplex P) (orderComplex Q) = orderComplex (P × Q) := by
  refine AbstractSimplicialComplex.ext (Set.ext fun (σ : Finset (P × Q)) => ?_)
  have hiff [DecidableEq P] [DecidableEq Q] : (σ.image Prod.fst ∈ orderComplex P ∧
      σ.image Prod.snd ∈ orderComplex Q ∧
      IsChain (fun x y : P × Q => toLinearExtension x.1 ≤ toLinearExtension y.1 ∧
        toLinearExtension x.2 ≤ toLinearExtension y.2) (σ : Set (P × Q))) ↔
      σ ∈ orderComplex (P × Q) := by
    constructor
    · rintro ⟨h₁, h₂, h⟩
      refine mem_orderComplex_iff.2 ⟨Finset.image_nonempty.1 (mem_orderComplex_iff.1 h₁).1, ?_⟩
      intro x hx y hy hxy
      have hfst := le_or_le_of_mem_orderComplex h₁ (Finset.mem_image_of_mem _ (Finset.mem_coe.1 hx))
        (Finset.mem_image_of_mem _ (Finset.mem_coe.1 hy))
      have hsnd := le_or_le_of_mem_orderComplex h₂ (Finset.mem_image_of_mem _ (Finset.mem_coe.1 hx))
        (Finset.mem_image_of_mem _ (Finset.mem_coe.1 hy))
      rcases h hx hy hxy with h | h
      · exact Or.inl ⟨le_of_toLinearExtension_le hfst h.1, le_of_toLinearExtension_le hsnd h.2⟩
      · exact Or.inr ⟨le_of_toLinearExtension_le hfst.symm h.1,
          le_of_toLinearExtension_le hsnd.symm h.2⟩
    · intro h
      obtain ⟨hne, hc⟩ := mem_orderComplex_iff.1 h
      refine ⟨mem_orderComplex_iff.2 ⟨hne.image _, ?_⟩, mem_orderComplex_iff.2 ⟨hne.image _, ?_⟩,
        fun x hx y hy hxy => ?_⟩
      · rw [Finset.coe_image]
        exact (OrderHom.fst : P × Q →o P).monotone.isChain_image hc
      · rw [Finset.coe_image]
        exact (OrderHom.snd : P × Q →o Q).monotone.isChain_image hc
      rcases hc hx hy hxy with h | h
      · exact Or.inl ⟨toLinearExtension.monotone h.1, toLinearExtension.monotone h.2⟩
      · exact Or.inr ⟨toLinearExtension.monotone h.1, toLinearExtension.monotone h.2⟩
  exact AbstractSimplicialComplex.mem_orderedProd_iff.trans
    (@hiff (inferInstanceAs (DecidableEq (LinearExtension P)))
      (inferInstanceAs (DecidableEq (LinearExtension Q))))

variable [DecidableEq P] [DecidableEq Q]

/-- The map from the realization of the order complex of `P × Q` to the product of the realizations
of the order complexes of `P` and `Q` that is given by the two projections. -/
def orderComplexProdMap :
    C((orderComplex (P × Q)).Realization, (orderComplex P).Realization ×
      (orderComplex Q).Realization) :=
  (orderComplexMap (OrderHom.fst : P × Q →o P)).realizationMap.prodMk
    (orderComplexMap (OrderHom.snd : P × Q →o Q)).realizationMap

theorem orderComplexProdMap_fst (z : (orderComplex (P × Q)).Realization) :
    (orderComplexProdMap z).1.1 = z.1.mapDomain Prod.fst := by
  change ((orderComplexMap (OrderHom.fst : P × Q →o P)).realizationMap z).1 = _
  rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, coe_orderComplexMap]
  rfl

theorem orderComplexProdMap_snd (z : (orderComplex (P × Q)).Realization) :
    (orderComplexProdMap z).2.1 = z.1.mapDomain Prod.snd := by
  change ((orderComplexMap (OrderHom.snd : P × Q →o Q)).realizationMap z).1 = _
  rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, coe_orderComplexMap]
  rfl

theorem orderComplexProdMap_bijective [Finite P] [Finite Q] :
    Function.Bijective (orderComplexProdMap (P := P) (Q := Q)) := by
  let K : AbstractSimplicialComplex (LinearExtension P) := orderComplex P
  let L : AbstractSimplicialComplex (LinearExtension Q) := orderComplex Q
  have hKL : K.orderedProd L = orderComplex (P × Q) := orderedProd_orderComplex
  have : Finite (LinearExtension P × LinearExtension Q) := inferInstanceAs (Finite (P × Q))
  have : Finite (Finset (LinearExtension P × LinearExtension Q)) :=
    have := Fintype.ofFinite (LinearExtension P × LinearExtension Q)
    inferInstance
  have hfin : (K.orderedProd L).faces.Finite := Set.toFinite _
  let e := K.orderedProdRealizationHomeomorph L hfin
  have hs : (standardGeometricComplex (orderComplex (P × Q))).space =
      (standardGeometricComplex (K.orderedProd L)).space := by rw [hKL]; rfl
  let c : (orderComplex (P × Q)).Realization ≃ (K.orderedProd L).Realization :=
    { toFun z := ⟨z.1, hs.le z.2⟩
      invFun z := ⟨z.1, hs.ge z.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  have h : (orderComplexProdMap (P := P) (Q := Q) : _ → _) = e ∘ c := by
    funext z
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · refine (orderComplexProdMap_fst z).trans (Eq.symm ?_)
      exact (congrArg (fun q => q.1.1) (K.orderedProdRealizationHomeomorph_apply L hfin _)).trans
        (K.orderedProdRealizationMap_fst_val L (c z))
    · refine (orderComplexProdMap_snd z).trans (Eq.symm ?_)
      exact (congrArg (fun q => q.2.1) (K.orderedProdRealizationHomeomorph_apply L hfin _)).trans
        (K.orderedProdRealizationMap_snd_val L (c z))
  rw [h]
  exact e.bijective.comp c.bijective

variable (P Q) in
/-- **The order complex of a product.** For finite posets `P` and `Q`, the projections induce a
homeomorphism `|Δ(P × Q)| ≃ |Δ(P)| × |Δ(Q)|`. -/
def orderComplexProdHomeomorph [Finite P] [Finite Q] : (orderComplex (P × Q)).Realization ≃ₜ
    (orderComplex P).Realization × (orderComplex Q).Realization :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective orderComplexProdMap orderComplexProdMap_bijective)
    orderComplexProdMap.continuous

@[simp] theorem orderComplexProdHomeomorph_apply [Finite P] [Finite Q]
    (z : (orderComplex (P × Q)).Realization) :
    orderComplexProdHomeomorph P Q z = orderComplexProdMap z := rfl

end TopComb.Nerve
