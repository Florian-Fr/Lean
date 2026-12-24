module

public import TopComb.AcyclicCat.HallTheorem
public import TopComb.Nerve.PosetProduct
public import TopComb.Trisp.OfComplex

/-!
# Chapter 10, Section 5: The topology of the product of two posets

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 10.5, pp. 169–170.

This file contains Theorem 10.21 for posets. The order complex of a poset `P` is `orderComplex P`,
and a point of its realization is given by its barycentric coordinates, a finitely supported
function on `P`. The product of the realizations has the product topology. For arbitrary posets the
map given by the two projections is a continuous bijection; for finite posets it is a
homeomorphism.
-/

@[expose] public section

open CategoryTheory TopComb TopComb.AcyclicCat TopComb.Nerve AbstractSimplicialComplex
open TauCeti.AbstractSimplicialComplex (orderComplex)
open scoped Simplicial

universe u

namespace CombinatorialAlgebraicTopology

variable (P Q : Type*) [PartialOrder P] [PartialOrder Q]

/-- **Theorem 10.21** (p. 169) for arbitrary posets `P` and `Q`: the two projections of `P × Q`
induce a continuous bijection from `Δ(P × Q)` to `Δ(P) × Δ(Q)`. The weight of a pair `(p, q)` goes
to `p` and to `q`. So the map is linear on every closed simplex, and it maps the closed simplex of a
chain of pairs into the product of the closed simplices of its two projections. -/
theorem theorem_10_21_posets :
    ∃ f : C((orderComplex (P × Q)).Realization,
        (orderComplex P).Realization × (orderComplex Q).Realization),
      Function.Bijective f ∧ ∀ z,
        (f z).1.1 = z.1.mapDomain Prod.fst ∧ (f z).2.1 = z.1.mapDomain Prod.snd := by
  classical
  exact ⟨orderComplexProdMap, orderComplexProdMap_bijective_of_poset, fun z =>
    ⟨orderComplexProdMap_fst z, orderComplexProdMap_snd z⟩⟩

/-- **Theorem 10.21** with display (10.13) (p. 169) for finite posets `P` and `Q`: the space
`Δ(P × Q)` is homeomorphic to `Δ(P) × Δ(Q)`, and the homeomorphism makes `Δ(P × Q)` a subdivision of
the product: it is linear on every closed simplex, and the image of a point `z` lies in the product
of the closed simplices of the chains `σ` and `τ` if and only if `z` is supported on `σ × τ`. -/
theorem theorem_10_21_posets_finite [Finite P] [Finite Q] :
    ∃ e : (orderComplex (P × Q)).Realization ≃ₜ
        (orderComplex P).Realization × (orderComplex Q).Realization,
      (∀ z, (e z).1.1 = z.1.mapDomain Prod.fst ∧ (e z).2.1 = z.1.mapDomain Prod.snd) ∧
      ∀ z (σ : Finset P) (τ : Finset Q), (e z).1.1.support ⊆ σ ∧ (e z).2.1.support ⊆ τ ↔
        z.1.support ⊆ σ ×ˢ τ := by
  classical
  refine ⟨orderComplexProdHomeomorph P Q, fun z =>
    ⟨orderComplexProdMap_fst z, orderComplexProdMap_snd z⟩, fun z σ τ => ?_⟩
  rw [orderComplexProdHomeomorph_apply, orderComplexProdMap_fst, orderComplexProdMap_snd,
    Finsupp.support_mapDomain_of_nonneg (Realization.nonneg _ z),
    Finsupp.support_mapDomain_of_nonneg (Realization.nonneg _ z), Finset.image_subset_iff,
    Finset.image_subset_iff, ← forall₂_and]
  exact forall₂_congr fun p _ => Finset.mem_product.symm

/-- A bijection on the objects of two thin categories that preserves and reflects the existence of
morphisms is an equivalence. -/
private def equivalenceOfThin {C D : Type u} [Category.{u} C] [Category.{u} D] [Quiver.IsThin C]
    [Quiver.IsThin D] (f : C ≃ D) (h : ∀ {x y : C}, (x ⟶ y) → (f x ⟶ f y))
    (h' : ∀ {x y : D}, (x ⟶ y) → (f.symm x ⟶ f.symm y)) : C ≌ D where
  functor := { obj := f, map := h }
  inverse := { obj := f.symm, map := h' }
  unitIso := NatIso.ofComponents fun x => eqToIso (f.symm_apply_apply x).symm
  counitIso := NatIso.ofComponents fun x => eqToIso (f.apply_symm_apply x)

/-- **Theorem 10.21** (p. 169) for finite posets, in terms of the nerves: the realization of the
nerve of the product `P × Q` of the two categories is homeomorphic to the product of the
realizations of the nerves. -/
theorem theorem_10_21_posets_nerve (P Q : Type u) [PartialOrder P] [PartialOrder Q] [Finite P]
    [Finite Q] : Nonempty (|nerve (P × Q)| ≃ₜ |nerve P| × |nerve Q|) := by
  classical
  -- The product of the two categories and the category of the poset `P × Q` are equivalent.
  let e := @equivalenceOfThin (P × Q) (P × Q) (uniformProd P Q) (Preorder.smallCategory _) _ _
    (Equiv.refl _) (fun f => homOfLE ⟨leOfHom f.1, leOfHom f.2⟩)
    fun f => (homOfLE (leOfHom f).1, homOfLE (leOfHom f).2)
  exact ⟨(TopCat.homeoOfIso (SSet.toTop.mapIso (@nerveIsoOfEquivalence (P × Q) (uniformProd P Q)
    (P × Q) (Preorder.smallCategory _) _ _ e))).trans <|
      (posetNerveRealizationHomeomorph (P × Q)).trans ((orderComplexProdHomeomorph P Q).trans
    ((posetNerveRealizationHomeomorph P).symm.prodCongr
      (posetNerveRealizationHomeomorph Q).symm))⟩

end CombinatorialAlgebraicTopology
