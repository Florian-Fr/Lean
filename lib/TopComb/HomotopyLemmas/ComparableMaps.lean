module

public import TopComb.Carriers.VertexCarrier
public import TopComb.FiniteSpaces.Overview
public import TopComb.LefschetzFixedPoint.Lattices
public import TopComb.Nerve.Generalized

/-!
# Comparable simplicial maps that are not homotopic

By the order homotopy theorem, two simplicial maps `f, g : K → Δ(P)` with `f v ≤ g v` for all
vertices `v` are homotopic. For order-preserving maps `f` and `g` it is enough that `f x` and `g x`
are comparable for all `x`. `TopComb.HomotopyLemmas.exists_comparable_not_homotopic` shows that this
is not enough for simplicial maps: let `P` be the poset with the elements `0, 1 < 2, 3`. The order
complex of `P` is a cycle with four vertices. The identity and the simplicial map with
`0, 2 ↦ 0` and `1, 3 ↦ 3` have comparable values at every vertex. The second map is homotopic to a
constant map, and the cycle is not contractible.

## References

* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, Section 10, the
  remarks after Corollary 10.12.
-/

public section

open Set AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open TauCeti.SetLike TopComb.Nerve TopComb.Carriers TopComb.FiniteSpaces

namespace TopComb.HomotopyLemmas

/-- The automorphism of the pseudocircle that exchanges `0, 1` and `2, 3`. -/
private def swapMap (x : PseudoCircle) : PseudoCircle := (![1, 0, 3, 2] : Fin 4 → Fin 4) x

/-- The vertex map that identifies the opposite edges `0 < 2` and `1 < 3` with their vertices `0`
and `3`. -/
private def edgeMap (x : PseudoCircle) : PseudoCircle := (![0, 3, 0, 3] : Fin 4 → Fin 4) x

/-- The order complex of the poset `0, 1 < 2, 3` is not contractible. -/
theorem not_contractibleSpace_orderComplex_pseudoCircle :
    ¬ ContractibleSpace (orderComplex PseudoCircle).Realization := by
  intro h
  have : ContractibleSpace
      (Poly (fullSub (orderComplex PseudoCircle).toPreAbstractSimplicialComplex univ)) := by
    have h1 : fullSub (orderComplex PseudoCircle).toPreAbstractSimplicialComplex univ =
        (orderComplex PseudoCircle).toPreAbstractSimplicialComplex :=
      SetLike.ext fun σ => by simp
    rw [h1]
    exact contractibleSpace_poly_self_iff.2 h
  have hs : ∀ x y, x ≤ y → swapMap x ≤ swapMap y := by decide
  have hne : ∀ x, swapMap x ≠ x := by decide
  obtain ⟨y, hy⟩ := exists_apply_eq_of_monotone_of_contractibleSpace_fullSub
    (univ : Set PseudoCircle) (f := fun x => ⟨swapMap x, mem_univ _⟩) fun x y h => hs x y h
  exact hne _ (congrArg Subtype.val hy)

/-- **Comparable simplicial maps need not be homotopic** (A. Björner, *Topological methods*,
Handbook of Combinatorics, 1995, Section 10, the remarks after Corollary 10.12). There are a poset
`P` with four elements and two simplicial maps `f, g : Δ(P) → Δ(P)` such that `f x` and `g x` are
comparable for every `x`, and such that `f` and `g` are not homotopic. -/
theorem exists_comparable_not_homotopic : ∃ (P : Type) (_ : PartialOrder P) (_ : DecidableEq P)
    (f g : SimplicialMap (orderComplex P).toPreAbstractSimplicialComplex
      (orderComplex P).toPreAbstractSimplicialComplex),
    Nat.card P = 4 ∧ (∀ x, f x ≤ g x ∨ g x ≤ f x) ∧
      ¬ f.realizationMap.Homotopic g.realizationMap := by
  have hr : ∀ x y, edgeMap x ≤ edgeMap y ∨ edgeMap y ≤ edgeMap x := by decide
  have hc : ∀ x, x ≤ edgeMap x ∨ edgeMap x ≤ x := by decide
  let K := orderComplex PseudoCircle
  let C : Set PseudoCircle := range edgeMap
  have hC : ∀ σ : Finset PseudoCircle, σ.Nonempty → (∀ x ∈ σ, x ∈ C) → σ ∈ K := fun σ hσ h =>
    mem_orderComplex_iff.2 ⟨hσ, fun x hx y hy _ => by
      obtain ⟨a, rfl⟩ := h x hx
      obtain ⟨b, rfl⟩ := h y hy
      exact hr a b⟩
  let g : SimplicialMap K.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex :=
    ⟨edgeMap, fun {σ} hσ => hC _ ((K.isRelLowerSet_faces hσ).1.image _) fun x hx => by
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
      exact mem_range_self y⟩
  let c := SimplicialMap.const K.toPreAbstractSimplicialComplex
    (K := K.toPreAbstractSimplicialComplex) (edgeMap (0 : Fin 4))
    (hC _ (Finset.singleton_nonempty _)
      fun x hx => Finset.mem_singleton.1 hx ▸ mem_range_self _)
  have hid : ∀ x, SimplicialMap.id K.toPreAbstractSimplicialComplex x = x := fun x => by simp
  refine ⟨PseudoCircle, inferInstance, inferInstance, .id _, g, Nat.card_eq_fintype_card.trans rfl,
    fun x => (hid x).symm ▸ hc x, fun h => not_contractibleSpace_orderComplex_pseudoCircle ?_⟩
  have hcC : ∀ v, c v ∈ C := fun _ => mem_range_self (0 : Fin 4)
  have hfull : fullSub K.toPreAbstractSimplicialComplex C = simplexOn C := SetLike.ext fun σ => by
    rw [mem_fullSub, mem_simplexOn]
    exact ⟨fun h => ⟨(K.isRelLowerSet_faces h.1).1, h.2⟩, fun h => ⟨hC σ h.1 h.2, h.2⟩⟩
  obtain ⟨H, -⟩ := exists_homotopyRel_of_vertexCarrier (OrderHom.const _ C) g c
    (fun _ v _ => mem_range_self v) (fun _ v _ => hcC v) fun _ => by
      change ContractibleSpace (Poly (fullSub K.toPreAbstractSimplicialComplex C))
      rw [hfull]
      exact contractibleSpace_poly_simplexOn ⟨_, mem_range_self (0 : Fin 4)⟩
  refine (contractible_iff_id_nullhomotopic _).2 ⟨vertex K (edgeMap (0 : Fin 4)), ?_⟩
  simpa [c, SimplicialMap.realizationMap_id, SimplicialMap.realizationMap_const] using
    h.trans ⟨H.toHomotopy⟩

end TopComb.HomotopyLemmas
