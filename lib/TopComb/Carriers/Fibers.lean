module

public import TopComb.Carriers.OrderHomotopy
public import TopComb.Nerve.RelationFibers

/-!
# Fiber theorems for infinite posets and complexes

Let `K` be a simplicial complex and `P` a poset; both may be infinite, and no local finiteness is
assumed. A map of the vertices of `K` to `P` that maps faces to chains is a simplicial map
`f : K → Δ(P)` to the order complex.

* `TopComb.Carriers.exists_homotopyEquiv_realizationMap_of_contractible_Ici`: **the fiber
  theorem.** If for every `x ∈ P` the subcomplex of `K` induced on the vertices `v` with `x ≤ f v`
  is contractible, then `|f| : |K| → |Δ(P)|` is a homotopy equivalence.
* `TopComb.Carriers.exists_homotopyEquiv_realizationMap_of_contractible_Iic`: the same with the
  vertices `v` with `f v ≤ x`.
* `TopComb.Carriers.exists_homotopyEquiv_orderComplexMap_of_contractible_Iic` and
  `TopComb.Carriers.exists_homotopyEquiv_orderComplexMap_of_contractible_Ici`: the fiber lemma of
  D. Quillen for an order-preserving map of arbitrary posets.
* `TopComb.Carriers.exists_homotopyEquiv_realizationMap_of_contractible_preimage`: a simplicial map
  of arbitrary simplicial complexes is a homotopy equivalence if the preimages of all closed
  simplices are contractible.

The fiber lemma for order-preserving maps to a finite poset is
`TopComb.Nerve.exists_homotopyEquiv_orderComplexMap`; if all sets `{z | z ≤ y}` of the target are
finite, it is `TopComb.Nerve.exists_homotopyEquiv_orderComplexMap_of_finite_Iic`. The statement on
preimages of simplices for finite complexes is
`TopComb.Nerve.nonempty_homotopyEquiv_of_contractible_preimage`. The proof here uses the carrier
lemma and does not depend on these results.

## References

* D. Quillen, *Homotopy properties of the poset of nontrivial p-subgroups of a group*, Adv. Math. 28
  (1978), Proposition 1.6.
* J. W. Walker, *Homotopy type and Euler characteristic of partially ordered sets*, European J.
  Combin. 2 (1981).
* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, Theorem 10.5.
-/

@[expose] public section

open Set AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.SetLike TopComb.Nerve
open TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap

namespace TopComb.Carriers

variable {V W P Q : Type*} [PartialOrder P] [PartialOrder Q]
  {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}

section Simplicial

variable [DecidableEq P]

/-- **The fiber theorem** (D. Quillen, *Homotopy properties of the poset of nontrivial p-subgroups
of a group*, Adv. Math. 28 (1978); for simplicial maps, A. Björner, *Topological methods*, Handbook
of Combinatorics, 1995, Theorem 10.5 (i)). Let `f : K → Δ(P)` be a simplicial map from a simplicial
complex to the order complex of a poset. If for every `x ∈ P` the subcomplex of `K` that is induced
on the vertices `v` with `x ≤ f v` is contractible, then `f` induces a homotopy equivalence
`|K| → |Δ(P)|`. Both `K` and `P` may be infinite. -/
theorem exists_homotopyEquiv_realizationMap_of_contractible_Ici
    (f : SimplicialMap K.toPreAbstractSimplicialComplex
      (orderComplex P).toPreAbstractSimplicialComplex)
    (hf : ∀ x, ContractibleSpace (Poly (fullSub K.toPreAbstractSimplicialComplex
      (f ⁻¹' Ici x)))) :
    ∃ e : K.Realization ≃ₕ (orderComplex P).Realization, e.toFun = f.realizationMap := by
  -- the elements above the smallest element of the chain
  let S : Face (orderComplex P) →o Set P := ⟨fun τ => {y | ∃ t ∈ τ.1, t ≤ y},
    fun _ _ h _ ⟨t, ht, hty⟩ => ⟨t, h ht, hty⟩⟩
  have hS : ∀ τ, ∃ m, S τ = Ici m := fun τ => by
    obtain ⟨m, hm, hmin⟩ := exists_least_of_chains τ
    exact ⟨m, Set.ext fun y => ⟨fun ⟨t, ht, hty⟩ => (hmin t ht).trans hty, fun h => ⟨m, hm, h⟩⟩⟩
  obtain ⟨e, he, -⟩ := exists_homotopyEquiv_realizationMap_of_vertexSets f S
    (fun τ w hw => ⟨w, hw, le_rfl⟩) (fun τ => by
      obtain ⟨m, hm⟩ := hS τ
      rw [hm]
      exact contractibleSpace_poly_fullSub_of_comparable self_mem_Ici fun t ht => Or.inr ht)
    fun τ => by
      obtain ⟨m, hm⟩ := hS τ
      rw [hm]
      exact hf m
  exact ⟨e, he⟩

/-- **The fiber theorem for lower fibers.** Let `f : K → Δ(P)` be a simplicial map from a simplicial
complex to the order complex of a poset. If for every `x ∈ P` the subcomplex of `K` that is induced
on the vertices `v` with `f v ≤ x` is contractible, then `f` induces a homotopy equivalence
`|K| → |Δ(P)|`. Both `K` and `P` may be infinite. -/
theorem exists_homotopyEquiv_realizationMap_of_contractible_Iic
    (f : SimplicialMap K.toPreAbstractSimplicialComplex
      (orderComplex P).toPreAbstractSimplicialComplex)
    (hf : ∀ x, ContractibleSpace (Poly (fullSub K.toPreAbstractSimplicialComplex
      (f ⁻¹' Iic x)))) :
    ∃ e : K.Realization ≃ₕ (orderComplex P).Realization, e.toFun = f.realizationMap := by
  -- the elements below the largest element of the chain
  let S : Face (orderComplex P) →o Set P := ⟨fun τ => {y | ∃ t ∈ τ.1, y ≤ t},
    fun _ _ h _ ⟨t, ht, hty⟩ => ⟨t, h ht, hty⟩⟩
  have hS : ∀ τ, ∃ m, S τ = Iic m := fun τ => by
    have hτ := mem_orderComplex_iff'.1 τ.2
    obtain ⟨m, hm, hmax⟩ := τ.1.exists_maximal hτ.1
    exact ⟨m, Set.ext fun y => ⟨fun ⟨t, ht, hty⟩ =>
      hty.trans ((hτ.2 t ht m hm).elim id fun h => hmax ht h), fun h => ⟨m, hm, h⟩⟩⟩
  obtain ⟨e, he, -⟩ := exists_homotopyEquiv_realizationMap_of_vertexSets f S
    (fun τ w hw => ⟨w, hw, le_rfl⟩) (fun τ => by
      obtain ⟨m, hm⟩ := hS τ
      rw [hm]
      exact contractibleSpace_poly_fullSub_of_comparable self_mem_Iic fun t ht => Or.inl ht)
    fun τ => by
      obtain ⟨m, hm⟩ := hS τ
      rw [hm]
      exact hf m
  exact ⟨e, he⟩

/-! ### Order-preserving maps -/

/-- **The fiber lemma for arbitrary posets, lower fibers** (D. Quillen, *Homotopy properties of the
poset of nontrivial p-subgroups of a group*, Adv. Math. 28 (1978), Proposition 1.6). Let
`f : Q → P` be an order-preserving map of posets such that for every `y ∈ P` the order complex of
`{x | f x ≤ y}` is contractible. Then `f` induces a homotopy equivalence of the order complexes. -/
theorem exists_homotopyEquiv_orderComplexMap_of_contractible_Iic (f : Q →o P)
    (hf : ∀ y, ContractibleSpace (orderComplex {x : Q // f x ≤ y}).Realization) :
    ∃ e : (orderComplex Q).Realization ≃ₕ (orderComplex P).Realization,
      e.toFun = (orderComplexMap f).realizationMap :=
  exists_homotopyEquiv_realizationMap_of_contractible_Iic (orderComplexMap f) fun y => by
    rw [coe_orderComplexMap]
    exact contractibleSpace_poly_fullSub_iff.2 (hf y)

/-- **The fiber lemma for arbitrary posets, upper fibers** (D. Quillen, *Homotopy properties of the
poset of nontrivial p-subgroups of a group*, Adv. Math. 28 (1978), Proposition 1.6). Let
`f : Q → P` be an order-preserving map of posets such that for every `y ∈ P` the order complex of
`{x | y ≤ f x}` is contractible. Then `f` induces a homotopy equivalence of the order complexes. -/
theorem exists_homotopyEquiv_orderComplexMap_of_contractible_Ici (f : Q →o P)
    (hf : ∀ y, ContractibleSpace (orderComplex {x : Q // y ≤ f x}).Realization) :
    ∃ e : (orderComplex Q).Realization ≃ₕ (orderComplex P).Realization,
      e.toFun = (orderComplexMap f).realizationMap :=
  exists_homotopyEquiv_realizationMap_of_contractible_Ici (orderComplexMap f) fun y => by
    rw [coe_orderComplexMap]
    exact contractibleSpace_poly_fullSub_iff.2 (hf y)

end Simplicial

/-! ### Preimages of simplices -/

/-- The polyhedron of the subcomplex induced on the vertices of a face is contractible. -/
theorem contractibleSpace_poly_fullSub_face (τ : Face L) :
    ContractibleSpace (Poly (fullSub L.toPreAbstractSimplicialComplex (τ.1 : Set W))) := by
  classical
  obtain ⟨w, hw⟩ := (L.isRelLowerSet_faces τ.2).1
  have hsub : ∀ σ : Finset W, σ.Nonempty → σ ⊆ τ.1 →
      σ ∈ fullSub L.toPreAbstractSimplicialComplex (τ.1 : Set W) := fun σ hσ h =>
    mem_fullSub.2 ⟨(L.isRelLowerSet_faces τ.2).2 h hσ, h⟩
  exact contractibleSpace_poly_top_of_isCone (v := w)
    ⟨hsub _ (Finset.singleton_nonempty w) (Finset.singleton_subset_iff.2 hw), fun σ hσ =>
      hsub _ (Finset.insert_nonempty w σ) (Finset.insert_subset hw (mem_fullSub.1 hσ).2)⟩

/-- **Simplicial maps with contractible preimages of simplices** (a form of Theorem A of D. Quillen,
*Higher algebraic K-theory: I*, 1973). Let `φ : K → L` be a simplicial map of simplicial complexes
such that for every face `τ` of `L` the subcomplex `φ⁻¹(τ)` of `K` is contractible. Then `φ` induces
a homotopy equivalence `|K| → |L|`. Both complexes may be infinite. -/
theorem exists_homotopyEquiv_realizationMap_of_contractible_preimage [DecidableEq W]
    (φ : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hφ : ∀ τ ∈ L, ContractibleSpace (Poly (fullSub K.toPreAbstractSimplicialComplex
      (φ ⁻¹' (τ : Set W))))) :
    ∃ e : K.Realization ≃ₕ L.Realization, e.toFun = φ.realizationMap := by
  obtain ⟨e, he, -⟩ := exists_homotopyEquiv_realizationMap_of_vertexSets φ
    ⟨fun τ => (τ.1 : Set W), fun _ _ h => Finset.coe_subset.2 h⟩ (fun _ _ hw => hw)
    contractibleSpace_poly_fullSub_face fun τ => hφ τ.1 τ.2
  exact ⟨e, he⟩

end TopComb.Carriers
