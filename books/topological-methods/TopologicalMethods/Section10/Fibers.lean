module

public import TopComb.Carriers.Fibers
public import TopComb.Nerve.Connectivity
public import TopComb.Nerve.RelationFibers
public import PaperLib.AlgebraicTopology.SimplicialComplex.OrderComplexHomotopy

/-!
# Section 10: the fiber theorem and the ideal relation theorem

A. Björner, *Topological methods*, Theorems 10.5 and 10.10, pp. 1849 and 1851.

A simplicial map from a simplicial complex `Δ` to a poset `P` is a simplicial map from `Δ` to the
order complex of `P`. The fiber `f⁻¹(P_{≥ x})` is the subcomplex of `Δ` that is induced on the
vertices `v` with `x ≤ f v`. Complexes and posets may be infinite unless a finiteness assumption is
stated. The property `IsConnBelow m` is `(m - 1)`-connectedness.
-/

public section

open Set TopologicalSpace AbstractSimplicialComplex PreAbstractSimplicialComplex TopComb
open TauCeti.AbstractSimplicialComplex TopComb.Nerve TopComb.Carriers
open scoped ContinuousMap

namespace TopologicalMethods

/-- **The remark after Lemma 10.4** (p. 1849): an order-preserving or order-reversing map of posets
maps chains to chains; it is a simplicial map of the order complexes. -/
theorem section_10_image_mem_orderComplex {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [DecidableEq P] {f : Q → P} (hf : Monotone f ∨ Antitone f) {σ : Finset Q}
    (hσ : σ ∈ orderComplex Q) : σ.image f ∈ orderComplex P := by
  rw [mem_orderComplex_iff] at hσ ⊢
  refine ⟨hσ.1.image f, ?_⟩
  rw [Finset.coe_image]
  exact hf.elim (fun h => h.isChain_image hσ.2) fun h => h.isChain_image hσ.2

/-- **Theorem 10.5 (i)** (fiber theorem, p. 1849): let `f : Δ → P` be a simplicial map from a
simplicial complex to a poset such that all fibers `f⁻¹(P_{≥ x})` are contractible. Then `f` induces
a homotopy equivalence between `Δ` and `P`. -/
theorem theorem_10_5_i {V P : Type*} [PartialOrder P] [DecidableEq P]
    {Δ : AbstractSimplicialComplex V}
    (f : SimplicialMap Δ.toPreAbstractSimplicialComplex
      (orderComplex P).toPreAbstractSimplicialComplex)
    (hf : ∀ x, ContractibleSpace (Poly (fullSub Δ.toPreAbstractSimplicialComplex (f ⁻¹' Ici x)))) :
    ∃ e : Δ.Realization ≃ₕ (orderComplex P).Realization, e.toFun = f.realizationMap :=
  exists_homotopyEquiv_realizationMap_of_contractible_Ici f hf

/-- **Theorem 10.5 (i) for order-preserving maps** (p. 1849): let `f : Q → P` be an order-preserving
map of posets such that all fibers `f⁻¹(P_{≥ x})` are contractible. Then `f` induces a homotopy
equivalence between `Q` and `P`. -/
theorem theorem_10_5_i_posets {P Q : Type*} [PartialOrder P] [PartialOrder Q] [DecidableEq P]
    (f : Q →o P) (hf : ∀ x, ContractibleSpace (orderComplex {y : Q // x ≤ f y}).Realization) :
    ∃ e : (orderComplex Q).Realization ≃ₕ (orderComplex P).Realization,
      e.toFun = (orderComplexMap f).realizationMap :=
  exists_homotopyEquiv_orderComplexMap_of_contractible_Ici f hf

/-- **A case of Theorem 10.5 (ii)** (p. 1849), for `k = m - 1`: let `f : Q → P` be an
order-preserving map of finite posets such that all fibers `f⁻¹(P_{≥ x})` are `(m - 1)`-connected.
If `P` is `(m - 1)`-connected, then `Q` is `(m - 1)`-connected. The theorem states also the
converse, and it allows simplicial maps `Δ → P` and infinite `Δ` and `P`. -/
theorem theorem_10_5_ii_posets {P Q : Type} [PartialOrder P] [PartialOrder Q] [Finite P]
    [Finite Q] (f : Q →o P) {m : ℕ}
    (hf : ∀ x, IsConnBelow m (orderComplex {y : Q // x ≤ f y}).Realization)
    (hP : IsConnBelow m (orderComplex P).Realization) :
    IsConnBelow m (orderComplex Q).Realization := by
  classical
  have hdual : ∀ (X : Type) [PartialOrder X],
      IsConnBelow m (orderComplex Xᵒᵈ).Realization ↔ IsConnBelow m (orderComplex X).Realization :=
    fun X _ => IsConnBelow.homeomorph_iff (orderComplexDualHomeomorph X).symm m
  rw [← hdual]
  refine isConnBelow_orderComplex_of_fibers f.dual ((hdual P).2 hP) fun x => ?_
  have hx : IsConnBelow m (orderComplex {y : Qᵒᵈ // f.dual y ≤ x}).Realization :=
    (hdual {y : Q // OrderDual.ofDual x ≤ f y}).2 (hf (OrderDual.ofDual x))
  rcases isEmpty_or_nonempty {z : Pᵒᵈ // x < z} with h | h
  · exact .inl ⟨h, hx⟩
  · exact .inr ⟨m, 0, by omega, hx, (isConnBelow_zero _).2 ⟨vertex _ h.some⟩⟩

/-- **Theorem 10.10** (ideal relation theorem, p. 1851): let `R` be a relation between two posets
`P` and `Q` that is an order ideal of the product poset. If the sets `{y | R x y}` for `x ∈ P` and
`{x | R x y}` for `y ∈ Q` are contractible, then `P` and `Q` are homotopy equivalent. -/
theorem theorem_10_10 {P Q : Type*} [PartialOrder P] [PartialOrder Q] (R : P → Q → Prop)
    (hR : ∀ {x x' y y'}, x ≤ x' → y ≤ y' → R x' y' → R x y)
    (hP : ∀ x, ContractibleSpace (orderComplex {y // R x y}).Realization)
    (hQ : ∀ y, ContractibleSpace (orderComplex {x // R x y}).Realization) :
    Nonempty ((orderComplex P).Realization ≃ₕ (orderComplex Q).Realization) :=
  nonempty_homotopyEquiv_of_relation hR hP hQ

end TopologicalMethods
