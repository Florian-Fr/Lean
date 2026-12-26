module

public import TopComb.Carriers.Lattices
public import TopComb.Carriers.OrderHomotopy
public import TopComb.HomotopyLemmas.ComparableMaps

/-!
# Section 10: the order homotopy theorem

A. Björner, *Topological methods*, Theorem 10.11, Corollaries 10.12 and 10.13 and the remarks after
Corollary 10.12, pp. 1851–1852.

For a set `S` of elements of a poset `P`, the map `orderComplexMap (OrderHom.Subtype.val (· ∈ S))`
is the inclusion of the order complex of `S` into the one of `P`, and
`codRestrict f (range f) mem_range_self` is `f : P → P`, seen as a map to `f(P)`. Complexes and
posets may be infinite.
-/

public section

open Set AbstractSimplicialComplex PreAbstractSimplicialComplex TopComb.Nerve TopComb.Carriers
open TauCeti.AbstractSimplicialComplex TopComb.HomotopyLemmas
open scoped ContinuousMap

namespace TopologicalMethods

/-- **Theorem 10.11** (order homotopy theorem, p. 1851): let `f, g : Δ → P` be simplicial maps from
a simplicial complex to a poset such that `f x ≤ g x` for every vertex `x`. Then `f` and `g` are
homotopic. -/
theorem theorem_10_11 {V P : Type*} [PartialOrder P] [DecidableEq P]
    {Δ : AbstractSimplicialComplex V}
    (f g : SimplicialMap Δ.toPreAbstractSimplicialComplex
      (orderComplex P).toPreAbstractSimplicialComplex) (h : ∀ x, f x ≤ g x) :
    f.realizationMap.Homotopic g.realizationMap :=
  homotopic_of_forall_le f g h

variable {P : Type*} [PartialOrder P] [DecidableEq P]

/-- **Corollary 10.12, homotopy equivalence** (p. 1852): let `f : P → P` be an order-preserving map
with `x ≤ f x` for all `x`. Then `f` induces a homotopy equivalence between `P` and `f(P)`; the
inclusion of `f(P)` is a homotopy inverse. -/
theorem corollary_10_12 (f : P →o P) (h : ∀ x, x ≤ f x) :
    ∃ e : (orderComplex P).Realization ≃ₕ (orderComplex (range f)).Realization,
      e.toFun = (orderComplexMap (codRestrict f (range f) mem_range_self)).realizationMap ∧
      e.invFun = (orderComplexMap (OrderHom.Subtype.val (· ∈ range f))).realizationMap :=
  exists_homotopyEquiv_rangeFactorization f fun x => .inl (h x)

/-- **Corollary 10.12, closure operators** (p. 1852): let `f` be a closure operator on `P`, an
order-preserving map with `x ≤ f x` and `f (f x) = f x` for all `x`. Then `f(P)` is a strong
deformation retract of `P`: let `i` be the inclusion of `f(P)`, and let `r : P → f(P)` be the map
given by `f`. Then `r ∘ i` is the identity, and `i ∘ r` is homotopic to the identity relative to
`f(P)`. -/
theorem corollary_10_12_closure (f : P →o P) (h : ∀ x, x ≤ f x) (hf : ∀ x, f (f x) = f x) :
    (orderComplexMap (codRestrict f (range f) mem_range_self)).realizationMap.comp
        (orderComplexMap (OrderHom.Subtype.val (· ∈ range f))).realizationMap =
      ContinuousMap.id _ ∧
    ((orderComplexMap (OrderHom.Subtype.val (· ∈ range f))).realizationMap.comp
        (orderComplexMap (codRestrict f (range f) mem_range_self)).realizationMap).HomotopicRel
      (ContinuousMap.id _)
      (range (orderComplexMap (OrderHom.Subtype.val (· ∈ range f))).realizationMap) :=
  homotopicRel_retraction_of_comparable f (fun x => .inl (h x)) hf

/-- **The remark on Theorem 10.11** (p. 1852), for order-preserving maps: let `f, g : Q → P` be
order-preserving maps such that `f x` and `g x` are comparable for every `x`. Then `f` and `g` are
homotopic. -/
theorem section_10_comparable_maps {Q : Type*} [PartialOrder Q] (f g : Q →o P)
    (h : ∀ x, f x ≤ g x ∨ g x ≤ f x) :
    (orderComplexMap f).realizationMap.Homotopic (orderComplexMap g).realizationMap :=
  homotopic_orderComplexMap_of_comparable f g h

/-- **The remark on Corollary 10.12, homotopy equivalence** (p. 1852): it is enough that `x` and
`f x` are comparable for every `x`. -/
theorem section_10_comparable_identity (f : P →o P) (h : ∀ x, x ≤ f x ∨ f x ≤ x) :
    ∃ e : (orderComplex P).Realization ≃ₕ (orderComplex (range f)).Realization,
      e.toFun = (orderComplexMap (codRestrict f (range f) mem_range_self)).realizationMap ∧
      e.invFun = (orderComplexMap (OrderHom.Subtype.val (· ∈ range f))).realizationMap :=
  exists_homotopyEquiv_rangeFactorization f h

/-- **The remark on Corollary 10.12, strong deformation retracts** (p. 1852): it is enough that `x`
and `f x` are comparable for every `x`, and that `f (f x) = f x`. -/
theorem section_10_comparable_retraction (f : P →o P) (h : ∀ x, x ≤ f x ∨ f x ≤ x)
    (hf : ∀ x, f (f x) = f x) :
    (orderComplexMap (codRestrict f (range f) mem_range_self)).realizationMap.comp
        (orderComplexMap (OrderHom.Subtype.val (· ∈ range f))).realizationMap =
      ContinuousMap.id _ ∧
    ((orderComplexMap (OrderHom.Subtype.val (· ∈ range f))).realizationMap.comp
        (orderComplexMap (codRestrict f (range f) mem_range_self)).realizationMap).HomotopicRel
      (ContinuousMap.id _)
      (range (orderComplexMap (OrderHom.Subtype.val (· ∈ range f))).realizationMap) :=
  homotopicRel_retraction_of_comparable f h hf

/-- **An example for the remark on Theorem 10.11** (p. 1852): for simplicial maps comparability is
not enough. There are a poset `P` with four elements, whose order complex is a cycle, and two
simplicial maps `f, g : Δ(P) → Δ(P)` such that `f x` and `g x` are comparable for every `x`, and
such that `f` and `g` are not homotopic. -/
theorem section_10_comparable_simplicial_maps :
    ∃ (P : Type) (_ : PartialOrder P) (_ : DecidableEq P)
      (f g : SimplicialMap (orderComplex P).toPreAbstractSimplicialComplex
        (orderComplex P).toPreAbstractSimplicialComplex),
      Nat.card P = 4 ∧ (∀ x, f x ≤ g x ∨ g x ≤ f x) ∧
        ¬ f.realizationMap.Homotopic g.realizationMap :=
  exists_comparable_not_homotopic

omit [DecidableEq P] in
/-- **Corollary 10.13** (p. 1852): let `P` be a join-contractible poset, that is, for some element
`p` the join of `p` and `x` exists for every `x`. Then `P` is contractible. -/
theorem corollary_10_13 (p : P) (h : ∀ x, ∃ y, IsLUB {p, x} y) :
    ContractibleSpace (orderComplex P).Realization := by
  classical
  exact contractibleSpace_orderComplex_of_forall_isLUB p h

omit [DecidableEq P] in
/-- **Corollary 10.13, dual** (p. 1852): let `P` be a meet-contractible poset, that is, for some
element `p` the meet of `p` and `x` exists for every `x`. Then `P` is contractible. -/
theorem corollary_10_13_meet (p : P) (h : ∀ x, ∃ y, IsGLB {p, x} y) :
    ContractibleSpace (orderComplex P).Realization := by
  classical
  exact contractibleSpace_orderComplex_of_forall_isGLB p h

end TopologicalMethods
