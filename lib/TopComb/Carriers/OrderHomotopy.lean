module

public import TopComb.Carriers.VertexCarrier
public import TopComb.Nerve.FiniteSubcomplexes
public import TopComb.Nerve.LowerFiniteFiber
public import TopComb.Nerve.UpperFiber

/-!
# The order homotopy theorem

Let `Δ(P)` denote the order complex of a poset `P`. All complexes and posets may be infinite.

* `TopComb.Carriers.homotopic_of_forall_le`: **the order homotopy theorem.** Two simplicial maps
  `f, g : K → Δ(P)` from a simplicial complex with `f v ≤ g v` for all vertices `v` are homotopic.
* `TopComb.Carriers.homotopicRel_orderComplexMap_of_comparable`: two order-preserving maps
  `f, g : Q → P` such that `f x` and `g x` are comparable for all `x` are homotopic, relative to the
  chains on which `f` and `g` agree.
* `TopComb.Carriers.exists_homotopyEquiv_inclusion_of_comparable` and
  `TopComb.Carriers.exists_homotopyEquiv_rangeFactorization`: let `f : P → P` be order-preserving
  and such that `f x` and `x` are comparable for all `x`. Then `f` induces a homotopy equivalence
  `|Δ(P)| → |Δ(f(P))|`, and the inclusion of `f(P)` is a homotopy inverse.
* `TopComb.Carriers.homotopicRel_retraction_of_comparable`: if in addition `f ∘ f = f`, then
  `|Δ(f(P))|` is a strong deformation retract of `|Δ(P)|`.
* `TopComb.Carriers.contractibleSpace_orderComplex_of_isDirected`: a nonempty directed poset is
  contractible.

For simplicial maps `f, g : K → Δ(P)` it is not enough that `f v` and `g v` are comparable: let `K`
be the boundary of a square, with cyclically ordered vertices `v₀, …, v₃`, and let `P` have the
elements `a, b, c, d` with `a, b < c, d`. The simplicial maps with the values `a, c, b, d` and
`c, a, d, b` are pointwise comparable, but one is the composition of the other one with a reflection
of the circle `|Δ(P)|`, so that they are not homotopic. For order-preserving maps comparability is
enough, since the image of the smallest element `x` of a chain under one of the two maps lies below
all other images.

For finite posets the results on `f(P)` follow from the collapses in `TopComb.Nerve.ClosureCollapse`
and `TopComb.Nerve.RetractionCollapse`; there `CollapseRetraction.homotopicRel` is the strong
deformation retraction, and `ClosureRetraction.homotopyRetraction` is the homotopy equivalence of
arbitrary posets for compositions of closure operators. The homotopy between comparable
order-preserving maps `f ≤ g`, without a statement about the fixed points, is
`PaperLib.AbstractSimplicialComplex.orderComplexMap_homotopic_of_le`.

## References

* D. Quillen, *Homotopy properties of the poset of nontrivial p-subgroups of a group*, Adv. Math. 28
  (1978), Section 1.
* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, Theorem 10.11 and
  Corollary 10.12.
-/

@[expose] public section

open Set AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.SetLike TopComb.Nerve
open TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap

namespace TopComb.Carriers

variable {V P Q : Type*} [PartialOrder P] [PartialOrder Q] {K : AbstractSimplicialComplex V}

/-! ### Contractible sets of chains -/

/-- If a set `S` of elements of a poset has an element that is comparable to all elements of `S`,
then the complex of all chains in `S` is contractible. -/
theorem contractibleSpace_poly_fullSub_of_comparable {S : Set P} {c : P} (hc : c ∈ S)
    (h : ∀ t ∈ S, t ≤ c ∨ c ≤ t) :
    ContractibleSpace (Poly (fullSub (orderComplex P).toPreAbstractSimplicialComplex S)) := by
  classical
  exact contractibleSpace_poly_top_of_isCone (isCone_fullSub_orderComplex hc h)

/-- The polyhedron of the complex of all chains in a set `S` is homeomorphic to the realization of
the order complex of `S`. -/
theorem contractibleSpace_poly_fullSub_iff {S : Set P} :
    ContractibleSpace (Poly (fullSub (orderComplex P).toPreAbstractSimplicialComplex S)) ↔
      ContractibleSpace (orderComplex S).Realization := by
  classical
  have h := orderComplexHomeomorph (OrderEmbedding.subtype (· ∈ S))
  have hr : range (OrderEmbedding.subtype (· ∈ S)) = S := Subtype.range_coe
  rw [hr] at h
  exact ⟨fun _ => h.contractibleSpace, fun _ => h.symm.contractibleSpace⟩

/-- The order complexes of a poset and its dual are contractible at the same time. -/
theorem contractibleSpace_orderComplex_orderDual_iff :
    ContractibleSpace (orderComplex Pᵒᵈ).Realization ↔
      ContractibleSpace (orderComplex P).Realization := by
  classical
  exact ⟨fun _ => (orderComplexDualHomeomorph P).contractibleSpace,
    fun _ => (orderComplexDualHomeomorph P).symm.contractibleSpace⟩

/-! ### Homotopies -/

section Homotopies

variable [DecidableEq P]

/-- Let `f, g : K → Δ(P)` be simplicial maps such that for every face `σ` one of the elements of
`f(σ) ∪ g(σ)` is comparable to all of them. Then `f` and `g` are homotopic, relative to the points
of the subcomplex induced on the vertices `v` with `f v = g v`. -/
theorem homotopicRel_of_exists_apex
    (f g : SimplicialMap K.toPreAbstractSimplicialComplex
      (orderComplex P).toPreAbstractSimplicialComplex)
    (h : ∀ σ ∈ K, ∃ c ∈ σ.image f ∪ σ.image g, ∀ t ∈ σ.image f ∪ σ.image g, t ≤ c ∨ c ≤ t) :
    f.realizationMap.HomotopicRel g.realizationMap
      (poly K (fullSub K.toPreAbstractSimplicialComplex {v | f v = g v})) := by
  let S : Face K →o Set P :=
    ⟨fun σ => ↑(σ.1.image f ∪ σ.1.image g), fun σ τ hστ => Finset.coe_subset.2
      (Finset.union_subset_union (Finset.image_subset_image hστ) (Finset.image_subset_image hστ))⟩
  obtain ⟨H, -⟩ := exists_homotopyRel_of_vertexCarrier S f g
    (fun σ v hv => Finset.mem_union_left _ (Finset.mem_image_of_mem f hv))
    (fun σ v hv => Finset.mem_union_right _ (Finset.mem_image_of_mem g hv)) fun σ => by
      obtain ⟨c, hc, hct⟩ := h σ.1 σ.2
      exact contractibleSpace_poly_fullSub_of_comparable (S := S σ) hc hct
  exact ⟨H⟩

/-- **The order homotopy theorem** (D. Quillen, *Homotopy properties of the poset of nontrivial
p-subgroups of a group*, Adv. Math. 28 (1978); for simplicial maps, A. Björner, *Topological
methods*, Handbook of Combinatorics, 1995, Theorem 10.11), relative version. Let `f, g : K → Δ(P)`
be simplicial maps from a simplicial complex to the order complex of a poset such that `f v ≤ g v`
for every vertex `v`. Then `f` and `g` are homotopic, relative to the points of the subcomplex
induced on the vertices `v` with `f v = g v`. -/
theorem homotopicRel_of_forall_le
    (f g : SimplicialMap K.toPreAbstractSimplicialComplex
      (orderComplex P).toPreAbstractSimplicialComplex) (h : ∀ v, f v ≤ g v) :
    f.realizationMap.HomotopicRel g.realizationMap
      (poly K (fullSub K.toPreAbstractSimplicialComplex {v | f v = g v})) := by
  refine homotopicRel_of_exists_apex f g fun σ hσ => ?_
  have hf : σ.image f ∈ orderComplex P := f.map_face hσ
  obtain ⟨c, hc, hmin⟩ := (σ.image f).exists_minimal ((mem_orderComplex_iff'.1 hf).1)
  have hle : ∀ v ∈ σ, c ≤ f v := fun v hv => by
    have hv' := Finset.mem_image_of_mem f hv
    exact ((mem_orderComplex_iff'.1 hf).2 c hc _ hv').elim id fun h => hmin hv' h
  refine ⟨c, Finset.mem_union_left _ hc, fun t ht => Or.inr ?_⟩
  rcases Finset.mem_union.1 ht with ht | ht <;> obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ht
  · exact hle v hv
  · exact (hle v hv).trans (h v)

/-- **The order homotopy theorem** (D. Quillen, *Homotopy properties of the poset of nontrivial
p-subgroups of a group*, Adv. Math. 28 (1978); for simplicial maps, A. Björner, *Topological
methods*, Handbook of Combinatorics, 1995, Theorem 10.11). Let `f, g : K → Δ(P)` be simplicial maps
from a simplicial complex to the order complex of a poset such that `f v ≤ g v` for every vertex
`v`. Then `f` and `g` are homotopic. Both `K` and `P` may be infinite. -/
theorem homotopic_of_forall_le
    (f g : SimplicialMap K.toPreAbstractSimplicialComplex
      (orderComplex P).toPreAbstractSimplicialComplex) (h : ∀ v, f v ≤ g v) :
    f.realizationMap.Homotopic g.realizationMap :=
  (homotopicRel_of_forall_le f g h).homotopic

/-- **Comparable order-preserving maps are homotopic** (A. Björner, *Topological methods*, Handbook
of Combinatorics, 1995, remark after Corollary 10.12). Let `f, g : Q → P` be order-preserving maps
such that `f x` and `g x` are comparable for every `x`. Then the induced maps of the realizations
are homotopic, relative to the chains on which `f` and `g` agree. -/
theorem homotopicRel_orderComplexMap_of_comparable (f g : Q →o P)
    (h : ∀ x, f x ≤ g x ∨ g x ≤ f x) :
    (orderComplexMap f).realizationMap.HomotopicRel (orderComplexMap g).realizationMap
      (poly (orderComplex Q)
        (fullSub (orderComplex Q).toPreAbstractSimplicialComplex {x | f x = g x})) := by
  have key := homotopicRel_of_exists_apex (orderComplexMap f) (orderComplexMap g)
  simp only [coe_orderComplexMap] at key
  refine key fun σ hσ => ?_
  obtain ⟨c, hc, hmin⟩ := σ.exists_minimal ((mem_orderComplex_iff'.1 hσ).1)
  have hle : ∀ v ∈ σ, c ≤ v := fun v hv =>
    ((mem_orderComplex_iff'.1 hσ).2 c hc _ hv).elim id fun h => hmin hv h
  rcases h c with h | h
  · refine ⟨f c, Finset.mem_union_left _ (Finset.mem_image_of_mem f hc), fun t ht => Or.inr ?_⟩
    rcases Finset.mem_union.1 ht with ht | ht <;> obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ht
    · exact f.monotone (hle v hv)
    · exact h.trans (g.monotone (hle v hv))
  · refine ⟨g c, Finset.mem_union_right _ (Finset.mem_image_of_mem g hc), fun t ht => Or.inr ?_⟩
    rcases Finset.mem_union.1 ht with ht | ht <;> obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ht
    · exact h.trans (f.monotone (hle v hv))
    · exact g.monotone (hle v hv)

/-- Order-preserving maps that are comparable at every element are homotopic. -/
theorem homotopic_orderComplexMap_of_comparable (f g : Q →o P)
    (h : ∀ x, f x ≤ g x ∨ g x ≤ f x) :
    (orderComplexMap f).realizationMap.Homotopic (orderComplexMap g).realizationMap :=
  (homotopicRel_orderComplexMap_of_comparable f g h).homotopic

end Homotopies

/-! ### Maps that are comparable to the identity -/

/-- The order-preserving map `P → S` with the values of `f`, for a set `S` that contains them. -/
def codRestrict (f : P →o P) (S : Set P) (hS : ∀ x, f x ∈ S) : P →o S :=
  ⟨fun x => ⟨f x, hS x⟩, fun _ _ h => f.monotone h⟩

@[simp] theorem coe_codRestrict (f : P →o P) (S : Set P) (hS : ∀ x, f x ∈ S) (x : P) :
    (codRestrict f S hS x : P) = f x := rfl

section Comparable

variable [DecidableEq P]

/-- Composition of `f`, seen as a map to a set `S`, with the inclusion of `S`. -/
theorem realizationMap_inclusion_comp_codRestrict (f : P →o P) (S : Set P) (hS : ∀ x, f x ∈ S) :
    (orderComplexMap (OrderHom.Subtype.val (· ∈ S))).realizationMap.comp
      (orderComplexMap (codRestrict f S hS)).realizationMap =
      (orderComplexMap f).realizationMap := by
  rw [← SimplicialMap.realizationMap_comp, ← orderComplexMap_comp]
  rfl

/-- Let `f : P → P` be order-preserving, and let `f x` be comparable to `x` for every `x`. Let `S`
contain all values of `f`. Then the inclusion of `S` induces a homotopy equivalence
`|Δ(S)| → |Δ(P)|`, and `f` induces a homotopy inverse. -/
theorem exists_homotopyEquiv_inclusion_of_comparable (f : P →o P) (h : ∀ x, x ≤ f x ∨ f x ≤ x)
    (S : Set P) (hS : ∀ x, f x ∈ S) :
    ∃ e : (orderComplex P).Realization ≃ₕ (orderComplex S).Realization,
      e.toFun = (orderComplexMap (codRestrict f S hS)).realizationMap ∧
      e.invFun = (orderComplexMap (OrderHom.Subtype.val (· ∈ S))).realizationMap := by
  refine ⟨⟨(orderComplexMap (codRestrict f S hS)).realizationMap,
    (orderComplexMap (OrderHom.Subtype.val (· ∈ S))).realizationMap, ?_, ?_⟩, rfl, rfl⟩
  · rw [realizationMap_inclusion_comp_codRestrict, ← SimplicialMap.realizationMap_id,
      ← orderComplexMap_id]
    exact homotopic_orderComplexMap_of_comparable _ _ fun x => (h x).symm
  · rw [← SimplicialMap.realizationMap_comp, ← orderComplexMap_comp,
      ← SimplicialMap.realizationMap_id, ← orderComplexMap_id]
    exact homotopic_orderComplexMap_of_comparable _ _ fun x => (h x).symm

/-- **Order-preserving maps above, or below, the identity** (D. Quillen, *Homotopy properties of the
poset of nontrivial p-subgroups of a group*, Adv. Math. 28 (1978); A. Björner, *Topological
methods*, Handbook of Combinatorics, 1995, Corollary 10.12). Let `f : P → P` be an order-preserving
map such that `x ≤ f x` for all `x`, or more generally such that `x` and `f x` are comparable for
all `x`. Then `f` induces a homotopy equivalence between the order complexes of `P` and `f(P)`; the
inclusion of `f(P)` is a homotopy inverse. The poset may be infinite. -/
theorem exists_homotopyEquiv_rangeFactorization (f : P →o P) (h : ∀ x, x ≤ f x ∨ f x ≤ x) :
    ∃ e : (orderComplex P).Realization ≃ₕ (orderComplex (range f)).Realization,
      e.toFun = (orderComplexMap (codRestrict f (range f) mem_range_self)).realizationMap ∧
      e.invFun = (orderComplexMap (OrderHom.Subtype.val (· ∈ range f))).realizationMap :=
  exists_homotopyEquiv_inclusion_of_comparable f h _ _

/-- **Closure operators are strong deformation retractions** (A. Björner, *Topological methods*,
Handbook of Combinatorics, 1995, Corollary 10.12). Let `f : P → P` be an order-preserving map with
`f (f x) = f x` for all `x`, such that `x ≤ f x` for all `x` or, more generally, `x` and `f x` are
comparable for all `x`. Let `i` be the inclusion of `f(P)` into `P`, and let `r` be `f`, seen as a
map to `f(P)`. Then `|r| ∘ |i|` is the identity, and `|i| ∘ |r|` is homotopic to the identity of
`|Δ(P)|` relative to the image of `|i|`. The poset may be infinite. -/
theorem homotopicRel_retraction_of_comparable (f : P →o P) (h : ∀ x, x ≤ f x ∨ f x ≤ x)
    (hf : ∀ x, f (f x) = f x) :
    (orderComplexMap (codRestrict f (range f) mem_range_self)).realizationMap.comp
        (orderComplexMap (OrderHom.Subtype.val (· ∈ range f))).realizationMap =
      ContinuousMap.id _ ∧
    ((orderComplexMap (OrderHom.Subtype.val (· ∈ range f))).realizationMap.comp
        (orderComplexMap (codRestrict f (range f) mem_range_self)).realizationMap).HomotopicRel
      (ContinuousMap.id _)
      (range (orderComplexMap (OrderHom.Subtype.val (· ∈ range f))).realizationMap) := by
  constructor
  · rw [← SimplicialMap.realizationMap_comp, ← orderComplexMap_comp]
    have : (codRestrict f (range f) mem_range_self).comp (OrderHom.Subtype.val (· ∈ range f)) =
        OrderHom.id := by
      refine OrderHom.ext _ _ (funext fun x => Subtype.ext ?_)
      obtain ⟨_, y, rfl⟩ := x
      exact hf y
    rw [this, orderComplexMap_id, SimplicialMap.realizationMap_id]
  · rw [realizationMap_inclusion_comp_codRestrict]
    have key := homotopicRel_orderComplexMap_of_comparable f OrderHom.id fun x => (h x).symm
    rw [orderComplexMap_id, SimplicialMap.realizationMap_id] at key
    obtain ⟨H⟩ := key
    refine ⟨{ H with prop' := fun t x hx => H.eq_fst t ⟨support_mem _ x, ?_⟩ }⟩
    intro y hy
    obtain ⟨z, rfl⟩ := ((isClosedEmbedding_orderComplexMap_subtype (range f)).2 x).1 hx hy
    exact hf z

end Comparable

/-! ### Directed posets -/

/-- **Directed posets are contractible.** If `P` is nonempty and any two elements of `P` have an
upper bound, then the order complex of `P` is contractible. -/
theorem contractibleSpace_orderComplex_of_isDirected [Nonempty P] [IsDirectedOrder P] :
    ContractibleSpace (orderComplex P).Realization := by
  classical
  rw [← contractibleSpace_poly_self_iff]
  refine contractibleSpace_poly_of_finite_faces ⟨{Classical.arbitrary P},
    (orderComplex P).singleton_mem _⟩ fun U hU hUP => ?_
  obtain ⟨b, hb⟩ := (hU.toFinset.sup id).exists_le
  refine ⟨fullSub (orderComplex P).toPreAbstractSimplicialComplex (Iic b), fullSub_le _ _,
    fun σ hσ => ⟨hUP σ hσ, fun x hx => hb x ?_⟩,
    contractibleSpace_poly_fullSub_of_comparable (mem_Iic.2 le_rfl) fun t ht => Or.inl ht⟩
  exact Finset.mem_sup.2 ⟨σ, hU.mem_toFinset.2 hσ, hx⟩

/-- If `P` is nonempty and any two elements of `P` have a lower bound, then the order complex of `P`
is contractible. -/
theorem contractibleSpace_orderComplex_of_isCodirected [Nonempty P] [IsCodirectedOrder P] :
    ContractibleSpace (orderComplex P).Realization :=
  contractibleSpace_orderComplex_orderDual_iff.1 contractibleSpace_orderComplex_of_isDirected

end TopComb.Carriers
