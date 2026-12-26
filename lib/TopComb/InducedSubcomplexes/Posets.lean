module

public import TopComb.ConnectedMaps.Relations

/-!
# Subposets whose complement has highly connected upper sets

Let `A` be a subset of a poset `P` such that `P_{> x}` is highly connected for every `x ∉ A`. Then
the inclusion of `A` into `P` is a highly connected map of order complexes. The poset may be
infinite; it is assumed that there is no infinite strictly increasing sequence of elements outside
of `A`, for instance because `P` has finite rank.

`IsConnBelow n X` says that `X` is `(n - 1)`-connected.

* `TopComb.InducedSubcomplexes.isNConnected_orderComplexMap_subtype`: if `P_{> x}` is
  `(n - 1)`-connected for all `x ∉ A`, the inclusion of `A` into `P` is an `n`-connected map.
* `TopComb.InducedSubcomplexes.isConnBelow_orderComplex_iff`: then `A` is `(n - 1)`-connected if and
  only if `P` is.
* `TopComb.InducedSubcomplexes.isConnBelow_orderComplex_of_subset`: if `A` is `n`-connected, then so
  is `P`.
* `TopComb.InducedSubcomplexes.exists_homotopyEquiv_orderComplexMap_subtype`: if `P_{> x}` is
  contractible for all `x ∉ A`, the inclusion is a homotopy equivalence.

## References

* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, 1819–1872,
  Lemma 11.12.
-/

@[expose] public section

open Set TauCeti.AbstractSimplicialComplex TopologicalSpace TopComb.Nerve TopComb.Carriers
  TopComb.ConnectedMaps
open scoped ContinuousMap

namespace TopComb.InducedSubcomplexes

variable {P : Type*} [PartialOrder P] {A : Set P} {n : ℕ}

/-- If the chains outside of `A` have at most `N` elements, there is no infinite strictly increasing
sequence outside of `A`. -/
theorem wellFoundedGT_compl_of_card_le {N : ℕ}
    (hN : ∀ σ ∈ orderComplex P, (∀ v ∈ σ, v ∉ A) → σ.card ≤ N) : WellFoundedGT ↥(Aᶜ) := by
  refine RelEmbedding.wellFounded_iff_isEmpty.2 ⟨fun f => ?_⟩
  have hf : StrictMono fun k => (f k).1 := fun a b h => f.map_rel_iff.2 h
  have h := hN ((Finset.range (N + 1)).map ⟨_, hf.injective⟩)
    (mem_orderComplex_iff'.2 ⟨by simp, ?_⟩)
    fun v hv => ?_
  · rw [Finset.card_map, Finset.card_range] at h
    omega
  · intro p hp q hq
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hp
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 hq
    exact (le_total a b).imp (hf.monotone ·) (hf.monotone ·)
  · obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hv
    exact (f a).2

variable [DecidableEq P] [WellFoundedGT ↥(Aᶜ)]

/-- The elements of `A` above `x`, as a subset of `P_{> x}`. -/
def fiberIso {x : P} (hx : x ∉ A) :
    {z : Ioi x // z.1 ∈ A} ≃o {a : A // x ≤ a.1} where
  toFun z := ⟨⟨z.1.1, z.2⟩, z.1.2.le⟩
  invFun a := ⟨⟨a.1.1, lt_of_le_of_ne a.2 fun h => hx (h ▸ a.1.2)⟩, a.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- The elements of `A` above an element of `P_{> x}`, considered in `P_{> x}` or in `P`. -/
def fiberIoiIso {x : P} (z : Ioi x) :
    {a : {z : Ioi x // z.1 ∈ A} // z ≤ a.1} ≃o {a : A // z.1 ≤ a.1} where
  toFun a := ⟨⟨a.1.1.1, a.1.2⟩, a.2⟩
  invFun a := ⟨⟨⟨a.1.1, lt_of_lt_of_le z.2 a.2⟩, a.1.2⟩, a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- If `P_{> x}` is `(n - 1)`-connected for every `x ∉ A`, then so is the set of the elements of `A`
above `x`, for every `x ∉ A`. -/
theorem isConnBelow_fiber (h : ∀ x ∉ A, IsConnBelow n (orderComplex (Ioi x)).Realization) {x : P}
    (hx : x ∉ A) : IsConnBelow n (orderComplex {a : A // x ≤ a.1}).Realization := by
  induction hx' : (⟨x, hx⟩ : ↥(Aᶜ)) using WellFoundedGT.induction generalizing x with
  | ind y ih =>
    subst hx'
    rw [← IsConnBelow.homeomorph_iff (orderComplexHomeomorphOfOrderIso (fiberIso hx))]
    refine (isConnBelow_iff_of_isNConnected (isNConnected_subtype_of_isConnBelow_Ici
      {z : Ioi x | z.1 ∈ A} fun z hz => ?_) le_rfl).2 (h x hx)
    exact (IsConnBelow.homeomorph_iff (orderComplexHomeomorphOfOrderIso (fiberIoiIso z)) n).2
      (ih ⟨z.1, hz⟩ z.2 hz rfl)

/-- **Subposets whose complement has highly connected upper sets** (A. Björner, *Topological
methods*, Handbook of Combinatorics, 1995, Lemma 11.12 and its proof). Let `A` be a subset of a
poset `P` without infinite strictly increasing sequences outside of `A`, such that `P_{> x}` is
`(n - 1)`-connected for every `x ∉ A`. Then the inclusion of `A` into `P` induces an `n`-connected
map of order complexes. -/
theorem isNConnected_orderComplexMap_subtype
    (h : ∀ x ∉ A, IsConnBelow n (orderComplex (Ioi x)).Realization) :
    (orderComplexMap (OrderHom.Subtype.val (· ∈ A))).realizationMap.IsNConnected n :=
  isNConnected_subtype_of_isConnBelow_Ici A fun _ hz => isConnBelow_fiber h hz

/-- **Subposets whose complement has highly connected upper sets** (A. Björner, *Topological
methods*, Handbook of Combinatorics, 1995, Lemma 11.12). If `P_{> x}` is `(n - 1)`-connected for
every `x ∉ A`, then `A` is `(m - 1)`-connected if and only if `P` is, for every `m ≤ n`. -/
theorem isConnBelow_orderComplex_iff
    (h : ∀ x ∉ A, IsConnBelow n (orderComplex (Ioi x)).Realization) {m : ℕ} (hm : m ≤ n) :
    IsConnBelow m (orderComplex A).Realization ↔ IsConnBelow m (orderComplex P).Realization :=
  isConnBelow_iff_of_isNConnected (isNConnected_orderComplexMap_subtype h) hm

/-- If `P_{> x}` is `(n - 1)`-connected for every `x ∉ A` and `A` is `n`-connected, then `P` is
`n`-connected. -/
theorem isConnBelow_orderComplex_of_subset
    (h : ∀ x ∉ A, IsConnBelow n (orderComplex (Ioi x)).Realization)
    (hA : IsConnBelow (n + 1) (orderComplex A).Realization) :
    IsConnBelow (n + 1) (orderComplex P).Realization :=
  isConnBelow_succ_of_isNConnected (isNConnected_orderComplexMap_subtype h) hA

/-- **Subposets whose complement has contractible upper sets** (A. Björner, *Topological methods*,
Handbook of Combinatorics, 1995, p. 1858). If `P_{> x}` is contractible for every `x ∉ A`, the
inclusion of `A` into `P` induces a homotopy equivalence of order complexes. -/
theorem exists_homotopyEquiv_orderComplexMap_subtype
    (h : ∀ x ∉ A, ContractibleSpace (orderComplex (Ioi x)).Realization) :
    ∃ e : (orderComplex A).Realization ≃ₕ (orderComplex P).Realization,
      e.toFun = (orderComplexMap (OrderHom.Subtype.val (· ∈ A))).realizationMap := by
  have hw := ContinuousMap.isWeakHomotopyEquivalence_iff_forall_isNConnected.2 fun n =>
    isNConnected_orderComplexMap_subtype (n := n) fun x hx => by
      have := h x hx
      exact IsConnBelow.of_contractibleSpace n
  have := cwType_realization (orderComplex A)
  have := cwType_realization (orderComplex P)
  exact ⟨hw.homotopyEquiv, hw.homotopyEquiv_toFun⟩

end TopComb.InducedSubcomplexes
