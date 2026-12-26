module

public import TopComb.ConnectedMaps.Fibers
public import TopComb.ConnectedMaps.HomotopyGroups

/-!
# Subposets and relations with highly connected fibers

* `TopComb.ConnectedMaps.isNConnected_subtype_of_isConnBelow_Ici`, `…_Iic`: let `A` be a subset of a
  poset `Z` such that for every `z ∉ A` the set of the elements of `A` above `z` (or below `z`) is
  `(n - 1)`-connected. Then the inclusion of `A` into `Z` is an `n`-connected map.

Let `R` be a relation between two posets `P` and `Q` that is closed under passing to smaller
elements.

* `TopComb.ConnectedMaps.isConnBelow_iff_of_relation`: if for every `p` the set of the `q` with
  `R p q` is `(n - 1)`-connected, and the same holds with `P` and `Q` interchanged, then `P` is
  `(n - 1)`-connected if and only if `Q` is.
* `TopComb.ConnectedMaps.exists_isNConnected_of_relation`: if for every `p` the set of the `q` with
  `R p q` is contractible, and for every `q` the set of the `p` with `R p q` is
  `(n - 1)`-connected, then there is an `n`-connected map from the order complex of `P` to the order
  complex of `Q`.

If all these sets are contractible, then `P` and `Q` are homotopy equivalent
(`TopComb.Nerve.nonempty_homotopyEquiv_of_relation`). For the proof, `P` and the dual of `Q` are
subposets of the *collage* `TopComb.ConnectedMaps.Collage` of the relation, their disjoint union in
which `p` is below `q` if `R p q`.

## References

* D. Quillen, *Homotopy properties of the poset of nontrivial p-subgroups of a group*, Adv. Math. 28
  (1978), 101–128, Propositions 1.7 and 7.6.
* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, 1819–1872,
  Theorem 10.10.
-/

@[expose] public section

noncomputable section

open Set AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.SetLike
open TauCeti.AbstractSimplicialComplex TopologicalSpace TopComb.Nerve TopComb.Carriers
open scoped ContinuousMap

namespace TopComb.ConnectedMaps

/-! ### Subposets -/

section Subposet

variable {Z : Type*} [PartialOrder Z] [DecidableEq Z] {n : ℕ}

/-- **Subposets with highly connected upper fibers.** Let `A` be a subset of a poset `Z` such that
for every `z ∉ A` the poset of the elements `a ∈ A` with `z ≤ a` is `(n - 1)`-connected. Then the
inclusion of `A` into `Z` induces an `n`-connected map of order complexes. -/
theorem isNConnected_subtype_of_isConnBelow_Ici (A : Set Z)
    (h : ∀ z ∉ A, IsConnBelow n (orderComplex {a : A // z ≤ a.1}).Realization) :
    (orderComplexMap (OrderHom.Subtype.val (· ∈ A))).realizationMap.IsNConnected n := by
  refine isNConnected_orderComplexMap_of_isConnBelow_Ici _ fun z => ?_
  by_cases hz : z ∈ A
  · have := contractibleSpace_poly_fullSub_iff.1 (contractibleSpace_poly_fullSub_of_comparable
      (S := {a : A | z ≤ a.1}) (c := ⟨z, hz⟩) (le_refl z) fun a ha => Or.inr ha)
    exact IsConnBelow.of_contractibleSpace (X := (orderComplex {a : A // z ≤ a.1}).Realization) n
  · exact h z hz

/-- **Subposets with highly connected lower fibers.** Let `A` be a subset of a poset `Z` such that
for every `z ∉ A` the poset of the elements `a ∈ A` with `a ≤ z` is `(n - 1)`-connected. Then the
inclusion of `A` into `Z` induces an `n`-connected map of order complexes. -/
theorem isNConnected_subtype_of_isConnBelow_Iic (A : Set Z)
    (h : ∀ z ∉ A, IsConnBelow n (orderComplex {a : A // a.1 ≤ z}).Realization) :
    (orderComplexMap (OrderHom.Subtype.val (· ∈ A))).realizationMap.IsNConnected n := by
  refine isNConnected_orderComplexMap_of_isConnBelow_Iic _ fun z => ?_
  by_cases hz : z ∈ A
  · have := contractibleSpace_poly_fullSub_iff.1 (contractibleSpace_poly_fullSub_of_comparable
      (S := {a : A | a.1 ≤ z}) (c := ⟨z, hz⟩) (le_refl z) fun a ha => Or.inl ha)
    exact IsConnBelow.of_contractibleSpace (X := (orderComplex {a : A // a.1 ≤ z}).Realization) n
  · exact h z hz

end Subposet

/-! ### The collage of a relation -/

section Collage

attribute [local instance] Classical.decEq

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q] {R : P → Q → Prop}

/-- The collage of a relation `R` between two posets that is closed under passing to smaller
elements of `P` and to larger elements of `Q`: the disjoint union of `P` and `Q`, in which `p ≤ q`
if and only if `R p q`. -/
def Collage (_ : ∀ {p p' q q'}, p' ≤ p → q ≤ q' → R p q → R p' q') : Type _ := P ⊕ Q

variable (hR : ∀ {p p' q q'}, p' ≤ p → q ≤ q' → R p q → R p' q')

instance : PartialOrder (Collage hR) where
  le
    | .inl p, .inl p' => p ≤ p'
    | .inl p, .inr q => R p q
    | .inr _, .inl _ => False
    | .inr q, .inr q' => q ≤ q'
  le_refl := by rintro (p | q) <;> exact le_rfl
  le_trans := by
    rintro (p | q) (p' | q') (p'' | q'') h h'
    exacts [le_trans (α := P) h h', hR h le_rfl h', h'.elim, hR le_rfl h' h, h.elim, h.elim,
      h'.elim, le_trans (α := Q) h h']
  le_antisymm := by
    rintro (p | q) (p' | q') h h'
    exacts [congrArg Sum.inl (le_antisymm (α := P) h h'), h'.elim, h.elim,
      congrArg Sum.inr (le_antisymm (α := Q) h h')]

/-- The inclusion of the lower poset into the collage. -/
def collageInl : P →o Collage hR := ⟨Sum.inl, fun _ _ h => h⟩

/-- The inclusion of the upper poset into the collage. -/
def collageInr : Q →o Collage hR := ⟨Sum.inr, fun _ _ h => h⟩

/-- The inclusion of `P` into the collage is `n`-connected if for every `q` the poset of the `p`
with `R p q` is `(n - 1)`-connected. -/
theorem isNConnected_collageInl {n : ℕ}
    (h : ∀ q, IsConnBelow n (orderComplex {p // R p q}).Realization) :
    (orderComplexMap (collageInl hR)).realizationMap.IsNConnected n := by
  refine isNConnected_orderComplexMap_of_isConnBelow_Iic _ fun z => ?_
  rcases z with p | q
  · have := contractibleSpace_poly_fullSub_iff.1 (contractibleSpace_poly_fullSub_of_comparable
      (S := Iic p) self_mem_Iic fun a ha => Or.inl ha)
    exact IsConnBelow.of_contractibleSpace (X := (orderComplex (Iic p)).Realization) n
  · exact h q

/-- The inclusion of `Q` into the collage is `n`-connected if for every `p` the poset of the `q`
with `R p q` is `(n - 1)`-connected. -/
theorem isNConnected_collageInr {n : ℕ}
    (h : ∀ p, IsConnBelow n (orderComplex {q // R p q}).Realization) :
    (orderComplexMap (collageInr hR)).realizationMap.IsNConnected n := by
  refine isNConnected_orderComplexMap_of_isConnBelow_Ici _ fun z => ?_
  rcases z with p | q
  · exact h p
  · have := contractibleSpace_poly_fullSub_iff.1 (contractibleSpace_poly_fullSub_of_comparable
      (S := Ici q) self_mem_Ici fun a ha => Or.inr ha)
    exact IsConnBelow.of_contractibleSpace (X := (orderComplex (Ici q)).Realization) n

/-- The inclusion of `Q` into the collage is a homotopy equivalence if for every `p` the poset of
the `q` with `R p q` is contractible. -/
theorem exists_homotopyEquiv_collageInr
    (h : ∀ p, ContractibleSpace (orderComplex {q // R p q}).Realization) :
    ∃ e : (orderComplex Q).Realization ≃ₕ (orderComplex (Collage hR)).Realization,
      e.toFun = (orderComplexMap (collageInr hR)).realizationMap := by
  refine exists_homotopyEquiv_orderComplexMap_of_contractible_Ici _ fun z => ?_
  rcases z with p | q
  · exact h p
  · exact contractibleSpace_poly_fullSub_iff.1 (contractibleSpace_poly_fullSub_of_comparable
      (S := Ici q) self_mem_Ici fun a ha => Or.inr ha)

include hR in
/-- Let `R` be a relation between posets `P` and `Q` that is closed under passing to smaller
elements of `P` and to larger elements of `Q`. If for every `p` the poset of the `q` with `R p q` is
contractible, and for every `q` the poset of the `p` with `R p q` is `(n - 1)`-connected, then there
is an `n`-connected map from the order complex of `P` to the order complex of `Q`. -/
theorem exists_isNConnected_of_relation' {n : ℕ}
    (hP : ∀ p, ContractibleSpace (orderComplex {q // R p q}).Realization)
    (hQ : ∀ q, IsConnBelow n (orderComplex {p // R p q}).Realization) :
    ∃ f : C((orderComplex P).Realization, (orderComplex Q).Realization), f.IsNConnected n := by
  obtain ⟨e, -⟩ := exists_homotopyEquiv_collageInr hR hP
  exact ⟨e.symm.toFun.comp (orderComplexMap (collageInl hR)).realizationMap,
    e.symm.isWeakHomotopyEquivalence.isNConnected_comp_iff.2 (isNConnected_collageInl hR hQ)⟩

end Collage

/-! ### Relations that are closed under passing to smaller elements -/

section Relation

attribute [local instance] Classical.decEq

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q] {R : P → Q → Prop} {n : ℕ}

private theorem isConnBelow_dual_fiber {S : Q → Prop} {m : ℕ} :
    IsConnBelow m (orderComplex {q : Qᵒᵈ // S (OrderDual.ofDual q)}).Realization ↔
      IsConnBelow m (orderComplex {q // S q}).Realization :=
  isConnBelow_orderComplex_orderDual_iff (P := {q // S q})

/-- **Relations with highly connected fibers** (the connectivity version of a theorem of D. Quillen,
*Homotopy properties of the poset of nontrivial p-subgroups of a group*, Adv. Math. 28 (1978),
Proposition 1.7; A. Björner, *Topological methods*, Handbook of Combinatorics, 1995, Theorem 10.10).
Let `R` be a relation between posets `P` and `Q` that is closed under passing to smaller elements.
If for every `p` the poset of the `q` with `R p q` is `(n - 1)`-connected and for every `q` the
poset of the `p` with `R p q` is `(n - 1)`-connected, then for `m ≤ n` the poset `P` is
`(m - 1)`-connected if and only if `Q` is. -/
theorem isConnBelow_iff_of_relation (hR : ∀ {p p' q q'}, p' ≤ p → q' ≤ q → R p q → R p' q')
    (hP : ∀ p, IsConnBelow n (orderComplex {q // R p q}).Realization)
    (hQ : ∀ q, IsConnBelow n (orderComplex {p // R p q}).Realization) {m : ℕ} (hm : m ≤ n) :
    IsConnBelow m (orderComplex P).Realization ↔ IsConnBelow m (orderComplex Q).Realization := by
  let R' : P → Qᵒᵈ → Prop := fun p q => R p (OrderDual.ofDual q)
  have hR' : ∀ {p p' q q'}, p' ≤ p → q ≤ q' → R' p q → R' p' q' := fun hp hq h => hR hp hq h
  rw [isConnBelow_iff_of_isNConnected (isNConnected_collageInl hR' fun q => hQ q) hm,
    ← isConnBelow_orderComplex_orderDual_iff (P := Q)]
  exact (isConnBelow_iff_of_isNConnected
    (isNConnected_collageInr hR' fun p => isConnBelow_dual_fiber.2 (hP p)) hm).symm

/-- **Relations with highly connected fibers on one side.** Let `R` be a relation between posets `P`
and `Q` that is closed under passing to smaller elements. If for every `p` the poset of the `q` with
`R p q` is contractible, and for every `q` the poset of the `p` with `R p q` is
`(n - 1)`-connected, then there is an `n`-connected map from the order complex of `P` to the order
complex of `Q`. -/
theorem exists_isNConnected_of_relation
    (hR : ∀ {p p' q q'}, p' ≤ p → q' ≤ q → R p q → R p' q')
    (hP : ∀ p, ContractibleSpace (orderComplex {q // R p q}).Realization)
    (hQ : ∀ q, IsConnBelow n (orderComplex {p // R p q}).Realization) :
    ∃ f : C((orderComplex P).Realization, (orderComplex Q).Realization), f.IsNConnected n := by
  let R' : P → Qᵒᵈ → Prop := fun p q => R p (OrderDual.ofDual q)
  have hR' : ∀ {p p' q q'}, p' ≤ p → q ≤ q' → R' p q → R' p' q' := fun hp hq h => hR hp hq h
  obtain ⟨f, hf⟩ := exists_isNConnected_of_relation' (R := R') hR' (fun p => by
    have := hP p
    exact (orderComplexDualHomeomorph {q // R p q}).symm.contractibleSpace) hQ
  exact ⟨ContinuousMap.comp ⟨_, (orderComplexDualHomeomorph Q).symm.continuous⟩ f,
    ((orderComplexDualHomeomorph Q).symm.toHomotopyEquiv.isWeakHomotopyEquivalence
      |>.isNConnected_comp_iff).2 hf⟩

end Relation

end TopComb.ConnectedMaps
