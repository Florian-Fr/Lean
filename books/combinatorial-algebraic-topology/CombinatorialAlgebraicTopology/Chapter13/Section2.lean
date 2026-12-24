module

public import TopComb.Nerve.ClosureCollapse

/-!
# Chapter 13, Section 2: closure operators

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 13.2.1, p. 232.

The order complex `Δ(P)` is `orderComplex P`; its simplices are the nonempty finite chains. The
complex `Δ(φ(P))` is the subcomplex of `Δ(P)` of the chains in the image of `φ`, written
`fullSub (orderComplex P) (Set.range φ)`. A collapse is a finite sequence of elementary collapses.
-/

@[expose] public section

open PreAbstractSimplicialComplex AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open TopComb TopComb.Nerve

namespace CombinatorialAlgebraicTopology

variable {P : Type*} [PartialOrder P]

/-- **Definition 13.11** (p. 232). An order-preserving map `φ` of a poset to itself is a descending
closure operator if `φ² = φ` and `φ(x) ≤ x` for all `x`. -/
structure IsDescendingClosureOperator (φ : P →o P) : Prop where
  /-- The map is idempotent. -/
  idem : ∀ x, φ (φ x) = φ x
  /-- The map is descending. -/
  le : ∀ x, φ x ≤ x

/-- **Definition 13.11** (p. 232). An order-preserving map `φ` of a poset to itself is an ascending
closure operator if `φ² = φ` and `φ(x) ≥ x` for all `x`. -/
structure IsAscendingClosureOperator (φ : P →o P) : Prop where
  /-- The map is idempotent. -/
  idem : ∀ x, φ (φ x) = φ x
  /-- The map is ascending. -/
  le : ∀ x, x ≤ φ x

/-- **Definition 13.11** (p. 232): the ascending closure operators are Mathlib's closure
operators. -/
theorem definition_13_11_ascending (φ : P →o P) :
    IsAscendingClosureOperator φ ↔ ∃ c : ClosureOperator P, c.toOrderHom = φ := by
  constructor
  · intro h
    exact ⟨ClosureOperator.mk' φ φ.monotone h.le fun x => (h.idem x).le, rfl⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c.idempotent, c.le_closure⟩

/-- **Definition 13.11** (p. 232): `φ` is a descending closure operator on `P` if and only if it is
an ascending one on the poset with the reversed order. -/
theorem definition_13_11_descending (φ : P →o P) :
    IsDescendingClosureOperator φ ↔ IsAscendingClosureOperator φ.dual :=
  ⟨fun h => ⟨h.idem, h.le⟩, fun h => ⟨h.idem, h.le⟩⟩

/-- **Theorem 13.12** (p. 232). Let `P` be a finite poset and `φ` a descending closure operator.
Then `Δ(P)` collapses onto `Δ(φ(P))`. -/
theorem theorem_13_12 [Finite P] {φ : P →o P} (h : IsDescendingClosureOperator φ) :
    CollapsesTo (orderComplex P).toPreAbstractSimplicialComplex
      (fullSub (orderComplex P).toPreAbstractSimplicialComplex (Set.range φ)) :=
  collapsesTo_range_of_descending φ h.idem h.le

/-- **Theorem 13.12** (p. 232), the second sentence: the same is true for an ascending closure
operator. -/
theorem theorem_13_12_ascending [Finite P] {φ : P →o P} (h : IsAscendingClosureOperator φ) :
    CollapsesTo (orderComplex P).toPreAbstractSimplicialComplex
      (fullSub (orderComplex P).toPreAbstractSimplicialComplex (Set.range φ)) :=
  collapsesTo_range_of_ascending φ h.idem h.le

/-- The text after **Definition 13.11** (p. 232), for a finite poset: a descending or ascending
closure operator induces a strong deformation retraction of the realization of `Δ(P)` onto the
points supported on `Δ(φ(P))`. -/
theorem definition_13_11_retraction [Finite P] {φ : P →o P}
    (h : IsDescendingClosureOperator φ ∨ IsAscendingClosureOperator φ) :
    let Y : Set (Realization (orderComplex P)) :=
      {x | x.1.support ∈ fullSub (orderComplex P).toPreAbstractSimplicialComplex (Set.range φ)}
    ∃ r : C(Realization (orderComplex P), Y), (∀ y : Y, r y = y) ∧
      (ContinuousMap.id _).HomotopicRel (ContinuousMap.comp ⟨Subtype.val, continuous_subtype_val⟩ r)
        Y :=
  exists_retraction_realization_of_collapsesTo (h.elim theorem_13_12 theorem_13_12_ascending)

end CombinatorialAlgebraicTopology
