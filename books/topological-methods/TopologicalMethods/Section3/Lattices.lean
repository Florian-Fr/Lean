module

public import TopComb.Carriers.OrderHomotopy
public import TopComb.FixedPointTheorems.Overview

/-!
# Section 3: fixed points in lattices

A. Björner, *Topological methods*, Section 3, p. 1824.

A poset `P` has the fixed point property if every order-preserving map `f : P → P` has a fixed
point. The proper part `L̄` of a finite lattice `L` is the poset of the elements different from the
least element `⊥` and the greatest element `⊤`. The complements of `z` are the elements `y` with
`IsCompl z y`.
-/

public section

open TauCeti.AbstractSimplicialComplex TopComb Function
open scoped Nat

namespace TopologicalMethods

/-- **Section 3, the theorem of Davis and Tarski** (p. 1824): a lattice has the fixed point property
if and only if it is complete, that is, all subsets have a join and a meet. -/
theorem section_3_davis_tarski {L : Type*} [Lattice L] :
    (∀ f : L → L, Monotone f → ∃ x, f x = x) ↔
      ∀ S : Set L, (∃ a, IsLUB S a) ∧ ∃ a, IsGLB S a := by
  rw [forall_exists_apply_eq_iff_forall_exists_isLUB]
  refine ⟨fun h S => ⟨h S, ?_⟩, fun h S => (h S).1⟩
  obtain ⟨a, ha⟩ := h (lowerBounds S)
  exact ⟨a, isLUB_lowerBounds.1 ha⟩

/-- **Section 3, finite lattices** (p. 1824): a finite nonempty lattice has the fixed point
property. -/
theorem section_3_finite_lattice {L : Type*} [Lattice L] [Finite L] [Nonempty L] {f : L → L}
    (hf : Monotone f) : ∃ x, f x = x := by
  classical
  have := Fintype.ofFinite L
  let _ : BoundedOrder L := Fintype.toBoundedOrder L
  let _ : CompleteLattice L := Fintype.toCompleteLattice L
  exact ⟨OrderHom.lfp ⟨f, hf⟩, OrderHom.map_lfp ⟨f, hf⟩⟩

variable {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] {z : L}

/-- **Theorem 3.1** (Baclawski and Björner, p. 1824): let `z` be an element of the proper part of a
finite lattice. The poset `L̄ - Co(z)` of the elements of the proper part that are no complements of
`z` has the fixed point property. -/
theorem theorem_3_1 (h0 : z ≠ ⊥) (h1 : z ≠ ⊤)
    {f : ↥({y : L | y ≠ ⊥ ∧ y ≠ ⊤} \ {y | IsCompl z y}) →
      ↥({y : L | y ≠ ⊥ ∧ y ≠ ⊤} \ {y | IsCompl z y})} (hf : Monotone f) : ∃ y, f y = y :=
  exists_apply_eq_of_monotone_diff_isCompl h0 h1 hf

/-- **Theorem 3.1, noncomplemented lattices** (p. 1824): the proper part of a finite noncomplemented
lattice has the fixed point property. -/
theorem theorem_3_1_noncomplemented (h : ¬ ComplementedLattice L)
    {f : {y : L // y ≠ ⊥ ∧ y ≠ ⊤} → {y : L // y ≠ ⊥ ∧ y ≠ ⊤}} (hf : Monotone f) :
    ∃ y, f y = y :=
  exists_apply_eq_of_not_complementedLattice h hf

/-- **Section 3, the order complex of `L̄ - Co(z)`** (p. 1824): it is contractible. -/
theorem section_3_contractible (h0 : z ≠ ⊥) (h1 : z ≠ ⊤) :
    ContractibleSpace (orderComplex
      ↥({y : L | y ≠ ⊥ ∧ y ≠ ⊤} \ {y | IsCompl z y})).Realization := by
  classical
  exact Carriers.contractibleSpace_poly_fullSub_iff.1 (contractibleSpace_fullSub_diff_isCompl h0 h1)

/-- **Section 3, the topological fixed point property** (p. 1824): every continuous self-map of the
order complex of `L̄ - Co(z)` has a fixed point. -/
theorem section_3_topological_fixed_point_property (h0 : z ≠ ⊥) (h1 : z ≠ ⊤)
    (f : C((orderComplex ↥({y : L | y ≠ ⊥ ∧ y ≠ ⊤} \ {y | IsCompl z y})).Realization,
      (orderComplex ↥({y : L | y ≠ ⊥ ∧ y ≠ ⊤} \ {y | IsCompl z y})).Realization)) :
    ∃ x, f x = x := by
  have := section_3_contractible h0 h1
  have : CompactSpace (orderComplex
      ↥({y : L | y ≠ ⊥ ∧ y ≠ ⊤} \ {y | IsCompl z y})).Realization :=
    (orderComplex _).compactSpace_realization_iff_finite.2 inferInstance
  exact (AbstractSimplicialComplex.isTriangulable_realization
    _).isENR.exists_isFixedPt_of_contractibleSpace f

/-- **Section 3, Boolean lattices** (p. 1824): the proper part of a finite Boolean lattice with `n`
atoms has exactly `(n - 1)!` automorphisms without fixed points. -/
theorem section_3_boolean_automorphisms (B : Type*) [BooleanAlgebra B] [Finite B] :
    Nat.card {e : {y : B // y ≠ ⊥ ∧ y ≠ ⊤} ≃o {y : B // y ≠ ⊥ ∧ y ≠ ⊤} // ∀ y, e y ≠ y} =
      (Nat.card {a : B // IsAtom a} - 1)! :=
  card_fixedPointFree_orderIso_booleanAlgebra B

/-- **Section 3, Boolean lattices without an element** (p. 1824): the proper part of a finite
Boolean lattice without one of its elements `w` has the fixed point property. -/
theorem section_3_boolean_remove_element {B : Type*} [BooleanAlgebra B] [Finite B] {w : B}
    (h0 : w ≠ ⊥) (h1 : w ≠ ⊤)
    {f : {y : B // (y ≠ ⊥ ∧ y ≠ ⊤) ∧ y ≠ w} → {y : B // (y ≠ ⊥ ∧ y ≠ ⊤) ∧ y ≠ w}}
    (hf : Monotone f) : ∃ y, f y = y :=
  exists_apply_eq_of_monotone_booleanAlgebra_diff_singleton h0 h1 hf

end TopologicalMethods
