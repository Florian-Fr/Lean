module

public import TopComb.LefschetzFixedPoint.Posets
public import TopComb.PosetFibers.Complementation

/-!
# Fixed points in the proper parts of finite lattices

Let `L` be a finite lattice with least element `0` and greatest element `1`, and let `z ∈ L` be
different from `0` and `1`. The poset of the elements `y ≠ 0, 1` that are no complements of `z` has
a contractible order complex, by a theorem of A. Björner and J. W. Walker. So it has the fixed point
property:

* `TopComb.exists_apply_eq_of_monotone_diff_isCompl`: every order-preserving self-map of the poset
  of the elements `y ≠ 0, 1` that are no complements of `z` has a fixed point.
* `TopComb.exists_apply_eq_of_not_complementedLattice`: if `L` is not complemented, then every
  order-preserving self-map of `L ∖ {0, 1}` has a fixed point.
* `TopComb.exists_apply_eq_of_monotone_booleanAlgebra_diff_singleton`: if one element is removed
  from the proper part of a finite Boolean algebra, then the rest has the fixed point property.

## References

* A. Björner, *Topological methods*, in: Handbook of Combinatorics (R. L. Graham, M. Grötschel,
  L. Lovász, eds.), Elsevier, 1995, pp. 1819–1872, Theorem 3.1.
* K. Baclawski, A. Björner, *Fixed points in partially ordered sets*, Adv. Math. 31 (1979),
  263–287.
-/

@[expose] public section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti
  TauCeti.AbstractSimplicialComplex TopComb.Nerve

namespace TopComb

/-- A subset of a finite poset with a contractible order complex is acyclic over every commutative
ring. -/
theorem isAcyclicBelow_orderComplex_of_contractibleSpace_fullSub {P : Type*} [PartialOrder P]
    [Finite P] (S : Set P)
    [ContractibleSpace (Poly (fullSub (orderComplex P).toPreAbstractSimplicialComplex S))]
    (R : Type*) [CommRing R] (m : ℕ) :
    IsAcyclicBelow R (orderComplex S).toPreAbstractSimplicialComplex m := by
  classical
  exact (isAcyclicBelow_fullSub_orderComplex_iff R S m).1
    ((isAcyclicBelow_of_isConnBelow (TopologicalSpace.IsConnBelow.of_contractibleSpace m)).mono
      (Nat.le_succ m))

/-- **The fixed point property of a subset with a contractible order complex.** If the order complex
of a subset `S` of a finite poset is contractible, then every order-preserving map `S → S` has a
fixed point. -/
theorem exists_apply_eq_of_monotone_of_contractibleSpace_fullSub {P : Type*} [PartialOrder P]
    [Finite P] (S : Set P)
    [ContractibleSpace (Poly (fullSub (orderComplex P).toPreAbstractSimplicialComplex S))]
    {f : S → S} (hf : Monotone f) : ∃ y, f y = y :=
  exists_apply_eq_of_monotone (k := ℚ)
    (isAcyclicBelow_orderComplex_of_contractibleSpace_fullSub S ℚ) hf

section Lattice

variable {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] {z : L}

/-- **The proper part of a finite lattice without the complements of an element** (K. Baclawski,
A. Björner; Björner, *Topological methods*, Theorem 3.1). Let `z` be an element of a finite lattice,
different from `0` and `1`. Every order-preserving self-map of the poset of the elements that are
different from `0` and `1` and are no complements of `z` has a fixed point. -/
theorem exists_apply_eq_of_monotone_diff_isCompl (hbot : z ≠ ⊥) (htop : z ≠ ⊤)
    {f : ↥({y : L | y ≠ ⊥ ∧ y ≠ ⊤} \ {y | IsCompl z y}) →
      ↥({y : L | y ≠ ⊥ ∧ y ≠ ⊤} \ {y | IsCompl z y})} (hf : Monotone f) : ∃ y, f y = y := by
  have := contractibleSpace_fullSub_diff_isCompl hbot htop
  exact exists_apply_eq_of_monotone_of_contractibleSpace_fullSub _ hf

/-- If an element `z` of a finite lattice, different from `0` and `1`, has no complement, then every
order-preserving self-map of the proper part of the lattice has a fixed point. -/
theorem exists_apply_eq_of_monotone_of_forall_not_isCompl (hbot : z ≠ ⊥) (htop : z ≠ ⊤)
    (h : ∀ y, ¬ IsCompl z y) {f : {y : L // y ≠ ⊥ ∧ y ≠ ⊤} → {y : L // y ≠ ⊥ ∧ y ≠ ⊤}}
    (hf : Monotone f) : ∃ y, f y = y := by
  have := contractibleSpace_fullSub_of_forall_not_isCompl hbot htop h
  exact exists_apply_eq_of_monotone_of_contractibleSpace_fullSub {y : L | y ≠ ⊥ ∧ y ≠ ⊤} hf

/-- **The proper part of a noncomplemented finite lattice has the fixed point property**
(K. Baclawski, A. Björner; Björner, *Topological methods*, Theorem 3.1). -/
theorem exists_apply_eq_of_not_complementedLattice (h : ¬ ComplementedLattice L)
    {f : {y : L // y ≠ ⊥ ∧ y ≠ ⊤} → {y : L // y ≠ ⊥ ∧ y ≠ ⊤}} (hf : Monotone f) :
    ∃ y, f y = y := by
  obtain ⟨z, hz⟩ : ∃ z : L, ∀ y, ¬ IsCompl z y := by
    by_contra! hc
    exact h ⟨hc⟩
  refine exists_apply_eq_of_monotone_of_forall_not_isCompl ?_ ?_ hz hf
  · rintro rfl
    exact hz ⊤ isCompl_bot_top
  · rintro rfl
    exact hz ⊥ isCompl_top_bot

end Lattice

/-- **The proper part of a finite Boolean algebra without one element has the fixed point property**
(Björner, *Topological methods*, Section 3). -/
theorem exists_apply_eq_of_monotone_booleanAlgebra_diff_singleton {B : Type*} [BooleanAlgebra B]
    [Finite B] {w : B} (hbot : w ≠ ⊥) (htop : w ≠ ⊤)
    {f : {y : B // (y ≠ ⊥ ∧ y ≠ ⊤) ∧ y ≠ w} → {y : B // (y ≠ ⊥ ∧ y ≠ ⊤) ∧ y ≠ w}}
    (hf : Monotone f) : ∃ y, f y = y := by
  have h : {y : B | y ≠ ⊥ ∧ y ≠ ⊤} \ {y | IsCompl wᶜ y} = {y | (y ≠ ⊥ ∧ y ≠ ⊤) ∧ y ≠ w} := by
    ext y
    refine and_congr_right fun _ => not_congr ⟨fun h => ?_, ?_⟩
    · rw [← h.compl_eq, compl_compl]
    · rintro rfl
      exact isCompl_compl.symm
  have := contractibleSpace_fullSub_diff_isCompl (z := wᶜ) (by simpa using htop)
    (by simpa using hbot)
  rw [h] at this
  exact exists_apply_eq_of_monotone_of_contractibleSpace_fullSub
    {y : B | (y ≠ ⊥ ∧ y ≠ ⊤) ∧ y ≠ w} hf

end TopComb
