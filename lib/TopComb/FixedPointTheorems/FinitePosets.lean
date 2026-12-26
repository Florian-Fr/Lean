module

public import TopComb.LefschetzFixedPoint.Lattices
public import TopComb.LefschetzFixedPoint.BooleanAutomorphisms

/-!
# Fixed points in finite posets: antichains and Boolean algebras

* `TopComb.existsUnique_apply_eq_of_monotone_of_isAntichain`: if the fixed points of an
  order-preserving map of a finite `ℚ`-acyclic poset are pairwise incomparable, there is exactly
  one. So two or more pairwise incomparable elements are not the set of fixed points of such a map.
* `TopComb.card_fixedPointFree_orderIso_booleanAlgebra`: the proper part of a finite Boolean algebra
  with `n` atoms has `(n - 1)!` automorphisms without fixed points.

## References

* A. Björner, *Topological methods*, in: Handbook of Combinatorics (R. L. Graham, M. Grötschel,
  L. Lovász, eds.), Elsevier, 1995, pp. 1819–1872, Section 3.
* K. Baclawski, A. Björner, *Fixed points in partially ordered sets*, Adv. Math. 31 (1979),
  263–287.
-/

@[expose] public section

open Finset AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti
  TauCeti.AbstractSimplicialComplex TopComb.Nerve
open scoped Nat

namespace TopComb

/-- A finite antichain whose order complex has reduced Euler characteristic `0` has exactly one
element. -/
theorem existsUnique_mem_of_isAntichain_of_reducedEulerChar_eq_zero {P : Type*} [PartialOrder P]
    [Finite P] {S : Set P} (hS : IsAntichain (· ≤ ·) S)
    (h : (orderComplex S).reducedEulerChar = 0) : ∃! p, p ∈ S := by
  classical
  have hfix : (fullSub (orderComplex P).toPreAbstractSimplicialComplex S).faces.Finite :=
    Set.toFinite _
  rw [← reducedEulerChar_fullSub_orderComplex, PreAbstractSimplicialComplex.reducedEulerChar_def,
    sub_eq_zero, eulerChar_eq_sum_toFinset hfix] at h
  -- the chains are the sets with one element
  have hcard : ∀ s ∈ hfix.toFinset, s.card = 1 := fun s hs => by
    obtain ⟨hne, hch, hs'⟩ := mem_fullSub_orderComplex.1 (hfix.mem_toFinset.1 hs)
    refine le_antisymm (card_le_one.2 fun a ha b hb => ?_) hne.card_pos
    exact (hch a ha b hb).elim (hS.eq (hs' a ha) (hs' b hb)) fun h =>
      (hS.eq (hs' b hb) (hs' a ha) h).symm
  rw [sum_congr rfl (g := fun _ => (1 : ℤ)) fun s hs => by rw [hcard s hs]; norm_num, sum_const,
    nsmul_one, Nat.cast_eq_one, card_eq_one] at h
  obtain ⟨s, hs⟩ := h
  have hmem : ∀ p ∈ S, ({p} : Finset P) = s := fun p hp =>
    mem_singleton.1 (hs ▸ hfix.mem_toFinset.2 (mem_fullSub_orderComplex.2
      ⟨singleton_nonempty p, by simp, fun q hq => by rwa [mem_singleton.1 hq]⟩))
  obtain ⟨⟨p, hp⟩, -, hps⟩ :=
    mem_fullSub_orderComplex.1 (hfix.mem_toFinset.1 (hs ▸ mem_singleton_self s))
  exact ⟨p, hps p hp, fun q hq => singleton_injective ((hmem q hq).trans (hmem p (hps p hp)).symm)⟩

/-- **Pairwise incomparable fixed points** (K. Baclawski, A. Björner; Björner, *Topological
methods*, Section 3). Let `f` be an order-preserving map of a finite poset that is acyclic over a
field of characteristic zero. If the fixed points of `f` are pairwise incomparable, then there is
exactly one. -/
theorem existsUnique_apply_eq_of_monotone_of_isAntichain {P : Type*} [PartialOrder P] [Finite P]
    {k : Type*} [Field k] [CharZero k]
    (h : ∀ m, IsAcyclicBelow k (orderComplex P).toPreAbstractSimplicialComplex m) {f : P → P}
    (hf : Monotone f) (hanti : IsAntichain (· ≤ ·) {p | f p = p}) : ∃! p, f p = p :=
  existsUnique_mem_of_isAntichain_of_reducedEulerChar_eq_zero hanti
    (reducedEulerChar_fixedPoints_of_monotone h hf)

/-- An order isomorphism of bounded orders restricts to one of the proper parts. -/
def properPartIso {A B : Type*} [PartialOrder A] [BoundedOrder A] [PartialOrder B] [BoundedOrder B]
    (e : A ≃o B) : {y : A // y ≠ ⊥ ∧ y ≠ ⊤} ≃o {y : B // y ≠ ⊥ ∧ y ≠ ⊤} where
  toEquiv := e.toEquiv.subtypeEquiv fun y => by
    simp
  map_rel_iff' := e.le_iff_le

/-- The number of the automorphisms without fixed points is the same for isomorphic posets. -/
theorem card_fixedPointFree_orderIso_congr {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) :
    Nat.card {f : P ≃o P // ∀ y, f y ≠ y} = Nat.card {f : Q ≃o Q // ∀ y, f y ≠ y} := by
  refine Nat.card_congr (Equiv.subtypeEquiv
    { toFun := fun f => (e.symm.trans f).trans e
      invFun := fun f => (e.trans f).trans e.symm
      left_inv := fun f => by ext; simp
      right_inv := fun f => by ext; simp } fun f => ?_)
  change _ ↔ ∀ y, e (f (e.symm y)) ≠ y
  rw [e.forall_congr_left]
  simp [OrderIso.eq_symm_apply]

/-- **The automorphisms without fixed points of the proper part of a finite Boolean algebra**
(Björner, *Topological methods*, Section 3). If a finite Boolean algebra has `n` atoms, then the
poset of its elements different from `0` and `1` has exactly `(n - 1)!` order automorphisms without
fixed points. -/
theorem card_fixedPointFree_orderIso_booleanAlgebra (B : Type*) [BooleanAlgebra B] [Finite B] :
    Nat.card {e : {y : B // y ≠ ⊥ ∧ y ≠ ⊤} ≃o {y : B // y ≠ ⊥ ∧ y ≠ ⊤} // ∀ y, e y ≠ y} =
      (Nat.card {a : B // IsAtom a} - 1)! := by
  classical
  have := Fintype.ofFinite B
  let _ : CompleteAtomicBooleanAlgebra B := Fintype.toCompleteAtomicBooleanAlgebra B
  rw [← card_fixedPointFree_orderIso_booleanProperPart]
  exact card_fixedPointFree_orderIso_congr
    (properPartIso CompleteAtomicBooleanAlgebra.toSetOfIsAtom)

end TopComb
