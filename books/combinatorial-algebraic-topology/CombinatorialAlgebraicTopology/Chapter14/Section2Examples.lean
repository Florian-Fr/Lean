module

public import TopComb.AcyclicCat.QuotientSmallPosets

/-!
# Chapter 14: Examples of quotients of posets

D. N. Kozlov, *Combinatorial Algebraic Topology*, Examples 14.9 and 14.10, pp. 249–250, and Example
14.15, p. 254.

`TwoPointLevels n` is the order sum of `n` antichains with two elements. Its elements are
`.of (i, b)` with `i : Fin n` and `b : Bool`, and `x < y` if and only if the level `i` of `x` is
smaller than the level of `y`. The group `ℤ₂` is `Equiv.Perm Bool`. A poset has an arrow `x ⟶ y` for
`x ≤ y`; in the book the arrows go from the larger to the smaller elements.
-/

@[expose] public section

open CategoryTheory Opposite Simplicial TopComb TopComb.AcyclicCat

namespace CombinatorialAlgebraicTopology

/-- **Example 14.9** (p. 249), the category. Let `ℤ₂` act on the order sum of two antichains with
two elements by simultaneously permuting the elements of both antichains. The quotient `P/ℤ₂` in the
category of acyclic categories has two objects, the two levels, and exactly two morphisms from the
first to the second one. -/
theorem example_14_9 : ∃ e : QuotientCat (diagonalAction 2) ≃ Fin 2,
    (∀ x : TwoPointLevels 2, e ((quotientπ (diagonalAction 2)).obj x) = x.level) ∧
      Nat.card (e.symm 0 ⟶ e.symm 1) = 2 := by
  refine ⟨quotientDiagonalEquiv 2, quotientDiagonalEquiv_mk, ?_⟩
  have h (i : Fin 2) : (quotientDiagonalEquiv 2).symm i =
      (quotientπ (diagonalAction 2)).obj (.of (i, false)) :=
    (Equiv.symm_apply_eq _).2 rfl
  rw [h, h]
  exact natCard_hom_diagonalAction (by decide) false false

/-- **Example 14.9** (p. 249), the nerve. The quotient in the category of acyclic categories
commutes with `Δ`: the canonical map `λ` is an isomorphism. -/
theorem example_14_9_nerve : IsIso (quotientNerveMap (diagonalAction 2)) :=
  isIso_quotientNerveMap_iff.2 conditionC2_diagonalAction

/-- **Example 14.9** (p. 249), the poset. The quotient of `P` in the category of posets is the chain
with two elements: every order-preserving map on `P` that is invariant under the action factors
uniquely through the level. -/
theorem example_14_9_poset {Q : Type*} [PartialOrder Q] (f : TwoPointLevels 2 →o Q)
    (hf : ∀ g x, f ((act (diagonalAction 2) g).obj x) = f x) :
    ∃! f' : Fin 2 →o Q, ∀ x : TwoPointLevels 2, f' x.level = f x :=
  existsUnique_levelHom_diagonalAction f hf

/-- **Example 14.9** (p. 249), the poset and the nerve. The quotient in the category of posets does
not commute with `Δ`: the canonical map from `Δ(P)/ℤ₂` to the nerve of the chain with two elements
is not injective on edges. -/
theorem example_14_9_poset_nerve :
    (∀ (t : ℕ) (s : ComposableArrows (TwoPointLevels 2) t),
      (levelNerveMap 2).app (op ⦋t⦌) (chainOrbit (diagonalAction 2) s) = s ⋙ levelFunctor 2) ∧
    ¬ Function.Injective ((levelNerveMap 2).app (op ⦋1⦌)) :=
  ⟨fun _ _ => rfl, levelNerveMap_not_injective le_rfl⟩

/-- **Example 14.10** (pp. 249–250), the quotient. Let `ℤ₂` act on the poset with two minimal
elements, two maximal elements and one element `x` between them by simultaneously permuting the
minimal and the maximal elements, while fixing `x`. The quotient is a fully ordered set with three
elements. -/
theorem example_14_10 : ∃ F : QuotientCat hourglassAction ⥤ Fin 3, F.IsIso :=
  ⟨hourglassDesc, isIso_hourglassDesc⟩

/-- **Example 14.10** (p. 250), the simplices. The simplices of dimension two of `Δ(P)` are the four
chains `low b < mid < up c`. The quotient `Δ(P)/ℤ₂` has exactly two simplices of dimension two. -/
theorem example_14_10_simplices :
    (nerve Hourglass).nonDegenerate 2 = {s | ∃ b c, s = Hourglass.chain b c} ∧
      ((orbitSSet (nerveAction hourglassAction)).nonDegenerate 2).ncard = 2 := by
  refine ⟨Set.ext fun s => mem_nonDegenerate_hourglass_iff, ?_⟩
  obtain ⟨h, hne⟩ := nonDegenerate_two_hourglass
  rw [h]
  exact Set.ncard_pair hne

/-- **Example 14.10** (p. 250), the canonical map. The map `λ` maps both simplices of dimension two
of `Δ(P)/ℤ₂` to the same simplex, and it is not injective on edges. -/
theorem example_14_10_map :
    (∀ x ∈ (orbitSSet (nerveAction hourglassAction)).nonDegenerate 2,
      ∀ y ∈ (orbitSSet (nerveAction hourglassAction)).nonDegenerate 2,
        (quotientNerveMap hourglassAction).app (op ⦋2⦌) x =
          (quotientNerveMap hourglassAction).app (op ⦋2⦌) y) ∧
    ¬ Function.Injective ((quotientNerveMap hourglassAction).app (op ⦋1⦌)) := by
  refine ⟨fun x hx y hy => ?_, fun h =>
    not_conditionR_hourglassAction ((conditionR_iff_injective _).2 h)⟩
  rw [nonDegenerate_two_hourglass.1] at hx hy
  obtain rfl | rfl := hx <;> obtain rfl | rfl := hy <;> exact quotientNerveMap_hourglass _ _ _ _

/-- **Example 14.15** (p. 254), the group. The automorphism group of the order sum of `n` antichains
with two elements is the product of `n` copies of `ℤ₂`, and the elements with an even number of
components that are not the identity form a subgroup of index two, for `n > 0`. -/
theorem example_14_15_group (n : ℕ) :
    Nonempty ((Fin n → Equiv.Perm Bool) ≃* (TwoPointLevels n ≃o TwoPointLevels n)) ∧
      (∀ v, v ∈ evenSwaps n ↔ Even (Finset.univ.filter fun i => v i ≠ 1).card) ∧
        (0 < n → (evenSwaps n).index = 2) :=
  ⟨⟨levelSwapEquiv n⟩, fun _ => mem_evenSwaps_iff, index_evenSwaps⟩

/-- **Example 14.15** (p. 254). Let `k ≥ 1`, and let the subgroup of index two act on the order sum
of `k + 2` antichains with two elements. Then Condition (C1) holds for chains of `t` morphisms for
`t = 1, …, k`, and it does not hold for `t = k + 1`. (`ConditionC1At ρ j` is the condition for
chains of `j + 1` morphisms.) -/
theorem example_14_15 {k : ℕ} (hk : 1 ≤ k) :
    (∀ t, 1 ≤ t → t ≤ k → ConditionC1At (evenAction (k + 2)) (t - 1)) ∧
      ¬ ConditionC1At (evenAction (k + 2)) k := by
  constructor
  · exact fun t ht htk => (conditionC1At_evenAction_iff (by lia) _).2 (by lia)
  · exact fun h => by
      have := (conditionC1At_evenAction_iff (by lia) _).1 h
      lia

/-- **Example 14.15** (p. 254), with the number of copies in the text. Let `k ≥ 2`, and let the
subgroup of index two act on the order sum `P_{k+1}` of `k + 1` antichains with two elements. Then
Condition (C1) holds for chains with `t` objects for `t = 2, …, k`, and it does not hold for chains
with `k + 1` objects. A chain with `t` objects has `t - 1` morphisms. -/
theorem example_14_15_objects {k : ℕ} (hk : 2 ≤ k) :
    (∀ t, 2 ≤ t → t ≤ k → ConditionC1At (evenAction (k + 1)) (t - 2)) ∧
      ¬ ConditionC1At (evenAction (k + 1)) (k - 1) := by
  constructor
  · exact fun t ht htk => (conditionC1At_evenAction_iff (by lia) _).2 (by lia)
  · exact fun h => by
      have := (conditionC1At_evenAction_iff (by lia) _).1 h
      lia

/-- **Example 14.15** (p. 254), the canonical map. For `k ≥ 1` and the order sum of `k + 2`
antichains the canonical map `λ` is injective on the simplices of dimension `t` if and only if
`t ≤ k`. -/
theorem example_14_15_map {k : ℕ} (hk : 1 ≤ k) (t : ℕ) :
    Function.Injective ((quotientNerveMap (evenAction (k + 2))).app (op ⦋t⦌)) ↔ t ≤ k := by
  rw [quotientNerveMap_evenAction_injective_iff (by lia)]
  lia

end CombinatorialAlgebraicTopology
