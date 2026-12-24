/-
Copyright (c) 2026 TopComb contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TopComb.CechBorel.ProjectiveSquares

/-!
# Equations for the fixed set of an involution on a cohomology projective space

Let the group `G` of order `2` act on the finitistic space `X ∼₂ Pʰ(n)` with fixed set `F`, let
`α ∈ Ȟⁿ_G(X; ℤ₂)` be a lift of the generator, and let `u ∈ Ȟ^*(F; ℤ₂)` be the value of `α | F` at
`t = 1` (`CechBorel.fixedValue`). The classes of degree `N`, `n ≤ N < 2n`, in `Ȟ_G^*(X; ℤ₂)` are the
combinations of `tᴺ` and `tᴺ⁻ⁿ α` (`CechBorel.exists_combination`). So the squares of `α` give the
equations

* `Sq(uₙ) = d + e u + u²` with `d, e ∈ ℤ₂` (`CechBorel.exists_total_equation`), and
* `d + e u = Sq¹ u + ∑ⱼ (n - j) uⱼ`, where `Sq¹ α = d tⁿ⁺¹ + e t α` (`CechBorel.first_equation`).
-/

@[expose] public section

noncomputable section

open CategoryTheory DirectSum TopComb.Smith

universe u

namespace TopComb.CechBorel

section Combination

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {X : Type u} [TopologicalSpace X] [T2Space X]
  [MulAction G X] [ContinuousConstSMul G X] (W : ClassifyingGenerators.{u} p G)
  (hG : Nat.card G = p) {h n : ℕ} {a : Cech.CohomologyGroup (ZMod p) X n}
  (ha : Function.Bijective fun c : Fin (h + 1) → ZMod p =>
    ∑ j, c j • DirectSum.of (Cech.CohomologyGroup (ZMod p) X) n a ^ (j : ℕ))
  {α : BorelGroup p G X n} (hα : (toCech (G := G) (∅ : Set X) (Fp.{u} p) n).hom α = a)

include hG ha hα in
/-- **The classes of low degree**: for `N < 2n` the classes of degree `N` in `Ȟ_G^*(X; ℤ_p)`,
`X ∼_p Pʰ(n)`, are the combinations of `w_N` and, if `n ≤ N`, `w_{N-n} α`. -/
theorem exists_combination {N : ℕ} (hN' : N < n + n) (z : BorelGroup p G X N) :
    ∃ d e : ZMod p, DirectSum.of (BorelGroup p G X) N z =
      d • W.pull X N + e • (W.pull X (N - n) * DirectSum.of (BorelGroup p G X) n α) := by
  obtain ⟨l, hl, hl'⟩ := exists_power_lifts ha hα
  obtain ⟨x, hx⟩ := (bijective_of_lifts p (∅ : Set X) hG l hl smul_empty_subset W.w W.ne_zero N).2 z
  have hx' : DirectSum.of (BorelGroup p G X) N z = ∑ i : Fin (N + 1), W.pull X (N - i) *
      DirectSum.of (BorelGroup p G X) i (l i (x i)) := by
    rw [← hx, map_sum]
    exact Finset.sum_congr rfl fun i _ => of_act W _ _
  suffices H : DirectSum.of (BorelGroup p G X) N z ∈ Submodule.span (ZMod p)
      {W.pull X N, W.pull X (N - n) * DirectSum.of (BorelGroup p G X) n α} by
    obtain ⟨d, e, h⟩ := Submodule.mem_span_pair.1 H
    exact ⟨d, e, h.symm⟩
  rw [hx']
  refine Submodule.sum_mem _ fun i _ => ?_
  obtain ⟨c, hc⟩ := hl' i (x i)
  rw [hc, Finset.mul_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [mul_smul_comm]
  refine Submodule.smul_mem _ _ ?_
  by_cases hij : (i : ℕ) = j * n
  · have hj : (j : ℕ) < 2 := by
      by_contra hj
      have := Nat.mul_le_mul_right n (not_lt.1 hj)
      omega
    rw [hij, degreePart_pow_same]
    rcases (show (j : ℕ) = 0 ∨ (j : ℕ) = 1 by omega) with h0 | h1
    · rw [h0, zero_mul, pow_zero, mul_one]
      exact Submodule.subset_span (Or.inl rfl)
    · rw [h1, one_mul, pow_one]
      exact Submodule.subset_span (Or.inr rfl)
  · rw [degreePart_pow_ne α hij, mul_zero]
    exact Submodule.zero_mem _

end Combination

section Value

variable {G : Type} [Group G] {X : Type u} [TopologicalSpace X] [T2Space X] [MulAction G X]
  (W : ClassifyingGenerators.{u} 2 G) (hG : Nat.card G = 2)

/-- **The value of `α | F` at `t = 1`** for a class `α ∈ Ȟⁿ_G(X; ℤ₂)`. -/
def fixedValue {n : ℕ} (α : BorelGroup 2 G X n) : Cech.CohomologyRing (ZMod 2) (fixedSub G X) :=
  dehomogenize W hG (fixedSub_smul (G := G) (X := X))
    (fixedRingMap 2 G X (DirectSum.of (BorelGroup 2 G X) n α))

/-- The value of `d w_a + e w_b α` at `t = 1` is `d + e u`. -/
theorem dehomogenize_fixed_combination {n : ℕ} (α : BorelGroup 2 G X n) (a b : ℕ) (d e : ZMod 2) :
    dehomogenize W hG (fixedSub_smul (G := G) (X := X)) (fixedRingMap 2 G X
      (d • W.pull X a + e • (W.pull X b * DirectSum.of (BorelGroup 2 G X) n α))) =
        algebraMap (ZMod 2) _ d + e • fixedValue W hG α := by
  have h : ∀ i, fixedRingMap 2 G X (W.pull X i) = W.pull (fixedSub G X) i :=
    fun i => borelRingMap_pull W _ _ _
  rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul, map_mul, h, h, dehomogenize_pull,
    dehomogenize_pull_mul W hG _ (Or.inl rfl), Algebra.algebraMap_eq_smul_one]
  rfl

/-- The components of the value at `t = 1` of a class of degree `n` vanish above degree `n`. -/
theorem fixedValue_apply_of_gt {n i : ℕ} (hi : n < i) (α : BorelGroup 2 G X n) :
    fixedValue W hG α i = 0 := by
  rw [fixedValue, fixedRingMap_of]
  exact dehomogenize_of_apply_of_gt W hG _ hi _

/-- The component of degree `n` of the value at `t = 1` is the restriction to `F` of the image of
the class in `Ȟⁿ(X; ℤ₂)`. -/
theorem fixedValue_apply_self {n : ℕ} (α : BorelGroup 2 G X n) : fixedValue W hG α n =
    Cech.groupMap (continuous_subtype_val : Continuous (Subtype.val : fixedSub G X → X)) n
      ((toCech (G := G) (∅ : Set X) (Fp.{u} 2) n).hom α) := by
  rw [fixedValue, fixedRingMap_of, dehomogenize_of_apply_self]
  exact toCech_borelGroupMap (f := (Subtype.val : fixedSub G X → X)) continuous_subtype_val
    (fun _ _ => rfl) n α

variable [ContinuousConstSMul G X] {h n : ℕ} {a : Cech.CohomologyGroup (ZMod 2) X n}
  (ha : Function.Bijective fun c : Fin (h + 1) → ZMod 2 =>
    ∑ j, c j • DirectSum.of (Cech.CohomologyGroup (ZMod 2) X) n a ^ (j : ℕ))
  {α : BorelGroup 2 G X n} (hα : (toCech (G := G) (∅ : Set X) (Fp.{u} 2) n).hom α = a)

include ha hα in
/-- **The equation of the total square** `Sq(uₙ) = d + e u + u²` for the value `u` of `α | F` at
`t = 1`, with `d, e ∈ ℤ₂`. -/
theorem exists_total_equation : ∃ d e : ZMod 2,
    (Cech.cechSquares (fixedSub G X)).total (degreePart (ZMod 2)
      (Cech.CohomologyGroup (ZMod 2) (fixedSub G X)) n (fixedValue W hG α)) =
      algebraMap (ZMod 2) _ d + e • fixedValue W hG α + fixedValue W hG α * fixedValue W hG α := by
  have h1 : ∀ i : ℕ, ∃ d e : ZMod 2, i < n →
      dehomogenize W hG (fixedSub_smul (G := G) (X := X)) (fixedRingMap 2 G X
        ((borelSquares G X).single i (DirectSum.of (BorelGroup 2 G X) n α))) =
          algebraMap (ZMod 2) _ d + e • fixedValue W hG α := by
    intro i
    by_cases hi : i < n
    · obtain ⟨d, e, h2⟩ := exists_combination W hG ha hα
        (show i + n < n + n by omega) ((borelSquares G X).sq i n α)
      refine ⟨d, e, fun _ => ?_⟩
      rw [SquareFamily.single_of, h2, dehomogenize_fixed_combination]
    · exact ⟨0, 0, fun h => absurd h hi⟩
  choose d e hde using h1
  refine ⟨∑ i ∈ Finset.range n, d i, ∑ i ∈ Finset.range n, e i, ?_⟩
  have h2 : dehomogenize W hG (fixedSub_smul (G := G) (X := X)) ((borelSquares G _).total
      (fixedRingMap 2 G X (DirectSum.of (BorelGroup 2 G X) n α))) =
        (Cech.cechSquares (fixedSub G X)).total (degreePart (ZMod 2)
          (Cech.CohomologyGroup (ZMod 2) (fixedSub G X)) n (fixedValue W hG α)) := by
    rw [fixedValue, fixedRingMap_of, dehomogenize_total]
  have h3 : fixedRingMap 2 G X ((borelSquares G X).total (DirectSum.of (BorelGroup 2 G X) n α)) =
      (borelSquares G _).total (fixedRingMap 2 G X (DirectSum.of (BorelGroup 2 G X) n α)) :=
    borelRingMap_total _ _ _
  rw [← h2, ← h3, (borelSquares G X).total_of n.lt_succ_self, Finset.sum_range_succ,
    SquareFamily.single_of_self, map_add, map_add, map_mul, dehomogenize_mul_two, map_sum, map_sum,
    Finset.sum_congr rfl fun i hi => hde i (Finset.mem_range.1 hi), Finset.sum_add_distrib,
    map_sum, Finset.sum_smul]
  rfl

omit [ContinuousConstSMul G X] in
/-- **The equation of the square `Sq¹`**: if `Sq¹ α = d tⁿ⁺¹ + e t α`, then
`d + e u = Sq¹ u + ∑ⱼ (n - j) uⱼ` for the value `u` of `α | F` at `t = 1`. -/
theorem first_equation {d e : ZMod 2} (h1 : (borelSquares G X).single 1
    (DirectSum.of (BorelGroup 2 G X) n α) =
      d • W.pull X (n + 1) + e • (W.pull X 1 * DirectSum.of (BorelGroup 2 G X) n α)) :
    algebraMap (ZMod 2) _ d + e • fixedValue W hG α =
      (Cech.cechSquares (fixedSub G X)).single 1 (fixedValue W hG α) +
        ∑ j ∈ Finset.range (n + 1), ((n - j : ℕ) : ZMod 2) • degreePart (ZMod 2)
          (Cech.CohomologyGroup (ZMod 2) (fixedSub G X)) j (fixedValue W hG α) := by
  rw [← dehomogenize_fixed_combination W hG α (n + 1) 1, ← h1]
  refine (congrArg _ (borelRingMap_single (f := (Subtype.val : fixedSub G X → X))
    continuous_subtype_val (fun _ _ => rfl) 1 _)).trans ?_
  change dehomogenize W hG _ ((borelSquares G _).single 1 (fixedRingMap 2 G X _)) = _
  rw [fixedValue, fixedRingMap_of, dehomogenize_single_one]

end Value

end TopComb.CechBorel
