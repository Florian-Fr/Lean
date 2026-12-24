/-
Copyright (c) 2026 TopComb contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TopComb.CechBorel.ProjectiveInvolution

/-!
# The square `Sq¹` on a lift of the generator

Let an involution act on the finitistic space `X ∼₂ Pʰ(n)`, `h ≥ 2`, `n ≥ 2`, with a fixed point,
and let `α ∈ Ȟⁿ_G(X; ℤ₂)` be a lift of the generator. Then `Sq¹ α = d tⁿ⁺¹ + e t α` with
`d, e ∈ ℤ₂`. We show that `e = 1` exactly when the fixed set `F` has type `Pʰ(1)`, and that `n = 2`
in this case (`CechBorel.first_coefficient`). The lift that restricts to zero at a fixed point
satisfies `Sq¹ α = e t α` (`CechBorel.exists_lift_single_one`).
-/

@[expose] public section

noncomputable section

open CategoryTheory DirectSum TopComb.Smith

universe u

namespace TopComb.CechBorel

variable {G : Type} [Group G] {X : Type u} [TopologicalSpace X] [T2Space X] [MulAction G X]
  [ContinuousConstSMul G X] (W : ClassifyingGenerators.{u} 2 G) (hG : Nat.card G = 2)
  {h n : ℕ} {a : Cech.CohomologyGroup (ZMod 2) X n}
  (ha : Function.Bijective fun c : Fin (h + 1) → ZMod 2 =>
    ∑ j, c j • DirectSum.of (Cech.CohomologyGroup (ZMod 2) X) n a ^ (j : ℕ))
  {α : BorelGroup 2 G X n} (hα : (toCech (G := G) (∅ : Set X) (Fp.{u} 2) n).hom α = a)

include hG in
omit [ContinuousConstSMul G X] in
/-- **The equation of `Sq¹` at a fixed point** `x`: if `Sq¹ α = d tⁿ⁺¹ + e t α`, then
`d + e v = n v` for the value `v ∈ ℤ₂` of `α` at `x` for `t = 1`. -/
theorem first_equation_at {d e : ZMod 2} (h1 : (borelSquares G X).single 1
    (DirectSum.of (BorelGroup 2 G X) n α) =
      d • W.pull X (n + 1) + e • (W.pull X 1 * DirectSum.of (BorelGroup 2 G X) n α))
    (x : fixedSub G X) : ∃ v : ZMod 2, d + e * v = n * v := by
  obtain ⟨v, hv⟩ : ∃ v, Cech.evalAt (ZMod 2) x (fixedValue W hG α) = algebraMap (ZMod 2) _ v := by
    rw [← Cech.evalAt_degreePart_zero, degreePart_apply, Cech.evalAt_of]
    exact Cech.exists_algebraMap_eq_of_connectedSpace _
  have : Nontrivial (Cech.CohomologyRing (ZMod 2) PUnit.{u + 1}) :=
    ⟨DirectSum.of _ 0 (Cech.one PUnit.{1} _ (ZMod 2)), 0, fun h =>
      Cech.one_ne_zero_of_nonempty (k := ZMod 2) (Y := PUnit.{u + 1})
        (DirectSum.of_injective 0 (h.trans (map_zero _).symm))⟩
  refine ⟨v, FaithfulSMul.algebraMap_injective (ZMod 2)
    (Cech.CohomologyRing (ZMod 2) PUnit.{u + 1}) ?_⟩
  have hE := congrArg (Cech.evalAt (ZMod 2) x) (first_equation W hG h1)
  rw [map_add, map_add, AlgHom.commutes, map_smul, map_sum, Finset.sum_eq_single 0] at hE
  · rw [← Cech.evalAt_degreePart_zero x ((Cech.cechSquares _).single 1 _),
      SquareFamily.degreePart_single_of_lt _ Nat.zero_lt_one, map_zero, zero_add, map_smul,
      Cech.evalAt_degreePart_zero, hv, Algebra.smul_def, Algebra.smul_def, ← map_mul, ← map_mul,
      ← map_add, Nat.sub_zero] at hE
    exact hE
  · intro j _ hj
    rw [map_smul, ← Cech.evalAt_degreePart_zero, degreePart_apply, degreePart_apply,
      DirectSum.of_eq_of_ne _ _ _ (Ne.symm hj), map_zero, map_zero, smul_zero]
  · exact fun h => absurd (Finset.mem_range.2 (Nat.succ_pos n)) h

include hG ha hα in
/-- **A lift with `Sq¹ α = e t α`**: the lift `α` of the generator that vanishes at a fixed
point. -/
theorem exists_lift_single_one (hn : 2 ≤ n) (hF : (MulAction.fixedPoints G X).Nonempty) :
    ∃ (β : BorelGroup 2 G X n) (e : ZMod 2),
      (toCech (G := G) (∅ : Set X) (Fp.{u} 2) n).hom β = a ∧
        (borelSquares G X).single 1 (DirectSum.of (BorelGroup 2 G X) n β) =
          e • (W.pull X 1 * DirectSum.of (BorelGroup 2 G X) n β) := by
  obtain ⟨x⟩ := hF.to_subtype
  obtain ⟨d, e, hde⟩ := exists_combination W hG ha hα (N := 1 + n) (by omega)
    ((borelSquares G X).sq 1 n α)
  rw [Nat.add_sub_cancel, ← SquareFamily.single_of, Nat.add_comm 1 n] at hde
  obtain ⟨v, hv⟩ := first_equation_at W hG hde x
  have hof : DirectSum.of (BorelGroup 2 G X) n (α + v • (fromPoint Set.univ n).hom (W.w n)) =
      DirectSum.of (BorelGroup 2 G X) n α + v • W.pull X n := by
    rw [map_add]
    exact congrArg _ (DirectSum.lof (ZMod 2) ℕ (BorelGroup 2 G X) n |>.map_smul v _)
  refine ⟨α + v • (fromPoint Set.univ n).hom (W.w n), e, ?_, ?_⟩
  · refine DirectSum.of_injective (β := Cech.CohomologyGroup (ZMod 2) X) n ?_
    rw [← fibreRingMap_of, hof, map_add, map_smul, fibreRingMap_pull W (by omega), smul_zero,
      add_zero, fibreRingMap_of, hα]
  · rw [hof, map_add, map_smul, hde, single_one_pull, mul_add, mul_smul_comm,
      pull_mul W (Or.inl rfl), Nat.add_comm 1 n, smul_add, add_right_comm, smul_smul, smul_smul,
      ← add_smul, add_comm]
    have key : ∀ d e m v : ZMod 2, d + e * v = m * v → d + v * m = e * v := by decide
    rw [key _ _ _ _ hv]

include W hG ha hα in
/-- **The coefficient `e` of `Sq¹ α = d tⁿ⁺¹ + e t α`**, for `h ≥ 2` and `n ≥ 2`: it is one exactly
if `F ∼₂ Pʰ(1)`, and then `n = 2`. -/
theorem first_coefficient [ParacompactSpace X] (hX : Cech.Finitistic X) (hh : 2 ≤ h) (hn : 2 ≤ n)
    (hF : (MulAction.fixedPoints G X).Nonempty) {d e : ZMod 2} (h1 : (borelSquares G X).single 1
    (DirectSum.of (BorelGroup 2 G X) n α) =
      d • W.pull X (n + 1) + e • (W.pull X 1 * DirectSum.of (BorelGroup 2 G X) n α)) :
    (e = 1 ∧ n = 2 ∧ Cech.IsCohomologyProjectiveSpace (ZMod 2) (fixedSub G X) h 1) ∨
      (e = 0 ∧ ¬ Cech.IsCohomologyProjectiveSpace (ZMod 2) (fixedSub G X) h 1) := by
  have hE := first_equation W hG h1
  have hne : ∀ {Y : Type u} [TopologicalSpace Y] {i : ℕ} {y : Cech.CohomologyGroup (ZMod 2) Y i},
      y ≠ 0 → DirectSum.of (Cech.CohomologyGroup (ZMod 2) Y) i y ≠ 0 := fun hy h0 =>
    hy (DirectSum.of_injective _ (h0.trans (map_zero _).symm))
  by_cases hc : ConnectedSpace (fixedSub G X)
  · obtain ⟨m, hm, hmn, hun, hum, hgen⟩ :=
      exists_generator_of_connected W hG hX ha hα hh (by omega)
    by_cases hm1 : m = 1
    · subst hm1
      have hn2 : n = 2 := by omega
      refine Or.inl ⟨(Cech.cechSquares _).coeff_eq_one_of_first hE hn2 ?_, hn2, _, hgen⟩
      rw [degreePart_apply]
      exact hne hum
    · refine Or.inr ⟨(Cech.cechSquares _).coeff_eq_zero_of_first hE (k := n - 1) (by omega)
        (by omega) ?_ ?_, fun hP => ?_⟩
      · rw [degreePart_apply]
        exact hne hun
      · have := subsingleton_of_bijective_powers hgen.bijective (i := n - 1) fun j _ hj => by
          rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl | rfl | h2
          · omega
          · omega
          · have := Nat.mul_le_mul_right m h2
            omega
        rw [degreePart_apply, Subsingleton.elim (fixedValue W hG α (n - 1)) 0, map_zero]
      · have h2 := finrank_cohomologyGroup_eq_one hP (by omega) le_rfl
        have := subsingleton_of_bijective_powers hgen.bijective (i := 1) fun j _ hj =>
          hm1 (Nat.dvd_one.1 ⟨j, hj.trans (mul_comm _ _)⟩)
        rw [Module.finrank_zero_of_subsingleton] at h2
        exact zero_ne_one h2
  · have hnP : ¬ Cech.IsCohomologyProjectiveSpace (ZMod 2) (fixedSub G X) h 1 := fun hP => by
      have := connectedSpace_of_projective le_rfl hP
      exact hc { toNonempty := hF.to_subtype }
    obtain ⟨hcard, -, h', hP', hsum, hC⟩ :=
      exists_components_of_not_connected W hG hX ha hα (by omega) hF hc
    obtain ⟨C, hC1⟩ : ∃ C, 1 ≤ h' C := by
      by_contra hno
      have h0 : ∀ C, h' C + 1 = 1 := fun C => by
        by_contra h2
        exact hno ⟨C, by omega⟩
      have : Finite (ConnectedComponents (fixedSub G X)) :=
        Nat.finite_of_card_ne_zero (by omega)
      have := Fintype.ofFinite (ConnectedComponents (fixedSub G X))
      rw [finsum_congr h0, finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ,
        ← Nat.card_eq_fintype_card, hcard, smul_eq_mul] at hsum
      omega
    refine Or.inr ⟨?_, hnP⟩
    let r := Cech.cohomologyRingMap (R := ZMod 2)
      (continuous_subtype_val : Continuous (Subtype.val : Cech.componentSet C → fixedSub G X))
    have hr : ∀ i, degreePart (ZMod 2) _ i (r (fixedValue W hG α)) =
        r (degreePart (ZMod 2) _ i (fixedValue W hG α)) := fun i => by
      rw [degreePart_apply, degreePart_apply, Cech.cohomologyRingMap_of,
        Cech.cohomologyRingMap_apply]
    have hEC : algebraMap (ZMod 2) _ d + e • r (fixedValue W hG α) =
        (Cech.cechSquares _).single 1 (r (fixedValue W hG α)) +
          ∑ j ∈ Finset.range (n + 1), ((n - j : ℕ) : ZMod 2) •
            degreePart (ZMod 2) _ j (r (fixedValue W hG α)) := by
      have h2 := congrArg r hE
      rw [map_add, map_add, AlgHom.commutes, map_smul, Cech.cohomologyRingMap_single, map_sum] at h2
      rw [h2]
      exact congrArg _ (Finset.sum_congr rfl fun j _ => by rw [map_smul, hr])
    refine (Cech.cechSquares _).coeff_eq_zero_of_first hEC (k := n - 1) (by omega) (by omega) ?_ ?_
    · rw [degreePart_apply, Cech.cohomologyRingMap_apply]
      exact hne (hC C hC1)
    · obtain ⟨b, hb⟩ := hP' C
      have := subsingleton_of_bijective_powers hb.bijective (i := n - 1) fun j _ hj => by
        rcases Nat.eq_zero_or_pos j with rfl | h2
        · omega
        · have := Nat.le_mul_of_pos_left n h2
          omega
      rw [degreePart_apply, Subsingleton.elim (r (fixedValue W hG α) (n - 1)) 0, map_zero]

end TopComb.CechBorel
