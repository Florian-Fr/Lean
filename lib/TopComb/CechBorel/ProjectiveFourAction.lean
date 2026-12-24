/-
Copyright (c) 2026 TopComb contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TopComb.CechBorel.ProjectiveFirstSquare
public import TopComb.CechBorel.ProjectiveFourFibre

/-!
# The action of an involution on `Ȟⁿ(X; ℤ₄)` for a cohomology projective space `X`

Theorem VII.3.3 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), p. 384: let an involution act with a fixed point on the finitistic space `X ∼₂ Pʰ(n)`,
`h ≥ 2`, `n ≥ 2`. Then `Ȟⁿ(X; ℤ₄) ≅ ℤ₄`, and the involution acts on this group by `-1` if the fixed
set has type `Pʰ(1)` and trivially otherwise (`CechBorel.smulCohomologyMap_four`). The first case
occurs only for `n = 2`.
-/

@[expose] public section

noncomputable section

open CategoryTheory DirectSum TopComb.Smith TopComb.Cech

universe u

namespace TopComb.CechBorel

/-- **The homomorphisms** `G → {1, -1}` **of a group of order two** with a given value on the
element that is not the unit. -/
def involutionSign {G : Type} [Group G] (hG : Nat.card G = 2) (s : ℤˣ) : G →* ℤˣ := by
  classical
  exact
  { toFun g := if g = 1 then 1 else s
    map_one' := ite_eq_left rfl
    map_mul' g g' := by
      by_cases h : g = 1
      · rw [h, one_mul, ite_eq_left rfl, one_mul]
      by_cases h' : g' = 1
      · rw [h', mul_one, ite_eq_left rfl, mul_one]
      obtain ⟨T, -, hT⟩ := (Nat.card_eq_two_iff' (1 : G)).1 hG
      have h1 : g * g' = 1 := by
        rw [hT g h, ← hT g'⁻¹ (inv_ne_one.2 h'), inv_mul_cancel]
      rw [ite_eq_right h, ite_eq_right h', ite_eq_left h1]
      exact (Int.units_mul_self s).symm }

/-- The value of `involutionSign` on the element that is not the unit. -/
theorem involutionSign_apply {G : Type} [Group G] (hG : Nat.card G = 2) (s : ℤˣ) {g : G}
    (hg : g ≠ 1) : involutionSign hG s g = s := by
  classical
  exact ite_eq_right hg

section Four

attribute [-instance] AddCommGroup.toIntModule ZSMul.toSMul Ring.toIntAlgebra
  instMulActionIntOfSubtractionMonoid instSMulWithZeroInt AddGroup.intSMulWithZero

/-- In a group isomorphic to `ℤ₄` two additive maps that agree on an element `y` with `2 y ≠ 0`
agree. -/
theorem eq_of_two_smul_ne_zero {E : Type*} [AddCommGroup E] [Module ℤ E] (e : E ≃+ ZMod 4) {y : E}
    (hy : (2 : ℤ) • y ≠ 0) {f g : E →ₗ[ℤ] E} (h : f y = g y) : f = g := by
  have key : ∀ b : ZMod 4, b + b ≠ 0 → ∀ c, c = 0 ∨ c = b ∨ c = b + b ∨ c = b + b + b := by decide
  refine LinearMap.ext fun z => ?_
  rcases key (e y) (fun h0 => hy (by
    rw [two_smul]
    exact e.injective ((map_add e y y).trans (h0.trans (map_zero e).symm)))) (e z) with
      hz | hz | hz | hz
  · rw [e.injective (hz.trans (map_zero e).symm), map_zero, map_zero]
  · rw [e.injective hz, h]
  · rw [e.injective (hz.trans (map_add e y y).symm), map_add, map_add, h]
  · rw [e.injective (hz.trans ((congrArg (· + e y) (map_add e y y).symm).trans
      (map_add e (y + y) y).symm)), map_add, map_add, map_add, map_add, h]

variable {G : Type} [Group G] {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
  [MulAction G X] [ContinuousConstSMul G X]

/-- **The action of an involution on `Ȟⁿ(X; ℤ₄)`** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem VII.3.3, p. 384): let the group `G` of order two act with a fixed point on the
finitistic space `X ∼₂ Pʰ(n)`, `h ≥ 2`, `n ≥ 2`. Either `n = 2`, the fixed set has type `Pʰ(1)` and
the generator of `G` acts on `Ȟⁿ(X; ℤ₄) ≅ ℤ₄` as `-1 ≠ 1`, or the fixed set does not have type
`Pʰ(1)` and `G` acts trivially on `Ȟⁿ(X; ℤ₄)`. -/
theorem smulCohomologyMap_four (hG : Nat.card G = 2) (hX : Cech.Finitistic X) {h n : ℕ}
    (hh : 2 ≤ h) (hn : 2 ≤ n) (hP : Cech.IsCohomologyProjectiveSpace (ZMod 2) X h n)
    (hF : (MulAction.fixedPoints G X).Nonempty) :
    (n = 2 ∧ Cech.IsCohomologyProjectiveSpace (ZMod 2) (MulAction.fixedPoints G X) h 1 ∧
      ∀ g : G, g ≠ 1 →
        (smulCohomologyMap (fourCoeff.{u}) n (A := (∅ : Set X)) smul_empty_subset g).hom =
          -LinearMap.id ∧
        smulCohomologyMap (fourCoeff.{u}) n (A := (∅ : Set X)) smul_empty_subset g ≠ 𝟙 _) ∨
    (¬ Cech.IsCohomologyProjectiveSpace (ZMod 2) (MulAction.fixedPoints G X) h 1 ∧
      ∀ g : G, smulCohomologyMap (fourCoeff.{u}) n (A := (∅ : Set X)) smul_empty_subset g =
        𝟙 _) := by
  obtain ⟨E⟩ := hP.nonempty_addEquiv_modFour (by omega) hn
  obtain ⟨W⟩ := nonempty_classifyingGenerators.{u} 2 hG
  obtain ⟨a, haT⟩ := id hP
  obtain ⟨α, hα⟩ := exists_lift_generator hG (by omega) haT.bijective hF
  obtain ⟨β, e, hβ, he⟩ := exists_lift_single_one W hG haT.bijective hα hn hF
  have ha0 : a ≠ 0 := by
    rintro rfl
    have h1 := finrank_cohomologyGroup_eq_one hP (by omega) (by omega)
    have h2 := @haT.bijective.1 (Pi.single ⟨1, by omega⟩ 1) 0 (by
      refine (Finset.sum_eq_zero fun j _ => ?_).trans
        (Finset.sum_eq_zero fun j _ => by rw [Pi.zero_apply, zero_smul]).symm
      by_cases hj : j = ⟨1, by omega⟩
      · rw [hj, map_zero, pow_one, smul_zero]
      · rw [Pi.single_eq_of_ne hj, zero_smul])
    exact one_ne_zero ((Pi.single_eq_same _ _).symm.trans (congrFun h2 ⟨1, by omega⟩))
  have hcoef := first_coefficient W hG haT.bijective hβ hX hh hn hF (d := 0) (e := e)
    (he.trans (by rw [zero_smul, zero_add]))
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hs : Subsingleton (CohomologyGroup (ZMod 2) X (k + 1)) :=
    subsingleton_of_bijective_powers haT.bijective fun j _ hj => by
      rcases Nat.eq_zero_or_pos j with rfl | h2
      · omega
      · have := Nat.le_mul_of_pos_left (k + 2) h2
        omega
  have hk : 1 + (k + 2) = k + 3 := by omega
  have hsq : (sq Set.univ ∅ 1 (k + 2) (k + 3) hk).hom β =
      e • act Set.univ ∅ (twoCoeff.{u} G) hk (W.w 1) β := by
    refine DirectSum.of_injective (β := BorelGroup 2 G X) (k + 3) ?_
    refine (of_sq hk β).trans (((borelSquares G X).single_of 1 β).symm.trans (he.trans ?_))
    refine Eq.trans (congrArg (e • ·) (of_act W hk β).symm) ?_
    exact ((DirectSum.lof (ZMod 2) ℕ (BorelGroup 2 G X) (k + 3)).map_smul e _).symm
  obtain ⟨y, hy, hg⟩ := exists_four_class hG (W.ne_zero 1) hs hk hsq
    (fun h0 => ha0 (hβ.symm.trans h0))
    (involutionSign hG (if e = 0 then 1 else -1)) fun g hg => involutionSign_apply hG _ hg
  rcases hcoef with ⟨rfl, hn2, hF1⟩ | ⟨rfl, hF1⟩
  · refine Or.inl ⟨hn2, hF1, fun g hg1 => ?_⟩
    have h1 : (smulCohomologyMap (fourCoeff.{u}) (k + 2) (A := (∅ : Set X)) smul_empty_subset
        g).hom y = -y := by
      rw [hg g, involutionSign_apply hG _ hg1, ite_eq_right one_ne_zero, Units.val_neg,
        Units.val_one, neg_smul, one_smul]
    refine ⟨eq_of_two_smul_ne_zero E hy h1, fun h2 => hy ?_⟩
    rw [h2] at h1
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.1 h1
  · refine Or.inr ⟨hF1, fun g => ModuleCat.hom_ext (eq_of_two_smul_ne_zero E hy ?_)⟩
    rw [hg g]
    by_cases hg1 : g = 1
    · rw [hg1, map_one, Units.val_one, one_smul]
      rfl
    · rw [involutionSign_apply hG _ hg1, ite_eq_left rfl, Units.val_one, one_smul]
      rfl

end Four

end TopComb.CechBorel
