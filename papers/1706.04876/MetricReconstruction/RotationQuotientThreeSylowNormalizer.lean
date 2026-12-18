module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Sign

import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic

public section

/-!
# The two translation cycles on six letters

The subgroup translating each of two three-element blocks is elementary abelian.
Conjugation by an even permutation normalizing this subgroup preserves the determinant
pairing on its two translation coordinates.
-/

open Equiv Equiv.Perm

namespace MetricReconstruction

/-- The space of translation coordinates for the two cycles. -/
abbrev ThreeCycleCoordinates := Multiplicative (ZMod 3) × Multiplicative (ZMod 3)

/-- Two disjoint blocks of three letters. -/
abbrev ThreeCycleLetters := ZMod 3 ⊕ ZMod 3

/-- The two translations act independently on their respective blocks. -/
def threeCycleTranslation : ThreeCycleCoordinates →* Equiv.Perm ThreeCycleLetters where
  toFun x := (Equiv.addRight x.1.toAdd).sumCongr (Equiv.addRight x.2.toAdd)
  map_one' := by
    ext (i | i)
    · change Sum.inl (i + 0) = Sum.inl i
      rw [add_zero]
    · change Sum.inr (i + 0) = Sum.inr i
      rw [add_zero]
  map_mul' x y := by
    ext (i | i)
    · change Sum.inl (i + (x.1.toAdd + y.1.toAdd)) = Sum.inl (i + y.1.toAdd + x.1.toAdd)
      congr 1
      abel
    · change Sum.inr (i + (x.2.toAdd + y.2.toAdd)) = Sum.inr (i + y.2.toAdd + x.2.toAdd)
      congr 1
      abel

/-- Recover the two translation coordinates from the images of the two zero letters. -/
def threeCycleReadCoordinates (σ : Equiv.Perm ThreeCycleLetters) : ThreeCycleCoordinates :=
  (Multiplicative.ofAdd ((σ (Sum.inl 0)).elim id (fun _ => 0)),
    Multiplicative.ofAdd ((σ (Sum.inr 0)).elim (fun _ => 0) id))

@[simp]
theorem threeCycleReadCoordinates_translation (x : ThreeCycleCoordinates) :
    threeCycleReadCoordinates (threeCycleTranslation x) = x := by
  change (Multiplicative.ofAdd (0 + x.1.toAdd), Multiplicative.ofAdd (0 + x.2.toAdd)) = x
  rw [zero_add, zero_add]
  rfl

/-- The translation coordinates give a faithful permutation action. -/
theorem threeCycleTranslation_injective : Function.Injective threeCycleTranslation :=
  Function.LeftInverse.injective threeCycleReadCoordinates_translation

/-- Translations in the two blocks are even permutations. -/
theorem threeCycleTranslation_sign (x : ThreeCycleCoordinates) :
    sign (threeCycleTranslation x) = 1 := by
  decide +revert

/-- The translation generator on the first block. -/
def threeCycleBasisLeft : ThreeCycleCoordinates := (Multiplicative.ofAdd 1, 1)

/-- The translation generator on the second block. -/
def threeCycleBasisRight : ThreeCycleCoordinates := (1, Multiplicative.ofAdd 1)

/-- The alternating determinant pairing on the two translation coordinates. -/
def threeCycleDet (x y : ThreeCycleCoordinates) : ZMod 3 :=
  x.1.toAdd * y.2.toAdd - x.2.toAdd * y.1.toAdd

private def conjugateCoordinate (σ : Equiv.Perm ThreeCycleLetters) (x : ThreeCycleCoordinates) :
    ThreeCycleCoordinates :=
  threeCycleReadCoordinates (σ * threeCycleTranslation x * σ⁻¹)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
private theorem threeCycle_det_basis_of_even :
    ∀ σ : Equiv.Perm ThreeCycleLetters,
      sign σ = 1 →
      σ * threeCycleTranslation threeCycleBasisLeft * σ⁻¹ =
        threeCycleTranslation (conjugateCoordinate σ threeCycleBasisLeft) →
      σ * threeCycleTranslation threeCycleBasisRight * σ⁻¹ =
        threeCycleTranslation (conjugateCoordinate σ threeCycleBasisRight) →
      threeCycleDet (conjugateCoordinate σ threeCycleBasisLeft)
        (conjugateCoordinate σ threeCycleBasisRight) = 1 := by
  decide

private theorem threeCycle_basis_expression (x : ThreeCycleCoordinates) :
    x = threeCycleBasisLeft ^ x.1.toAdd.val * threeCycleBasisRight ^ x.2.toAdd.val := by
  decide +revert

private theorem threeCycle_det_basis_expression (a b x y : ThreeCycleCoordinates) :
    threeCycleDet (a ^ x.1.toAdd.val * b ^ x.2.toAdd.val)
      (a ^ y.1.toAdd.val * b ^ y.2.toAdd.val) = threeCycleDet a b * threeCycleDet x y := by
  change ((x.1.toAdd.val • a.1.toAdd + x.2.toAdd.val • b.1.toAdd) *
    (y.1.toAdd.val • a.2.toAdd + y.2.toAdd.val • b.2.toAdd) -
    (x.1.toAdd.val • a.2.toAdd + x.2.toAdd.val • b.2.toAdd) *
      (y.1.toAdd.val • a.1.toAdd + y.2.toAdd.val • b.1.toAdd)) =
    (a.1.toAdd * b.2.toAdd - a.2.toAdd * b.1.toAdd) *
      (x.1.toAdd * y.2.toAdd - x.2.toAdd * y.1.toAdd)
  simp only [nsmul_eq_mul, ZMod.natCast_zmod_val]
  ring

/-- Conjugating two translations by an even permutation normalizing the translation subgroup
preserves their determinant pairing. -/
theorem threeCycle_normalizer_preserves_det (σ : Equiv.Perm ThreeCycleLetters)
    (hσ : sign σ = 1) (hn : σ ∈ Subgroup.normalizer (threeCycleTranslation.range : Set _))
    {x y x' y' : ThreeCycleCoordinates}
    (hx : σ * threeCycleTranslation x * σ⁻¹ = threeCycleTranslation x')
    (hy : σ * threeCycleTranslation y * σ⁻¹ = threeCycleTranslation y') :
    threeCycleDet x' y' = threeCycleDet x y := by
  let a := conjugateCoordinate σ threeCycleBasisLeft
  let b := conjugateCoordinate σ threeCycleBasisRight
  have hc (z : ThreeCycleCoordinates) : σ * threeCycleTranslation z * σ⁻¹ =
      threeCycleTranslation (conjugateCoordinate σ z) := by
    have hm : σ * threeCycleTranslation z * σ⁻¹ ∈ threeCycleTranslation.range := by
      have he := Subgroup.mem_normalizer_iff_conj_image_eq.mp hn
      change σ * threeCycleTranslation z * σ⁻¹ ∈ (threeCycleTranslation.range : Set _)
      rw [← he]
      exact ⟨threeCycleTranslation z, ⟨z, rfl⟩, rfl⟩
    obtain ⟨w, hw⟩ := hm
    rw [conjugateCoordinate, ← hw, threeCycleReadCoordinates_translation]
  have hd : threeCycleDet a b = 1 :=
    threeCycle_det_basis_of_even σ hσ (hc threeCycleBasisLeft) (hc threeCycleBasisRight)
  have he {z z' : ThreeCycleCoordinates}
      (hz : σ * threeCycleTranslation z * σ⁻¹ = threeCycleTranslation z') :
      z' = a ^ z.1.toAdd.val * b ^ z.2.toAdd.val := by
    apply threeCycleTranslation_injective
    rw [map_mul, map_pow, map_pow, ← hz, ← hc threeCycleBasisLeft, ← hc threeCycleBasisRight]
    conv_lhs => rw [threeCycle_basis_expression z]
    rw [map_mul, map_pow, map_pow]
    change MulAut.conj σ (threeCycleTranslation threeCycleBasisLeft ^ z.1.toAdd.val *
      threeCycleTranslation threeCycleBasisRight ^ z.2.toAdd.val) = _
    rw [map_mul, map_pow, map_pow]
    rfl
  rw [he hx, he hy, threeCycle_det_basis_expression, hd, one_mul]

private def fixExtraLetters (Ω : Type) :
    Equiv.Perm ThreeCycleLetters →* Equiv.Perm (ThreeCycleLetters ⊕ Ω) :=
  (Equiv.Perm.sumCongrHom ThreeCycleLetters Ω).comp ((MonoidHom.id _).prod 1)

private theorem fixExtraLetters_injective (Ω : Type) :
    Function.Injective (fixExtraLetters Ω) := by
  intro u v huv
  apply Equiv.ext
  intro x
  exact Sum.inl.inj (Equiv.congr_fun huv (Sum.inl x))

/-- The translation action extended by fixing an additional block of letters. -/
def threeCycleTranslationWithFixedLetters (Ω : Type) :
    ThreeCycleCoordinates →* Equiv.Perm (ThreeCycleLetters ⊕ Ω) :=
  (fixExtraLetters Ω).comp threeCycleTranslation

/-- Adding fixed letters preserves the faithfulness of the two translations. -/
theorem threeCycleTranslationWithFixedLetters_injective (Ω : Type) :
    Function.Injective (threeCycleTranslationWithFixedLetters Ω) :=
  (fixExtraLetters_injective Ω).comp threeCycleTranslation_injective

/-- The subgroup of translations, even when extended by fixed letters, has order nine. -/
theorem threeCycleTranslationWithFixedLetters_card_range (Ω : Type) :
    Nat.card (threeCycleTranslationWithFixedLetters Ω).range = 9 := by
  rw [Nat.card_congr (MonoidHom.ofInjective (threeCycleTranslationWithFixedLetters_injective Ω)).symm.toEquiv]
  rw [Nat.card_eq_fintype_card]
  decide

/-- Extending translations by fixed letters preserves their parity. -/
theorem threeCycleTranslationWithFixedLetters_sign (Ω : Type) [Fintype Ω] [DecidableEq Ω]
    (x : ThreeCycleCoordinates) : sign (threeCycleTranslationWithFixedLetters Ω x) = 1 := by
  change sign ((threeCycleTranslation x).sumCongr (1 : Equiv.Perm Ω)) = 1
  rw [sign_sumCongr, threeCycleTranslation_sign, map_one, mul_one]

private theorem threeCycle_translation_moves_each (x : ThreeCycleLetters) :
    threeCycleTranslation (threeCycleBasisLeft * threeCycleBasisRight) x ≠ x := by
  decide +revert

private theorem fixedLetters_inr_normalizer {Ω : Type} [Subsingleton Ω]
    (σ : Equiv.Perm (ThreeCycleLetters ⊕ Ω))
    (hn : σ ∈ Subgroup.normalizer ((threeCycleTranslationWithFixedLetters Ω).range : Set _))
    (x : Ω) : σ (Sum.inr x) = Sum.inr x := by
  let T := threeCycleTranslationWithFixedLetters Ω
  let z := threeCycleBasisLeft * threeCycleBasisRight
  have hInv : σ⁻¹ ∈ Subgroup.normalizer (T.range : Set _) := Subgroup.inv_mem _ hn
  have hEq := Subgroup.mem_normalizer_iff_conj_image_eq.mp hInv
  have hTZ : σ⁻¹ * T z * σ ∈ T.range := by
    change σ⁻¹ * T z * σ ∈ (T.range : Set _)
    rw [← hEq]
    exact ⟨T z, ⟨z, rfl⟩, by simp⟩
  obtain ⟨w, hw⟩ := hTZ
  have hfixed : T z (σ (Sum.inr x)) = σ (Sum.inr x) := by
    have h := Equiv.congr_fun hw (Sum.inr x)
    change Sum.inr x = σ.symm (T z (σ (Sum.inr x))) at h
    simpa only [Equiv.apply_symm_apply] using congrArg σ h.symm
  cases h : σ (Sum.inr x) with
  | inr y => rw [Subsingleton.elim y x]
  | inl y =>
    rw [h] at hfixed
    exact ((threeCycle_translation_moves_each y) (Sum.inl.inj hfixed)).elim

/-- Adding at most one fixed letter leaves the normalizer's determinant action unchanged.
This covers the seven-letter model as well as the six-letter model. -/
theorem threeCycle_fixedLetters_normalizer_preserves_det
    {Ω : Type} [Fintype Ω] [DecidableEq Ω] [Subsingleton Ω]
    (σ : Equiv.Perm (ThreeCycleLetters ⊕ Ω)) (hσ : sign σ = 1)
    (hn : σ ∈ Subgroup.normalizer ((threeCycleTranslationWithFixedLetters Ω).range : Set _))
    {x y x' y' : ThreeCycleCoordinates}
    (hx : σ * threeCycleTranslationWithFixedLetters Ω x * σ⁻¹ =
      threeCycleTranslationWithFixedLetters Ω x')
    (hy : σ * threeCycleTranslationWithFixedLetters Ω y * σ⁻¹ =
      threeCycleTranslationWithFixedLetters Ω y') :
    threeCycleDet x' y' = threeCycleDet x y := by
  let T := threeCycleTranslationWithFixedLetters Ω
  let f (a : ThreeCycleLetters) : ThreeCycleLetters :=
    (σ (Sum.inl a)).elim id (fun _ => Sum.inl 0)
  have hf (a : ThreeCycleLetters) : σ (Sum.inl a) = Sum.inl (f a) := by
    cases h : σ (Sum.inl a) with
    | inl b =>
      change Sum.inl b = Sum.inl ((σ (Sum.inl a)).elim id _)
      rw [h]
      rfl
    | inr b =>
      have hh := σ.injective (h.trans (fixedLetters_inr_normalizer σ hn b).symm)
      cases hh
  have hfinj : Function.Injective f := fun a b h => Sum.inl.inj <| σ.injective <|
    (hf a).trans ((congrArg Sum.inl h).trans (hf b).symm)
  let ρ : Equiv.Perm ThreeCycleLetters :=
    Equiv.ofBijective f ⟨hfinj, Finite.surjective_of_injective hfinj⟩
  have hρ : σ = fixExtraLetters Ω ρ := by
    ext (a | b)
    · exact hf a
    · exact fixedLetters_inr_normalizer σ hn b
  have hρsign : sign ρ = 1 := by
    rw [hρ] at hσ
    simpa [fixExtraLetters, Equiv.Perm.sign_sumCongr] using hσ
  have hρnorm : ρ ∈ Subgroup.normalizer (threeCycleTranslation.range : Set _) := by
    rw [Subgroup.mem_normalizer_iff_conj_image_eq]
    ext u
    constructor
    · rintro ⟨v, ⟨w, rfl⟩, rfl⟩
      have him : σ * T w * σ⁻¹ ∈ T.range := by
        change σ * T w * σ⁻¹ ∈ (T.range : Set _)
        rw [← Subgroup.mem_normalizer_iff_conj_image_eq.mp hn]
        exact ⟨T w, ⟨w, rfl⟩, rfl⟩
      obtain ⟨k, hk⟩ := him
      refine ⟨k, fixExtraLetters_injective Ω ?_⟩
      change T k = fixExtraLetters Ω (ρ * threeCycleTranslation w * ρ⁻¹)
      rwa [map_mul, map_mul, map_inv, ← hρ]
    · rintro ⟨w, rfl⟩
      have him : T w ∈ MulAut.conj σ '' (T.range : Set _) := by
        rw [Subgroup.mem_normalizer_iff_conj_image_eq.mp hn]
        exact ⟨w, rfl⟩
      obtain ⟨v, ⟨k, rfl⟩, hv⟩ := him
      refine ⟨threeCycleTranslation k, ⟨k, rfl⟩, fixExtraLetters_injective Ω ?_⟩
      change fixExtraLetters Ω (ρ * threeCycleTranslation k * ρ⁻¹) = T w
      rwa [map_mul, map_mul, map_inv, ← hρ]
  apply threeCycle_normalizer_preserves_det ρ hρsign hρnorm
  · apply fixExtraLetters_injective Ω
    rw [map_mul, map_mul, map_inv, ← hρ]
    exact hx
  · apply fixExtraLetters_injective Ω
    rw [map_mul, map_mul, map_inv, ← hρ]
    exact hy

end MetricReconstruction
