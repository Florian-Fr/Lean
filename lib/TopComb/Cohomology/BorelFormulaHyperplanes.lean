module

public import TopComb.Cohomology.BorelFormulaLocal
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.StdBasis

/-!
# Index-p subgroups and their defining forms

A choice of coordinates identifies characters of an elementary abelian group
with homogeneous linear polynomials. Their zero sets are the character kernels.
Two nonzero forms have the same kernel precisely when they generate the same
principal ideal. This realizes the denominator systems of III.(4.38)–(4.40)
using the actual index-p subgroups of the group.
-/

@[expose] public section

noncomputable section

namespace TopComb.BorelFormula

open MvPolynomial
open scoped Classical

/-- The codimension-one subgroups in the finite `p`-torus case of III.(4.35). -/
abbrev Hyperplane (p : ℕ) (G : Type*) [Group G] := {H : Subgroup G // H.index = p}

variable {p : ℕ} [hp : Fact p.Prime] {G : Type*} [CommGroup G]
  {σ : Type*} (b : G ≃* Multiplicative (σ → ZMod p))

local notation "Cₚ" => Multiplicative (ZMod p)

theorem card_cyclic : Nat.card Cₚ = p := by
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

theorem character_surjective {χ : G →* Cₚ} (hχ : χ ≠ 1) : Function.Surjective χ := by
  have : Fact (Nat.card Cₚ).Prime := ⟨by rw [card_cyclic]; exact hp.out⟩
  rw [← MonoidHom.range_eq_top]
  rcases χ.range.eq_bot_or_eq_top_of_prime_card with h | h
  · exact (hχ (MonoidHom.ext fun g =>
      Subgroup.mem_bot.mp (h ▸ (show χ g ∈ χ.range from ⟨g, rfl⟩)))).elim
  exact h

theorem index_ker_character {χ : G →* Cₚ} (hχ : χ ≠ 1) : χ.ker.index = p := by
  rw [Subgroup.index_eq_card,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective χ
      (character_surjective hχ)).toEquiv, card_cyclic]

namespace Hyperplane

/-- A defining character, chosen by identifying the quotient with `ℤ/p`. -/
def character (H : Hyperplane p G) : G →* Cₚ :=
  have hc : Nat.card (G ⧸ H.val) = p := H.val.index_eq_card.symm.trans H.property
  have : IsCyclic (G ⧸ H.val) := isCyclic_of_prime_card hc
  let e : (G ⧸ H.val) ≃* Cₚ := mulEquivOfCyclicCardEq (hc.trans card_cyclic.symm)
  e.toMonoidHom.comp (QuotientGroup.mk' H.val)

theorem ker_character (H : Hyperplane p G) : H.character.ker = H.val := by
  unfold character
  rw [MonoidHom.ker_comp_of_injective _ _ (MulEquiv.injective _), QuotientGroup.ker_mk']

theorem character_ne_one (H : Hyperplane p G) : H.character ≠ 1 := by
  rw [Ne, ← MonoidHom.ker_eq_top_iff, ker_character, ← Subgroup.index_eq_one, H.property]
  exact hp.out.ne_one

end Hyperplane

/-- A cyclic character as a linear functional in the chosen coordinates. -/
def functional (χ : G →* Cₚ) : (σ → ZMod p) →ₗ[ZMod p] ZMod p :=
  (AddMonoidHom.toMultiplicative.symm
    (χ.comp b.symm.toMonoidHom)).toZModLinearMap p

theorem functional_apply (χ : G →* Cₚ) (x : σ → ZMod p) :
    functional b χ x = Multiplicative.toAdd (χ (b.symm (Multiplicative.ofAdd x))) := rfl

variable [Fintype σ]

/-- The degree-one polynomial associated to a character. -/
def form (χ : G →* Cₚ) : MvPolynomial σ (ZMod p) :=
  ∑ i : σ, C (functional b χ (Pi.basisFun (ZMod p) σ i)) * X i

theorem form_homogeneous (χ : G →* Cₚ) : (form b χ).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _

theorem eval_form (χ : G →* Cₚ) (x : σ → ZMod p) :
    eval x (form b χ) = functional b χ x := by
  have h := congrArg (functional b χ) ((Pi.basisFun (ZMod p) σ).sum_repr x)
  simp only [map_sum, map_smul, Pi.basisFun_repr, smul_eq_mul] at h
  simpa only [form, map_sum, map_mul, eval_C, eval_X, mul_comm] using h

theorem eval_form_eq_zero (χ : G →* Cₚ) (g : G) :
    eval (Multiplicative.toAdd (b g)) (form b χ) = 0 ↔ g ∈ χ.ker := by
  rw [eval_form, functional_apply, ofAdd_toAdd, b.symm_apply_apply]
  exact Iff.rfl

theorem form_ne {χ : G →* Cₚ} (hχ : χ ≠ 1) : form b χ ≠ 0 := by
  intro h
  exact hχ (MonoidHom.ext fun g => (eval_form_eq_zero b χ g).mp (by rw [h, map_zero]))

theorem exists_form {z : MvPolynomial σ (ZMod p)} (hz : z.IsHomogeneous 1) :
    ∃ χ : G →* Cₚ, form b χ = z := by
  rw [← mem_homogeneousSubmodule, homogeneousSubmodule_one_eq_span_X,
    Submodule.mem_span_range_iff_exists_fun] at hz
  obtain ⟨c, hc⟩ := hz
  let ℓ := (Pi.basisFun (ZMod p) σ).constr (ZMod p) c
  let χ := (AddMonoidHom.toMultiplicative ℓ.toAddMonoidHom).comp b.toMonoidHom
  have he (x : σ → ZMod p) : functional b χ x = ℓ x := by
    change ℓ (Multiplicative.toAdd (b (b.symm (Multiplicative.ofAdd x)))) = _
    rw [b.apply_symm_apply]
    rfl
  refine ⟨χ, ?_⟩
  rw [form, ← hc]
  exact Finset.sum_congr rfl fun i _ => by
    rw [he, MvPolynomial.smul_eq_C_mul, Module.Basis.constr_basis]

/-- Divisibility of defining forms is equivalent to containment of their
kernels. This uses linearity, even when the field is finite. -/
theorem form_dvd_iff {χ : G →* Cₚ} (hχ : χ ≠ 1) (ψ : G →* Cₚ) :
    form b χ ∣ form b ψ ↔ χ.ker ≤ ψ.ker := by
  constructor
  · rintro ⟨q, hq⟩ g hg
    rw [← eval_form_eq_zero b, hq, map_mul, (eval_form_eq_zero b χ g).mpr hg, zero_mul]
  · intro h
    obtain ⟨g, hg⟩ := character_surjective hχ (Multiplicative.ofAdd 1)
    let y := Multiplicative.toAdd (b g)
    have hy : functional b χ y = 1 := by
      rw [functional_apply, show Multiplicative.ofAdd y = b g from rfl, b.symm_apply_apply, hg]
      rfl
    have he (x : σ → ZMod p) : functional b ψ x = functional b χ x * functional b ψ y := by
      have hx : functional b χ (x - functional b χ x • y) = 0 := by
        rw [map_sub, map_smul, hy, smul_eq_mul, mul_one, sub_self]
      have hz : functional b ψ (x - functional b χ x • y) = 0 :=
        h (show b.symm (Multiplicative.ofAdd (x - functional b χ x • y)) ∈ χ.ker from hx)
      rwa [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hz
    refine ⟨C (functional b ψ y), ?_⟩
    rw [form, form, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [he, map_mul, mul_right_comm]

/-- Choosing a different defining character for a hyperplane changes its
form by a unit, and conversely. -/
theorem form_associated_iff {χ ψ : G →* Cₚ} (hχ : χ ≠ 1) (hψ : ψ ≠ 1) :
    Associated (form b χ) (form b ψ) ↔ χ.ker = ψ.ker := by
  rw [le_antisymm_iff, ← form_dvd_iff b hχ, ← form_dvd_iff b hψ]
  exact ⟨Associated.dvd_dvd, fun h => associated_of_dvd_dvd h.1 h.2⟩

/-- The family `s_H` indexed by the actual hyperplanes of `G`. -/
def hyperplaneForms : Forms (Hyperplane p G) σ (ZMod p) where
  s H := form b H.character
  hom H := form_homogeneous b H.character
  ne H := form_ne b H.character_ne_one
  distinct {H J} h := Subtype.ext (H.ker_character.symm.trans
    (((form_associated_iff b H.character_ne_one J.character_ne_one).mp h).trans J.ker_character))

theorem hyperplane_zeros (H : Hyperplane p G) (g : G) :
    eval (Multiplicative.toAdd (b g)) ((hyperplaneForms b).s H) = 0 ↔ g ∈ H.val := by
  rw [← H.ker_character]
  exact eval_form_eq_zero b H.character g

theorem form_mem_global_iff (χ : G →* Cₚ) :
    form b χ ∈ (hyperplaneForms b).global ↔ χ ≠ 1 := by
  constructor
  · intro h he
    obtain ⟨m, hm⟩ := ((hyperplaneForms b).mem_global_iff _).mp h
    have hn := hm.ne_zero_iff.mpr ((hyperplaneForms b).product_ne m)
    exact hn (by simp [form, he, functional_apply])
  · intro h
    let H : Hyperplane p G := ⟨χ.ker, index_ker_character h⟩
    exact Submonoid.subset_closure (Or.inr ⟨H,
      (form_associated_iff b h H.character_ne_one).mpr H.ker_character.symm⟩)

theorem form_mem_away_iff (H : Hyperplane p G) (χ : G →* Cₚ) :
    form b χ ∈ (hyperplaneForms b).away H ↔ ¬ H.val ≤ χ.ker := by
  rw [Forms.mem_away, form_mem_global_iff]
  change χ ≠ 1 ∧ ¬ form b H.character ∣ form b χ ↔ _
  rw [form_dvd_iff b H.character_ne_one, H.ker_character]
  exact and_iff_right_of_imp fun h he => h ((MonoidHom.ker_eq_top_iff.mpr he).symm ▸ le_top)

/-- Every nonzero homogeneous linear form occurs up to scalar, so `S`
is the multiplicative system of all linear factors and units. -/
theorem hyperplane_global :
    (hyperplaneForms b).global = Submonoid.closure
      {z : MvPolynomial σ (ZMod p) | IsUnit z ∨ z.IsHomogeneous 1 ∧ z ≠ 0} := by
  apply le_antisymm
  · apply Submonoid.closure_le.mpr
    rintro z (hu | ⟨H, u, hu⟩)
    · exact Submonoid.subset_closure (Or.inl hu)
    have he := congrArg (· * (↑u⁻¹ : MvPolynomial σ (ZMod p))) hu
    rw [mul_assoc, Units.mul_inv, mul_one] at he
    rw [he]
    exact Submonoid.mul_mem _ (Submonoid.subset_closure
      (Or.inr ⟨(hyperplaneForms b).hom H, (hyperplaneForms b).ne H⟩))
      (Submonoid.subset_closure (Or.inl (u⁻¹).isUnit))
  · apply Submonoid.closure_le.mpr
    rintro z (hu | ⟨hz, hn⟩)
    · exact Submonoid.subset_closure (Or.inl hu)
    obtain ⟨χ, rfl⟩ := exists_form b hz
    apply (form_mem_global_iff b χ).mpr
    intro he
    exact hn (by simp [form, he, functional_apply])

end TopComb.BorelFormula
