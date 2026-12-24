module

public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.Topology.Covering.Quotient
public import TauCeti.Topology.Covering.BalancedProduct.Basic

/-!
# Quotients by the factors of a semidirect product

Let `G = N ⋊ Q` act on a space `Z` such that `r : Z → B` is a quotient covering map for `G`.
Then `Z → Z/N` is a quotient covering map for `N`, the group `Q` acts on `Z/N` by
`h • [z] = [h z]`, and `Z/N → B` is a quotient covering map for `Q`.

`TopComb.PeriodicExtensions.Restrict φ X` is the space `X` with the action of `N` obtained by
restriction. This is used for T. tom Dieck, *Transformation Groups* (de Gruyter, 1987),
Exercise III.(4.45).3.
-/

@[expose] public section

noncomputable section

open SemidirectProduct

namespace TopComb.PeriodicExtensions

variable {N Q : Type} [Group N] [Group Q] (φ : Q →* MulAut N)

/-- A space with an action of `N ⋊ Q`, regarded as a space with an action of `N`. -/
@[nolint unusedArguments]
def Restrict (_ : Q →* MulAut N) (X : Type) : Type := X

namespace Restrict

variable (X : Type) [TopologicalSpace X] [MulAction (N ⋊[φ] Q) X]

instance : TopologicalSpace (Restrict φ X) := inferInstanceAs (TopologicalSpace X)

instance : MulAction N (Restrict φ X) := MulAction.compHom X (inl : N →* N ⋊[φ] Q)

instance [T2Space X] : T2Space (Restrict φ X) := inferInstanceAs (T2Space X)

variable {φ X}

instance [ContinuousConstSMul (N ⋊[φ] Q) X] : ContinuousConstSMul N (Restrict φ X) :=
  ⟨fun n => continuous_const_smul (T := X) (inl n : N ⋊[φ] Q)⟩

end Restrict

section Orbits

variable (Z : Type) [MulAction (N ⋊[φ] Q) Z]

/-- The quotient of a `N ⋊ Q`-space by the normal factor. -/
abbrev Orb : Type := MulAction.orbitRel.Quotient N (Restrict φ Z)

variable {Z}

/-- The projection `Z → Z/N`. -/
def orbMk (z : Z) : Orb φ Z := Quotient.mk (MulAction.orbitRel N (Restrict φ Z)) z

theorem orbMk_eq_iff {z z' : Z} :
    orbMk φ z = orbMk φ z' ↔ ∃ n : N, (inl n : N ⋊[φ] Q) • z' = z :=
  Quotient.eq (r := MulAction.orbitRel N (Restrict φ Z))

theorem orbMk_surjective : Function.Surjective (orbMk φ (Z := Z)) := Quotient.mk_surjective

/-- The action of an element of the complement `Q` on `Z/N`. -/
def orbSMul (h : Q) : Orb φ Z → Orb φ Z :=
  Quotient.lift (fun z : Z => orbMk φ ((inr h : N ⋊[φ] Q) • z)) (by
    rintro (z : Z) (z' : Z) ⟨n, hn⟩
    refine (orbMk_eq_iff φ).mpr ⟨φ h n, ?_⟩
    have hn' : (inl n : N ⋊[φ] Q) • z' = z := hn
    rw [← hn', ← mul_smul, ← mul_smul, inl_aut, map_inv, inv_mul_cancel_right])

/-- The action of the complement `Q` on `Z/N`. -/
instance : MulAction Q (Orb φ Z) where
  smul h := orbSMul φ h
  one_smul z := by
    obtain ⟨z, rfl⟩ := orbMk_surjective φ z
    change orbMk φ ((inr 1 : N ⋊[φ] Q) • z) = _
    rw [map_one, one_smul]
  mul_smul g h z := by
    obtain ⟨z, rfl⟩ := orbMk_surjective φ z
    change orbMk φ ((inr (g * h) : N ⋊[φ] Q) • z) =
      orbMk φ ((inr g : N ⋊[φ] Q) • (inr h : N ⋊[φ] Q) • z)
    rw [map_mul, mul_smul]

theorem smul_orbMk (h : Q) (z : Z) : h • orbMk φ z = orbMk φ ((inr h : N ⋊[φ] Q) • z) := rfl

variable [TopologicalSpace Z]

variable {B : Type} [TopologicalSpace B] {r : Z → B} (hr : IsQuotientCoveringMap r (N ⋊[φ] Q))

/-- The map `Z/N → B` induced by the quotient map of `N ⋊ Q`. -/
def orbLift : Orb φ Z → B :=
  Quotient.lift (fun z : Z => r z) (by
    rintro (z : Z) (z' : Z) ⟨n, hn⟩
    exact (congrArg r hn.symm).trans (hr.map_smul (inl n)))

@[simp] theorem orbLift_mk (z : Z) : orbLift φ hr (orbMk φ z) = r z := rfl

include hr

theorem isQuotientCoveringMap_orbMk :
    IsQuotientCoveringMap (E := Restrict φ Z) (orbMk φ (Z := Z)) N := by
  have : ContinuousConstSMul (N ⋊[φ] Q) Z := hr.toContinuousConstSMul
  refine TauCeti.isQuotientCoveringMap_quotientMk_of_smul_disjoint fun e => ?_
  obtain ⟨U, hU, hd⟩ := hr.disjoint (show Z from e)
  exact ⟨U, hU, fun n hn => inl_injective ((hd (inl n) hn).trans (map_one inl).symm)⟩

theorem isQuotientCoveringMap_orbLift : IsQuotientCoveringMap (orbLift φ hr) Q := by
  have := hr.toContinuousConstSMul
  have hf : Function.Surjective (orbLift φ hr) := fun b => by
    obtain ⟨z, rfl⟩ := hr.surjective b
    exact ⟨orbMk φ z, rfl⟩
  let H := (inl : N →* N ⋊[φ] Q).range
  let ε : N ≃* H := MonoidHom.ofInjective inl_injective
  let : MulAction H (Restrict φ Z) := inferInstanceAs (MulAction H Z)
  have hH : IsQuotientCoveringMap (E := Z) (orbMk φ (Z := Z)) H :=
    (isQuotientCoveringMap_orbMk φ hr).of_smul_eq ε fun {_ _} => rfl
  have hc : IsCoveringMap (orbLift φ hr) := hr.isCoveringMap_of_comp hH rfl
  refine (isQuotientCoveringMap_iff_isCoveringMap_and ..).mpr ⟨hc, hf, ⟨fun h => ?_⟩, ⟨?_⟩, ?_⟩
  · refine hH.toIsQuotientMap.continuous_iff.mpr ?_
    exact hH.continuous.comp (continuous_const_smul (T := Z) (inr h : N ⋊[φ] Q))
  · intro g h z hz
    obtain ⟨z, rfl⟩ := orbMk_surjective φ z
    have := hr.isCancelSMul
    obtain ⟨n, hn⟩ := (orbMk_eq_iff φ).mp hz
    have hn' : ((inl n * inr h : N ⋊[φ] Q)) • z = (inr g : N ⋊[φ] Q) • z :=
      (mul_smul _ _ _).trans hn
    have := congrArg rightHom (IsCancelSMul.right_cancel _ _ _ hn')
    simpa using this.symm
  · intro x y
    obtain ⟨x, rfl⟩ := orbMk_surjective φ x
    obtain ⟨y, rfl⟩ := orbMk_surjective φ y
    rw [orbLift_mk, orbLift_mk, hr.apply_eq_iff_mem_orbit]
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨rightHom g, ((orbMk_eq_iff φ).mpr ⟨g.left, ?_⟩).symm⟩
      change (inl g.left : N ⋊[φ] Q) • (inr g.right : N ⋊[φ] Q) • y = x
      rw [← mul_smul, inl_left_mul_inr_right]
      exact hg
    · rintro ⟨h, hh⟩
      obtain ⟨n, hn⟩ := (orbMk_eq_iff φ).mp hh
      refine ⟨(inl n)⁻¹ * inr h, ?_⟩
      change ((inl n)⁻¹ * inr h : N ⋊[φ] Q) • y = x
      rw [mul_smul, inv_smul_eq_iff]
      exact hn.symm

end Orbits

end TopComb.PeriodicExtensions
