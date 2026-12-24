module

public import TopComb.Cohomology.PeriodicExtensions.CyclicScalars
public import TopComb.Cohomology.PeriodicExtensions.CoverModelRing
public import TopComb.Cohomology.PeriodicExtensions.SemidirectBorel
public import TopComb.Cohomology.BorelSpecialization
public import Mathlib.RingTheory.IntegralDomain

/-!
# The action of the complement on the cohomology of the classifying space of a cyclic group

Let `N` be cyclic of prime order `p` and let the finite group `Q` act on `N` through
`φ : Q → Aut(N)`. An automorphism of `N` raises a generator to a power, so `φ` is given by a
homomorphism `scalar φ` from `Q` to the multiplicative monoid of `𝔽_p`. The element `h ∈ Q` acts on
`H¹(BN; 𝔽_p)` and on `H²(BN; 𝔽_p)` by multiplication by `scalar φ h` (`act_one_eq`, `act_two_eq`),
hence on `tⁱ` by the `i`-th power (`act_tPow`) and on `tⁱ ⌣ s` by the `(i+1)`-st power
(`act_tPow_cup`).

If `φ` is injective, then the order `n` of `Q` is prime to `p`, and the sums of the powers of the
values of `scalar φ` over `Q`, and of the powers of one value, are those of the `n`-th roots of
unity (`sum_scalar_pow`, `sum_pow_scalar`).

This is used for T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Exercise III.(4.45).3.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti SemidirectProduct

namespace TopComb.PeriodicExtensions

open Volovikov.Periodicity (Cg Fp)
open CyclicCohomologyRing (Coh cup tPow one)
open BorelCyclicDegrees (H)

variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] (φ : Q →* MulAut (Cg p))

section Scalar

theorem mulAut_ofAdd (α : MulAut (Cg p)) (a : ZMod p) :
    α (Multiplicative.ofAdd a) =
      Multiplicative.ofAdd (a * (α (Multiplicative.ofAdd 1)).toAdd) := by
  let f : ZMod p →+ ZMod p := (MulEquiv.toMonoidHom α).toAdditive
  have h1 : f (a • (1 : ZMod p)) = a • f 1 := ZMod.map_smul f a 1
  rw [smul_eq_mul, mul_one, smul_eq_mul] at h1
  exact h1

/-- The multiplier of the action of an element on the generator. -/
def scalar : Q →* ZMod p where
  toFun h := (φ h (Multiplicative.ofAdd 1)).toAdd
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by
    rw [map_mul, MulAut.mul_apply]
    exact (congrArg Multiplicative.toAdd (mulAut_ofAdd (φ g) _)).trans (mul_comm _ _)

theorem scalar_ne_zero (h : Q) : scalar φ h ≠ 0 := fun h0 => by
  have h1 : scalar φ (h * h⁻¹) = 1 := by rw [mul_inv_cancel, map_one]
  rw [map_mul, h0, zero_mul] at h1
  exact zero_ne_one h1

theorem injective_scalar (hφ : Function.Injective φ) : Function.Injective (scalar φ) := by
  intro g h hgh
  apply hφ
  ext x
  exact congrArg Multiplicative.toAdd ((mulAut_ofAdd (φ g) x.toAdd).trans
    ((congrArg (fun c => Multiplicative.ofAdd (x.toAdd * c)) hgh).trans
      (mulAut_ofAdd (φ h) x.toAdd).symm))

variable [Fintype Q]

theorem scalar_pow_card (h : Q) : scalar φ h ^ Fintype.card Q = 1 := by
  rw [← map_pow, pow_card_eq_one, map_one]

theorem sum_scalar_pow (hφ : Function.Injective φ) (k : ℕ) (h0 : ¬ Fintype.card Q ∣ k) :
    ∑ h, scalar φ h ^ k = 0 := by
  have : IsCyclic Q := isCyclic_of_injective_ringHom _ (injective_scalar φ hφ)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Q)
  refine sum_hom_units_eq_zero (R := ZMod p) ((powMonoidHom k).comp (scalar φ)) fun h1 => h0 ?_
  have h2 : scalar φ (g ^ k) = scalar φ 1 := by
    rw [map_pow, map_one]
    exact DFunLike.congr_fun h1 g
  rw [← Nat.card_eq_fintype_card, ← orderOf_eq_card_of_forall_mem_zpowers hg]
  exact orderOf_dvd_of_pow_eq_one (injective_scalar φ hφ h2)

theorem sum_pow_scalar (hφ : Function.Injective φ) (h : Q) (hh : h ≠ 1) :
    ∑ k ∈ Finset.range (Fintype.card Q), scalar φ h ^ k = 0 := by
  have h1 : scalar φ h - 1 ≠ 0 := fun h0 => hh
    (injective_scalar φ hφ ((sub_eq_zero.mp h0).trans (map_one _).symm))
  have h2 := geom_sum_mul (scalar φ h) (Fintype.card Q)
  rw [scalar_pow_card, sub_self] at h2
  exact (mul_eq_zero.mp h2).resolve_right h1

theorem card_dvd_sub_one (hφ : Function.Injective φ) : Fintype.card Q ∣ p - 1 := by
  let f : Q →* (ZMod p)ˣ := (scalar φ).toHomUnits
  have hf : Function.Injective f := fun g h hgh =>
    injective_scalar φ hφ (congrArg Units.val hgh)
  rw [← ZMod.card_units p, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact Subgroup.card_dvd_of_injective f hf

theorem card_ne_zero_of_injective (hφ : Function.Injective φ) :
    (Fintype.card Q : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have h1 := h.trans (card_dvd_sub_one φ hφ)
  have h2 := (Fact.out : p.Prime).one_lt
  have h3 := Nat.le_of_dvd (by omega) h1
  omega

end Scalar

section Action

/-- The translation of `EG` by an element of the complement. -/
def translateTotal (h : Q) : TopCat.of (Restrict φ (universalGSpace (Cg p ⋊[φ] Q))) ⟶
    TopCat.of (Restrict φ (universalGSpace (Cg p ⋊[φ] Q))) :=
  TopCat.ofHom ⟨fun e => (inr h : Cg p ⋊[φ] Q) • (show universalGSpace (Cg p ⋊[φ] Q) from e),
    continuous_const_smul (T := universalGSpace (Cg p ⋊[φ] Q)) (inr h : Cg p ⋊[φ] Q)⟩

theorem twist_translateTotal (h : Q) :
    Twist p (E := TopCat.of (Restrict φ (universalGSpace (Cg p ⋊[φ] Q))))
      (TopCat.ofHom (orbProjection φ (universalGSpace (Cg p ⋊[φ] Q)))) (translateTotal φ h)
      (TopCat.ofHom ((baseModel p φ).shift h)) (scalar φ h).val where
  square := rfl
  smul e := by
    let e' : universalGSpace (Cg p ⋊[φ] Q) := e
    change (inr h : Cg p ⋊[φ] Q) • (inl (Multiplicative.ofAdd 1) : Cg p ⋊[φ] Q) • e' =
      (inl ((Multiplicative.ofAdd (1 : ZMod p)) ^ (scalar φ h).val) : Cg p ⋊[φ] Q) •
        (inr h : Cg p ⋊[φ] Q) • e'
    rw [← mul_smul, ← mul_smul, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    congr 1
    change _ = inl (φ h (Multiplicative.ofAdd 1)) * inr h
    rw [inl_aut, map_inv, inv_mul_cancel_right]

theorem isQuotientCoveringMap_orbProjection : IsQuotientCoveringMap
    (E := TopCat.of (Restrict φ (universalGSpace (Cg p ⋊[φ] Q))))
    (TopCat.ofHom (orbProjection φ (universalGSpace (Cg p ⋊[φ] Q)))) (Cg p) :=
  isQuotientCoveringMap_orbMk φ (isQuotientCoveringMap_classifyingSpaceProj (Cg p ⋊[φ] Q))

instance (φ : Q →* MulAut (Cg p)) :
    ContractibleSpace (Restrict φ (universalGSpace (Cg p ⋊[φ] Q))) :=
  inferInstanceAs (ContractibleSpace (universalGSpace (Cg p ⋊[φ] Q)))

theorem act_eq_of_class {i : ℕ} (x : H p (TopCat.of (baseModel p φ).Orbits) i) (hx : x ≠ 0)
    (h : Q) (hs : pull p ((baseModel p φ).shift h) i x = (scalar φ h).val • x) (y : Coh p i) :
    (baseModel p φ).act h i y = scalar φ h • y := by
  have hx' : ((baseModel p φ).equiv i x : Coh p i) ≠ 0 := fun h0 =>
    hx ((LinearEquiv.map_eq_zero_iff _).mp h0)
  obtain ⟨c, rfl⟩ := CyclicCohomologyRing.exists_smul_eq_of_ne_zero p hx' y
  rw [map_smul, CoverModel.act_equiv, hs, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p),
    ZMod.natCast_zmod_val, smul_comm]

/-- The complement acts on `H¹(BN; 𝔽_p)` through the multipliers. -/
theorem act_one_eq (h : Q) (y : Coh p 1) : (baseModel p φ).act h 1 y = scalar φ h • y := by
  obtain ⟨s, hs, H⟩ := exists_class_one
    (E := TopCat.of (Restrict φ (universalGSpace (Cg p ⋊[φ] Q))))
    (isQuotientCoveringMap_orbProjection φ)
  exact act_eq_of_class φ s hs h (H _ _ _ (twist_translateTotal φ h)) y

/-- The complement acts on `H²(BN; 𝔽_p)` through the multipliers. -/
theorem act_two_eq (h : Q) (y : Coh p 2) : (baseModel p φ).act h 2 y = scalar φ h • y := by
  obtain ⟨s, hs, H⟩ := exists_class_two
    (E := TopCat.of (Restrict φ (universalGSpace (Cg p ⋊[φ] Q))))
    (isQuotientCoveringMap_orbProjection φ)
  exact act_eq_of_class φ s hs h (H _ _ _
    (by rw [ZMod.natCast_zmod_val]; exact scalar_ne_zero φ h) (twist_translateTotal φ h)) y

theorem act_tPow (h : Q) (t : Coh p 2) : ∀ i,
    (baseModel p φ).act h (2 * i) (tPow p t i) = scalar φ h ^ i • tPow p t i
  | 0 => by
    rw [pow_zero, one_smul]
    have h0 := (baseModel p φ).act_unit h
    rw [show (cohomologyOne : CohomologyGroup (ZMod p) (TopCat.of (classifyingSpace (Cg p))) 0) =
      one p from BorelCyclicDegrees.zeroOne_eq_one p] at h0
    exact h0
  | i + 1 => by
    refine ((baseModel p φ).act_cup h 2 (2 * i) (2 * (i + 1)) (by ring) t (tPow p t i)).trans ?_
    rw [act_two_eq, act_tPow h t i, map_smul, map_smul, LinearMap.smul_apply, smul_smul,
      pow_succ]
    rfl

theorem act_tPow_cup (h : Q) (t : Coh p 2) (s : Coh p 1) (i : ℕ) :
    (baseModel p φ).act h (2 * i + 1) (cup p (2 * i) 1 (2 * i + 1) rfl (tPow p t i) s) =
      scalar φ h ^ (i + 1) • cup p (2 * i) 1 (2 * i + 1) rfl (tPow p t i) s := by
  refine ((baseModel p φ).act_cup h (2 * i) 1 (2 * i + 1) rfl (tPow p t i) s).trans ?_
  rw [act_one_eq, act_tPow, map_smul, map_smul, LinearMap.smul_apply, smul_smul, pow_succ']

end Action

end TopComb.PeriodicExtensions
