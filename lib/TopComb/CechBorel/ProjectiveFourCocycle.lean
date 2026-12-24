/-
Copyright (c) 2026 TopComb contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TopComb.CechBorel.ProjectiveBockstein
public import TopComb.CechBorel.ProjectiveModFour

/-!
# Lifts of cocycles to the coefficients `ℤ₄` with a sign

Let `χ : G → {1, -1}` be a homomorphism and let `θ` be an equivariant map of the vertices of a
complex to `G`. The representation `ℤ₄(χ)` is `CechBorel.signCoeff χ`. For an invariant cocycle `a`
of degree `n ≥ 1` with values in `ℤ₂` and an invariant cochain `v` with
`δv = a ∪ₙ₋₁ a + τ ∪ a`, where `τ(w₀, w₁) = [χ(θ w₀) ≠ χ(θ w₁)]`, the cochain
`χ(θ w₀) s(a(w)) + 2 v(w)` is an equivariant cocycle with coefficients `ℤ₄(χ)`
(`CechBorel.fourCocycle`). Here `s : ℤ₂ → ℤ₄` has the values `0` and `1`. Its reduction is `a`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.Smith TopComb.Cech TopComb.Steenrod

universe u

namespace TopComb.CechBorel

attribute [local instance 2000] ModuleCat.instLinear

section Representation

variable {G : Type} [Group G]

/-- **The coefficients `ℤ₄(χ)`**: the group `ℤ₄` on which `g` acts by the sign `χ(g)`. -/
def signCoeff (χ : G →* ℤˣ) : Representation ℤ G fourCoeff.{u} where
  toFun g := ((χ g : ℤˣ) : ℤ) • LinearMap.id
  map_one' := by
    rw [map_one, Units.val_one, one_smul]
    rfl
  map_mul' g h := by
    rw [map_mul, Units.val_mul, mul_smul]
    refine LinearMap.ext fun x => ?_
    rfl

/-- The element `g` acts on `ℤ₄(χ)` as the multiplication by `χ(g)`. -/
theorem signCoeff_apply (χ : G →* ℤˣ) (g : G) (x : fourCoeff.{u}) :
    signCoeff χ g x = ((χ g : ℤˣ) : ℤ) • x := rfl

/-- The action on `ℤ₄(χ)` as a product in the ring `ℤ₄`. -/
theorem down_signCoeff_apply (χ : G →* ℤˣ) (g : G) (x : ULift.{u} (ZMod 4)) :
    (signCoeff χ g x : ULift.{u} (ZMod 4)).down = (((χ g : ℤˣ) : ℤ) : ZMod 4) * x.down :=
  zsmul_eq_mul _ _

end Representation

variable {G : Type} [Group G] {W : Type u} [MulAction G W] {K L : PreAbstractSimplicialComplex W}

/-- The coboundary of a cochain with values in `ℤ₄`. -/
theorem down_coboundary_four {ρ : Representation ℤ G fourCoeff.{u}} {n : ℕ}
    (c : cochains K L ρ n) (w : Tuple K (n + 1)) :
    ((coboundary K L ρ n c).1 w : ULift.{u} (ZMod 4)).down = ∑ j : Fin (n + 2),
      (-1) ^ (j : ℕ) * (c.1 (w.comp j.succAbove) : ULift.{u} (ZMod 4)).down := by
  let D : ULift.{u} (ZMod 4) →+ ZMod 4 := AddEquiv.ulift.toAddMonoidHom
  refine (map_sum D _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
  refine (zsmul_eq_mul _ _).trans ?_
  push_cast
  rfl

/-- The coboundary of a cochain with values in `ℤ₂`. -/
theorem down_coboundary_two {n : ℕ} (c : cochains K L (twoCoeff.{u} G) n) (w : Tuple K (n + 1)) :
    ((coboundary K L (twoCoeff.{u} G) n c).1 w).down =
      ∑ j : Fin (n + 2), (c.1 (w.comp j.succAbove)).down := by
  refine (map_sum (ULift.moduleEquiv (R := ZMod 2) (M := ZMod 2)).toLinearMap _ _).trans
    (Finset.sum_congr rfl fun j _ => ?_)
  rw [Steenrod.neg_mod_two, one_pow, one_smul]
  rfl

/-- Signs do not change the elements of the image of `ℤ₂` in `ℤ₄`. -/
theorem unit_mul_twoInclusion (e : ℤˣ) (x : ZMod 2) :
    ((e : ℤ) : ZMod 4) * twoInclusion x = twoInclusion x := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · rw [Units.val_one, Int.cast_one, one_mul]
  · rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul, neg_twoInclusion]

/-- The product `2 x · s(y) = 2 x y` in `ℤ₄`. -/
theorem twoInclusion_mul (x y : ZMod 2) :
    twoInclusion x * twoSection y = twoInclusion (x * y) := by
  revert x y
  decide

/-- The elements of the image of `ℤ₂` in `ℤ₄` have order at most two. -/
theorem twoInclusion_add_self (x : ZMod 2) : twoInclusion x + twoInclusion x = 0 := by
  rw [← map_add, CharTwo.add_self_eq_zero, map_zero]

variable {θ : W → G} (hθ : ∀ (g : G) (w : W), θ (g • w) = g * θ w) (χ : G →* ℤˣ)

/-- **The cochain** `w ↦ χ(θ w₀) s(a(w)) + 2 v(w)` with coefficients `ℤ₄(χ)`. -/
def fourCochain {n : ℕ} (a v : cochains K L (twoCoeff.{u} G) n) :
    cochains K L (signCoeff.{u} χ) n :=
  ⟨fun w => ULift.up ((((χ (θ (w.1 0)) : ℤˣ) : ℤ) : ZMod 4) * twoSection (a.1 w).down +
      twoInclusion (v.1 w).down),
    fun g x y h => ULift.ext (by
      have ha : (a.1 y).down = (a.1 x).down := congrArg ULift.down (a.2.1 g x y h)
      have hv : (v.1 y).down = (v.1 x).down := congrArg ULift.down (v.2.1 g x y h)
      refine Eq.trans ?_ (down_signCoeff_apply χ g _).symm
      dsimp only
      rw [ha, hv, congrFun h 0, Pi.smul_apply, hθ, map_mul, Units.val_mul, Int.cast_mul, mul_add,
        unit_mul_twoInclusion, mul_assoc]),
    fun x h => ULift.ext (by
      have ha : (a.1 x).down = 0 := congrArg ULift.down (a.2.2 x h)
      have hv : (v.1 x).down = 0 := congrArg ULift.down (v.2.2 x h)
      change _ = (0 : ZMod 4)
      dsimp only
      rw [ha, hv, twoSection_zero, mul_zero, map_zero, add_zero])⟩

/-- The values of the lift with a sign. -/
theorem down_fourCochain {n : ℕ} (a v : cochains K L (twoCoeff.{u} G) n) (w : Tuple K n) :
    ((fourCochain hθ χ a v).1 w : ULift.{u} (ZMod 4)).down =
      (((χ (θ (w.1 0)) : ℤˣ) : ℤ) : ZMod 4) * twoSection (a.1 w).down +
        twoInclusion (v.1 w).down := rfl

/-- **The lift with a sign is a cocycle** if `δv = a ∪ₙ₋₁ a + τ ∪ a` for the cochain
`τ(w₀, w₁) = [χ(θ w₀) ≠ χ(θ w₁)]`. -/
theorem coboundary_fourCochain {m : ℕ} (a : cocycles K L (twoCoeff.{u} G) (m + 1))
    (v : cochains K L (twoCoeff.{u} G) (m + 1)) (τ : Tuple K 1 → ZMod 2)
    (hτ : ∀ w : Tuple K 1, (((χ (θ (w.1 1)) : ℤˣ) : ℤ) : ZMod 4) =
      (((χ (θ (w.1 0)) : ℤˣ) : ℤ) : ZMod 4) * (1 + twoInclusion (τ w)))
    (hv : ∀ w : Tuple K (m + 2), ((coboundary K L (twoCoeff.{u} G) (m + 1) v).1 w).down =
      cupWith ndiag m (fam a.1) (fam a.1) (m + 2) w +
        τ (w.comp ![0, 1]) * (a.1.1 (w.comp (Fin.succAbove 0))).down) :
    coboundary K L (signCoeff.{u} χ) (m + 1) (fourCochain hθ χ a.1 v) = 0 := by
  refine Subtype.ext (funext fun w => ULift.ext ?_)
  rw [down_coboundary_four]
  change _ = (0 : ZMod 4)
  have hB := alternating_sum_twoSection m (fam_ne a.1) (famCocycle a).2.2 w
  have hfam : ∀ x : Tuple K (m + 1), fam a.1 (m + 1) x = (a.1.1 x).down :=
    fun x => congrFun (fam_self a.1) x
  set e : ZMod 4 := (((χ (θ (w.1 0)) : ℤˣ) : ℤ) : ZMod 4) with he
  have hh : ∀ x : ZMod 2, e * twoInclusion x = twoInclusion x := unit_mul_twoInclusion _
  have h1 : ∑ j : Fin (m + 3), (-1) ^ (j : ℕ) *
      ((((χ (θ ((w.comp j.succAbove).1 0)) : ℤˣ) : ℤ) : ZMod 4) *
        twoSection (a.1.1 (w.comp j.succAbove)).down) =
      e * ∑ j : Fin (m + 3), (-1) ^ (j : ℕ) * twoSection (a.1.1 (w.comp j.succAbove)).down +
        twoInclusion (τ (w.comp ![0, 1]) * (a.1.1 (w.comp (Fin.succAbove 0))).down) := by
    refine (Fin.sum_univ_succ _).trans ?_
    rw [Fin.sum_univ_succ (fun j : Fin (m + 3) =>
      (-1) ^ (j : ℕ) * twoSection (a.1.1 (w.comp j.succAbove)).down), mul_add, Finset.mul_sum]
    have h2 : (((χ (θ ((w.comp (Fin.succAbove 0)).1 0)) : ℤˣ) : ℤ) : ZMod 4) =
        e * (1 + twoInclusion (τ (w.comp ![0, 1]))) := hτ (w.comp ![0, 1])
    have h3 : ∀ j : Fin (m + 2), (((χ (θ ((w.comp j.succ.succAbove).1 0)) : ℤˣ) : ℤ) : ZMod 4) =
        e := fun j => by
      change (((χ (θ (w.1 (j.succ.succAbove 0))) : ℤˣ) : ℤ) : ZMod 4) = e
      rw [Fin.succ_succAbove_zero]
    rw [h2, Finset.sum_congr rfl fun j _ => by rw [h3 j, mul_left_comm], ← twoInclusion_mul]
    rw [Fin.val_zero, pow_zero, one_mul, one_mul]
    linear_combination (twoSection (a.1.1 (w.comp (Fin.succAbove 0))).down) *
      hh (τ (w.comp ![0, 1]))
  simp only [down_fourCochain, mul_add, Finset.sum_add_distrib]
  rw [h1]
  simp only [hfam] at hB
  rw [hB, hh, ← map_add, ← hv, Finset.sum_congr rfl fun j _ => neg_one_pow_twoInclusion _ _,
    ← map_sum, ← down_coboundary_two, twoInclusion_add_self]

end TopComb.CechBorel
