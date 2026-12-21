module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import TopComb.Cohomology.BorelBasics

/-!
# The free action of `ℤ/m` on the unit circle and Borel cohomology of `X × SV`

`TopComb.RotationCircle m` is the unit circle `SV ⊆ V = ℂ` with `ℤ/m = Multiplicative (ZMod m)`
acting by multiplication with `e^{2πij/m}` (`ZMod.toCircle`). The action is free, so for every
locally compact Hausdorff `ℤ/m`-space `X` the diagonal action on `X × SV` is free and its orbit
map is a quotient covering map (`TopComb.RotationCircle.isQuotientCoveringMap_prod`). Hence
`H*_G(X × SV) ≅ H*((X × SV)/G)` with field coefficients
(`TopComb.RotationCircle.bijective_borelCohomology_prod`).

This is T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), III.(4.5), p. 198.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology TauCeti

namespace TopComb

/-- The unit circle `SV` of `V = ℂ`, with `ℤ/m` acting by the `m`-th roots of unity. -/
def RotationCircle (_m : ℕ) : Type := Circle

namespace RotationCircle

variable (m : ℕ) [NeZero m]

instance : TopologicalSpace (RotationCircle m) := inferInstanceAs (TopologicalSpace Circle)

instance : T2Space (RotationCircle m) := inferInstanceAs (T2Space Circle)

instance : LocallyCompactSpace (RotationCircle m) := inferInstanceAs (LocallyCompactSpace Circle)

/-- `j ↦ e^{2πij/m}`, `ℤ/m → S¹`. -/
def rot : Multiplicative (ZMod m) →* Circle := ZMod.toCircle.toMonoidHom

instance : MulAction (Multiplicative (ZMod m)) (RotationCircle m) :=
  (MulAction.compHom Circle (rot m) : MulAction (Multiplicative (ZMod m)) Circle)

theorem smul_def (g : Multiplicative (ZMod m)) (z : RotationCircle m) :
    g • z = (rot m g * (show Circle from z) : Circle) := rfl

instance : ContinuousConstSMul (Multiplicative (ZMod m)) (RotationCircle m) :=
  ⟨fun g => (continuous_const.mul continuous_id : Continuous fun z : Circle => rot m g * z)⟩

/-- The action of `ℤ/m` on `SV` is free. -/
theorem eq_one_of_smul_eq (g : Multiplicative (ZMod m)) (z : RotationCircle m) (h : g • z = z) :
    g = 1 := by
  rw [smul_def] at h
  have h1 : rot m g = 1 := mul_eq_right.mp h
  have h2 : ZMod.toCircle (Multiplicative.toAdd g) = ZMod.toCircle (0 : ZMod m) := by
    rw [AddChar.map_zero_eq_one]
    exact h1
  exact Multiplicative.toAdd.injective (ZMod.injective_toCircle h2)

variable {m} {X : Type} [TopologicalSpace X] [MulAction (Multiplicative (ZMod m)) X]
  [ContinuousConstSMul (Multiplicative (ZMod m)) X] [T2Space X] [LocallyCompactSpace X]

instance : IsCancelSMul (Multiplicative (ZMod m)) (X × RotationCircle m) :=
  isCancelSMul_iff_eq_one_of_smul_eq.mpr fun g p h =>
    eq_one_of_smul_eq m g p.2 (congrArg Prod.snd h)

/-- The orbit map of the free diagonal action of `ℤ/m` on `X × SV` is a quotient covering map. -/
theorem isQuotientCoveringMap_prod :
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel (Multiplicative (ZMod m))
      (X × RotationCircle m))) (Multiplicative (ZMod m)) :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

/-- **`H*_G(X × SV) ≅ H*((X × SV)/G)`** (tom Dieck III.(4.5)): for `G = ℤ/m` and a locally compact
Hausdorff `G`-space `X`, with coefficients in a field `k`, the projection
`(X × SV)_G → (X × SV)/G` induces isomorphisms in cohomology. -/
theorem bijective_borelCohomology_prod (k : Type) [Field k] (n : ℕ) :
    Function.Bijective (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (TopCat.ofHom (borelQuotientProj
        (isQuotientCoveringMap_prod (m := m) (X := X)))) n) :=
  bijective_borelCohomology_of_quotientCovering _ k n

end RotationCircle

end TopComb
