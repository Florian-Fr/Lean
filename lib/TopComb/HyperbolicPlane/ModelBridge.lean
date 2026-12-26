module

public import TopComb.LengthSpaces.ModelSpaces
public import TopComb.LengthSpaces.CurvatureBounds
public import TopComb.MetricConvergence.ScaledGeometry
public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscCoordinate
public import TauCeti.Analysis.Complex.Conformal.Poincare.Isometry.Equiv
public import Mathlib.Geometry.Euclidean.Inversion.Basic

/-!
# The models of the hyperbolic plane

The hyperbolic plane of curvature `-1` is the upper half-plane `ℍ` with its metric
`cosh d(z, w) = 1 + |z - w|² / (2 Im z Im w)`. This file gives the isometries to the other models:
the hyperboloid `HyperbolicSpace ℂ`, and the Poincaré disc. The distance of `TauCeti.PoincareDisc`
is `artanh |(z - w) / (1 - w̄ z)|`, which is half the distance of `ℍ`; its curvature is `-4`. The
disc of curvature `-1` is therefore `ScaledSpace 2 PoincareDisc`.

## Main definitions and results

* `hyperboloidIsometryEquiv : ℍ ≃ᵢ HyperbolicSpace ℂ`, the map
  `x + iy ↦ ((1 + |z|²) / 2y, x / y + i (|z|² - 1) / 2y)`; `hyperbolicSpaceIsometryEquiv` for any
  plane `E`.
* `cayleyIsometryEquiv z : ℍ ≃ᵢ ScaledSpace 2 PoincareDisc`, the map `τ ↦ (τ - z) / (τ - z̄)`.
* `inversionIsometryEquiv : ℍ ≃ᵢ ScaledSpace 2 PoincareDisc`, the inversion with centre `-i` and
  radius `√2`: `coe_inversionIsometryEquiv`, `coe_inversionIsometryEquiv_symm`.
* Instances: `ℍ` is a CAT(-1) and a CBB(-1) space, and the disc of `TauCeti.PoincareDisc` is a
  CAT(-4) and a CBB(-4) space.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS 2001, Section 5.3.
* J. Ratcliffe, *Foundations of Hyperbolic Manifolds*, third edition, Springer 2019, Sections 4.5
  and 4.6.
-/

@[expose] public section

open Complex TauCeti TopComb.LengthSpaces TopComb.MetricConvergence
open scoped UpperHalfPlane ComplexConjugate Real

noncomputable section

namespace TopComb.HyperbolicPlane

/-! ### The hyperboloid -/

/-- The point of the hyperboloid that corresponds to a point of the upper half-plane. -/
def toHyperboloidPlane (z : ℍ) : HyperbolicSpace ℂ :=
  HyperbolicSpace.ofHyperboloid
    ⟨((1 + z.re ^ 2 + z.im ^ 2) / (2 * z.im),
      ⟨z.re / z.im, (z.re ^ 2 + z.im ^ 2 - 1) / (2 * z.im)⟩), by
      have h := z.im_pos
      rw [mem_hyperboloid, minkowskiNormSq_def, ← normSq_eq_norm_sq, normSq_mk]
      refine ⟨by positivity, ?_⟩
      field_simp
      ring⟩

theorem coe_toHyperboloidPlane (z : ℍ) : (toHyperboloidPlane z : ℝ × ℂ) =
    ((1 + z.re ^ 2 + z.im ^ 2) / (2 * z.im),
      ⟨z.re / z.im, (z.re ^ 2 + z.im ^ 2 - 1) / (2 * z.im)⟩) := rfl

/-- The map from the upper half-plane to the hyperboloid preserves distances. -/
theorem isometry_toHyperboloidPlane : Isometry toHyperboloidPlane := by
  refine Isometry.of_dist_eq fun z w ↦ ?_
  have h : Real.cosh (dist (toHyperboloidPlane z) (toHyperboloidPlane w)) =
      Real.cosh (dist z w) := by
    rw [HyperbolicSpace.cosh_dist, UpperHalfPlane.cosh_dist', lorentz_apply,
      coe_toHyperboloidPlane, coe_toHyperboloidPlane, Complex.inner]
    have hz := z.im_pos
    have hw := w.im_pos
    simp only [mul_re, conj_re, conj_im]
    field_simp
    ring
  exact Real.cosh_strictMonoOn.injOn dist_nonneg dist_nonneg h

theorem surjective_toHyperboloidPlane : Function.Surjective toHyperboloidPlane := by
  intro p
  obtain ⟨⟨t, u⟩, hp⟩ := p
  obtain ⟨h1, h2⟩ := mem_hyperboloid.1 hp
  rw [minkowskiNormSq_def, ← normSq_eq_norm_sq, normSq_apply] at h2
  simp only at h1 h2
  have h3 : 0 < t - u.im := by nlinarith [sq_nonneg u.re, sq_nonneg (t + u.im)]
  refine ⟨⟨⟨u.re / (t - u.im), 1 / (t - u.im)⟩, by positivity⟩, ?_⟩
  apply HyperbolicSpace.coe_injective
  simp only [coe_toHyperboloidPlane]
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  all_goals
    simp only [UpperHalfPlane.mk_re, UpperHalfPlane.mk_im]
    field_simp
  all_goals linarith

/-- **The upper half-plane is isometric to the hyperboloid** in `ℝ × ℂ`. -/
def hyperboloidIsometryEquiv : ℍ ≃ᵢ HyperbolicSpace ℂ where
  toEquiv := Equiv.ofBijective toHyperboloidPlane
    ⟨isometry_toHyperboloidPlane.injective, surjective_toHyperboloidPlane⟩
  isometry_toFun := isometry_toHyperboloidPlane

@[simp]
theorem coe_hyperboloidIsometryEquiv : ⇑hyperboloidIsometryEquiv = toHyperboloidPlane := rfl

theorem toHyperboloidPlane_I : toHyperboloidPlane UpperHalfPlane.I = HyperbolicSpace.origin := by
  apply HyperbolicSpace.coe_injective
  simp only [coe_toHyperboloidPlane, HyperbolicSpace.coe_origin]
  refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp

section Plane

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A linear isometry of inner product spaces induces an isometry of hyperbolic spaces. -/
def hyperbolicSpaceCongr (e : E ≃ₗᵢ[ℝ] F) : HyperbolicSpace E ≃ᵢ HyperbolicSpace F where
  toFun p := HyperbolicSpace.ofHyperboloid ⟨((p : ℝ × E).1, e (p : ℝ × E).2), by
    have h := HyperbolicSpace.coe_mem p
    rw [mem_hyperboloid, minkowskiNormSq_def] at h ⊢
    simpa using h⟩
  invFun p := HyperbolicSpace.ofHyperboloid ⟨((p : ℝ × F).1, e.symm (p : ℝ × F).2), by
    have h := HyperbolicSpace.coe_mem p
    rw [mem_hyperboloid, minkowskiNormSq_def] at h ⊢
    simpa using h⟩
  left_inv p := HyperbolicSpace.coe_injective (Prod.ext rfl (e.symm_apply_apply _))
  right_inv p := HyperbolicSpace.coe_injective (Prod.ext rfl (e.apply_symm_apply _))
  isometry_toFun := Isometry.of_dist_eq fun p q ↦ by
    rw [HyperbolicSpace.dist_eq, HyperbolicSpace.dist_eq, lorentz_apply, lorentz_apply]
    exact congrArg (fun a : ℝ ↦ Real.arcosh (-(a - (p : ℝ × E).1 * (q : ℝ × E).1)))
      (e.inner_map_map (p : ℝ × E).2 (q : ℝ × E).2)

variable (E) in
/-- The upper half-plane is isometric to `HyperbolicSpace E` for every Euclidean plane `E`. -/
def hyperbolicSpaceIsometryEquiv [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 2) :
    ℍ ≃ᵢ HyperbolicSpace E :=
  hyperboloidIsometryEquiv.trans (hyperbolicSpaceCongr
    ((stdOrthonormalBasis ℝ ℂ).equiv (stdOrthonormalBasis ℝ E)
      (finCongr (Complex.finrank_real_complex.trans hE.symm))))

end Plane

/-- The upper half-plane is a CAT(-1) space. -/
instance : IsCATSpace (-1) ℍ := .of_isometryEquiv hyperboloidIsometryEquiv.symm

/-- The upper half-plane is a CBB(-1) space. -/
instance : IsCBBSpace (-1) ℍ := .of_isometryEquiv hyperboloidIsometryEquiv.symm

/-! ### The disc -/

/-- The pseudohyperbolic distance of the images of two points under the Cayley transform is the
hyperbolic tangent of half their distance. -/
theorem pseudoHyperbolicExpr_discCoordinate (z τ w : ℍ) :
    pseudoHyperbolicExpr (UpperHalfPlane.discCoordinate z τ) (UpperHalfPlane.discCoordinate z w) =
      Real.tanh (dist τ w / 2) := by
  have h1 := UpperHalfPlane.coe_sub_conj_ne_zero z τ
  have h2 := UpperHalfPlane.coe_sub_conj_ne_zero z w
  have h3 := UpperHalfPlane.coe_sub_conj_ne_zero z z
  have h4 := UpperHalfPlane.coe_sub_conj_ne_zero w τ
  have h2' : conj (w : ℂ) - z ≠ 0 := by
    intro h
    apply h2
    have := congrArg conj h
    simpa using this
  have key : (UpperHalfPlane.discCoordinate z τ - UpperHalfPlane.discCoordinate z w) /
      (1 - conj (UpperHalfPlane.discCoordinate z w) * UpperHalfPlane.discCoordinate z τ) =
      -((conj (w : ℂ) - z) / (w - conj (z : ℂ))) * ((τ - w) / (τ - conj (w : ℂ))) := by
    have e1 : UpperHalfPlane.discCoordinate z τ - UpperHalfPlane.discCoordinate z w =
        (τ - w) * (z - conj (z : ℂ)) / ((τ - conj (z : ℂ)) * (w - conj (z : ℂ))) := by
      rw [UpperHalfPlane.discCoordinate_def, UpperHalfPlane.discCoordinate_def]
      field_simp
      ring
    have e2 : 1 - conj (UpperHalfPlane.discCoordinate z w) * UpperHalfPlane.discCoordinate z τ =
        -((τ - conj (w : ℂ)) * (z - conj (z : ℂ)) /
          ((τ - conj (z : ℂ)) * (conj (w : ℂ) - z))) := by
      rw [UpperHalfPlane.discCoordinate_def, UpperHalfPlane.discCoordinate_def]
      simp only [map_div₀, map_sub, conj_conj]
      field_simp
      ring
    rw [e1, e2]
    field_simp
  have h5 : ‖(conj (w : ℂ) - z) / (w - conj (z : ℂ))‖ = 1 := by
    have : conj (w : ℂ) - z = conj ((w : ℂ) - conj (z : ℂ)) := by simp
    rw [norm_div, this, RCLike.norm_conj, div_self (norm_ne_zero_iff.2 h2)]
  rw [pseudoHyperbolicExpr_def, key, norm_mul, norm_neg, h5, one_mul, norm_div,
    UpperHalfPlane.tanh_half_dist, dist_eq_norm, dist_eq_norm]

/-- Under the Cayley transform the distance of the upper half-plane is twice the distance
`hyperbolicDist` of the unit disc. -/
theorem two_mul_hyperbolicDist_discCoordinate (z τ w : ℍ) :
    2 * hyperbolicDist (UpperHalfPlane.discCoordinate z τ) (UpperHalfPlane.discCoordinate z w) =
      dist τ w := by
  rw [hyperbolicDist_def, pseudoHyperbolicExpr_discCoordinate, Real.artanh_tanh]
  ring

/-- **The upper half-plane is isometric to the disc** with twice the distance of
`TauCeti.PoincareDisc`, by the Cayley transform `τ ↦ (τ - z) / (τ - z̄)`, which sends the given
point `z` to `0`. -/
def cayleyIsometryEquiv (z : ℍ) : ℍ ≃ᵢ ScaledSpace 2 PoincareDisc where
  toEquiv := (UpperHalfPlane.discCoordinateHomeomorph z).toEquiv.trans
    (Complex.UnitDisc.toPoincare.trans (toScaled 2))
  isometry_toFun := Isometry.of_dist_eq fun τ w ↦ by
    rw [← two_mul_hyperbolicDist_discCoordinate z τ w]
    change |(2 : ℝ)| * dist
      (Complex.UnitDisc.toPoincare (UpperHalfPlane.discCoordinateHomeomorph z τ))
      (Complex.UnitDisc.toPoincare (UpperHalfPlane.discCoordinateHomeomorph z w)) = _
    rw [PoincareDisc.dist_eq, PoincareDisc.toUnitDisc_toPoincare,
      PoincareDisc.toUnitDisc_toPoincare, UpperHalfPlane.coe_discCoordinateHomeomorph_apply,
      UpperHalfPlane.coe_discCoordinateHomeomorph_apply, abs_two]

theorem cayleyIsometryEquiv_apply (z τ : ℍ) : cayleyIsometryEquiv z τ =
    toScaled 2 (Complex.UnitDisc.toPoincare (UpperHalfPlane.discCoordinateHomeomorph z τ)) := rfl

theorem coe_cayleyIsometryEquiv (z τ : ℍ) :
    ((PoincareDisc.toUnitDisc ((toScaled 2).symm (cayleyIsometryEquiv z τ)) :
      Complex.UnitDisc) : ℂ) = (τ - z) / (τ - conj (z : ℂ)) := by
  rw [cayleyIsometryEquiv_apply, Equiv.symm_apply_apply, PoincareDisc.toUnitDisc_toPoincare,
    UpperHalfPlane.coe_discCoordinateHomeomorph_apply, UpperHalfPlane.discCoordinate_def]

/-- The isometry `z ↦ -i z̄` of the disc, the reflection in the diameter through `e^{-iπ/4}`. -/
def quarterTurnStar : PoincareDisc ≃ᵢ PoincareDisc :=
  PoincareDisc.starIsometryEquiv.trans (PoincareDisc.unitDiscStandardAutomorphismIsometryEquiv
    (Circle.exp (-(π / 2))) 0)

theorem coe_quarterTurnStar (z : PoincareDisc) :
    ((PoincareDisc.toUnitDisc (quarterTurnStar z) : Complex.UnitDisc) : ℂ) =
      -I * conj (PoincareDisc.toUnitDisc z : ℂ) := by
  rw [quarterTurnStar, IsometryEquiv.trans_apply,
    PoincareDisc.unitDiscStandardAutomorphismIsometryEquiv_apply,
    PoincareDisc.starIsometryEquiv_apply]
  simp [Circle.coe_exp, neg_mul, exp_pi_div_two_mul_I]

/-- **The inversion between the half-plane and the disc**: the inversion with centre `-i` and
radius `√2` is an isometry from the upper half-plane to the disc of curvature `-1`. Its values are
given in `coe_inversionIsometryEquiv`. -/
def inversionIsometryEquiv : ℍ ≃ᵢ ScaledSpace 2 PoincareDisc :=
  (cayleyIsometryEquiv UpperHalfPlane.I).trans (scaledCongr 2 quarterTurnStar)

theorem inversion_eq_quotient (z : ℂ) (hz : z ≠ -I) :
    EuclideanGeometry.inversion (-I) √2 z = -I * conj ((z - I) / (z + I)) := by
  have h1 : z + I ≠ 0 := fun h ↦ hz (eq_neg_of_add_eq_zero_left h)
  have h2 : conj z - I ≠ 0 := by
    intro h
    apply h1
    have := congrArg conj h
    simpa using this
  have h3 : ((dist z (-I) : ℝ) : ℂ) ^ 2 = (z + I) * (conj z - I) := by
    rw [dist_eq_norm, sub_neg_eq_add, ← ofReal_pow, ← normSq_eq_norm_sq, ← mul_conj, map_add,
      conj_I, sub_eq_add_neg]
  rw [EuclideanGeometry.inversion, vsub_eq_sub, vadd_eq_add, sub_neg_eq_add, div_pow,
    Real.sq_sqrt (by norm_num), real_smul, ofReal_div, ofReal_pow, h3]
  simp only [map_div₀, map_sub, map_add, conj_I, sub_neg_eq_add, ofReal_ofNat, ← sub_eq_add_neg]
  field_simp
  linear_combination 2 * I_sq

/-- The isometry `inversionIsometryEquiv` is the inversion with centre `-i` and radius `√2`. -/
theorem coe_inversionIsometryEquiv (z : ℍ) :
    ((PoincareDisc.toUnitDisc ((toScaled 2).symm (inversionIsometryEquiv z)) :
      Complex.UnitDisc) : ℂ) = EuclideanGeometry.inversion (-I) √2 (z : ℂ) := by
  have h0 : (z : ℂ) ≠ -I := by
    intro h
    have h1 := z.im_pos
    have h2 := congrArg im h
    simp only [UpperHalfPlane.coe_im, neg_im, I_im] at h2
    linarith
  rw [inversion_eq_quotient _ h0]
  change ((PoincareDisc.toUnitDisc (quarterTurnStar ((toScaled 2).symm
    (cayleyIsometryEquiv UpperHalfPlane.I z))) : Complex.UnitDisc) : ℂ) = _
  rw [coe_quarterTurnStar, coe_cayleyIsometryEquiv]
  simp

/-- The inverse of `inversionIsometryEquiv` is the same inversion. -/
theorem coe_inversionIsometryEquiv_symm (w : PoincareDisc) :
    ((inversionIsometryEquiv.symm (toScaled 2 w) : ℍ) : ℂ) =
      EuclideanGeometry.inversion (-I) √2 (PoincareDisc.toUnitDisc w : ℂ) := by
  obtain ⟨z, hz⟩ := inversionIsometryEquiv.surjective (toScaled 2 w)
  have h := coe_inversionIsometryEquiv z
  rw [hz, Equiv.symm_apply_apply] at h
  rw [← hz, IsometryEquiv.symm_apply_apply, h,
    EuclideanGeometry.inversion_inversion _ (by positivity)]

/-- The upper half-plane scaled by `1/2` is isometric to the disc `TauCeti.PoincareDisc`. -/
def discIsometryEquivScaled : ScaledSpace (1 / 2) ℍ ≃ᵢ PoincareDisc :=
  (scaledCongr (1 / 2) inversionIsometryEquiv).trans
    ((scaledScaled (1 / 2) 2).trans (by
      rw [show (1 / 2 : ℝ) * 2 = 1 by norm_num]
      exact scaledOne))

/-- The disc with the distance `artanh |(z - w) / (1 - w̄ z)|` is a CAT(-4) space. -/
instance : IsCATSpace (-4) PoincareDisc := by
  have h : IsCATSpace (-1 / (1 / 2) ^ 2) (ScaledSpace (1 / 2) ℍ) :=
    isCATSpace_scaledSpace (by norm_num)
  norm_num at h
  exact .of_isometryEquiv discIsometryEquivScaled

/-- The disc with the distance `artanh |(z - w) / (1 - w̄ z)|` is a CBB(-4) space. -/
instance : IsCBBSpace (-4) PoincareDisc := by
  have h : IsCBBSpace (-1 / (1 / 2) ^ 2) (ScaledSpace (1 / 2) ℍ) :=
    isCBBSpace_scaledSpace (by norm_num)
  norm_num at h
  exact .of_isometryEquiv discIsometryEquivScaled

end TopComb.HyperbolicPlane
