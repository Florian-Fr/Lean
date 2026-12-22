module

public import TopComb.Cohomology.MappingTorus
public import TopComb.Cohomology.RotationCircle

/-!
# Orbit spaces of products with a rotation circle

For a cyclic action of order `m`, the map `(x,t) ↦ [x, exp(2πit/m)]` presents the diagonal
orbit space of `X × S¹` as a mapping torus. For the action of the whole circle the quotient is
homeomorphic to `X`. These give the two dimension bounds of tom Dieck, *Transformation Groups*,
III.(4.6), p. 198, for singular cohomology with constant coefficients.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Topology
open scoped Real

namespace TopComb.RotationCircle

variable (m : ℕ) [hm0 : NeZero m] (X : Type) [TopologicalSpace X]

/-- The circle coordinate in units of one turn of the quotient. -/
def wind (t : ℝ) : RotationCircle m := Circle.exp (2 * π / m * t)

include hm0 in
private theorem step_ne_zero : 2 * π / (m : ℝ) ≠ 0 :=
  div_ne_zero (by positivity) (Nat.cast_ne_zero.mpr (NeZero.ne m))

include hm0 in
theorem wind_open : IsOpenMap (wind m) :=
  isLocalHomeomorph_circleExp.isOpenMap.comp
    (Homeomorph.mulLeft₀ (2 * π / m) (step_ne_zero m)).isOpenMap

include hm0 in
theorem wind_surjective : Function.Surjective (wind m) :=
  Circle.exp_surjective.comp
    (Homeomorph.mulLeft₀ (2 * π / m) (step_ne_zero m)).surjective

theorem wind_shift (t : ℝ) (j : ℤ) :
    Multiplicative.ofAdd (j : ZMod m) • wind m t = wind m (t + j) := by
  change ZMod.toCircle (j : ZMod m) * Circle.exp _ = Circle.exp _
  have hz : ZMod.toCircle (j : ZMod m) = Circle.exp (2 * π / m * j) := by
    ext
    rw [ZMod.toCircle_intCast, Circle.coe_exp]
    push_cast
    congr 1
    ring
  rw [hz, ← Circle.exp_add]
  congr 1
  ring

theorem wind_time {s t : ℝ} {g : Multiplicative (ZMod m)}
    (h : g • wind m t = wind m s) : ∃ j : ℤ, s = t + j := by
  change ZMod.toCircle g.toAdd * Circle.exp _ = Circle.exp _ at h
  rw [ZMod.toCircle_eq_circleExp, ← Circle.exp_add] at h
  obtain ⟨j, hj⟩ := Circle.exp_eq_exp.mp h.symm
  refine ⟨g.toAdd.val + j * (m : ℤ), ?_⟩
  push_cast
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  field_simp at hj
  linarith

variable [MulAction (Multiplicative (ZMod m)) X]
  [ContinuousConstSMul (Multiplicative (ZMod m)) X]

/-- The diagonal quotient of the product with the rotation circle. -/
abbrev Orbit := Quotient (MulAction.orbitRel (Multiplicative (ZMod m)) (X × RotationCircle m))

/-- The quotient of `X × S¹` by the finite cyclic group is a mapping torus. -/
def presentation : MappingTorus.Presentation X (Orbit m X) where
  proj z := Quotient.mk _ (z.1, wind m z.2)
  continuous := by
    have h : Continuous (wind m) := Circle.exp.continuous.comp (continuous_const.mul continuous_id)
    exact continuous_quot_mk.comp (continuous_fst.prodMk (h.comp continuous_snd))
  isOpenMap := isOpenMap_quotient_mk'_mul.comp
    ((Homeomorph.refl X).isOpenMap.prodMap (wind_open m))
  surjective := by
    rintro ⟨x, z⟩
    obtain ⟨t, rfl⟩ := wind_surjective m z
    exact ⟨(x, t), rfl⟩
  eq_time := by
    intro x y s t he
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact he))
    exact wind_time m (g := g) (congrArg Prod.snd hg)
  shift := by
    intro x t j
    let g := Multiplicative.ofAdd (j : ZMod m)
    refine ⟨g • x, Quotient.sound (MulAction.orbitRel_apply.mpr
      (MulAction.mem_orbit_iff.mpr ⟨g, ?_⟩))⟩
    exact Prod.ext rfl (wind_shift m t j)
  inj := by
    intro x y t he
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact he))
    have hg1 := eq_one_of_smul_eq m g (wind m t) (congrArg Prod.snd hg)
    rw [hg1, one_smul] at hg
    exact (congrArg Prod.fst hg).symm

/-- For a finite rotation group, passage to the orbit space of the product with the circle
raises the upper cohomological bound by at most one. -/
theorem vanishing_orbit {k : Type} [CommRing k] (R M : ModuleCat.{0} k) (n : ℕ)
    (h : ∀ i, n < i → Subsingleton ((TopCat.of X).singularCohomology R k M i))
    (j : ℕ) (hj : n + 1 < j) :
    Subsingleton ((TopCat.of (Orbit m X)).singularCohomology R k M j) := by
  obtain _ | i := j
  · omega
  have hi := h i (by omega)
  have hi' := h (i + 1) (by omega)
  exact ModuleCat.subsingleton_of_isZero ((presentation m X).isZero_succ R M (i := i)
    (by omega) (ModuleCat.isZero_of_subsingleton _) (ModuleCat.isZero_of_subsingleton _))

end TopComb.RotationCircle

namespace TopComb

/-- Cancelling a group factor in a diagonal quotient via `[x,g] ↦ g⁻¹ • x`. -/
def diagonalOrbitHomeomorph (G X : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] :
    Quotient (MulAction.orbitRel G (X × G)) ≃ₜ X where
  toFun := Quotient.lift (fun z : X × G => z.2⁻¹ • z.1) fun a b hab => by
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hab)
    change (g * b.2)⁻¹ • (g • b.1) = _
    rw [mul_inv_rev, mul_smul, inv_smul_smul]
  invFun x := Quotient.mk _ (x, 1)
  left_inv := by
    rintro ⟨x, g⟩
    apply Quotient.sound
    exact MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr
      ⟨g⁻¹, Prod.ext rfl (inv_mul_cancel g)⟩)
  right_inv x := by
    change (1 : G)⁻¹ • x = x
    rw [inv_one, one_smul]
  continuous_toFun := continuous_quot_lift _ (continuous_snd.inv.smul continuous_fst)
  continuous_invFun := continuous_quot_mk.comp (continuous_id.prodMk continuous_const)

end TopComb
