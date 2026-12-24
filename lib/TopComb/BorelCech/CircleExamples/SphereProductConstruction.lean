module

public import TopComb.BorelCech.CircleExamples.SphereProductExtension
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# A circle action on `S⁵ × S³` that extends the action on `S³ × S³`

Let the circle `G` act on `S³ × S³` by `z (p, q) = (p, p z p⁻¹ q z⁻¹)` (Bredon, *Introduction to
Compact Transformation Groups*, Exercise VII.17, p. 430). Here `S⁵` is the unit sphere of
`ℍ × ℂ`, and `S³ × S³ ⊆ S⁵ × S³` is the set of the points `((x, c), q)` with `c = 0`.

* `BorelCech.FiveSphere`: the unit sphere of `ℍ × ℂ`; `BorelCech.FiveSphere.isRoundSphere`.
* `BorelCech.FiveSphere.vector`: for `c ≠ 0` the quaternion
  `K(x, c) = x c x̄ + max(0, |c|² - 1/4) x j x̄ + max(0, |c|² - 1/2)` is different from zero.
* `BorelCech.FiveSphere.cocycle`: with the unit vectors `k(x, c) = K(x, c) / |K(x, c)|`, the
  function `g(z, (x, c)) = k(x, z c) k(x, c)⁻¹` extends continuously to `c = 0` by `x z x⁻¹`.
* `BorelCech.ExtendedProduct`: the space `S⁵ × S³` with the action
  `z ((x, c), q) = ((x, z c), g(z, (x, c)) q z⁻¹)`.
* `BorelCech.ExtendedProduct.extension`: this action extends the action on `S³ × S³` and is free
  outside `S³ × S³`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TopComb.Cech Quaternion Filter

namespace TopComb.BorelCech

/-! ### Unit vectors -/

open Classical in
/-- **The unit vector** `q / |q|` of a quaternion `q ≠ 0`; the value at `0` is `1`. -/
def unitVector (q : ℍ[ℝ]) : unitary ℍ[ℝ] :=
  if h : q = 0 then 1 else ⟨(‖q‖⁻¹ : ℝ) • q, (Quaternion.mem_unitary_iff_normSq_eq_one _).2 (by
    rw [Quaternion.normSq_smul, Quaternion.normSq_eq_norm_mul_self, ← pow_two, ← mul_pow,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 h), one_pow])⟩

theorem coe_unitVector {q : ℍ[ℝ]} (h : q ≠ 0) : (unitVector q : ℍ[ℝ]) = (‖q‖⁻¹ : ℝ) • q := by
  rw [unitVector, dite_eq_right h]

theorem unitVector_mul {p q : ℍ[ℝ]} (hp : p ≠ 0) (hq : q ≠ 0) :
    unitVector (p * q) = unitVector p * unitVector q := by
  refine Subtype.ext ?_
  change _ = (unitVector p : ℍ[ℝ]) * (unitVector q : ℍ[ℝ])
  rw [coe_unitVector (mul_ne_zero hp hq), coe_unitVector hp, coe_unitVector hq, norm_mul,
    smul_mul_smul_comm, mul_inv]

theorem unitVector_coe (q : unitary ℍ[ℝ]) : unitVector (q : ℍ[ℝ]) = q := by
  have h : ‖(q : ℍ[ℝ])‖ = 1 := by
    have h₁ := (Quaternion.mem_unitary_iff_normSq_eq_one _).1 q.2
    rw [Quaternion.normSq_eq_norm_mul_self, ← pow_two] at h₁
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h₁
  have h0 : (q : ℍ[ℝ]) ≠ 0 := norm_ne_zero_iff.1 (by rw [h]; exact one_ne_zero)
  exact Subtype.ext (by rw [coe_unitVector h0, h, inv_one, one_smul])

theorem unitVector_star {q : ℍ[ℝ]} (hq : q ≠ 0) : unitVector (star q) = (unitVector q)⁻¹ := by
  refine Subtype.ext ?_
  change _ = star (unitVector q : ℍ[ℝ])
  rw [coe_unitVector (star_ne_zero.2 hq), coe_unitVector hq, norm_star, Quaternion.star_smul]

theorem continuousAt_unitVector {q : ℍ[ℝ]} (hq : q ≠ 0) : ContinuousAt unitVector q := by
  refine IsInducing.subtypeVal.continuousAt_iff.2 ?_
  refine ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hq)).smul continuousAt_id).congr ?_
  exact (isOpen_ne.eventually_mem hq).mono fun p hp => (coe_unitVector hp).symm

/-! ### The sphere of dimension five -/

/-- **The unit sphere** `S⁵` of `ℍ × ℂ`. -/
def FiveSphere : Type := {y : ℍ[ℝ] × ℂ // normSq y.1 + Complex.normSq y.2 = 1}

namespace FiveSphere

instance : TopologicalSpace FiveSphere := instTopologicalSpaceSubtype

instance : T2Space FiveSphere := inferInstanceAs (T2Space {_y : ℍ[ℝ] × ℂ // _})

/-- The coordinate in `ℍ`. -/
def quat (y : FiveSphere) : ℍ[ℝ] := y.1.1

/-- The coordinate in `ℂ`. -/
def comp (y : FiveSphere) : ℂ := y.1.2

theorem normSq_add (y : FiveSphere) : normSq y.quat + Complex.normSq y.comp = 1 := y.2

theorem continuous_quat : Continuous quat := continuous_fst.comp continuous_subtype_val

theorem continuous_comp : Continuous comp := continuous_snd.comp continuous_subtype_val

/-- The space is homeomorphic to the unit sphere of `ℝ⁶`. -/
theorem isRoundSphere : IsRoundSphere 5 FiveSphere := by
  let E := WithLp 2 (ℍ[ℝ] × ℂ)
  have hE : Module.finrank ℝ E = 5 + 1 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℍ[ℝ] × ℂ)).finrank_eq, Module.finrank_prod,
      Quaternion.finrank_eq_four, Complex.finrank_real_complex]
  refine (IsRoundSphere.sphere hE).of_homeomorph
    ((WithLp.homeomorphProd 2 ℍ[ℝ] ℂ).symm.subtype fun y => ?_)
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    WithLp.prod_norm_sq_eq_of_L2, Quaternion.normSq_eq_norm_mul_self, Complex.normSq_eq_norm_sq,
    ← pow_two]
  rfl

instance : MulAction Circle FiveSphere where
  smul z y := ⟨(y.quat, z * y.comp), by
    rw [Complex.normSq_mul, Circle.normSq_coe, one_mul]
    exact y.2⟩
  one_smul y := Subtype.ext (Prod.ext rfl (one_mul y.comp))
  mul_smul z z' y := Subtype.ext (Prod.ext rfl (by
    change ((z * z' : Circle) : ℂ) * y.comp = z * (z' * y.comp)
    rw [Circle.coe_mul, mul_assoc]))

theorem quat_smul (z : Circle) (y : FiveSphere) : (z • y).quat = y.quat := rfl

theorem comp_smul (z : Circle) (y : FiveSphere) : (z • y).comp = z * y.comp := rfl

theorem comp_smul_ne_zero (z : Circle) {y : FiveSphere} (h : y.comp ≠ 0) : (z • y).comp ≠ 0 :=
  mul_ne_zero z.coe_ne_zero h

theorem normSq_comp_smul (z : Circle) (y : FiveSphere) :
    Complex.normSq (z • y).comp = Complex.normSq y.comp := by
  rw [comp_smul, Complex.normSq_mul, Circle.normSq_coe, one_mul]

instance : ContinuousSMul Circle FiveSphere :=
  ⟨((continuous_quat.comp continuous_snd).prodMk
    ((continuous_subtype_val (p := (· ∈ Submonoid.unitSphere ℂ)).comp continuous_fst).mul
      (continuous_comp.comp continuous_snd))).subtype_mk _⟩

/-! ### The cocycle -/

/-- **The vector** `K(x, c) = x c x̄ + max(0, |c|² - 1/4) x j x̄ + max(0, |c|² - 1/2)`. -/
def vector (y : FiveSphere) : ℍ[ℝ] :=
  y.quat * ((y.comp : ℍ[ℝ]) + max 0 (Complex.normSq y.comp - 1 / 4) • (⟨0, 0, 1, 0⟩ : ℍ[ℝ])) *
    star y.quat + ((max 0 (Complex.normSq y.comp - 1 / 2) : ℝ) : ℍ[ℝ])

theorem continuous_vector : Continuous vector := by
  have h := Complex.continuous_normSq.comp continuous_comp
  refine ((continuous_quat.mul ((continuous_coeComplex.comp continuous_comp).add
    ((continuous_const.max (h.sub continuous_const)).smul continuous_const))).mul
      continuous_quat.star).add ?_
  exact Quaternion.continuous_coe.comp (continuous_const.max (h.sub continuous_const))

/-- `K(x, c) = x c x̄` for `|c|² ≤ 1/4`. -/
theorem vector_eq {y : FiveSphere} (h : Complex.normSq y.comp ≤ 1 / 4) :
    y.vector = y.quat * (y.comp : ℍ[ℝ]) * star y.quat := by
  rw [vector, max_eq_left (by linarith), max_eq_left (by linarith), zero_smul, add_zero,
    Quaternion.coe_zero, add_zero]

/-- `K(x, c) ≠ 0` for `c ≠ 0`. -/
theorem vector_ne_zero {y : FiveSphere} (h : y.comp ≠ 0) : y.vector ≠ 0 := by
  intro h0
  by_cases hx : y.quat = 0
  · have h₁ := y.normSq_add
    rw [hx, map_zero, zero_add] at h₁
    have h₂ := congrArg QuaternionAlgebra.re h0
    rw [vector, hx, zero_mul, zero_mul, zero_add, h₁, Quaternion.re_coe] at h₂
    norm_num at h₂
  · rcases le_or_gt (Complex.normSq y.comp) (1 / 4) with h₁ | h₁
    · rw [vector_eq h₁] at h0
      exact mul_ne_zero (mul_ne_zero hx fun e => h (by
        have := congrArg normSq e
        rwa [normSq_coeComplex, map_zero, Complex.normSq_eq_zero] at this)) (star_ne_zero.2 hx) h0
    · have h₂ : star y.quat * y.vector * y.quat = 0 := by rw [h0, mul_zero, zero_mul]
      have h₃ : ∀ (x v : ℍ[ℝ]) (r : ℝ), star x * (x * v * star x + (r : ℍ[ℝ])) * x =
          ((normSq x ^ 2 : ℝ) • v + ((r * normSq x : ℝ) : ℍ[ℝ])) := fun x v r => by
        have e : star x * (x * v * star x + (r : ℍ[ℝ])) * x =
            (star x * x) * v * (star x * x) + r * (star x * x) := by
          rw [mul_add, add_mul, (Quaternion.coe_commutes r (star x)).symm]
          noncomm_ring
        rw [e, Quaternion.star_mul_self, Quaternion.mul_coe_eq_smul, Quaternion.coe_mul_eq_smul,
          smul_smul, ← pow_two, Quaternion.coe_mul]
      rw [vector, h₃] at h₂
      have h₄ := congrArg QuaternionAlgebra.imJ h₂
      have h₅ : 0 < Complex.normSq y.comp - 1 / 4 := by linarith
      have h₆ : normSq y.quat ≠ 0 := Quaternion.normSq_ne_zero.2 hx
      rw [max_eq_right h₅.le] at h₄
      simp only [Quaternion.imJ_add, Quaternion.imJ_smul, Quaternion.imJ_coe, imJ_coeComplex,
        Quaternion.imJ_zero, smul_eq_mul, zero_add, add_zero, mul_one] at h₄
      exact mul_ne_zero (pow_ne_zero 2 h₆) h₅.ne' h₄

/-- The unit quaternion of a unit complex number times a complex number. -/
theorem unitVector_circle_mul (z : Circle) {c : ℂ} (hc : c ≠ 0) :
    unitVector (((z : ℂ) * c : ℂ) : ℍ[ℝ]) = circleQuaternion z * unitVector (c : ℍ[ℝ]) := by
  have h : ∀ {c : ℂ}, c ≠ 0 → (c : ℍ[ℝ]) ≠ 0 := fun hc e => hc (by
    have := congrArg normSq e
    rwa [normSq_coeComplex, map_zero, Complex.normSq_eq_zero] at this)
  rw [Quaternion.coeComplex_mul, unitVector_mul (h z.coe_ne_zero) (h hc), ← coe_circleQuaternion,
    unitVector_coe]

open Classical in
/-- **The cocycle** `g(z, (x, c)) = k(x, z c) k(x, c)⁻¹` for `c ≠ 0`, with the value `x z x⁻¹` for
`c = 0`. -/
def cocycle (z : Circle) (y : FiveSphere) : unitary ℍ[ℝ] :=
  if y.comp = 0 then unitVector y.quat * circleQuaternion z * (unitVector y.quat)⁻¹
  else unitVector (z • y).vector * (unitVector y.vector)⁻¹

theorem cocycle_of_eq_zero (z : Circle) {y : FiveSphere} (h : y.comp = 0) :
    cocycle z y = unitVector y.quat * circleQuaternion z * (unitVector y.quat)⁻¹ := ite_eq_left h

theorem cocycle_of_ne_zero (z : Circle) {y : FiveSphere} (h : y.comp ≠ 0) :
    cocycle z y = unitVector (z • y).vector * (unitVector y.vector)⁻¹ := ite_eq_right h

/-- `g(z, (x, c)) = x z x⁻¹` for `|c|² ≤ 1/4`, where `x` is replaced by its unit vector. -/
theorem cocycle_of_le (z : Circle) {y : FiveSphere} (h : Complex.normSq y.comp ≤ 1 / 4) :
    cocycle z y = unitVector y.quat * circleQuaternion z * (unitVector y.quat)⁻¹ := by
  by_cases h0 : y.comp = 0
  · exact cocycle_of_eq_zero z h0
  have hx : y.quat ≠ 0 := fun e => by
    have h₁ := y.normSq_add
    rw [e, map_zero, zero_add] at h₁
    linarith
  have hc : ∀ {c : ℂ}, c ≠ 0 → (c : ℍ[ℝ]) ≠ 0 := fun hc e => hc (by
    have := congrArg normSq e
    rwa [normSq_coeComplex, map_zero, Complex.normSq_eq_zero] at this)
  rw [cocycle_of_ne_zero z h0, vector_eq h, vector_eq (by rwa [normSq_comp_smul]), quat_smul,
    unitVector_mul (mul_ne_zero hx (hc (comp_smul_ne_zero z h0))) (star_ne_zero.2 hx),
    unitVector_mul hx (hc (comp_smul_ne_zero z h0)),
    unitVector_mul (mul_ne_zero hx (hc h0)) (star_ne_zero.2 hx), unitVector_mul hx (hc h0),
    unitVector_star hx, comp_smul, unitVector_circle_mul z h0]
  group

theorem cocycle_one (y : FiveSphere) : cocycle 1 y = 1 := by
  by_cases h : y.comp = 0
  · rw [cocycle_of_eq_zero 1 h, map_one, mul_one, mul_inv_cancel]
  · rw [cocycle_of_ne_zero 1 h, one_smul, mul_inv_cancel]

theorem cocycle_mul (z z' : Circle) (y : FiveSphere) :
    cocycle (z * z') y = cocycle z (z' • y) * cocycle z' y := by
  by_cases h : y.comp = 0
  · have h' : (z' • y).comp = 0 := by rw [comp_smul, h, mul_zero]
    rw [cocycle_of_eq_zero _ h, cocycle_of_eq_zero _ h', cocycle_of_eq_zero _ h, map_mul, quat_smul]
    group
  · rw [cocycle_of_ne_zero _ h, cocycle_of_ne_zero _ (comp_smul_ne_zero z' h),
      cocycle_of_ne_zero _ h, mul_smul, mul_assoc, inv_mul_cancel_left]

/-- **The cocycle is continuous.** -/
theorem continuous_cocycle : Continuous fun a : Circle × FiveSphere => cocycle a.1 a.2 := by
  have hq : Continuous fun a : Circle × FiveSphere => a.2.quat :=
    continuous_quat.comp continuous_snd
  have hc : Continuous fun a : Circle × FiveSphere => a.2.comp :=
    continuous_comp.comp continuous_snd
  refine continuous_iff_continuousAt.2 fun ⟨z, y⟩ => ?_
  by_cases h : y.comp = 0
  · have hx : y.quat ≠ 0 := fun e => by
      have h₁ := y.normSq_add
      rw [e, h, map_zero, map_zero, zero_add] at h₁
      exact zero_ne_one h₁
    have hu : ContinuousAt (fun a : Circle × FiveSphere => unitVector a.2.quat) (z, y) :=
      ContinuousAt.comp (f := fun a : Circle × FiveSphere => a.2.quat)
        (continuousAt_unitVector hx) hq.continuousAt
    refine ((hu.mul (continuous_circleQuaternion.comp continuous_fst).continuousAt).mul
      hu.inv).congr ?_
    have ho : ∀ᶠ a in 𝓝 (z, y), Complex.normSq a.2.comp < 1 / 4 :=
      (Complex.continuous_normSq.comp hc).continuousAt.eventually_lt continuousAt_const (by
        change Complex.normSq y.comp < 1 / 4
        rw [h, map_zero]
        norm_num)
    exact ho.mono fun a ha => (cocycle_of_le a.1 ha.le).symm
  · have h₁ : ContinuousAt (fun a : Circle × FiveSphere => unitVector (a.1 • a.2).vector) (z, y) :=
      ContinuousAt.comp (f := fun a : Circle × FiveSphere => (a.1 • a.2).vector)
        (continuousAt_unitVector (vector_ne_zero (comp_smul_ne_zero z h)))
        (continuous_vector.comp continuous_smul).continuousAt
    have h₂ : ContinuousAt (fun a : Circle × FiveSphere => unitVector a.2.vector) (z, y) :=
      ContinuousAt.comp (f := fun a : Circle × FiveSphere => a.2.vector)
        (continuousAt_unitVector (vector_ne_zero h))
        (continuous_vector.comp continuous_snd).continuousAt
    refine (h₁.mul h₂.inv).congr ?_
    exact (hc.continuousAt.eventually_ne h).mono fun a ha => (cocycle_of_ne_zero a.1 ha).symm

end FiveSphere

/-! ### The action -/

/-- **The space** `S⁵ × S³` **with the action** `z ((x, c), q) = ((x, z c), g(z, (x, c)) q z⁻¹)` of
the circle. -/
def ExtendedProduct : Type := FiveSphere × unitary ℍ[ℝ]

namespace ExtendedProduct

instance : TopologicalSpace ExtendedProduct :=
  inferInstanceAs (TopologicalSpace (FiveSphere × unitary ℍ[ℝ]))

instance : T2Space ExtendedProduct := inferInstanceAs (T2Space (FiveSphere × unitary ℍ[ℝ]))

instance : CompactSpace ExtendedProduct :=
  have : CompactSpace FiveSphere := FiveSphere.isRoundSphere.some.symm.compactSpace
  inferInstanceAs (CompactSpace (FiveSphere × unitary ℍ[ℝ]))

/-- The point `(y, q)`. -/
def mk (y : FiveSphere) (q : unitary ℍ[ℝ]) : ExtendedProduct := (y, q)

instance : MulAction Circle ExtendedProduct where
  smul z a := mk (z • a.1) (a.1.cocycle z * a.2 * (circleQuaternion z)⁻¹)
  one_smul a := by
    change mk ((1 : Circle) • a.1) (a.1.cocycle 1 * a.2 * (circleQuaternion 1)⁻¹) = mk a.1 a.2
    rw [one_smul, FiveSphere.cocycle_one, map_one, one_mul, inv_one, mul_one]
  mul_smul z z' a := by
    change mk ((z * z') • a.1) (a.1.cocycle (z * z') * a.2 * (circleQuaternion (z * z'))⁻¹) =
      mk (z • z' • a.1) ((z' • a.1).cocycle z *
        (a.1.cocycle z' * a.2 * (circleQuaternion z')⁻¹) * (circleQuaternion z)⁻¹)
    rw [mul_smul, FiveSphere.cocycle_mul, map_mul, mul_inv_rev]
    simp only [mul_assoc]

theorem smul_mk (z : Circle) (y : FiveSphere) (q : unitary ℍ[ℝ]) :
    z • mk y q = mk (z • y) (y.cocycle z * q * (circleQuaternion z)⁻¹) := rfl

instance : ContinuousSMul Circle ExtendedProduct := ⟨by
  have h₁ : Continuous fun a : Circle × (FiveSphere × unitary ℍ[ℝ]) => a.1 • a.2.1 :=
    continuous_fst.smul (continuous_fst.comp continuous_snd)
  have h₂ : Continuous fun a : Circle × (FiveSphere × unitary ℍ[ℝ]) =>
      a.2.1.cocycle a.1 * a.2.2 * (circleQuaternion a.1)⁻¹ :=
    ((FiveSphere.continuous_cocycle.comp (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd))).mul (continuous_snd.comp continuous_snd)).mul
        (continuous_circleQuaternion.comp continuous_fst).inv
  exact h₁.prodMk h₂⟩

/-- **The embedding** `S³ × S³ → S⁵ × S³`, `(p, q) ↦ ((p, 0), q)`. -/
def incl : C(TwistedProduct, ExtendedProduct) :=
  have h : ∀ y : TwistedProduct, normSq (y.fst : ℍ[ℝ]) + Complex.normSq 0 = 1 := fun y => by
    rw [Complex.normSq_zero, add_zero]
    exact (Quaternion.mem_unitary_iff_normSq_eq_one _).1 y.fst.2
  ⟨fun y => mk ⟨((y.fst : ℍ[ℝ]), 0), h y⟩ y.snd,
    (((continuous_subtype_val.comp TwistedProduct.continuous_fst).prodMk
      continuous_const).subtype_mk h).prodMk TwistedProduct.continuous_snd⟩

/-- **The action on** `S⁵ × S³` **extends the action** `z (p, q) = (p, p z p⁻¹ q z⁻¹)` **on**
`S³ × S³` **and is free outside** `S³ × S³` (Bredon, *Introduction to Compact Transformation
Groups*, Exercise VII.17, p. 430). -/
def extension : TwistedProduct.Extension ExtendedProduct FiveSphere where
  toProd := Homeomorph.refl (FiveSphere × unitary ℍ[ℝ])
  isRoundSphere := FiveSphere.isRoundSphere
  incl := incl
  injective_incl y y' h := by
    have h₁ : y.fst = y'.fst := Subtype.ext (congrArg (fun a : ExtendedProduct => a.1.quat) h)
    have h₂ : y.snd = y'.snd := congrArg (fun a : ExtendedProduct => a.2) h
    exact Prod.ext h₁ h₂
  incl_smul z y := by
    suffices h : (incl (z • y)).2 = (z • incl y).2 from
      Prod.ext (Subtype.ext (Prod.ext rfl (mul_zero (z : ℂ)).symm)) h
    refine congrArg (· * y.snd * (circleQuaternion z)⁻¹) ?_
    refine Eq.symm ((FiveSphere.cocycle_of_eq_zero z rfl).trans ?_)
    exact congrArg₂ (fun a b => a * circleQuaternion z * b⁻¹) (unitVector_coe y.fst)
      (unitVector_coe y.fst)
  snd_incl _ := rfl
  free z a ha h := by
    have hc : a.1.comp ≠ 0 := fun h0 => ha (by
      have h₁ := a.1.normSq_add
      rw [h0, map_zero, add_zero] at h₁
      exact ⟨TwistedProduct.mk ⟨a.1.quat, (Quaternion.mem_unitary_iff_normSq_eq_one _).2 h₁⟩ a.2,
        Prod.ext (Subtype.ext (Prod.ext rfl h0.symm)) rfl⟩)
    have h₁ : (z : ℂ) * a.1.comp = a.1.comp := congrArg (fun a : ExtendedProduct => a.1.comp) h
    exact Circle.ext (mul_right_cancel₀ hc (h₁.trans (one_mul _).symm))

end ExtendedProduct

end TopComb.BorelCech
