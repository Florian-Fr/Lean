module

public import TopComb.BorelCech.CircleExamples.WeightSpheres

/-!
# The circle on `S³ × S³` by `z (p, q) = (p, p z p⁻¹ q z⁻¹)`

Let `S³` be the group of the unit quaternions and `S¹ ⊆ S³` the circle of the unit complex numbers.
The formula `z (p, q) = (p, p z p⁻¹ q z⁻¹)` defines an action of the circle on `S³ × S³` (Bredon,
*Introduction to Compact Transformation Groups*, Exercise VII.17, p. 430), here the space
`BorelCech.TwistedProduct`.

* `BorelCech.TwistedProduct.homeomorph`: the map `(p, q) ↦ (p, p⁻¹ q)` is an equivalence with the
  product of the trivial action and the action `q ↦ z q z⁻¹ `, which is the action
  `a + b j ↦ a + z² b j` of `BorelCech.WeightSphere 2`.
* `BorelCech.TwistedProduct.range_fixedMap`, `BorelCech.TwistedProduct.fixedHomeomorph`: the fixed
  point set `F = {(p, q) : p⁻¹ q ∈ S¹}` is homeomorphic to `S¹ × S³`.
* `BorelCech.TwistedProduct.forall_smul_eq_iff`: the kernel of the action is `{1, −1}`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TopComb.Cech Quaternion

namespace TopComb.BorelCech

/-- The action `z q = z q z⁻¹` on the unit quaternions is the action of weight `2`. -/
theorem WeightSphere.smul_two (z : Circle) (q : unitary ℍ[ℝ]) :
    z • WeightSphere.mk 2 q =
      WeightSphere.mk 2 (circleQuaternion z * q * (circleQuaternion z)⁻¹) :=
  WeightSphere.ext (circle_conj_eq_turn z q).symm

/-- **The space** `S³ × S³` **with the action** `z (p, q) = (p, p z p⁻¹ q z⁻¹)` of the circle
(Bredon, *Introduction to Compact Transformation Groups*, Exercise VII.17, p. 430). -/
def TwistedProduct : Type := unitary ℍ[ℝ] × unitary ℍ[ℝ]

namespace TwistedProduct

instance : TopologicalSpace TwistedProduct :=
  inferInstanceAs (TopologicalSpace (unitary ℍ[ℝ] × unitary ℍ[ℝ]))

instance : T2Space TwistedProduct := inferInstanceAs (T2Space (unitary ℍ[ℝ] × unitary ℍ[ℝ]))

instance : CompactSpace TwistedProduct :=
  inferInstanceAs (CompactSpace (unitary ℍ[ℝ] × unitary ℍ[ℝ]))

/-- The point `(p, q)`. -/
def mk (p q : unitary ℍ[ℝ]) : TwistedProduct := (p, q)

/-- The first coordinate. -/
def fst (x : TwistedProduct) : unitary ℍ[ℝ] := x.1

/-- The second coordinate. -/
def snd (x : TwistedProduct) : unitary ℍ[ℝ] := x.2

theorem mk_fst_snd (x : TwistedProduct) : mk x.fst x.snd = x := rfl

theorem continuous_fst : Continuous fst := _root_.continuous_fst

theorem continuous_snd : Continuous snd := _root_.continuous_snd

theorem continuous_mk {X : Type*} [TopologicalSpace X] {f g : X → unitary ℍ[ℝ]}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => mk (f x) (g x) :=
  hf.prodMk hg

instance : MulAction Circle TwistedProduct where
  smul z x := mk x.fst (x.fst * circleQuaternion z * x.fst⁻¹ * x.snd * (circleQuaternion z)⁻¹)
  one_smul x := by
    change mk x.fst (x.fst * circleQuaternion 1 * x.fst⁻¹ * x.snd * (circleQuaternion 1)⁻¹) = x
    rw [map_one, mul_one, mul_inv_cancel, one_mul, inv_one, mul_one, mk_fst_snd]
  mul_smul z z' x := by
    refine congrArg (mk x.fst) ?_
    change x.fst * circleQuaternion (z * z') * x.fst⁻¹ * x.snd * (circleQuaternion (z * z'))⁻¹ =
      x.fst * circleQuaternion z * x.fst⁻¹ *
        (x.fst * circleQuaternion z' * x.fst⁻¹ * x.snd * (circleQuaternion z')⁻¹) *
          (circleQuaternion z)⁻¹
    rw [map_mul]
    group

/-- **The formula of the action**: `z (p, q) = (p, p z p⁻¹ q z⁻¹)`. -/
theorem smul_mk (z : Circle) (p q : unitary ℍ[ℝ]) :
    z • mk p q = mk p (p * circleQuaternion z * p⁻¹ * q * (circleQuaternion z)⁻¹) := rfl

instance : ContinuousSMul Circle TwistedProduct := ⟨by
  have h₁ : Continuous fun x : Circle × TwistedProduct => circleQuaternion x.1 :=
    continuous_circleQuaternion.comp _root_.continuous_fst
  have h₂ := continuous_fst.comp (_root_.continuous_snd (X := Circle) (Y := TwistedProduct))
  have h₃ := continuous_snd.comp (_root_.continuous_snd (X := Circle) (Y := TwistedProduct))
  exact continuous_mk h₂ ((((h₂.mul h₁).mul h₂.inv).mul h₃).mul h₁.inv)⟩

/-- **The action on `S³ × S³` is equivalent to a product action** (Bredon, *Introduction to Compact
Transformation Groups*, Exercise VII.17, p. 430): the map `(p, q) ↦ (p, p⁻¹ q)` is an equivariant
homeomorphism onto the product of `S³` with the trivial action and `S³` with the action
`q ↦ z q z⁻¹`. -/
def homeomorph : TwistedProduct ≃ₜ TrivialSpace (unitary ℍ[ℝ]) × WeightSphere 2 where
  toFun x := (x.fst, WeightSphere.mk 2 (x.fst⁻¹ * x.snd))
  invFun y := let p : unitary ℍ[ℝ] := y.1; mk p (p * y.2.val)
  left_inv x := congrArg (mk x.fst) (mul_inv_cancel_left x.fst x.snd)
  right_inv y := Prod.ext rfl (inv_mul_cancel_left (G := unitary ℍ[ℝ]) y.1 y.2.val)
  continuous_toFun := continuous_fst.prodMk
    (WeightSphere.continuous_mk.comp (continuous_fst.inv.mul continuous_snd))
  continuous_invFun :=
    have h : Continuous fun y : unitary ℍ[ℝ] × unitary ℍ[ℝ] => mk y.1 (y.1 * y.2) :=
      continuous_mk _root_.continuous_fst (_root_.continuous_fst.mul _root_.continuous_snd)
    h

theorem homeomorph_smul (z : Circle) (x : TwistedProduct) :
    homeomorph (z • x) = z • homeomorph x := by
  refine Prod.ext rfl ?_
  change WeightSphere.mk 2 (x.fst⁻¹ *
    (x.fst * circleQuaternion z * x.fst⁻¹ * x.snd * (circleQuaternion z)⁻¹)) =
      z • WeightSphere.mk 2 (x.fst⁻¹ * x.snd)
  rw [WeightSphere.smul_two]
  have h : ∀ p w q : unitary ℍ[ℝ], p⁻¹ * (p * w * p⁻¹ * q * w⁻¹) = w * (p⁻¹ * q) * w⁻¹ :=
    fun p w q => by group
  exact congrArg (WeightSphere.mk 2) (h _ _ _)

/-! ### The fixed point set -/

/-- `z (p, q) = (p, q)` if and only if `z` commutes with `p⁻¹ q`. -/
theorem smul_eq_iff (z : Circle) (x : TwistedProduct) : z • x = x ↔
    circleQuaternion z * (x.fst⁻¹ * x.snd) = x.fst⁻¹ * x.snd * circleQuaternion z := by
  refine (homeomorph.injective.eq_iff.symm.trans ?_)
  rw [homeomorph_smul]
  refine Iff.trans ⟨fun h => congrArg Prod.snd h, fun h => Prod.ext rfl h⟩ ?_
  change z • WeightSphere.mk 2 (x.fst⁻¹ * x.snd) = WeightSphere.mk 2 (x.fst⁻¹ * x.snd) ↔ _
  rw [WeightSphere.smul_two]
  exact Iff.trans ⟨fun h => congrArg WeightSphere.val h, fun h => congrArg (WeightSphere.mk 2) h⟩
    mul_inv_eq_iff_eq_mul

/-- **The parametrization** `(l, p) ↦ (p, p l)` of the fixed point set. -/
def fixedMap : C(TrivialSpace (Circle × unitary ℍ[ℝ]), TwistedProduct) :=
  ⟨fun y : Circle × unitary ℍ[ℝ] => mk y.2 (y.2 * circleQuaternion y.1),
    (continuous_mk _root_.continuous_snd (_root_.continuous_snd.mul
      (continuous_circleQuaternion.comp _root_.continuous_fst)) :
        Continuous fun y : Circle × unitary ℍ[ℝ] => mk y.2 (y.2 * circleQuaternion y.1))⟩

theorem fixedMap_apply (l : Circle) (p : unitary ℍ[ℝ]) :
    fixedMap (l, p) = mk p (p * circleQuaternion l) := rfl

theorem fixedMap_smul (z : Circle) (y : TrivialSpace (Circle × unitary ℍ[ℝ])) :
    fixedMap (z • y) = z • fixedMap y := by
  refine ((smul_eq_iff z (fixedMap y)).2 ?_).symm
  have h : (fixedMap y).fst⁻¹ * (fixedMap y).snd = circleQuaternion y.1 :=
    inv_mul_cancel_left (G := unitary ℍ[ℝ]) y.2 (circleQuaternion y.1)
  rw [h, ← map_mul, ← map_mul, mul_comm]

theorem injective_fixedMap : Function.Injective fixedMap := by
  rintro ⟨l, p⟩ ⟨l', p'⟩ h
  obtain rfl : p = p' := congrArg fst h
  have h₁ : p * circleQuaternion l = p * circleQuaternion l' := congrArg snd h
  rw [injective_circleQuaternion (mul_left_cancel h₁)]

/-- The circle element `i`. -/
def circleI : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.2 Complex.norm_I⟩

/-- A unit quaternion that commutes with `i` is a unit complex number. -/
theorem mem_range_of_commute_I {q : unitary ℍ[ℝ]}
    (h : circleQuaternion circleI * q = q * circleQuaternion circleI) :
    q ∈ range circleQuaternion := by
  have h₁ : ((Complex.I : ℂ) : ℍ[ℝ]) * (q : ℍ[ℝ]) = (q : ℍ[ℝ]) * ((Complex.I : ℂ) : ℍ[ℝ]) :=
    congrArg Subtype.val h
  have hJ := congrArg QuaternionAlgebra.imJ h₁
  have hK := congrArg QuaternionAlgebra.imK h₁
  simp only [Quaternion.imJ_mul, Quaternion.imK_mul, re_coeComplex, imI_coeComplex, imJ_coeComplex,
    imK_coeComplex, Complex.I_re, Complex.I_im] at hJ hK
  exact mem_range_circleQuaternion.2 ⟨by linarith, by linarith⟩

/-- **The fixed point set** is the set of the points `(p, p l)` with `l ∈ S¹`. -/
theorem range_fixedMap : range fixedMap = fixedPoints Circle TwistedProduct := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨y, rfl⟩ z
    exact (fixedMap_smul z y).symm
  · obtain ⟨l, hl⟩ := mem_range_of_commute_I ((smul_eq_iff circleI x).1 (hx circleI))
    refine ⟨(l, x.fst), ?_⟩
    rw [fixedMap_apply, hl, mul_inv_cancel_left, mk_fst_snd]

/-- **The fixed point set is homeomorphic to** `S¹ × S³`. -/
def fixedHomeomorph : Circle × unitary ℍ[ℝ] ≃ₜ fixedPoints Circle TwistedProduct :=
  (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective fixedMap injective_fixedMap)
    (fixedMap.continuous.subtype_mk _)).trans (Homeomorph.setCongr range_fixedMap)

/-- **The kernel of the action** is `{1, −1}`. -/
theorem forall_smul_eq_iff (z : Circle) :
    (∀ x : TwistedProduct, z • x = x) ↔ z = 1 ∨ z = -1 := by
  let q : unitary ℍ[ℝ] := ⟨⟨0, 0, 1, 0⟩, (Quaternion.mem_unitary_iff_normSq_eq_one _).2 (by
    rw [Quaternion.normSq_def']
    norm_num)⟩
  constructor
  · intro h
    have h₁ := (smul_eq_iff z (mk 1 q)).1 (h _)
    have h₂ : ((z : ℂ) : ℍ[ℝ]) * (q : ℍ[ℝ]) = (q : ℍ[ℝ]) * ((z : ℂ) : ℍ[ℝ]) := by
      have h₃ : (mk 1 q).fst⁻¹ * (mk 1 q).snd = q := by
        change (1 : unitary ℍ[ℝ])⁻¹ * q = q
        rw [inv_one, one_mul]
      rw [h₃] at h₁
      exact congrArg Subtype.val h₁
    have hK := congrArg QuaternionAlgebra.imK h₂
    simp only [Quaternion.imK_mul, re_coeComplex, imI_coeComplex, imJ_coeComplex,
      imK_coeComplex, q] at hK
    have him : (z : ℂ).im = 0 := by linarith
    have hn := Circle.normSq_coe z
    rw [Complex.normSq_apply, him] at hn
    have h₄ : ((z : ℂ).re - 1) * ((z : ℂ).re + 1) = 0 := by linarith
    rcases mul_eq_zero.1 h₄ with h₅ | h₅
    · exact Or.inl (Circle.ext (Complex.ext (by rw [Circle.coe_one, Complex.one_re]; linarith)
        (by rw [Circle.coe_one, Complex.one_im, him])))
    · refine Or.inr (Circle.ext (Complex.ext ?_ ?_))
      · change _ = (-(1 : ℂ)).re
        rw [Complex.neg_re, Complex.one_re]
        linarith
      · change _ = (-(1 : ℂ)).im
        rw [Complex.neg_im, Complex.one_im, him, neg_zero]
  · rintro (rfl | rfl) x
    · exact one_smul _ x
    · refine (smul_eq_iff _ x).2 ?_
      have h : ∀ y : unitary ℍ[ℝ],
          circleQuaternion (-1) * y = y * circleQuaternion (-1) := fun y => by
        have e : (((-1 : Circle) : ℂ) : ℍ[ℝ]) = -1 := by
          ext <;> simp
        refine Subtype.ext ?_
        change (((-1 : Circle) : ℂ) : ℍ[ℝ]) * (y : ℍ[ℝ]) = (y : ℍ[ℝ]) * _
        rw [coe_circleQuaternion, e, neg_one_mul, mul_neg_one]
      exact h _

end TwistedProduct

end TopComb.BorelCech
