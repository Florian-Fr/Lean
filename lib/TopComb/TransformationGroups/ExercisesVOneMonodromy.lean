module

public import TopComb.TransformationGroups.ExercisesVOneTwisted
public import TopComb.TransformationGroups.BrieskornOrthogonal

/-!
# Exercise V.1: the twisted principal bundle `P₁`

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Exercise V.1 (p. 293). For `G = O(n)`, `H = O(n - 2)`, the group `N = N(H)/H ≅ O(2)` acts on the
plane of `e₀, e₁`; `TopComb.planeSign` is the determinant of this action, `± 1`, and
`TopComb.flipClass` the class of the reflection `e₁ ↦ -e₁`.

The principal `N`-bundle `P₁` over `X₁ = {‖y‖ ≤ 3/4} × S¹` with monodromy a reflection is
`TopComb.TwistedPrincipal`: the pairs `((y, u), k)` with `k` of sign `1`, over `(y, u²)`. An
element `k` of sign `1` acts by `((y, u), k') ↦ ((y, u), k' k⁻¹)`, an element of sign `-1` by
`((y, u), k') ↦ ((y, -u), m k' k⁻¹)`, `m` the reflection; it is the quotient of
`X₁ × N` by `((y, u), k') ∼ ((y, -u), m k')`, through the representatives of sign `1`.
-/

@[expose] public section

noncomputable section

open Set Function MulAction Metric Topology Matrix

open scoped RealInnerProductSpace

namespace TopComb

variable {n : ℕ} (hn : 2 ≤ n)

local notation "Gn" => orthogonalGroup (Fin n) ℝ
local notation "Hn" => orthogonalStabilizer n 2
local notation "Nn" => NormalizerQuotient (orthogonalStabilizer n 2)
local notation "Xr" => solidTorusCollar.regular

/-! ### The determinant on the plane of `e₀, e₁` -/

/-- **The determinant of `m` on the plane of `e₀, e₁`**,
`⟪e₀, m e₀⟫ ⟪e₁, m e₁⟫ - ⟪e₁, m e₀⟫ ⟪e₀, m e₁⟫`. -/
def planeDet (m : Gn) : ℝ :=
  ⟪sigmaE0 hn, m • sigmaE0 hn⟫ * ⟪sigmaE1 hn, m • sigmaE1 hn⟫ -
    ⟪sigmaE1 hn, m • sigmaE0 hn⟫ * ⟪sigmaE0 hn, m • sigmaE1 hn⟫

theorem continuous_planeDet : Continuous (planeDet hn) := by
  have := continuousSMul_orthogonalGroup_euclideanSpace n
  have h0 : Continuous fun m : Gn => m • sigmaE0 hn := continuous_id.smul continuous_const
  have h1 : Continuous fun m : Gn => m • sigmaE1 hn := continuous_id.smul continuous_const
  exact ((continuous_const.inner h0).mul (continuous_const.inner h1)).sub
    ((continuous_const.inner h0).mul (continuous_const.inner h1))

theorem inner_mul_smul_sigmaE0 (m : Gn) (m' : Subgroup.normalizer (Hn : Set Gn))
    (v : EuclideanSpace ℝ (Fin n)) :
    ⟪v, (m * m') • sigmaE0 hn⟫ = ⟪sigmaE0 hn, (m' : Gn) • sigmaE0 hn⟫ * ⟪v, m • sigmaE0 hn⟫ +
      ⟪sigmaE1 hn, (m' : Gn) • sigmaE0 hn⟫ * ⟪v, m • sigmaE1 hn⟫ := by
  have h := normalizer_smul_sigmaE0 hn m'
  rw [mul_smul]
  conv_lhs => rw [h, smul_add, smul_comm m, smul_comm m, inner_add_right, real_inner_smul_right,
    real_inner_smul_right]

theorem inner_mul_smul_sigmaE1 (m : Gn) (m' : Subgroup.normalizer (Hn : Set Gn))
    (v : EuclideanSpace ℝ (Fin n)) :
    ⟪v, (m * m') • sigmaE1 hn⟫ = ⟪sigmaE0 hn, (m' : Gn) • sigmaE1 hn⟫ * ⟪v, m • sigmaE0 hn⟫ +
      ⟪sigmaE1 hn, (m' : Gn) • sigmaE1 hn⟫ * ⟪v, m • sigmaE1 hn⟫ := by
  have h := normalizer_smul_sigmaE1 hn m'
  rw [mul_smul]
  conv_lhs => rw [h, smul_add, smul_comm m, smul_comm m, inner_add_right, real_inner_smul_right,
    real_inner_smul_right]

/-- **The determinant is multiplicative** on `N(H)`. -/
theorem planeDet_mul (m : Gn) (m' : Subgroup.normalizer (Hn : Set Gn)) :
    planeDet hn (m * m') = planeDet hn m * planeDet hn m' := by
  simp only [planeDet]
  rw [inner_mul_smul_sigmaE0, inner_mul_smul_sigmaE0, inner_mul_smul_sigmaE1,
    inner_mul_smul_sigmaE1]
  ring

theorem planeDet_sq (m : Subgroup.normalizer (Hn : Set Gn)) : planeDet hn m ^ 2 = 1 := by
  have h0 := normSq_normalizer_smul_sigmaE0 hn m
  have h1 : ⟪sigmaE0 hn, (m : Gn) • sigmaE1 hn⟫ ^ 2 +
      ⟪sigmaE1 hn, (m : Gn) • sigmaE1 hn⟫ ^ 2 = 1 := by
    rw [← norm_sq_sigmaE hn, ← normalizer_smul_sigmaE1 hn m, norm_orthogonalGroup_smul,
      norm_sigmaE1, one_pow]
  have h01 : ⟪sigmaE0 hn, (m : Gn) • sigmaE0 hn⟫ * ⟪sigmaE0 hn, (m : Gn) • sigmaE1 hn⟫ +
      ⟪sigmaE1 hn, (m : Gn) • sigmaE0 hn⟫ * ⟪sigmaE1 hn, (m : Gn) • sigmaE1 hn⟫ = 0 := by
    have h : ⟪(m : Gn) • sigmaE0 hn, (m : Gn) • sigmaE1 hn⟫ = 0 := by
      rw [inner_orthogonalGroup_smul, inner_sigmaE0_sigmaE1]
    rw [normalizer_smul_sigmaE0 hn m, inner_add_left, real_inner_smul_left,
      real_inner_smul_left] at h
    exact h
  simp only [planeDet]
  linear_combination
    (⟪sigmaE0 hn, (m : Gn) • sigmaE1 hn⟫ ^ 2 + ⟪sigmaE1 hn, (m : Gn) • sigmaE1 hn⟫ ^ 2) * h0 +
      h1 - (⟪sigmaE0 hn, (m : Gn) • sigmaE0 hn⟫ * ⟪sigmaE0 hn, (m : Gn) • sigmaE1 hn⟫ +
        ⟪sigmaE1 hn, (m : Gn) • sigmaE0 hn⟫ * ⟪sigmaE1 hn, (m : Gn) • sigmaE1 hn⟫) * h01

theorem planeDet_of_mem {h : Gn} (hh : h ∈ Hn) : planeDet hn h = 1 := by
  obtain ⟨h0, h1⟩ := (mem_orthogonalStabilizer_two_iff hn).1 hh
  rw [planeDet, h0, h1, inner_sigmaE0_self, inner_sigmaE1_self, inner_sigmaE1_sigmaE0,
    inner_sigmaE0_sigmaE1]
  ring

theorem planeDet_planeFlip : planeDet hn (planeFlip hn) = -1 := by
  rw [planeDet, planeFlip_smul_sigmaE0, planeFlip_smul_sigmaE1, inner_neg_right, inner_neg_right,
    inner_sigmaE0_self, inner_sigmaE1_self, inner_sigmaE1_sigmaE0, inner_sigmaE0_sigmaE1]
  ring

theorem planeDet_circleRotation (w : Circle) : planeDet hn (circleRotation hn w) = 1 := by
  rw [planeDet, circleRotation_smul_sigmaE0, circleRotation_smul_sigmaE1]
  simp only [inner_add_right, real_inner_smul_right, inner_sigmaE0_self, inner_sigmaE1_self,
    inner_sigmaE0_sigmaE1, inner_sigmaE1_sigmaE0]
  have h := Circle.normSq_coe w
  rw [Complex.normSq_apply] at h
  linear_combination h

/-! ### The sign on `N = N(H)/H` -/

/-- **The sign `N → {± 1}`**, the determinant of the action on the plane of `e₀, e₁`. -/
def planeSign : Nn → ℝ :=
  Quotient.lift (fun m : Subgroup.normalizer (Hn : Set Gn) => planeDet hn m) fun m m' h => by
    obtain ⟨k, hk, rfl⟩ : ∃ k, k ∈ (orthogonalStabilizer n 2).subgroupOf (Subgroup.normalizer _) ∧
        m' = m * k :=
      ⟨m⁻¹ * m', QuotientGroup.leftRel_apply.1 h, by group⟩
    change planeDet hn m = planeDet hn ((m : Gn) * (k : Gn))
    rw [planeDet_mul hn m k, planeDet_of_mem hn (Subgroup.mem_subgroupOf.1 hk), mul_one]

theorem planeSign_mk (m : Subgroup.normalizer (Hn : Set Gn)) :
    planeSign hn (m : Nn) = planeDet hn m :=
  rfl

theorem continuous_planeSign : Continuous (planeSign hn) :=
  Continuous.quotient_lift ((continuous_planeDet hn).comp continuous_subtype_val) _

theorem planeSign_mul (k k' : Nn) :
    planeSign hn (k * k') = planeSign hn k * planeSign hn k' := by
  induction k using QuotientGroup.induction_on with
  | H m =>
  induction k' using QuotientGroup.induction_on with
  | H m' => exact planeDet_mul hn m m'

theorem planeSign_one : planeSign hn 1 = 1 :=
  planeDet_of_mem hn (one_mem _)

theorem planeSign_eq_or (k : Nn) : planeSign hn k = 1 ∨ planeSign hn k = -1 := by
  induction k using QuotientGroup.induction_on with
  | H m =>
  have h := planeDet_sq hn m
  change planeDet hn m = 1 ∨ planeDet hn m = -1
  exact mul_self_eq_one_iff.1 (by rw [← sq]; exact h)

theorem planeSign_inv (k : Nn) : planeSign hn k⁻¹ = planeSign hn k := by
  have h := planeSign_mul hn k k⁻¹
  rw [mul_inv_cancel, planeSign_one] at h
  rcases planeSign_eq_or hn k with hk | hk <;> rw [hk] at h ⊢ <;> linarith

theorem planeSign_ne_zero (k : Nn) : planeSign hn k ≠ 0 := by
  rcases planeSign_eq_or hn k with hk | hk <;> rw [hk] <;> norm_num

/-- The reflection `e₁ ↦ -e₁` as an element of `N(H)`. -/
def flipElt : Subgroup.normalizer (Hn : Set Gn) :=
  ⟨planeFlip hn, planeFlip_mem_normalizer_two hn⟩

/-- **The class `m ∈ N` of the reflection** `e₁ ↦ -e₁`. -/
def flipClass : Nn :=
  (flipElt hn : Nn)

theorem planeSign_flipClass : planeSign hn (flipClass hn) = -1 :=
  planeDet_planeFlip hn

theorem flipClass_mul_self : flipClass hn * flipClass hn = 1 := by
  rw [flipClass, ← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf,
    mem_orthogonalStabilizer_two_iff hn]
  rw [Subgroup.coe_mul, mul_smul, mul_smul]
  change planeFlip hn • planeFlip hn • sigmaE0 hn = sigmaE0 hn ∧
    planeFlip hn • planeFlip hn • sigmaE1 hn = sigmaE1 hn
  rw [planeFlip_smul_sigmaE0, planeFlip_smul_sigmaE0, planeFlip_smul_sigmaE1, smul_neg,
    planeFlip_smul_sigmaE1, neg_neg]
  exact ⟨rfl, rfl⟩

theorem flipClass_inv : (flipClass hn)⁻¹ = flipClass hn :=
  inv_eq_of_mul_eq_one_right (flipClass_mul_self hn)

theorem planeSign_rotationClass (w : Circle) : planeSign hn (rotationClass hn w) = 1 :=
  planeDet_circleRotation hn w

/-- **The elements of sign `1` are the rotations.** -/
theorem exists_rotationClass_eq_of_sign {k : Nn} (hk : planeSign hn k = 1) :
    ∃ w, rotationClass hn w = k := by
  induction k using QuotientGroup.induction_on with
  | H m =>
  obtain ⟨w, d, h⟩ := exists_rotation_flip_mem hn m
  have hd : d = false := by
    by_contra hd
    rw [Bool.not_eq_false] at hd
    subst hd
    have hm : (m : Gn) = circleRotation hn w * planeFlip hn *
        ((circleRotation hn w * flipPow hn true)⁻¹ * ↑m) := by
      rw [show flipPow hn true = planeFlip hn from rfl]
      group
    have h1 : planeDet hn (m : Gn) = -1 := by
      rw [hm, planeDet_mul hn _ ⟨_, Subgroup.le_normalizer h⟩, planeDet_of_mem hn h, mul_one]
      exact (planeDet_mul hn (circleRotation hn w) (flipElt hn)).trans (by
        rw [planeDet_circleRotation, one_mul]; exact planeDet_planeFlip hn)
    rw [planeSign_mk, h1] at hk
    norm_num at hk
  subst hd
  refine ⟨w, QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ?_)⟩
  simpa [rotationClass, flipPow] using h

/-! ### Square roots on the circle -/

/-- A square root on the circle, `w ↦ exp(i arg(w)/2)`, continuous off `-1`. -/
def circleSqrt (w : Circle) : Circle :=
  Circle.exp (Complex.arg w / 2)

theorem circleSqrt_sq (w : Circle) : circleSqrt w ^ 2 = w := by
  rw [circleSqrt, sq, ← Circle.exp_add, add_halves, Circle.exp_arg]

theorem continuousAt_circleSqrt {w : Circle} (hw : w ≠ -1) : ContinuousAt circleSqrt w := by
  have hs : (w : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_contra h
    push Not at h
    have h1 := Circle.normSq_coe w
    rw [Complex.normSq_apply, h.2, mul_zero, add_zero] at h1
    have h2 : (w : ℂ).re = -1 := by nlinarith
    exact hw (Circle.ext (Complex.ext (by rw [h2, Circle.coe_neg, Circle.coe_one]; simp)
      (by rw [h.2, Circle.coe_neg, Circle.coe_one]; simp)))
  exact Circle.exp.continuous.continuousAt.comp
    (((Complex.continuousAt_arg hs).comp continuous_subtype_val.continuousAt).div_const 2)

theorem circle_ne_neg (u : Circle) : u ≠ -u := by
  intro h
  have h2 := congrArg (fun v : Circle => (v : ℂ)) h
  simp only [Circle.coe_neg] at h2
  have : (u : ℂ) = 0 := by linear_combination h2 / 2
  exact Circle.coe_ne_zero u this

/-! ### The base `X₁` -/

theorem mem_regular_of_fst {x : SolidTorus} (hx : x ∈ Xr) (u : Circle) :
    ((x.1, u) : SolidTorus) ∈ Xr := by
  rw [mem_solidTorusCollar_regular_iff] at hx ⊢
  exact hx

/-- `(y, u) ↦ (y, -u)` on `X₁`. -/
def regularNeg (x : Xr) : Xr :=
  ⟨((x : SolidTorus).1, -(x : SolidTorus).2), mem_regular_of_fst x.2 _⟩

/-- `(y, u) ↦ (y, u²)` on `X₁`. -/
def regularSq (x : Xr) : Xr :=
  ⟨((x : SolidTorus).1, (x : SolidTorus).2 ^ 2), mem_regular_of_fst x.2 _⟩

theorem continuous_regularNeg : Continuous regularNeg :=
  ((continuous_fst.comp continuous_subtype_val).prodMk
    (continuous_snd.comp continuous_subtype_val).neg).subtype_mk _

theorem continuous_regularSq : Continuous regularSq :=
  ((continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_pow 2).comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _

theorem regularNeg_regularNeg (x : Xr) : regularNeg (regularNeg x) = x :=
  Subtype.ext (Prod.ext rfl (neg_neg _))

theorem regularSq_regularNeg (x : Xr) : regularSq (regularNeg x) = regularSq x :=
  Subtype.ext (Prod.ext rfl (by
    change (-(x : SolidTorus).2) ^ 2 = (x : SolidTorus).2 ^ 2
    apply Circle.ext
    rw [Circle.coe_pow, Circle.coe_pow, Circle.coe_neg, neg_sq]))

theorem regularNeg_ne (x : Xr) : regularNeg x ≠ x := fun h =>
  circle_ne_neg (x : SolidTorus).2 (congrArg (fun x : Xr => (x : SolidTorus).2) h).symm

theorem eq_or_eq_regularNeg {x x' : Xr} (h : regularSq x' = regularSq x) :
    x' = x ∨ x' = regularNeg x := by
  have h1 : (x' : SolidTorus).1 = (x : SolidTorus).1 := by
    have := congrArg (fun x : Xr => (x : SolidTorus).1) h
    exact this
  have h2 : (x' : SolidTorus).2 ^ 2 = (x : SolidTorus).2 ^ 2 := by
    have := congrArg (fun x : Xr => (x : SolidTorus).2) h
    exact this
  rcases eq_or_eq_neg_of_sq_eq h2 with h3 | h3
  · exact Or.inl (Subtype.ext (Prod.ext h1 h3))
  · exact Or.inr (Subtype.ext (Prod.ext h1 h3))

/-! ### The twisted principal bundle `P₁` -/

/-- **The twisted principal `N`-bundle `P₁` over `X₁`**: pairs `((y, u), k)` with `k` of sign
`1`, over `(y, u²)`. -/
def TwistedPrincipal : Type :=
  {p : Xr × Nn // planeSign hn p.2 = 1}

instance : TopologicalSpace (TwistedPrincipal hn) :=
  inferInstanceAs (TopologicalSpace {p : Xr × Nn // planeSign hn p.2 = 1})

instance : T2Space (TwistedPrincipal hn) := by
  have := t2Space_normalizerQuotient (isClosed_orthogonalStabilizer_two hn)
  exact inferInstanceAs (T2Space {p : Xr × Nn // planeSign hn p.2 = 1})

open Classical in
/-- The action on representatives: `k` of sign `1` by `((y, u), k') ↦ ((y, u), k' k⁻¹)`, of sign
`-1` by `((y, u), k') ↦ ((y, -u), m k' k⁻¹)`. -/
def twistedSMulFun (k : Nn) (p : Xr × Nn) : Xr × Nn :=
  if planeSign hn k = 1 then (p.1, p.2 * k⁻¹) else (regularNeg p.1, flipClass hn * p.2 * k⁻¹)

theorem twistedSMulFun_of_pos {k : Nn} (hk : planeSign hn k = 1) (p : Xr × Nn) :
    twistedSMulFun hn k p = (p.1, p.2 * k⁻¹) :=
  ite_eq_left hk

theorem twistedSMulFun_of_neg {k : Nn} (hk : planeSign hn k = -1) (p : Xr × Nn) :
    twistedSMulFun hn k p = (regularNeg p.1, flipClass hn * p.2 * k⁻¹) :=
  ite_eq_right (by rw [hk]; norm_num)

theorem planeSign_twistedSMulFun (k : Nn) {p : Xr × Nn} (hp : planeSign hn p.2 = 1) :
    planeSign hn (twistedSMulFun hn k p).2 = 1 := by
  rcases planeSign_eq_or hn k with hk | hk
  · rw [twistedSMulFun_of_pos hn hk, planeSign_mul, planeSign_inv, hp, hk, one_mul]
  · rw [twistedSMulFun_of_neg hn hk, planeSign_mul, planeSign_mul, planeSign_inv,
      hp, hk, planeSign_flipClass]
    norm_num

instance TwistedPrincipal.instSMul : SMul Nn (TwistedPrincipal hn) :=
  ⟨fun k p => ⟨twistedSMulFun hn k p.1, planeSign_twistedSMulFun hn k p.2⟩⟩

theorem coe_smul_twistedPrincipal (k : Nn) (p : TwistedPrincipal hn) :
    (k • p).1 = twistedSMulFun hn k p.1 :=
  rfl

instance TwistedPrincipal.instMulAction : MulAction Nn (TwistedPrincipal hn) where
  one_smul p := Subtype.ext (by
    rw [coe_smul_twistedPrincipal, twistedSMulFun_of_pos hn (planeSign_one hn), inv_one,
      mul_one])
  mul_smul k k' p := Subtype.ext (by
    rw [coe_smul_twistedPrincipal, coe_smul_twistedPrincipal, coe_smul_twistedPrincipal]
    have hkk := planeSign_mul hn k k'
    rcases planeSign_eq_or hn k with hk | hk <;>
      rcases planeSign_eq_or hn k' with hk' | hk' <;> rw [hk, hk'] at hkk <;> norm_num at hkk
    · rw [twistedSMulFun_of_pos hn hkk, twistedSMulFun_of_pos hn hk',
        twistedSMulFun_of_pos hn hk, _root_.mul_inv_rev, mul_assoc]
    · rw [twistedSMulFun_of_neg hn hkk, twistedSMulFun_of_neg hn hk',
        twistedSMulFun_of_pos hn hk, _root_.mul_inv_rev]
      simp only [mul_assoc]
    · rw [twistedSMulFun_of_neg hn hkk, twistedSMulFun_of_pos hn hk',
        twistedSMulFun_of_neg hn hk, _root_.mul_inv_rev]
      simp only [mul_assoc]
    · rw [twistedSMulFun_of_pos hn hkk, twistedSMulFun_of_neg hn hk',
        twistedSMulFun_of_neg hn hk, _root_.mul_inv_rev, regularNeg_regularNeg]
      simp only [← mul_assoc, flipClass_mul_self, one_mul])

instance TwistedPrincipal.instContinuousSMul : ContinuousSMul Nn (TwistedPrincipal hn) := by
  have := t2Space_normalizerQuotient (isClosed_orthogonalStabilizer_two hn)
  constructor
  refine Continuous.subtype_mk ?_ _
  have h : (fun q : Nn × TwistedPrincipal hn => twistedSMulFun hn q.1 q.2.1) = fun q =>
      if planeSign hn q.1 ≤ 0 then (regularNeg q.2.1.1, flipClass hn * q.2.1.2 * q.1⁻¹)
      else (q.2.1.1, q.2.1.2 * q.1⁻¹) := funext fun q => by
    rcases planeSign_eq_or hn q.1 with hk | hk
    · rw [twistedSMulFun_of_pos hn hk, ite_eq_right (by rw [hk]; norm_num)]
    · rw [twistedSMulFun_of_neg hn hk, ite_eq_left (by rw [hk]; norm_num)]
  rw [h]
  have hp : Continuous fun q : Nn × TwistedPrincipal hn => q.2.1 :=
    continuous_subtype_val.comp continuous_snd
  exact Continuous.if_le
    ((continuous_regularNeg.comp (continuous_fst.comp hp)).prodMk
      ((continuous_const.mul (continuous_snd.comp hp)).mul continuous_fst.inv))
    ((continuous_fst.comp hp).prodMk ((continuous_snd.comp hp).mul continuous_fst.inv))
    ((continuous_planeSign hn).comp continuous_fst) continuous_const
    fun q hq => absurd hq (planeSign_ne_zero hn q.1)

/-- **The projection `P₁ → X₁`**, `((y, u), k) ↦ (y, u²)`. -/
def twistedPrincipalProj (p : TwistedPrincipal hn) : Xr :=
  regularSq p.1.1

theorem continuous_twistedPrincipalProj : Continuous (twistedPrincipalProj hn) :=
  continuous_regularSq.comp (continuous_fst.comp continuous_subtype_val)

theorem twistedPrincipalProj_smul (k : Nn) (p : TwistedPrincipal hn) :
    twistedPrincipalProj hn (k • p) = twistedPrincipalProj hn p := by
  change regularSq (twistedSMulFun hn k p.1).1 = regularSq p.1.1
  rcases planeSign_eq_or hn k with hk | hk
  · rw [twistedSMulFun_of_pos hn hk]
  · rw [twistedSMulFun_of_neg hn hk]
    exact regularSq_regularNeg _

theorem eq_one_of_smul_twisted {k : Nn} {p : TwistedPrincipal hn} (h : k • p = p) : k = 1 := by
  rcases planeSign_eq_or hn k with hk | hk
  · have h2 : (twistedSMulFun hn k p.1).2 = p.1.2 :=
      congrArg (fun p : TwistedPrincipal hn => p.1.2) h
    rw [twistedSMulFun_of_pos hn hk] at h2
    exact inv_eq_one.1 (mul_eq_left.1 h2)
  · have h2 : (twistedSMulFun hn k p.1).1 = p.1.1 :=
      congrArg (fun p : TwistedPrincipal hn => p.1.1) h
    rw [twistedSMulFun_of_neg hn hk] at h2
    exact absurd h2 (regularNeg_ne _)

/-- `Re(u' ū)` for the circle coordinates `u, u'` of `p, p'`. -/
def twistedRe (p p' : TwistedPrincipal hn) : ℝ :=
  (((p'.1.1 : SolidTorus).2 : ℂ) * (starRingEnd ℂ) ((p.1.1 : SolidTorus).2 : ℂ)).re

theorem continuous_twistedRe :
    Continuous fun z : TwistedPrincipal hn × TwistedPrincipal hn => twistedRe hn z.1 z.2 := by
  have h1 : Continuous fun p : TwistedPrincipal hn => p.1.1 :=
    continuous_fst.comp continuous_subtype_val
  have h2 : Continuous fun x : Xr => (((x : SolidTorus).2 : Circle) : ℂ) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  have hu : Continuous fun p : TwistedPrincipal hn => (((p.1.1 : SolidTorus).2 : Circle) : ℂ) :=
    h2.comp h1
  exact Complex.continuous_re.comp ((hu.comp continuous_snd).mul
    (Complex.continuous_conj.comp (hu.comp continuous_fst)))

open Classical in
/-- **The translation element** `p'.k⁻¹ c p.k`, `c = m` if `u' = -u` and `c = 1` if `u' = u`. -/
def twistedTrans (p p' : TwistedPrincipal hn) : Nn :=
  p'.1.2⁻¹ * (if twistedRe hn p p' ≤ 0 then flipClass hn else 1) * p.1.2

theorem twistedRe_self_eq (u : Circle) : ((u : ℂ) * (starRingEnd ℂ) (u : ℂ)).re = 1 := by
  rw [Complex.mul_conj, Complex.ofReal_re, Circle.normSq_coe]

theorem twistedRe_smul (k : Nn) (p : TwistedPrincipal hn) :
    twistedRe hn p (k • p) = planeSign hn k := by
  have hp : (k • p).1 = twistedSMulFun hn k p.1 := rfl
  rcases planeSign_eq_or hn k with hk | hk
  · rw [twistedRe, hp, twistedSMulFun_of_pos hn hk, hk]
    exact twistedRe_self_eq _
  · rw [twistedRe, hp, twistedSMulFun_of_neg hn hk, hk]
    change ((-((p.1.1 : SolidTorus).2) : Circle) * (starRingEnd ℂ) _ : ℂ).re = -1
    rw [Circle.coe_neg, neg_mul, Complex.neg_re, twistedRe_self_eq]

theorem twistedTrans_smul (k : Nn) (p : TwistedPrincipal hn) : twistedTrans hn p (k • p) = k := by
  have hp : (k • p).1 = twistedSMulFun hn k p.1 := rfl
  rcases planeSign_eq_or hn k with hk | hk
  · have hre : twistedRe hn p (k • p) = 1 := by
      rw [twistedRe, hp, twistedSMulFun_of_pos hn hk]
      exact twistedRe_self_eq _
    rw [twistedTrans, hre, ite_eq_right (by norm_num), hp, twistedSMulFun_of_pos hn hk]
    group
  · have hre : twistedRe hn p (k • p) = -1 := by
      rw [twistedRe, hp, twistedSMulFun_of_neg hn hk]
      change ((-((p.1.1 : SolidTorus).2) : Circle) * (starRingEnd ℂ) _ : ℂ).re = -1
      rw [Circle.coe_neg, neg_mul, Complex.neg_re, twistedRe_self_eq]
    rw [twistedTrans, hre, ite_eq_left (by norm_num), hp, twistedSMulFun_of_neg hn hk]
    group

/-- **`P₁` is a principal `N`-bundle over `X₁`**: local sections are
`(y, z) ↦ ((y, √z₀ √(z/z₀)), 1)` off `z = -z₀`. -/
theorem hasEquivariantCharts_twistedPrincipal :
    HasEquivariantCharts Nn (twistedPrincipalProj hn) := by
  have := t2Space_normalizerQuotient (isClosed_orthogonalStabilizer_two hn)
  have hfree : ∀ (k : Nn) (p : TwistedPrincipal hn), k • p = p → k = 1 := fun _ _ h =>
    eq_one_of_smul_twisted hn h
  refine hasEquivariantCharts_of_localSection (continuous_twistedPrincipalProj hn)
    (twistedPrincipalProj_smul hn)
    (fun p p' h => ?_) hfree ?_ fun b => ?_
  · rcases eq_or_eq_regularNeg h.symm with hx | hx
    · refine ⟨p'.1.2⁻¹ * p.1.2, Subtype.ext ?_⟩
      have hs : planeSign hn (p'.1.2⁻¹ * p.1.2) = 1 := by
        rw [planeSign_mul, planeSign_inv, p.2, p'.2, one_mul]
      change twistedSMulFun hn _ p.1 = p'.1
      rw [twistedSMulFun_of_pos hn hs, ← hx, _root_.mul_inv_rev, inv_inv, mul_inv_cancel_left]
    · refine ⟨p'.1.2⁻¹ * flipClass hn * p.1.2, Subtype.ext ?_⟩
      have hs : planeSign hn (p'.1.2⁻¹ * flipClass hn * p.1.2) = -1 := by
        rw [planeSign_mul, planeSign_mul, planeSign_inv, p.2, p'.2,
          planeSign_flipClass]
        norm_num
      change twistedSMulFun hn _ p.1 = p'.1
      rw [twistedSMulFun_of_neg hn hs, ← hx]
      exact Prod.ext rfl (by group)
  · have he : translationFunction (G := Nn) (E := TwistedPrincipal hn) =
        fun z : translationDomain Nn (TwistedPrincipal hn) =>
        twistedTrans hn (z : TwistedPrincipal hn × TwistedPrincipal hn).1
          (z : TwistedPrincipal hn × TwistedPrincipal hn).2 := by
      funext z
      obtain ⟨k, hk⟩ := z.2
      refine translationFunction_eq hfree ?_
      rw [← hk, twistedTrans_smul]
    have hre : ∀ z : translationDomain Nn (TwistedPrincipal hn),
        twistedRe hn (z : TwistedPrincipal hn × TwistedPrincipal hn).1
          (z : TwistedPrincipal hn × TwistedPrincipal hn).2 ≠ 0 := fun z => by
      obtain ⟨k, hk⟩ := z.2
      rw [← hk, twistedRe_smul]
      exact planeSign_ne_zero hn k
    rw [he]
    have hk : Continuous fun p : TwistedPrincipal hn => p.1.2 :=
      continuous_snd.comp continuous_subtype_val
    have hv : Continuous fun z : translationDomain Nn (TwistedPrincipal hn) =>
        (z : TwistedPrincipal hn × TwistedPrincipal hn) := continuous_subtype_val
    exact ((hk.comp (continuous_snd.comp hv)).inv.mul (Continuous.if_le continuous_const
      continuous_const ((continuous_twistedRe hn).comp hv) continuous_const
      fun z hz => absurd hz (hre z))).mul (hk.comp (continuous_fst.comp hv))
  · set u₀ : Circle := (b : SolidTorus).2
    have hU : IsOpen {x : Xr | (x : SolidTorus).2 ≠ -u₀} :=
      isOpen_ne_fun (continuous_snd.comp continuous_subtype_val) continuous_const
    have hne : ∀ x : {x : Xr | (x : SolidTorus).2 ≠ -u₀},
        ((x : Xr) : SolidTorus).2 * u₀⁻¹ ≠ -1 := fun x h => by
      apply x.2
      rw [mul_inv_eq_iff_eq_mul] at h
      rw [h]
      apply Circle.ext
      rw [Circle.coe_mul, Circle.coe_neg, Circle.coe_neg, Circle.coe_one, neg_one_mul]
    have hm : Continuous fun x : {x : Xr | (x : SolidTorus).2 ≠ -u₀} =>
        ((x : Xr) : SolidTorus).2 * u₀⁻¹ :=
      ((continuous_snd.comp continuous_subtype_val).comp continuous_subtype_val).mul
        continuous_const
    have hF : Continuous fun x : {x : Xr | (x : SolidTorus).2 ≠ -u₀} =>
        circleSqrt (((x : Xr) : SolidTorus).2 * u₀⁻¹) :=
      continuous_iff_continuousAt.2 fun x => (continuousAt_circleSqrt (hne x)).comp
        (f := fun x : {x : Xr | (x : SolidTorus).2 ≠ -u₀} => ((x : Xr) : SolidTorus).2 * u₀⁻¹)
        hm.continuousAt
    refine ⟨_, hU, circle_ne_neg u₀, fun x => ⟨(⟨(((x : Xr) : SolidTorus).1,
      circleSqrt u₀ * circleSqrt (((x : Xr) : SolidTorus).2 * u₀⁻¹)),
        mem_regular_of_fst (x : Xr).2 _⟩, 1), planeSign_one hn⟩, ?_, fun x => ?_⟩
    · exact Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk
        ((((continuous_fst.comp continuous_subtype_val).comp continuous_subtype_val)).prodMk
          (continuous_const.mul hF)) _) continuous_const) _
    · refine Subtype.ext (Prod.ext rfl ?_)
      change (circleSqrt u₀ * circleSqrt (((x : Xr) : SolidTorus).2 * u₀⁻¹)) ^ 2 = _
      rw [mul_pow, circleSqrt_sq, circleSqrt_sq, mul_comm (((x : Xr) : SolidTorus).2),
        mul_inv_cancel_left]

end TopComb
