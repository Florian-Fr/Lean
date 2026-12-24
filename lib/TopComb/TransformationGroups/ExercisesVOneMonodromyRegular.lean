module

public import TopComb.TransformationGroups.ExercisesVOneMonodromyHalves

/-!
# Exercise V.1: the two regular bundles

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Exercise V.1 (p. 293). Over `X₁ = {‖y‖ ≤ 3/4} × S¹` there are two `O(n)`-spaces with orbit type
`O(n)/O(n - 2)` everywhere, up to equivalence over `X₁`: the product
`O(n)/O(n - 2) × X₁` (`ρ` trivial) and `O(n)/O(n - 2) ×_N P₁` for the twisted principal bundle
`P₁` (`TopComb.twistedRegularSpaceOver`, "`ρ` twisted").

* `TopComb.regularBundleTrivial_or_twisted`: the regular bundle of every `O(n)`-space over
  `D³ × S¹` with the orbit structure of the exercise is trivial or twisted;
* `TopComb.not_regularBundleTrivial_and_twisted`: not both.

The sections `d ↦ [e, (1, x)]` of the product and `d ↦ [e, ((y, √z), 1)]` of the twisted space
over the halves of `X₁` have seam elements `(1, 1)` and `(1, m)` (`m` the reflection), of sign
products `1` and `-1`.
-/

@[expose] public section

noncomputable section

open Set Function MulAction Metric Topology Matrix TauCeti

namespace TopComb

attribute [local instance] balancedProductSMulLeft

variable {n : ℕ} (hn : 2 ≤ n)

local notation "Gn" => orthogonalGroup (Fin n) ℝ
local notation "Hn" => orthogonalStabilizer n 2
local notation "Nn" => NormalizerQuotient (orthogonalStabilizer n 2)
local notation "Xr" => solidTorusCollar.regular

/-! ### The points `[e, p]` -/

section Coset

variable {P : Type} [MulAction (NormalizerQuotient (orthogonalStabilizer n 2)) P]

variable (n) in
/-- The action of `N` on the `H`-fixed points of `G/H ×_N P`, as an `SMul` instance (a shortcut
for instance search). -/
abbrev fixedBalancedSMul : SMul Nn (fixedSubMulAction Hn (BalancedProduct Nn (Gn ⧸ Hn) P)) :=
  (inferInstance : MulAction Nn
    (fixedSubMulAction Hn (BalancedProduct Nn (Gn ⧸ Hn) P))).toSemigroupAction.toSMul

attribute [local instance high] fixedBalancedSMul

/-- The point `[e, p]` of `G/H ×_N P`, fixed by `H`. -/
def cosetPointFixed (p : P) :
    fixedSubMulAction Hn (BalancedProduct Nn (Gn ⧸ Hn) P) :=
  ⟨BalancedProduct.mk _ ((1 : Gn) : Gn ⧸ Hn) p, mem_fixedSubMulAction.2 fun h hh => by
    rw [smul_balancedProduct_mk, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
    exact congrArg (BalancedProduct.mk _ · p)
      (QuotientGroup.eq.2 (by simpa using (orthogonalStabilizer n 2).inv_mem hh))⟩

theorem coe_cosetPointFixed (p : P) :
    (cosetPointFixed (n := n) p : BalancedProduct Nn (Gn ⧸ Hn) P) =
      BalancedProduct.mk _ ((1 : Gn) : Gn ⧸ Hn) p :=
  rfl

theorem nn_smul_cosetPointFixed (k : Nn) (p : P) :
    k • cosetPointFixed (n := n) p = cosetPointFixed (k • p) := by
  obtain ⟨m, rfl⟩ := QuotientGroup.mk_surjective k
  refine Subtype.ext ?_
  rw [coe_nn_smul_fixed _ _ m rfl, coe_cosetPointFixed, coe_cosetPointFixed,
    smul_balancedProduct_mk, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
  have h : ((m : Gn) : Gn ⧸ Hn) = (((m⁻¹ : Subgroup.normalizer ((Hn : Subgroup Gn) : Set Gn)) :
      Nn) • ((1 : Gn) : Gn ⧸ Hn)) := by
    rw [normalizerQuotient_smul_mk, one_mul, Subgroup.coe_inv, inv_inv]
  rw [h, BalancedProduct.mk_smul_left, QuotientGroup.mk_inv, inv_inv]

end Coset

attribute [local instance high] fixedBalancedSMul

/-! ### The two models over `X₁` -/

/-- **The `O(n)`-space `O(n)/O(n - 2) ×_N P₁` over `X₁`** of the twisted principal bundle `P₁`. -/
def twistedRegularSpaceOver :
    SpaceOver (fun x : Xr => solidTorusOrbitType n x)
      (BalancedProduct Nn (Gn ⧸ Hn) (TwistedPrincipal hn)) :=
  regularSpaceOver solidTorusCollar (hasEquivariantCharts_twistedPrincipal hn)
    (solidTorusOrbitType_regular (n := n))

/-- The product `O(n)/O(n - 2) × X₁` over `X₁`. -/
abbrev trivialRegularSpaceOver :
    SpaceOver (fun x : Xr => solidTorusOrbitType n x)
      (BalancedProduct Nn (Gn ⧸ Hn) (TrivialPrincipal Nn Xr)) :=
  trivialBundleSpaceOver (orthogonalStabilizer n 2) _ (solidTorusOrbitType_regular (n := n))

variable {W : Type} [TopologicalSpace W] [MulAction (orthogonalGroup (Fin n) ℝ) W]
  [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W] [T2Space W]

/-- **The regular bundle `ρ` is twisted**: the part of `W` over `X₁` is equivalent over `X₁` to
`O(n)/O(n - 2) ×_N P₁`. -/
def RegularBundleTwisted (s : SpaceOver (solidTorusOrbitType n) W) : Prop :=
  (s.restrict Xr).Equivalent (twistedRegularSpaceOver hn)

omit [T2Space W] in
/-- **Twistedness of `ρ` is invariant under equivalence over `D³ × S¹`.** -/
theorem RegularBundleTwisted.of_equivalent {W' : Type} [TopologicalSpace W']
    [MulAction (orthogonalGroup (Fin n) ℝ) W'] [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W']
    {s : SpaceOver (solidTorusOrbitType n) W}
    {s' : SpaceOver (solidTorusOrbitType n) W'} (h : s.Equivalent s')
    (hs : RegularBundleTwisted hn s') : RegularBundleTwisted hn s :=
  (h.restrict _).trans hs

/-- The square root `√((1 + r)/2) + iε√((1 - r)/2)` of `r + iε√(1 - r²)`. -/
def sqrtHalf (ε : ℝ) (hε : ε ^ 2 = 1) (r : Icc (-1 : ℝ) 1) : Circle :=
  ⟨((√((1 + r) / 2) : ℝ) : ℂ) + ((ε * √((1 - r) / 2) : ℝ) : ℂ) * Complex.I, by
    have h1 : 0 ≤ (1 + (r : ℝ)) / 2 := by linarith [r.2.1]
    have h2 : 0 ≤ (1 - (r : ℝ)) / 2 := by linarith [r.2.2]
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
      Complex.norm_def, Complex.normSq_add_mul_I, mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h2, hε,
      one_mul, show (1 + (r : ℝ)) / 2 + (1 - r) / 2 = 1 by ring, Real.sqrt_one]⟩

theorem sqrtHalf_sq (ε : ℝ) (hε : ε ^ 2 = 1) (r : Icc (-1 : ℝ) 1) :
    sqrtHalf ε hε r ^ 2 = halfPoint ε hε r := by
  have h1 : 0 ≤ (1 + (r : ℝ)) / 2 := by linarith [r.2.1]
  have h2 : 0 ≤ (1 - (r : ℝ)) / 2 := by linarith [r.2.2]
  have h4 : 2 * (√((1 + r) / 2) * √((1 - r) / 2)) = √(1 - (r : ℝ) * r) := by
    rw [← Real.sqrt_mul h1, show (1 + (r : ℝ)) / 2 * ((1 - r) / 2) = (1 - r * r) / 4 by ring,
      Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  apply Circle.ext
  rw [Circle.coe_pow, coe_halfPoint]
  change (((√((1 + r) / 2) : ℝ) : ℂ) + ((ε * √((1 - r) / 2) : ℝ) : ℂ) * Complex.I) ^ 2 = _
  apply Complex.ext
  · simp only [sq, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.mul_im,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im]
    have e1 := Real.mul_self_sqrt h1
    have e2 := Real.mul_self_sqrt h2
    have e3 : ε * ε = 1 := by rw [← sq, hε]
    simp only [mul_zero, sub_zero, add_zero, mul_one, zero_add]
    linear_combination e1 - (ε * ε) * e2 - ((1 - (r : ℝ)) / 2) * e3
  · simp only [sq, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.mul_im,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im]
    simp only [mul_zero, sub_zero, add_zero, mul_one, zero_add]
    linear_combination ε * h4

theorem continuous_sqrtHalf (ε : ℝ) (hε : ε ^ 2 = 1) : Continuous (sqrtHalf ε hε) := by
  refine Continuous.subtype_mk ?_ _
  have hr : Continuous fun r : Icc (-1 : ℝ) 1 => (r : ℝ) := continuous_subtype_val
  exact (Complex.continuous_ofReal.comp ((continuous_const.add hr).div_const 2).sqrt).add
    ((Complex.continuous_ofReal.comp (continuous_const.mul
      ((continuous_const.sub hr).div_const 2).sqrt)).mul continuous_const)

theorem sqrtHalf_one (ε : ℝ) (hε : ε ^ 2 = 1) : sqrtHalf ε hε ⟨1, by norm_num, le_rfl⟩ = 1 := by
  apply Circle.ext
  change ((√((1 + 1) / 2) : ℝ) : ℂ) + ((ε * √((1 - 1) / 2) : ℝ) : ℂ) * Complex.I = _
  norm_num

theorem sqrtHalf_neg_one (ε : ℝ) (hε : ε ^ 2 = 1) :
    (sqrtHalf ε hε ⟨-1, le_rfl, by norm_num⟩ : ℂ) = ε * Complex.I := by
  change ((√((1 + -1) / 2) : ℝ) : ℂ) + ((ε * √((1 - -1) / 2) : ℝ) : ℂ) * Complex.I = _
  norm_num

/-- **The point `((y, √z), 1)` of `P₁`** over `halfEmb ε d`, `√z = sqrtHalf ε r`. -/
def twistedHalfPoint (ε : ℝ) (hε : ε ^ 2 = 1) (d : HalfParam) : TwistedPrincipal hn :=
  ⟨(⟨(⟨d.1, closedBall_subset_closedBall (by norm_num) d.1.2⟩, sqrtHalf ε hε d.2),
    mem_regular_of_mem_ball _ _⟩, 1), planeSign_one hn⟩

theorem continuous_twistedHalfPoint (ε : ℝ) (hε : ε ^ 2 = 1) :
    Continuous (twistedHalfPoint hn ε hε) :=
  Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk (Continuous.prodMk
    ((continuous_subtype_val.comp continuous_fst).subtype_mk _)
    ((continuous_sqrtHalf ε hε).comp continuous_snd)) _) continuous_const) _

theorem twistedPrincipalProj_twistedHalfPoint (ε : ℝ) (hε : ε ^ 2 = 1) (d : HalfParam) :
    twistedPrincipalProj hn (twistedHalfPoint hn ε hε d) = halfEmb ε hε d :=
  Subtype.ext (Prod.ext rfl (sqrtHalf_sq ε hε d.2))

theorem twistedHalfPoint_seamPlus (y : closedBall (0 : EuclideanSpace ℝ (Fin 3)) (3 / 4)) :
    twistedHalfPoint hn 1 (one_pow 2) (seamPlus y) =
      twistedHalfPoint hn (-1) neg_one_sq (seamPlus y) := by
  refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl ?_)) rfl)
  exact (sqrtHalf_one 1 (one_pow 2)).trans (sqrtHalf_one (-1) neg_one_sq).symm

theorem flipClass_smul_twistedHalfPoint (y : closedBall (0 : EuclideanSpace ℝ (Fin 3)) (3 / 4)) :
    flipClass hn • twistedHalfPoint hn 1 (one_pow 2) (seamMinus y) =
      twistedHalfPoint hn (-1) neg_one_sq (seamMinus y) := by
  refine Subtype.ext ?_
  rw [coe_smul_twistedPrincipal, twistedSMulFun_of_neg hn (planeSign_flipClass hn)]
  refine Prod.ext (Subtype.ext (Prod.ext rfl (Circle.ext ?_))) ?_
  · have e1 : (sqrtHalf 1 (one_pow 2) (seamMinus y).2 : ℂ) = (1 : ℝ) * Complex.I :=
      sqrtHalf_neg_one _ _
    have e2 : (sqrtHalf (-1) neg_one_sq (seamMinus y).2 : ℂ) = ((-1 : ℝ) : ℂ) * Complex.I :=
      sqrtHalf_neg_one _ _
    change -(sqrtHalf 1 (one_pow 2) (seamMinus y).2 : ℂ) = _
    change _ = (sqrtHalf (-1) neg_one_sq (seamMinus y).2 : ℂ)
    rw [e1, e2]
    push_cast
    ring
  · change flipClass hn * 1 * (flipClass hn)⁻¹ = 1
    rw [mul_one, mul_inv_cancel]

/-- The sections `d ↦ [e, ((y, √z), 1)]` of `O(n)/O(n - 2) ×_N P₁` over the halves. -/
def twistedHalfSection (ε : ℝ) (hε : ε ^ 2 = 1) :
    C(HalfParam, fixedSubMulAction Hn (BalancedProduct Nn (Gn ⧸ Hn) (TwistedPrincipal hn))) :=
  ⟨fun d => cosetPointFixed (twistedHalfPoint hn ε hε d),
    (continuous_quotient_mk'.comp (continuous_const.prodMk
      (continuous_twistedHalfPoint hn ε hε))).subtype_mk _⟩

theorem proj_twistedHalfSection (ε : ℝ) (hε : ε ^ 2 = 1) (d : HalfParam) :
    (twistedRegularSpaceOver hn).proj (twistedHalfSection hn ε hε d) = halfEmb ε hε d :=
  (regularSpaceOver_proj _ _ _ _ _).trans (twistedPrincipalProj_twistedHalfPoint hn ε hε d)

/-- The sections `d ↦ [e, (1, x)]` of the product `O(n)/O(n - 2) × X₁` over the halves. -/
def trivialHalfSection (ε : ℝ) (hε : ε ^ 2 = 1) :
    C(HalfParam, fixedSubMulAction Hn (BalancedProduct Nn (Gn ⧸ Hn) (TrivialPrincipal Nn Xr))) :=
  ⟨fun d => cosetPointFixed (TrivialPrincipal.homeomorph ((1 : Nn), halfEmb ε hε d)),
    (continuous_quotient_mk'.comp (continuous_const.prodMk
      (TrivialPrincipal.homeomorph.continuous.comp
        (continuous_const.prodMk (continuous_halfEmb ε hε))))).subtype_mk _⟩

theorem proj_trivialHalfSection (ε : ℝ) (hε : ε ^ 2 = 1) (d : HalfParam) :
    (trivialRegularSpaceOver (n := n)).proj (trivialHalfSection (n := n) ε hε d) =
      halfEmb ε hε d :=
  (trivialBundleSpaceOver_proj _ _ _ _ _).trans (TrivialPrincipal.proj_homeomorph _ _)

theorem trivialHalfSection_seamPlus (y : closedBall (0 : EuclideanSpace ℝ (Fin 3)) (3 / 4)) :
    trivialHalfSection (n := n) 1 (one_pow 2) (seamPlus y) =
      trivialHalfSection (-1) neg_one_sq (seamPlus y) := by
  change cosetPointFixed _ = cosetPointFixed _
  rw [halfEmb_seamPlus 1 (one_pow 2) (-1) neg_one_sq]

theorem trivialHalfSection_seamMinus (y : closedBall (0 : EuclideanSpace ℝ (Fin 3)) (3 / 4)) :
    trivialHalfSection (n := n) 1 (one_pow 2) (seamMinus y) =
      trivialHalfSection (-1) neg_one_sq (seamMinus y) := by
  change cosetPointFixed _ = cosetPointFixed _
  rw [halfEmb_seamMinus 1 (one_pow 2) (-1) neg_one_sq]

theorem twistedHalfSection_seamPlus (y : closedBall (0 : EuclideanSpace ℝ (Fin 3)) (3 / 4)) :
    twistedHalfSection hn 1 (one_pow 2) (seamPlus y) =
      twistedHalfSection hn (-1) neg_one_sq (seamPlus y) := by
  change cosetPointFixed _ = cosetPointFixed _
  rw [twistedHalfPoint_seamPlus]

theorem flipClass_smul_twistedHalfSection
    (y : closedBall (0 : EuclideanSpace ℝ (Fin 3)) (3 / 4)) :
    flipClass hn • twistedHalfSection hn 1 (one_pow 2) (seamMinus y) =
      twistedHalfSection hn (-1) neg_one_sq (seamMinus y) := by
  change flipClass hn • cosetPointFixed _ = cosetPointFixed _
  rw [nn_smul_cosetPointFixed, flipClass_smul_twistedHalfPoint]

theorem solidTorusOrbitType_regular' :
    ∀ x : Xr, (fun x : Xr => solidTorusOrbitType n x) x = OrbitType.mk Hn :=
  solidTorusOrbitType_regular

/-- **The regular bundle is trivial or twisted** (Bredon, *Introduction to Compact Transformation
Groups*, Exercise V.1 (p. 293)): for every `O(n)`-space `W` over `D³ × S¹` with the orbit
structure of the exercise, the part over `X₁` is equivalent over `X₁` to `O(n)/O(n - 2) × X₁` or
to `O(n)/O(n - 2) ×_N P₁`. -/
theorem regularBundleTrivial_or_twisted (s : SpaceOver (solidTorusOrbitType n) W) :
    RegularBundleTrivial s ∨ RegularBundleTwisted hn s := by
  have := t2Space_normalizerQuotient (isClosed_orthogonalStabilizer_two hn)
  have hω := solidTorusOrbitType_regular' (n := n)
  obtain ⟨a₁, a₂, c, hc, ha₁, ha₂, hp, hm⟩ := exists_halfSections_normal hn (s.restrict Xr) hω
  rcases hc with rfl | rfl
  · left
    have := continuousSMul_regularSpace solidTorusCollar (hasEquivariantCharts_trivialRegular n)
    have := t2Space_balancedProduct (E := TrivialPrincipal Nn Xr)
      (isClosed_orthogonalStabilizer_two hn)
    refine equivalent_of_halfSections (s.restrict Xr) trivialRegularSpaceOver hω ha₁ ha₂
      (proj_trivialHalfSection 1 (one_pow 2)) (proj_trivialHalfSection (-1) neg_one_sq) ?_
    rintro d (hd | hd) <;> refine ⟨1, ?_, ?_⟩ <;> rw [hd, one_smul]
    · exact hp _
    · exact trivialHalfSection_seamPlus _
    · exact (one_smul _ _).symm.trans (hm _)
    · exact trivialHalfSection_seamMinus _
  · right
    have := continuousSMul_regularSpace solidTorusCollar (hasEquivariantCharts_twistedPrincipal hn)
    have := t2Space_balancedProduct (E := TwistedPrincipal hn)
      (isClosed_orthogonalStabilizer_two hn)
    refine equivalent_of_halfSections (s.restrict Xr) (twistedRegularSpaceOver hn) hω ha₁ ha₂
      (proj_twistedHalfSection hn 1 (one_pow 2)) (proj_twistedHalfSection hn (-1) neg_one_sq) ?_
    rintro d (hd | hd)
    · refine ⟨1, ?_, ?_⟩ <;> rw [hd, one_smul]
      · exact hp _
      · exact twistedHalfSection_seamPlus hn _
    · refine ⟨flipClass hn, ?_, ?_⟩ <;> rw [hd]
      · exact hm _
      · exact flipClass_smul_twistedHalfSection hn _

/-- **The two regular bundles are different**: `O(n)/O(n - 2) × X₁` and
`O(n)/O(n - 2) ×_N P₁` are not equivalent over `X₁`; their seam elements have sign products `1`
and `-1` (`TopComb.planeSign_mul_eq_of_equivalent`). -/
theorem not_equivalent_trivial_twistedRegularSpaceOver :
    ¬ (trivialRegularSpaceOver (n := n)).Equivalent (twistedRegularSpaceOver hn) := by
  intro h
  have := t2Space_normalizerQuotient (isClosed_orthogonalStabilizer_two hn)
  have := continuousSMul_regularSpace solidTorusCollar (hasEquivariantCharts_twistedPrincipal hn)
  have := t2Space_balancedProduct (E := TwistedPrincipal hn) (isClosed_orthogonalStabilizer_two hn)
  have := continuousSMul_regularSpace solidTorusCollar (hasEquivariantCharts_trivialRegular n)
  have := t2Space_balancedProduct (E := TrivialPrincipal Nn Xr)
    (isClosed_orthogonalStabilizer_two hn)
  have e := planeSign_mul_eq_of_equivalent hn (solidTorusOrbitType_regular' (n := n)) h
    (proj_trivialHalfSection 1 (one_pow 2)) (proj_trivialHalfSection (-1) neg_one_sq)
    (proj_twistedHalfSection hn 1 (one_pow 2)) (proj_twistedHalfSection hn (-1) neg_one_sq)
    (c₁ := 1) (c₂ := 1) (c₁' := 1) (c₂' := flipClass hn)
    (by rw [one_smul]; exact trivialHalfSection_seamPlus _)
    (by rw [one_smul]; exact trivialHalfSection_seamMinus _)
    (by rw [one_smul]; exact twistedHalfSection_seamPlus hn _)
    (flipClass_smul_twistedHalfSection hn _)
  rw [planeSign_one, planeSign_flipClass] at e
  norm_num at e

omit [T2Space W] in
/-- **The regular bundle is not both trivial and twisted.** -/
theorem not_regularBundleTrivial_and_twisted (s : SpaceOver (solidTorusOrbitType n) W) :
    ¬ (RegularBundleTrivial s ∧ RegularBundleTwisted hn s) := fun h =>
  not_equivalent_trivial_twistedRegularSpaceOver hn (h.1.symm.trans h.2)

end TopComb
