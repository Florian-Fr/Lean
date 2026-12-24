module

public import TopComb.TransformationGroups.ExercisesVOneMonodromySections

/-!
# Exercise V.1: the singular bundles of the models with twisted regular bundle

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Exercise V.1 (p. 293). The models `Y(P₁, τ_c)`, `c = ± 1` (`TopComb.twistedModel`), have
singular bundles `σ_c = O(n)/O(n - 1) ×_S Q_c` over `B = S² × S¹`, with `Q_c = τ_c^* P₁|B₁`.
Over the double cover `(y, u) ↦ (y, u²)` of `B`, `Q₊` has the points `p₀(y, u)` and `Q₋` the
points `q₋(y, u) = R(e^{iπ/2})⁻¹ p₀(y, u)`; the two lifts of a point of `B` differ by the
reflection `m` (in `O(n - 1)`) for `Q₊`, and by `R⁻¹ m R`, which sends `e₀` to `-e₀`, for `Q₋`.

* `TopComb.singularBundleTrivial_twistedModel_one`: `σ₊` is trivial, through
  `((y, u²), g K) ↦ [g K, p₀(y, u)]`;
* `TopComb.not_singularBundleTrivial_twistedModel_neg_one`: `σ₋` is not trivial. A
  trivialization gives a section `ψ` of `O(n - 1)`-fixed points; writing
  `ψ(y, u²) = [A(y, u), q₋(y, u)]`, the sign `⟪A(y, u) e₀, e₀⟫ = ± 1` would change under
  `u ↦ -u` on the connected space `S² × S¹`.
-/

@[expose] public section

noncomputable section

open Set Function MulAction Metric Topology Matrix unitInterval TauCeti

open scoped RealInnerProductSpace TopComb.SecondClassification

namespace TopComb

attribute [local instance] balancedProductSMulLeft

variable {n : ℕ} (hn : 2 ≤ n)

local notation "Gn" => orthogonalGroup (Fin n) ℝ
local notation "Hn" => orthogonalStabilizer n 2
local notation "Kn" => orthogonalStabilizer n 1
local notation "Nn" => NormalizerQuotient (orthogonalStabilizer n 2)
local notation "Sn" => normalizerInfQuotient (orthogonalStabilizer_two_le_one hn)
local notation "RT1" => regularTop solidTorusCollar (hasEquivariantCharts_twistedPrincipal hn)

/-- **The principal `S`-bundle `Q_c = τ_c^* P₁|B₁ → B`** of the model `Y(P₁, τ_c)`. -/
abbrev twistedQ (c : Circle) (hc : c⁻¹ = c) : SubMulAction Sn RT1 :=
  sectionSubMulAction Sn (hasEquivariantCharts_regularTop solidTorusCollar
    (hasEquivariantCharts_twistedPrincipal hn)) (twistedConstSection hn c hc).1

theorem isReduction_twistedQ (c : Circle) (hc : c⁻¹ = c) :
    IsReduction Sn (fun y : twistedQ hn c hc => regularTopProj solidTorusCollar
      (hasEquivariantCharts_twistedPrincipal hn) y)
      (regularTopProj solidTorusCollar (hasEquivariantCharts_twistedPrincipal hn))
      (fun y : twistedQ hn c hc => (y : RT1)) :=
  isReduction_sectionSubMulAction_regularTop (orthogonalStabilizer_two_le_one hn)
    solidTorusCollar (hasEquivariantCharts_twistedPrincipal hn)
    (isFiniteDimRealLieGroup_orthogonalGroup n) (isClosed_orthogonalStabilizer_two hn)
    (isClosed_orthogonalStabilizer_one hn) (twistedConstSection hn c hc)

/-- **The singular bundle `σ_c = O(n)/O(n - 1) ×_S Q_c`** of the model `Y(P₁, τ_c)` over `B`. -/
def twistedSingular (c : Circle) (hc : c⁻¹ = c) :
    SpaceOver (fun b => solidTorusOrbitType n (solidTorusCollar.onI (b, 0)))
      (BalancedProduct Sn (Gn ⧸ Kn) (twistedQ hn c hc)) :=
  singularSpaceOver (orthogonalStabilizer_two_le_one hn) solidTorusCollar
    (isFiniteDimRealLieGroup_orthogonalGroup n) (isClosed_orthogonalStabilizer_two hn)
    (isClosed_orthogonalStabilizer_one hn) (isReduction_twistedQ hn c hc).hasEquivariantCharts
    (solidTorusOrbitType_boundary n)

theorem twistedSingular_proj (c : Circle) (hc : c⁻¹ = c) (a : Gn ⧸ Kn) (q : twistedQ hn c hc) :
    (twistedSingular hn c hc).proj (BalancedProduct.mk Sn a q) =
      regularTopProj solidTorusCollar (hasEquivariantCharts_twistedPrincipal hn) q :=
  singularSpaceOver_proj _ _ _ _ _ _ _ a q

/-- **The singular part of `Y(P₁, τ_c)` is `σ_c`.** -/
theorem singularPart_twistedModel_equivalent (c : Circle) (hc : c⁻¹ = c) :
    ((twistedModel hn c hc).space.singularPart solidTorusCollar).Equivalent
      (twistedSingular hn c hc) := by
  have hf := isReduction_twistedQ hn c hc
  have hP := hasEquivariantCharts_twistedPrincipal hn
  have := t2Space_normalizerQuotient (isClosed_orthogonalStabilizer_two hn)
  have := continuousSMul_regularSpace solidTorusCollar hP
  have := continuousSMul_singularSpace (orthogonalStabilizer_two_le_one hn) solidTorusCollar hP
    (isFiniteDimRealLieGroup_orthogonalGroup n) (isClosed_orthogonalStabilizer_two hn)
    (isClosed_orthogonalStabilizer_one hn) hf
  have := hP.continuousSMul
  have := t2Space_balancedProduct (E := TwistedPrincipal hn) (isClosed_orthogonalStabilizer_two hn)
  have := t2Space_singularSpace (orthogonalStabilizer_two_le_one hn) solidTorusCollar hP
    (isFiniteDimRealLieGroup_orthogonalGroup n) (isClosed_orthogonalStabilizer_two hn)
    (isClosed_orthogonalStabilizer_one hn) hf
  exact glueSpaceOver_singularPart_equivalent _
    (orbitType_segment_of_forall_ne solidTorusCollar (solidTorusOrbitType_interior n))

/-! ### Points of `Q₊` and `Q₋` over the double cover -/

theorem regularTopProj_smul_twistedTopPoint (k : Nn) (b : SolidTorusBoundary) :
    regularTopProj solidTorusCollar (hasEquivariantCharts_twistedPrincipal hn)
      (k • twistedTopPoint hn b) = boundarySq b := by
  rw [(hasEquivariantCharts_regularTop solidTorusCollar
    (hasEquivariantCharts_twistedPrincipal hn)).proj_smul, regularTopProj_twistedTopPoint]

theorem mk_coe_eq_smul_one (k : Nn) : ((k : Nn) : Nn ⧸ Sn) = k • ((1 : Nn) : Nn ⧸ Sn) := by
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]

/-- **The point `p₀(y, u)` of `Q₊`.** -/
def twistedQPlus (b : SolidTorusBoundary) : twistedQ hn 1 one_inv_circle :=
  ⟨twistedTopPoint hn b, by
    change (twistedConstSection hn 1 one_inv_circle).1 (regularTopProj solidTorusCollar
      (hasEquivariantCharts_twistedPrincipal hn) (twistedTopPoint hn b)) = _
    rw [regularTopProj_twistedTopPoint, twistedConstSection_apply, modelLineInv_one,
      rotationClass_one hn]⟩

theorem continuous_twistedQPlus : Continuous (twistedQPlus hn) :=
  (continuous_twistedTopPoint hn).subtype_mk _

/-- The quarter turn `e^{iπ/2}`, with square `-1`. -/
def quarterTurn : Circle :=
  Circle.exp (Real.pi / 2)

theorem quarterTurn_sq : quarterTurn ^ 2 = -1 := by
  rw [quarterTurn, ← Circle.exp_nsmul, nsmul_eq_mul, Nat.cast_ofNat,
    show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring, circle_exp_pi]

theorem re_quarterTurn : ((quarterTurn : Circle) : ℂ).re = 0 := by
  rw [quarterTurn, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_two]

theorem im_quarterTurn : ((quarterTurn : Circle) : ℂ).im = 1 := by
  rw [quarterTurn, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_two]

/-- **The point `q₋(y, u) = R(e^{iπ/2})⁻¹ p₀(y, u)` of `Q₋`.** -/
def twistedQMinus (b : SolidTorusBoundary) : twistedQ hn (-1) neg_one_inv_circle :=
  ⟨(rotationClass hn quarterTurn)⁻¹ • twistedTopPoint hn b, by
    change (twistedConstSection hn (-1) neg_one_inv_circle).1 (regularTopProj solidTorusCollar
      (hasEquivariantCharts_twistedPrincipal hn) ((rotationClass hn quarterTurn)⁻¹ •
        twistedTopPoint hn b)) = _
    rw [regularTopProj_smul_twistedTopPoint, twistedConstSection_apply, ← quarterTurn_sq,
      modelLineInv_sq, mk_coe_eq_smul_one hn, BalancedProduct.mk_smul_left]⟩

theorem continuous_twistedQMinus : Continuous (twistedQMinus hn) := by
  have := (hasEquivariantCharts_regularTop solidTorusCollar
    (hasEquivariantCharts_twistedPrincipal hn)).continuousSMul
  exact ((continuous_const_smul _).comp (continuous_twistedTopPoint hn)).subtype_mk _

/-! ### `σ₊` is trivial -/

/-- **The reflection `m` as an element of `S`.** -/
def flipS : Sn :=
  normalizerInfQuotientMk (orthogonalStabilizer_two_le_one hn) ⟨planeFlip hn,
    Subgroup.mem_inf.2 ⟨planeFlip_mem_normalizer_two hn, planeFlip_mem_normalizer_one hn⟩⟩

theorem coe_flipS : ((flipS hn : Sn) : Nn) = flipClass hn :=
  rfl

theorem planeFlip_mem_one : planeFlip hn ∈ Kn :=
  (mem_orthogonalStabilizer_one_iff hn).2 (planeFlip_smul_sigmaE0 hn)

/-- **The reflection `m ∈ O(n - 1)` acts trivially on `O(n)/O(n - 1)`.** -/
theorem flipS_smul (a : Gn ⧸ Kn) : flipS hn • a = a := by
  induction a using QuotientGroup.induction_on with
  | H g =>
  rw [flipS, normalizerInfQuotientMk_smul_target]
  refine QuotientGroup.eq.2 ?_
  change (g * (planeFlip hn)⁻¹)⁻¹ * g ∈ Kn
  rw [_root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
  exact planeFlip_mem_one hn

theorem flipS_inv_smul (a : Gn ⧸ Kn) : (flipS hn)⁻¹ • a = a :=
  inv_smul_eq_iff.2 (flipS_smul hn a).symm

include hn in
theorem t2Space_cosetOne : T2Space (Gn ⧸ Kn) := by
  have : IsClosed (Kn : Set Gn) := isClosed_orthogonalStabilizer_one hn
  infer_instance

theorem twistedQPlus_neg (b : SolidTorusBoundary) :
    twistedQPlus hn (b.1, -b.2) = flipS hn • twistedQPlus hn b :=
  Subtype.ext (twistedTopPoint_neg hn b)

local notation "SP" => BalancedProduct Sn (Gn ⧸ Kn) (twistedQ hn 1 one_inv_circle)

/-- The map `((y, u), a) ↦ [a, p₀(y, u)]`. -/
def plusSectionPre : C(SolidTorusBoundary × (Gn ⧸ Kn), SP) where
  toFun p := BalancedProduct.mk Sn p.2 (twistedQPlus hn p.1)
  continuous_toFun := by
    refine continuous_quotient_mk'.comp (X := SolidTorusBoundary × (Gn ⧸ Kn)) ?_
    exact continuous_snd.prodMk ((continuous_twistedQPlus hn).comp continuous_fst)

theorem factorsThrough_plusSectionPre :
    FactorsThrough (plusSectionPre hn) (boundarySqProd (Gn ⧸ Kn)) := by
  rintro ⟨b', a'⟩ ⟨b, a⟩ h
  obtain ⟨hb, rfl⟩ := Prod.mk.inj h
  show BalancedProduct.mk Sn a' (twistedQPlus hn b') = BalancedProduct.mk Sn a' (twistedQPlus hn b)
  rcases eq_or_eq_neg_of_boundarySq_eq hb with rfl | rfl
  · rfl
  · rw [twistedQPlus_neg]
    exact (balancedProduct_mk_smul_right _ _ _).trans
      (congrArg (fun a => BalancedProduct.mk Sn a (twistedQPlus hn b)) (flipS_inv_smul hn a'))

/-- **The trivialization `((y, u²), a) ↦ [a, p₀(y, u)]` of `σ₊`.** -/
def plusSection : C(SolidTorusBoundary × (Gn ⧸ Kn), SP) :=
  haveI := t2Space_cosetOne hn
  (isQuotientMap_boundarySqProd (Gn ⧸ Kn)).lift (plusSectionPre hn)
    (factorsThrough_plusSectionPre hn)

theorem plusSection_apply (b : SolidTorusBoundary) (a : Gn ⧸ Kn) :
    plusSection hn (boundarySq b, a) = BalancedProduct.mk Sn a (twistedQPlus hn b) :=
  haveI := t2Space_cosetOne hn
  ContinuousMap.congr_fun ((isQuotientMap_boundarySqProd (Gn ⧸ Kn)).lift_comp
    (plusSectionPre hn) (factorsThrough_plusSectionPre hn)) (b, a)

theorem plusSection_smul_boundarySq (g : Gn) (b : SolidTorusBoundary) (a : Gn ⧸ Kn) :
    plusSection hn (boundarySq b, g • a) = g • plusSection hn (boundarySq b, a) := by
  rw [plusSection_apply, plusSection_apply]
  rfl

theorem plusSection_smul (g : Gn) (b : SolidTorusBoundary) (a : Gn ⧸ Kn) :
    plusSection hn (b, g • a) = g • plusSection hn (b, a) :=
  (surjective_boundarySq.forall
    (p := fun b => plusSection hn (b, g • a) = g • plusSection hn (b, a))).2
    (fun b' => plusSection_smul_boundarySq hn g b' a) b

theorem twistedSingular_proj_plusSection_boundarySq (b : SolidTorusBoundary) (a : Gn ⧸ Kn) :
    (twistedSingular hn 1 one_inv_circle).proj (plusSection hn (boundarySq b, a)) =
      boundarySq b := by
  rw [plusSection_apply, twistedSingular_proj]
  exact regularTopProj_twistedTopPoint hn b

theorem twistedSingular_proj_plusSection (b : SolidTorusBoundary) (a : Gn ⧸ Kn) :
    (twistedSingular hn 1 one_inv_circle).proj (plusSection hn (b, a)) = b := by
  obtain ⟨b', hb⟩ := surjective_boundarySq b
  rw [← hb]
  exact twistedSingular_proj_plusSection_boundarySq hn b' a

local notation "Prod" => BalancedProduct (NormalizerQuotient (orthogonalStabilizer n 1))
  (orthogonalGroup (Fin n) ℝ ⧸ orthogonalStabilizer n 1)
  (TrivialPrincipal (NormalizerQuotient (orthogonalStabilizer n 1)) SolidTorusBoundary)

local notation "NK" => NormalizerQuotient (orthogonalStabilizer n 1)

/-- The map `(a, (l, b)) ↦ [l⁻¹ a, p₀(b)]`. -/
def productToPlusFun (z : (Gn ⧸ Kn) × TrivialPrincipal NK SolidTorusBoundary) : SP :=
  plusSection hn ((TrivialPrincipal.homeomorph.symm z.2).2,
    (TrivialPrincipal.homeomorph.symm z.2).1⁻¹ • z.1)

theorem productPair_smul (l : NK) (z : (Gn ⧸ Kn) × TrivialPrincipal NK SolidTorusBoundary) :
    (((TrivialPrincipal.homeomorph.symm (l • z).2).2,
      (TrivialPrincipal.homeomorph.symm (l • z).2).1⁻¹ • (l • z).1) :
        SolidTorusBoundary × (Gn ⧸ Kn)) =
      ((TrivialPrincipal.homeomorph.symm z.2).2,
        (TrivialPrincipal.homeomorph.symm z.2).1⁻¹ • z.1) := by
  rw [Prod.smul_fst, Prod.smul_snd,
    TrivialPrincipal.homeomorph_symm_smul, _root_.mul_inv_rev, mul_smul, inv_smul_smul]

theorem productToPlusFun_smul (l : NK) (z : (Gn ⧸ Kn) × TrivialPrincipal NK SolidTorusBoundary) :
    productToPlusFun hn (l • z) = productToPlusFun hn z :=
  congrArg (plusSection hn) (productPair_smul l z)

/-- The map `O(n)/O(n - 1) ×_{N(K)/K} (N(K)/K × B) → σ₊`, `[a, (l, b)] ↦ [l⁻¹ a, p₀(b)]`. -/
def productToPlus : Prod → SP :=
  Quotient.lift (productToPlusFun hn) fun z z' h => by
    obtain ⟨l, hl⟩ := h
    rw [← hl]
    exact productToPlusFun_smul hn l z'

theorem continuous_productToPlus : Continuous (productToPlus hn) := by
  have hs : Continuous fun p : TrivialPrincipal (NormalizerQuotient (orthogonalStabilizer n 1))
      SolidTorusBoundary => TrivialPrincipal.homeomorph.symm p :=
    TrivialPrincipal.homeomorph.symm.continuous
  refine Continuous.quotient_lift ((plusSection hn).continuous.comp (X := (Gn ⧸ Kn) × _) ?_) _
  exact (continuous_snd.comp (hs.comp continuous_snd)).prodMk
    ((continuous_inv.comp (continuous_fst.comp (hs.comp continuous_snd))).smul continuous_fst)

theorem productToPlus_smul (g : Gn) (z : Prod) :
    productToPlus hn (g • z) = g • productToPlus hn z := by
  induction z using Quotient.inductionOn with
  | h z =>
  obtain ⟨a, p⟩ := z
  change productToPlusFun hn (g • a, p) = g • productToPlusFun hn (a, p)
  have h := smul_comm g (((TrivialPrincipal.homeomorph.symm p).1)⁻¹ : NK) a
  unfold productToPlusFun
  rw [← h]
  exact plusSection_smul hn g _ _

include hn in
/-- **`σ₊` is trivial**: the singular part of `Y(P₁, τ₊)` is equivalent over `B` to the product
`O(n)/O(n - 1) × B`. -/
theorem singularBundleTrivial_twistedModel_one :
    SingularBundleTrivial (twistedModel hn 1 one_inv_circle).space := by
  have hP := hasEquivariantCharts_twistedPrincipal hn
  have hf := isReduction_twistedQ hn 1 one_inv_circle
  have := t2Space_normalizerQuotient (isClosed_orthogonalStabilizer_one hn)
  have := t2Space_normalizerQuotient (isClosed_orthogonalStabilizer_two hn)
  have := continuousSMul_singularSpace (orthogonalStabilizer_two_le_one hn) solidTorusCollar hP
    (isFiniteDimRealLieGroup_orthogonalGroup n) (isClosed_orthogonalStabilizer_two hn)
    (isClosed_orthogonalStabilizer_one hn) hf
  have := t2Space_singularSpace (orthogonalStabilizer_two_le_one hn) solidTorusCollar hP
    (isFiniteDimRealLieGroup_orthogonalGroup n) (isClosed_orthogonalStabilizer_two hn)
    (isClosed_orthogonalStabilizer_one hn) hf
  have := continuousSMul_balancedProduct (G := Gn) (H := Kn)
    (E := TrivialPrincipal (NormalizerQuotient (orthogonalStabilizer n 1)) SolidTorusBoundary)
  have := t2Space_balancedProduct
    (E := TrivialPrincipal (NormalizerQuotient (orthogonalStabilizer n 1)) SolidTorusBoundary)
    (isClosed_orthogonalStabilizer_one hn)
  let F : EquivariantMap Gn Prod SP :=
    ⟨⟨productToPlus hn, continuous_productToPlus hn⟩, productToPlus_smul hn⟩
  suffices hF : ∀ z, (twistedSingular hn 1 one_inv_circle).proj (F z) =
      (trivialBundleSpaceOver Kn _ (solidTorusOrbitType_boundary n)).proj z from
    (singularPart_twistedModel_equivalent hn 1 one_inv_circle).trans
      (SpaceOver.equivalent_of_map _ _ F hF).symm
  intro z
  induction z using Quotient.inductionOn with
  | h z =>
  obtain ⟨a, p⟩ := z
  change (twistedSingular hn 1 one_inv_circle).proj (productToPlusFun hn (a, p)) =
    (trivialBundleSpaceOver Kn _ (solidTorusOrbitType_boundary n)).proj (BalancedProduct.mk NK a p)
  rw [productToPlusFun, twistedSingular_proj_plusSection, trivialBundleSpaceOver_proj]
  rfl

/-! ### `σ₋` is not trivial -/

/-- The element `R⁻¹ m R` of `N(H) ∩ N(K)`, `R = R(e^{iπ/2})`, which sends `e₀` to `-e₀`. -/
def reflElt : Gn :=
  (circleRotation hn quarterTurn)⁻¹ * planeFlip hn * circleRotation hn quarterTurn

theorem circleRotation_quarterTurn_smul_sigmaE0 :
    circleRotation hn quarterTurn • sigmaE0 hn = sigmaE1 hn := by
  rw [circleRotation_smul_sigmaE0, re_quarterTurn, im_quarterTurn, zero_smul, one_smul, zero_add]

theorem reflElt_smul_sigmaE0 : reflElt hn • sigmaE0 hn = -sigmaE0 hn := by
  rw [reflElt, mul_smul, mul_smul, circleRotation_quarterTurn_smul_sigmaE0, planeFlip_smul_sigmaE1,
    smul_neg, inv_smul_eq_iff.2 (circleRotation_quarterTurn_smul_sigmaE0 hn).symm]

theorem reflElt_inv_smul_sigmaE0 : (reflElt hn)⁻¹ • sigmaE0 hn = -sigmaE0 hn := by
  rw [inv_smul_eq_iff, smul_neg, reflElt_smul_sigmaE0, neg_neg]

theorem reflElt_mem : reflElt hn ∈
    Subgroup.normalizer (Hn : Set Gn) ⊓ Subgroup.normalizer (Kn : Set Gn) := by
  have hR := circleRotation_mem_normalizer hn quarterTurn
  refine Subgroup.mem_inf.2 ⟨?_, mem_normalizer_one_of_or hn (Or.inr (reflElt_smul_sigmaE0 hn))⟩
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hR)
    (planeFlip_mem_normalizer_two hn)) hR

/-- **The element `R⁻¹ m R` of `S`.** -/
def reflS : Sn :=
  normalizerInfQuotientMk (orthogonalStabilizer_two_le_one hn) ⟨reflElt hn, reflElt_mem hn⟩

theorem coe_reflS : ((reflS hn : Sn) : Nn) =
    (rotationClass hn quarterTurn)⁻¹ * flipClass hn * rotationClass hn quarterTurn :=
  rfl

/-- The inverse of `reflS`, from the representative `(R⁻¹ m R)⁻¹`. -/
def reflSInv : Sn :=
  normalizerInfQuotientMk (orthogonalStabilizer_two_le_one hn)
    ⟨(reflElt hn)⁻¹, Subgroup.inv_mem _ (reflElt_mem hn)⟩

theorem reflS_inv : (reflS hn)⁻¹ = reflSInv hn :=
  rfl

theorem cosetInner_reflSInv_smul (a : Gn ⧸ Kn) :
    cosetInner hn (reflSInv hn • a) = -cosetInner hn a := by
  induction a using QuotientGroup.induction_on with
  | H g =>
  rw [reflSInv, normalizerInfQuotientMk_smul_target, cosetInner_mk, cosetInner_mk, mul_smul]
  change ⟪g • ((reflElt hn)⁻¹)⁻¹ • sigmaE0 hn, _⟫ = _
  rw [inv_inv, reflElt_smul_sigmaE0, smul_neg, inner_neg_left]

theorem twistedQMinus_neg (b : SolidTorusBoundary) :
    twistedQMinus hn (b.1, -b.2) = reflS hn • twistedQMinus hn b := by
  refine Subtype.ext ?_
  change (rotationClass hn quarterTurn)⁻¹ • twistedTopPoint hn (b.1, -b.2) =
    ((reflS hn : Sn) : Nn) • (rotationClass hn quarterTurn)⁻¹ • twistedTopPoint hn b
  rw [twistedTopPoint_neg, coe_reflS, ← mul_smul, ← mul_smul]
  congr 1
  group

local notation "SM" => BalancedProduct Sn (Gn ⧸ Kn) (twistedQ hn (-1) neg_one_inv_circle)

/-- **The fibre of `Q₋` over `(y, u²)`** is `S q₋(y, u)`. -/
theorem exists_smul_twistedQMinus_eq {q : twistedQ hn (-1) neg_one_inv_circle}
    {b : SolidTorusBoundary}
    (h : regularTopProj solidTorusCollar (hasEquivariantCharts_twistedPrincipal hn) q =
      boundarySq b) : ∃ s : Sn, s • twistedQMinus hn b = q := by
  obtain ⟨k, hk⟩ := exists_smul_twistedTopPoint_eq hn h
  set k' : Nn := k * rotationClass hn quarterTurn
  have hk' : k' • ((twistedQMinus hn b : twistedQ hn (-1) neg_one_inv_circle) : RT1) = q := by
    change (k * rotationClass hn quarterTurn) • (rotationClass hn quarterTurn)⁻¹ •
      twistedTopPoint hn b = q
    rw [mul_smul, smul_inv_smul, hk]
  have hq := q.2
  have hm := (twistedQMinus hn b).2
  rw [mem_sectionSubMulAction] at hq hm
  rw [← hk', (hasEquivariantCharts_regularTop solidTorusCollar
    (hasEquivariantCharts_twistedPrincipal hn)).proj_smul, hm, balancedProduct_mk_smul_right]
    at hq
  have h1 := eq_of_balancedProduct_mk_eq_of_free
    (fun k y hy => eq_one_of_smul_regularTop_twisted hn hy) hq
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one] at h1
  have hmem : k' ∈ Sn := by
    have := QuotientGroup.eq.1 h1
    rwa [inv_one, one_mul, inv_mem_iff] at this
  exact ⟨⟨k', hmem⟩, Subtype.ext hk'⟩

theorem eq_one_of_smul_twistedQ {s : Sn} {q : twistedQ hn (-1) neg_one_inv_circle}
    (h : s • q = q) : s = 1 :=
  Subtype.ext (eq_one_of_smul_regularTop_twisted hn (congrArg Subtype.val h))

theorem existsUnique_minusCoord {ψ : SolidTorusBoundary → SM}
    (hψ : ∀ b, (twistedSingular hn (-1) neg_one_inv_circle).proj (ψ b) = b)
    (b : SolidTorusBoundary) :
    ∃! a : Gn ⧸ Kn, ψ (boundarySq b) = BalancedProduct.mk Sn a (twistedQMinus hn b) := by
  obtain ⟨⟨a, q⟩, haq⟩ := Quotient.exists_rep (ψ (boundarySq b))
  have hq : regularTopProj solidTorusCollar (hasEquivariantCharts_twistedPrincipal hn) q =
      boundarySq b := by
    have h := hψ (boundarySq b)
    rw [← haq] at h
    exact (twistedSingular_proj hn _ _ a q).symm.trans h
  obtain ⟨s, rfl⟩ := exists_smul_twistedQMinus_eq hn hq
  refine ⟨s⁻¹ • a, ?_, fun a' ha' => ?_⟩
  · rw [← haq]
    exact balancedProduct_mk_smul_right s a _
  · rw [← haq] at ha'
    exact eq_of_balancedProduct_mk_eq_of_free (fun s q hq => eq_one_of_smul_twistedQ hn hq)
      (ha'.symm.trans (balancedProduct_mk_smul_right _ _ _))

theorem mk_twistedQMinus_neg (a : Gn ⧸ Kn) (b : SolidTorusBoundary) :
    (BalancedProduct.mk Sn a (twistedQMinus hn (b.1, -b.2)) : SM) =
      BalancedProduct.mk Sn (reflSInv hn • a) (twistedQMinus hn b) := by
  rw [twistedQMinus_neg, ← reflS_inv]
  exact balancedProduct_mk_smul_right _ _ _

theorem smul_mk_one_twistedQ (g : Gn) (q : twistedQ hn (-1) neg_one_inv_circle) :
    g • (BalancedProduct.mk Sn ((1 : Gn) : Gn ⧸ Kn) q : SM) =
      BalancedProduct.mk Sn (g : Gn ⧸ Kn) q := by
  change BalancedProduct.mk Sn (g • ((1 : Gn) : Gn ⧸ Kn)) q = _
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]

/-- **On `O(n - 1)`-fixed points `[g K, q]` of `σ₋`, `⟪g e₀, e₀⟫ = ± 1`.** -/
theorem cosetInner_mul_self_of_fixed (g : Gn) (q : twistedQ hn (-1) neg_one_inv_circle)
    (hz : ∀ A ∈ Kn, A • (BalancedProduct.mk Sn (g : Gn ⧸ Kn) q : SM) =
      BalancedProduct.mk Sn (g : Gn ⧸ Kn) q) :
    cosetInner hn (g : Gn ⧸ Kn) * cosetInner hn (g : Gn ⧸ Kn) = 1 := by
  have hfix : ∀ A ∈ Kn, A • g • sigmaE0 hn = g • sigmaE0 hn := by
    intro A hA
    have h1 := hz A hA
    change BalancedProduct.mk Sn (A • (g : Gn ⧸ Kn)) q = _ at h1
    rw [MulAction.Quotient.smul_mk, smul_eq_mul] at h1
    have h2 := eq_of_balancedProduct_mk_eq_of_free
      (fun s q hq => eq_one_of_smul_twistedQ hn hq) h1
    have h4 := mem_one_smul_sigmaE0 hn (QuotientGroup.eq.1 h2)
    rw [mul_smul, inv_smul_eq_iff, mul_smul] at h4
    exact h4.symm
  rw [cosetInner_mk]
  exact inner_sq_of_fixed hn (by rw [norm_orthogonalGroup_smul, norm_sigmaE0]) hfix

include hn in
/-- **`σ₋` is not trivial**: the singular part of `Y(P₁, τ₋)` is not equivalent over `B` to the
product `O(n)/O(n - 1) × B`. A trivialization gives a section `ψ` of `O(n - 1)`-fixed points of
`σ₋`; with `ψ(y, u²) = [A(y, u), q₋(y, u)]`, the function `(y, u) ↦ ⟪A(y, u) e₀, e₀⟫` is
continuous with values `± 1` and changes sign under `u ↦ -u`, which is impossible on the connected
space `S² × S¹`. -/
theorem not_singularBundleTrivial_twistedModel_neg_one :
    ¬ SingularBundleTrivial (twistedModel hn (-1) neg_one_inv_circle).space := by
  intro h
  have hP := hasEquivariantCharts_twistedPrincipal hn
  have hf := isReduction_twistedQ hn (-1) neg_one_inv_circle
  have := t2Space_singularSpace (orthogonalStabilizer_two_le_one hn) solidTorusCollar hP
    (isFiniteDimRealLieGroup_orthogonalGroup n) (isClosed_orthogonalStabilizer_two hn)
    (isClosed_orthogonalStabilizer_one hn) hf
  have := connectedSpace_sphereTwo
  obtain ⟨θ, hθ⟩ := h.symm.trans (singularPart_twistedModel_equivalent hn (-1) neg_one_inv_circle)
  let ψ : SolidTorusBoundary → SM := fun b => θ (productSection b)
  have hψc : Continuous ψ := θ.continuous.comp (continuous_productSection (n := n))
  have hψp : ∀ b, (twistedSingular hn (-1) neg_one_inv_circle).proj (ψ b) = b := fun b => by
    change (twistedSingular hn (-1) neg_one_inv_circle).proj (θ (productSection b)) = b
    rw [hθ, productSection, trivialBundleSpaceOver_proj, TrivialPrincipal.proj_homeomorph]
  have hfix : ∀ b, ∀ A ∈ Kn, A • ψ b = ψ b := fun b A hA =>
    (θ.map_smul A _).symm.trans (congrArg θ (smul_productSection b A hA))
  choose A hA hAu using existsUnique_minusCoord hn hψp
  have hAc : Continuous A := by
    refine continuous_of_isClosed_graph ?_
    have hg : A.graph = {p : SolidTorusBoundary × (Gn ⧸ Kn) |
        ψ (boundarySq p.1) = BalancedProduct.mk Sn p.2 (twistedQMinus hn p.1)} := by
      ext p
      refine ⟨fun h => ?_, fun h => (hAu p.1 p.2 h).symm⟩
      change A p.1 = p.2 at h
      change ψ (boundarySq p.1) = _
      rw [← h]
      exact hA p.1
    rw [hg]
    exact isClosed_eq (hψc.comp (boundarySq.continuous.comp continuous_fst))
      (continuous_quotient_mk'.comp (X := SolidTorusBoundary × (Gn ⧸ Kn))
        (continuous_snd.prodMk ((continuous_twistedQMinus hn).comp continuous_fst)))
  let ε : SolidTorusBoundary → ℝ := fun b => cosetInner hn (A b)
  have hεc : Continuous ε := (cosetInner hn).continuous.comp hAc
  have hε2 : ∀ b, ε b * ε b = 1 := fun b => by
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (A b)
    have hz := hfix (boundarySq b)
    rw [hA b, ← hg] at hz
    change cosetInner hn (A b) * cosetInner hn (A b) = 1
    rw [← hg]
    exact cosetInner_mul_self_of_fixed hn g _ hz
  have hεneg : ∀ b : SolidTorusBoundary, ε (b.1, -b.2) = -ε b := fun b => by
    have e3 := hAu b _ ((congrArg ψ (boundarySq_neg b)).symm.trans
      ((hA (b.1, -b.2)).trans (mk_twistedQMinus_neg hn _ b)))
    have e4 : cosetInner hn (A b) = -cosetInner hn (A (b.1, -b.2)) :=
      (congrArg (cosetInner hn) e3).symm.trans (cosetInner_reflSInv_smul hn _)
    exact neg_eq_iff_eq_neg.1 e4.symm
  have h0 : ∀ b, ε b ≠ 0 := fun b hb => by
    have := hε2 b
    rw [hb, mul_zero] at this
    exact zero_ne_one this
  have hivt : ∀ b₀ : SolidTorusBoundary, ε b₀ = -1 → False := fun b₀ h1 => by
    obtain ⟨x, hx⟩ := intermediate_value_univ b₀ (b₀.1, -b₀.2) hεc
      (show (0 : ℝ) ∈ Icc (ε b₀) (ε (b₀.1, -b₀.2)) by
        rw [hεneg, h1]
        constructor <;> norm_num)
    exact h0 x hx
  rcases mul_self_eq_one_iff.1 (hε2 (sphereBase, 1)) with h1 | h1
  · exact hivt (_, _) ((hεneg (sphereBase, 1)).trans (by rw [h1]))
  · exact hivt (sphereBase, 1) h1

end TopComb
