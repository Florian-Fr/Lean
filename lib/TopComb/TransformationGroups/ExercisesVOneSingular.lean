module

public import TopComb.TransformationGroups.ExercisesVOneClasses

/-!
# Exercise V.1: the singular bundles of the models

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Exercise V.1 (p. 293). For the trivial regular bundle `ρ` over `X₁ ⊆ D³ × S¹`, the two models
`Y(ρ, τ₀)` and `Y(ρ, τ₁)` (`TopComb.solidTorusModel`) have singular bundles
`σᵣ = O(n)/O(n - 1) ×_S Qᵣ` over `B = S² × S¹`, with `Qᵣ = τᵣ^* P|B₁`.

* `TopComb.singularBundleTrivial_solidTorusModel_zero`: `σ₀` is trivial, through the section
  `b ↦ [R(1)⁻¹, c(b, 1)]` of `Q₀`;
* `TopComb.not_singularBundleTrivial_solidTorusModel_one`: `σ₁` is not trivial. On `σ₁` the
  function `[g K, (k, x)] ↦ ⟪g e₀, e₀⟫ · (k⁻¹ e₀)` (the second factor read in the plane of
  `e₀, e₁` as a complex number) is defined; on a section of `O(n - 1)`-fixed points its square is
  `(y, z) ↦ z`, and `z` has no continuous square root on `S¹`.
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

/-- The principal `S`-bundle `Qᵣ = τᵣ^* P|B₁ → B` of the model `Y(ρ, τᵣ)`. -/
abbrev solidTorusQ (r : ℤ) : SubMulAction Sn (regularTop solidTorusCollar
    (hasEquivariantCharts_trivialRegular n)) :=
  sectionSubMulAction Sn (hasEquivariantCharts_regularTop solidTorusCollar
    (hasEquivariantCharts_trivialRegular n)) (solidTorusSection hn r).1

theorem isReduction_solidTorusQ (r : ℤ) :
    IsReduction Sn (fun y : solidTorusQ hn r => regularTopProj solidTorusCollar
      (hasEquivariantCharts_trivialRegular n) y)
      (regularTopProj solidTorusCollar (hasEquivariantCharts_trivialRegular n))
      (fun y : solidTorusQ hn r => (y : regularTop solidTorusCollar
        (hasEquivariantCharts_trivialRegular n))) :=
  isReduction_sectionSubMulAction_regularTop (orthogonalStabilizer_two_le_one hn)
    solidTorusCollar (hasEquivariantCharts_trivialRegular n)
    (isFiniteDimRealLieGroup_orthogonalGroup n) (isClosed_orthogonalStabilizer_two hn)
    (isClosed_orthogonalStabilizer_one hn) (solidTorusSection hn r)

/-- **The singular bundle `σᵣ = O(n)/O(n - 1) ×_S Qᵣ`** of the model `Y(ρ, τᵣ)` over `B`. -/
def solidTorusSingular (r : ℤ) :
    SpaceOver (fun b => solidTorusOrbitType n (solidTorusCollar.onI (b, 0)))
      (BalancedProduct Sn (Gn ⧸ Kn) (solidTorusQ hn r)) :=
  singularSpaceOver (orthogonalStabilizer_two_le_one hn) solidTorusCollar
    (isFiniteDimRealLieGroup_orthogonalGroup n) (isClosed_orthogonalStabilizer_two hn)
    (isClosed_orthogonalStabilizer_one hn) (isReduction_solidTorusQ hn r).hasEquivariantCharts
    (solidTorusOrbitType_boundary n)

theorem solidTorusSingular_proj (r : ℤ) (a : Gn ⧸ Kn) (q : solidTorusQ hn r) :
    (solidTorusSingular hn r).proj (BalancedProduct.mk Sn a q) =
      regularTopProj solidTorusCollar (hasEquivariantCharts_trivialRegular n) q :=
  singularSpaceOver_proj _ _ _ _ _ _ _ a q

/-- **The singular part of `Y(ρ, τᵣ)` is `σᵣ`.** -/
theorem singularPart_solidTorusModel_equivalent (r : ℤ) :
    ((solidTorusModel hn r).space.singularPart solidTorusCollar).Equivalent
      (solidTorusSingular hn r) := by
  have hf := isReduction_solidTorusQ hn r
  have hP := hasEquivariantCharts_trivialRegular n
  have := t2Space_normalizerQuotient (isClosed_orthogonalStabilizer_two hn)
  have := continuousSMul_regularSpace solidTorusCollar hP
  have := continuousSMul_singularSpace (orthogonalStabilizer_two_le_one hn) solidTorusCollar hP
    (isFiniteDimRealLieGroup_orthogonalGroup n) (isClosed_orthogonalStabilizer_two hn)
    (isClosed_orthogonalStabilizer_one hn) hf
  have := hP.continuousSMul
  have := t2Space_balancedProduct (E := TrivialPrincipal Nn solidTorusCollar.regular)
    (isClosed_orthogonalStabilizer_two hn)
  have := t2Space_singularSpace (orthogonalStabilizer_two_le_one hn) solidTorusCollar hP
    (isFiniteDimRealLieGroup_orthogonalGroup n) (isClosed_orthogonalStabilizer_two hn)
    (isClosed_orthogonalStabilizer_one hn) hf
  exact glueSpaceOver_singularPart_equivalent _
    (orbitType_segment_of_forall_ne solidTorusCollar (solidTorusOrbitType_interior n))

/-! ### The section `b ↦ e(1, c(b, 1))` of `P|B₁` -/

local notation "RT" => regularTop solidTorusCollar (hasEquivariantCharts_trivialRegular n)

variable (n) in
/-- The section `b ↦ (1, c(b, 1))` of `P|B₁` for `P = N × X₁`. -/
def solidTorusTop : C(SolidTorusBoundary, RT) :=
  topSection (c := solidTorusCollar) (hP := hasEquivariantCharts_trivialRegular n)
    TrivialPrincipal.homeomorph TrivialPrincipal.proj_homeomorph

theorem solidTorusSection_apply (r : ℤ) (b : SolidTorusBoundary) :
    (solidTorusSection hn r).1 b =
      BalancedProduct.mk Nn ((modelLineInv hn).comp (boundaryPow r) b) (solidTorusTop n b) :=
  rfl

theorem regularTopProj_smul_solidTorusTop (k : Nn) (b : SolidTorusBoundary) :
    regularTopProj solidTorusCollar (hasEquivariantCharts_trivialRegular n)
      (k • solidTorusTop n b) = b := by
  rw [(hasEquivariantCharts_regularTop solidTorusCollar
    (hasEquivariantCharts_trivialRegular n)).proj_smul]
  exact regularTopProj_topSection _ _ b

theorem modelLineInv_one : modelLineInv hn 1 = ((rotationClass hn 1 : Nn) : Nn ⧸ Sn) := by
  rw [← modelLineInv_sq, one_pow]

/-- **A section of `Q₀`**: `b ↦ R(1)⁻¹ (1, c(b, 1))`. -/
def solidTorusQZero (b : SolidTorusBoundary) : solidTorusQ hn 0 :=
  ⟨(rotationClass hn 1)⁻¹ • solidTorusTop n b, by
    change (solidTorusSection hn 0).1 (regularTopProj solidTorusCollar
      (hasEquivariantCharts_trivialRegular n) ((rotationClass hn 1)⁻¹ • solidTorusTop n b)) = _
    rw [regularTopProj_smul_solidTorusTop, solidTorusSection_apply, balancedProduct_mk_smul_right,
      inv_inv, ContinuousMap.comp_apply, boundaryPow_apply, zpow_zero, modelLineInv_one,
      MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]⟩

theorem continuous_solidTorusQZero : Continuous (solidTorusQZero hn) := by
  have := (hasEquivariantCharts_regularTop solidTorusCollar
    (hasEquivariantCharts_trivialRegular n)).continuousSMul
  exact ((continuous_const_smul _).comp (solidTorusTop n).continuous).subtype_mk _

theorem proj_solidTorusQZero (b : SolidTorusBoundary) :
    regularTopProj solidTorusCollar (hasEquivariantCharts_trivialRegular n)
      (solidTorusQZero hn b : RT) = b :=
  regularTopProj_smul_solidTorusTop _ b

/-! ### `σ₀` is trivial -/

local notation "Prod" => BalancedProduct (NormalizerQuotient (orthogonalStabilizer n 1))
  (orthogonalGroup (Fin n) ℝ ⧸ orthogonalStabilizer n 1)
  (TrivialPrincipal (NormalizerQuotient (orthogonalStabilizer n 1)) SolidTorusBoundary)

local notation "NK" => NormalizerQuotient (orthogonalStabilizer n 1)

theorem TrivialPrincipal.homeomorph_symm_smul {N Y : Type*} [Group N] [TopologicalSpace N]
    [TopologicalSpace Y] (l : N) (p : TrivialPrincipal N Y) :
    TrivialPrincipal.homeomorph.symm (l • p) =
      (l * (TrivialPrincipal.homeomorph.symm p).1, (TrivialPrincipal.homeomorph.symm p).2) :=
  rfl

/-- The map `(a, (l, b)) ↦ [l⁻¹ a, R(1)⁻¹(1, c(b, 1))]`. -/
def productToSingularFun (z : (Gn ⧸ Kn) × TrivialPrincipal NK SolidTorusBoundary) :
    BalancedProduct Sn (Gn ⧸ Kn) (solidTorusQ hn 0) :=
  BalancedProduct.mk Sn ((TrivialPrincipal.homeomorph.symm z.2).1⁻¹ • z.1)
    (solidTorusQZero hn (TrivialPrincipal.homeomorph.symm z.2).2)

theorem productToSingularFun_smul (l : NK)
    (z : (Gn ⧸ Kn) × TrivialPrincipal NK SolidTorusBoundary) :
    productToSingularFun hn (l • z) = productToSingularFun hn z := by
  rw [productToSingularFun, productToSingularFun, Prod.smul_fst, Prod.smul_snd,
    TrivialPrincipal.homeomorph_symm_smul, _root_.mul_inv_rev, mul_smul, inv_smul_smul]

/-- The map `G/K ×_{N(K)/K} (N(K)/K × B) → G/K ×_S Q₀`,
`[a, (l, b)] ↦ [l⁻¹ a, R(1)⁻¹(1, c(b, 1))]`. -/
def productToSingular : Prod → BalancedProduct Sn (Gn ⧸ Kn) (solidTorusQ hn 0) :=
  Quotient.lift (productToSingularFun hn) fun z z' h => by
    obtain ⟨l, hl⟩ := h
    rw [← hl]
    exact productToSingularFun_smul hn l z'

theorem continuous_productToSingular : Continuous (productToSingular hn) := by
  have hs : Continuous fun p : TrivialPrincipal (NormalizerQuotient (orthogonalStabilizer n 1))
      SolidTorusBoundary => TrivialPrincipal.homeomorph.symm p :=
    TrivialPrincipal.homeomorph.symm.continuous
  refine Continuous.quotient_lift (continuous_quotient_mk'.comp (X := (Gn ⧸ Kn) × _) ?_) _
  exact ((continuous_inv.comp (continuous_fst.comp (hs.comp continuous_snd))).smul
    continuous_fst).prodMk ((continuous_solidTorusQZero hn).comp
      (continuous_snd.comp (hs.comp continuous_snd)))

theorem productToSingular_smul (g : Gn) (z : Prod) :
    productToSingular hn (g • z) = g • productToSingular hn z := by
  induction z using Quotient.inductionOn with
  | h z =>
  obtain ⟨a, p⟩ := z
  change productToSingularFun hn (g • a, p) = g • productToSingularFun hn (a, p)
  have h := smul_comm g (((TrivialPrincipal.homeomorph.symm p).1)⁻¹ : NK) a
  unfold productToSingularFun
  rw [← h]
  rfl

include hn in
/-- **`σ₀` is trivial**: the singular part of `Y(ρ, τ₀)` is equivalent over `B` to the product
`O(n)/O(n - 1) × B`. -/
theorem singularBundleTrivial_solidTorusModel_zero :
    SingularBundleTrivial (solidTorusModel hn 0).space := by
  have hP := hasEquivariantCharts_trivialRegular n
  have hf := isReduction_solidTorusQ hn 0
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
  let F : EquivariantMap Gn Prod (BalancedProduct Sn (Gn ⧸ Kn) (solidTorusQ hn 0)) :=
    ⟨⟨productToSingular hn, continuous_productToSingular hn⟩, productToSingular_smul hn⟩
  suffices hF : ∀ z, (solidTorusSingular hn 0).proj (F z) =
      (trivialBundleSpaceOver Kn _ (solidTorusOrbitType_boundary n)).proj z from
    (singularPart_solidTorusModel_equivalent hn 0).trans
      (SpaceOver.equivalent_of_map _ _ F hF).symm
  intro z
  induction z using Quotient.inductionOn with
  | h z =>
  obtain ⟨a, p⟩ := z
  change (solidTorusSingular hn 0).proj (productToSingularFun hn (a, p)) =
    (trivialBundleSpaceOver Kn _ (solidTorusOrbitType_boundary n)).proj (BalancedProduct.mk NK a p)
  rw [productToSingularFun, solidTorusSingular_proj, trivialBundleSpaceOver_proj]
  exact proj_solidTorusQZero hn _

/-! ### The invariant of `σᵣ` -/

/-- The function `g K ↦ ⟪g e₀, e₀⟫` on `O(n)/O(n - 1)`. -/
def cosetInner : C(Gn ⧸ Kn, ℝ) :=
  ⟨Quotient.lift (fun g : Gn => ⟪g • sigmaE0 hn, sigmaE0 hn⟫) fun g g' h => by
      have hk : g⁻¹ * g' ∈ Kn := QuotientGroup.leftRel_apply.1 h
      change ⟪g • sigmaE0 hn, sigmaE0 hn⟫ = ⟪g' • sigmaE0 hn, sigmaE0 hn⟫
      rw [show g' = g * (g⁻¹ * g') by group, mul_smul, mem_one_smul_sigmaE0 hn hk],
    by
      have := continuousSMul_orthogonalGroup_euclideanSpace n
      exact Continuous.quotient_lift ((continuous_id.smul continuous_const).inner
        continuous_const) _⟩

theorem cosetInner_mk (g : Gn) : cosetInner hn (g : Gn ⧸ Kn) = ⟪g • sigmaE0 hn, sigmaE0 hn⟫ :=
  rfl

/-- `N(H)/H → S¹`, `[m] ↦ m e₀` (in the plane of `e₀, e₁`). -/
def normalizerFrame : Nn → Circle :=
  Quotient.lift (fun m => frameCoord hn m) fun m m' h => by
    obtain ⟨k, hk, rfl⟩ : ∃ k, k ∈ (orthogonalStabilizer n 2).subgroupOf
        (Subgroup.normalizer _) ∧ m' = m * k :=
      ⟨m⁻¹ * m', QuotientGroup.leftRel_apply.1 h, by group⟩
    exact (frameCoord_mul_mem_subgroupOf hn m hk).symm

theorem normalizerFrame_mk (m : Subgroup.normalizer (Hn : Set Gn)) :
    normalizerFrame hn (m : Nn) = frameCoord hn m :=
  rfl

theorem continuous_normalizerFrame : Continuous (normalizerFrame hn) :=
  Continuous.quotient_lift (continuous_frameCoord hn) _

theorem normalizerFrame_sq (k : Nn) : normalizerFrame hn k ^ 2 = normalizerLineCoord hn k := by
  induction k using QuotientGroup.induction_on with
  | H m => rfl

/-- The `N`-coordinate of `P|B₁ = N × B₁`. -/
abbrev solidTorusCoord : C(RT, Nn) :=
  topCoord (c := solidTorusCollar) (hP := hasEquivariantCharts_trivialRegular n)
    TrivialPrincipal.homeomorph

theorem solidTorusCoord_smul (k : Nn) (y : RT) :
    solidTorusCoord (n := n) (k • y) = k * solidTorusCoord y :=
  topCoord_smul _ TrivialPrincipal.homeomorph_mul k y

theorem normalizerFrame_mul_inv_of_mem (k : Nn) (s : Sn) :
    ∃ ε : ℝ, ε * ε = 1 ∧ (normalizerFrame hn ((s : Nn) * k)⁻¹ : ℂ) = ε * normalizerFrame hn k⁻¹ ∧
      ∀ g : Gn, cosetInner hn (s • (g : Gn ⧸ Kn)) = ε * cosetInner hn (g : Gn ⧸ Kn) := by
  obtain ⟨n₀, rfl⟩ := surjective_normalizerInfQuotientMk (orthogonalStabilizer_two_le_one hn) s
  set m₀ : Subgroup.normalizer (Hn : Set Gn) := ⟨n₀, (Subgroup.mem_inf.1 n₀.2).1⟩
  have hs : ((normalizerInfQuotientMk (orthogonalStabilizer_two_le_one hn) n₀ : Sn) : Nn) =
      (m₀ : Nn) := rfl
  induction k using QuotientGroup.induction_on with
  | H m =>
  rw [hs, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_inv,
    normalizerFrame_mk, normalizerFrame_mk, _root_.mul_inv_rev]
  have hinv : ∀ ε : ℝ, ε * ε = 1 → (m₀ : Gn) • sigmaE0 hn = ε • sigmaE0 hn →
      ((m₀⁻¹ : Subgroup.normalizer (Hn : Set Gn)) : Gn) • sigmaE0 hn = ε • sigmaE0 hn :=
    fun ε hε h => by
      rw [Subgroup.coe_inv, inv_smul_eq_iff, smul_comm, h, smul_smul, hε, one_smul]
  have hcos : ∀ ε : ℝ, ((m₀⁻¹ : Subgroup.normalizer (Hn : Set Gn)) : Gn) • sigmaE0 hn =
      ε • sigmaE0 hn → ∀ g : Gn, cosetInner hn
        (normalizerInfQuotientMk (orthogonalStabilizer_two_le_one hn) n₀ • (g : Gn ⧸ Kn)) =
        ε * cosetInner hn (g : Gn ⧸ Kn) := fun ε h g => by
    rw [normalizerInfQuotientMk_smul_target, cosetInner_mk, cosetInner_mk, mul_smul]
    change ⟪g • ((m₀⁻¹ : Subgroup.normalizer (Hn : Set Gn)) : Gn) • sigmaE0 hn, _⟫ = _
    rw [h, smul_comm, real_inner_smul_left]
  rcases smul_sigmaE0_eq_or_of_mem_normalizer hn m₀ (Subgroup.mem_inf.1 n₀.2).2 with h | h
  · have h' := hinv 1 (by norm_num) (by rw [h, one_smul])
    refine ⟨1, by norm_num, ?_, hcos 1 h'⟩
    rw [frameCoord_mul_of_mem hn (by rw [h', one_smul]), Complex.ofReal_one, one_mul]
  · have h' := hinv (-1) (by norm_num) (by rw [h, neg_one_smul])
    refine ⟨-1, by norm_num, ?_, hcos (-1) h'⟩
    rw [frameCoord_mul_of_neg hn (by rw [h', neg_one_smul]), Circle.coe_neg]
    push_cast
    ring

/-- The function `(g K, (k, x)) ↦ ⟪g e₀, e₀⟫ · k⁻¹ e₀` on `O(n)/O(n - 1) × Qᵣ`. -/
def singularInvariantFun (r : ℤ) (z : (Gn ⧸ Kn) × solidTorusQ hn r) : ℂ :=
  (cosetInner hn z.1 : ℂ) * (normalizerFrame hn (solidTorusCoord (z.2 : RT))⁻¹ : ℂ)

theorem singularInvariantFun_smul (r : ℤ) (s : Sn) (g : Gn) (q : solidTorusQ hn r) :
    singularInvariantFun hn r (s • (g : Gn ⧸ Kn), s • q) =
      singularInvariantFun hn r ((g : Gn ⧸ Kn), q) := by
  obtain ⟨ε, hε, hk, hg⟩ := normalizerFrame_mul_inv_of_mem hn (solidTorusCoord (q : RT)) s
  have hε' : (ε : ℂ) * (ε : ℂ) = 1 := by rw [← Complex.ofReal_mul, hε, Complex.ofReal_one]
  show (cosetInner hn (s • (g : Gn ⧸ Kn)) : ℂ) *
      (normalizerFrame hn (solidTorusCoord ((s : Nn) • (q : RT)))⁻¹ : ℂ) =
    (cosetInner hn (g : Gn ⧸ Kn) : ℂ) * (normalizerFrame hn (solidTorusCoord (q : RT))⁻¹ : ℂ)
  rw [solidTorusCoord_smul, hk, hg]
  push_cast
  linear_combination ((cosetInner hn (g : Gn ⧸ Kn) : ℂ) *
    (normalizerFrame hn (solidTorusCoord (q : RT))⁻¹ : ℂ)) * hε'

/-- **The invariant `[g K, (k, x)] ↦ ⟪g e₀, e₀⟫ · k⁻¹ e₀`** on `σᵣ = O(n)/O(n - 1) ×_S Qᵣ`. -/
def singularInvariant (r : ℤ) : BalancedProduct Sn (Gn ⧸ Kn) (solidTorusQ hn r) → ℂ :=
  Quotient.lift (singularInvariantFun hn r) fun z z' h => by
    obtain ⟨s, hs⟩ := h
    rw [← hs]
    obtain ⟨a, q⟩ := z'
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
    exact singularInvariantFun_smul hn r s g q

theorem singularInvariant_mk (r : ℤ) (a : Gn ⧸ Kn) (q : solidTorusQ hn r) :
    singularInvariant hn r (BalancedProduct.mk Sn a q) =
      (cosetInner hn a : ℂ) * (normalizerFrame hn (solidTorusCoord (q : RT))⁻¹ : ℂ) :=
  rfl

theorem continuous_singularInvariant (r : ℤ) : Continuous (singularInvariant hn r) :=
  Continuous.quotient_lift ((Complex.continuous_ofReal.comp ((cosetInner hn).continuous.comp
    continuous_fst)).mul (continuous_subtype_val.comp ((continuous_normalizerFrame hn).comp
      (continuous_inv.comp ((solidTorusCoord (n := n)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)))))) _

end TopComb
