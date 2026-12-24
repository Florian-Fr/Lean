module

public import TopComb.TransformationGroups.ExercisesVOneSingular

/-!
# Exercise V.1: the spaces with trivial regular bundle

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Exercise V.1 (p. 293).

* `TopComb.not_singularBundleTrivial_solidTorusModel_one`: the singular bundle
  `σ₁ = O(n)/O(n - 1) ×_S Q₁` of the model `Y(ρ, τ₁)` (`TopComb.solidTorusModel`) is not trivial.
  On the `O(n - 1)`-fixed points of `σ₁` the square of `TopComb.singularInvariant` is
  `(y, z) ↦ z`, which has no continuous square root on `S² × S¹`.
* `TopComb.equivalent_solidTorusModel_iff`: an `O(n)`-space over `D³ × S¹` with trivial regular
  bundle is equivalent to `Y(ρ, τ₀)` exactly when its singular bundle is trivial, and to
  `Y(ρ, τ₁)` otherwise.
-/

@[expose] public section

noncomputable section

open Set Function MulAction Metric Topology Matrix unitInterval TauCeti

open scoped RealInnerProductSpace TopComb.SecondClassification

namespace TopComb

attribute [local instance] balancedProductSMulLeft

variable {n : ℕ} (hn : 2 ≤ n)

local notation "Gn" => orthogonalGroup (Fin n) ℝ
local notation "Kn" => orthogonalStabilizer n 1
local notation "Nn" => NormalizerQuotient (orthogonalStabilizer n 2)
local notation "NK" => NormalizerQuotient (orthogonalStabilizer n 1)
local notation "Sn" => normalizerInfQuotient (orthogonalStabilizer_two_le_one hn)
local notation "RT" => regularTop solidTorusCollar (hasEquivariantCharts_trivialRegular n)
local notation "Prod" => BalancedProduct (NormalizerQuotient (orthogonalStabilizer n 1))
  (orthogonalGroup (Fin n) ℝ ⧸ orthogonalStabilizer n 1)
  (TrivialPrincipal (NormalizerQuotient (orthogonalStabilizer n 1)) SolidTorusBoundary)

/-- **Points of `Qᵣ`**: over `b`, the coordinate `k` of `(k, c(b, 1)) ∈ Qᵣ` has `[k⁻¹] = τᵣ(b)`,
which in `N ⧸ S ≅ S¹` is `zʳ` for `b = (y, z)`. -/
theorem modelLineInv_boundaryPow_eq (r : ℤ) (y : solidTorusQ hn r) :
    (modelLineInv hn).comp (boundaryPow r)
        (regularTopProj solidTorusCollar (hasEquivariantCharts_trivialRegular n) (y : RT)) =
      (solidTorusCoord (y : RT))⁻¹ • ((1 : Nn) : Nn ⧸ Sn) := by
  set E := sectionMapEquiv (orthogonalStabilizer_two_le_one hn) (c := solidTorusCollar)
    (hP := hasEquivariantCharts_trivialRegular n) TrivialPrincipal.homeomorph
    TrivialPrincipal.homeomorph_mul TrivialPrincipal.proj_homeomorph
  have h1 : E (solidTorusSection hn r) = (modelLineInv hn).comp (boundaryPow r) :=
    E.apply_symm_apply _
  have hy : (solidTorusSection hn r).1 (regularTopProj solidTorusCollar
      (hasEquivariantCharts_trivialRegular n) (y : RT)) =
      BalancedProduct.mk Nn ((1 : Nn) : Nn ⧸ Sn) (y : RT) := y.2
  rw [← h1, sectionMapEquiv_apply, hy, etaCoord_mk]

theorem normalizerFrame_sq_of_mem (y : solidTorusQ hn 1) :
    ((normalizerFrame hn (solidTorusCoord (y : RT))⁻¹ : ℂ)) ^ 2 =
      ((regularTopProj solidTorusCollar (hasEquivariantCharts_trivialRegular n) (y : RT)).2 :
        ℂ) := by
  have h := congrArg (planeLineCoord hn) (modelLineInv_boundaryPow_eq hn 1 y)
  rw [ContinuousMap.comp_apply, planeLineCoord_lineInv, boundaryPow_apply, zpow_one,
    MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, planeLineCoord_mk, ← normalizerFrame_sq] at h
  rw [h, Circle.coe_pow]

include hn in
/-- A vector fixed by `O(n - 1)` is a multiple of `e₀`; a unit vector is `± e₀`. -/
theorem inner_sq_of_fixed {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    (h : ∀ A ∈ Kn, A • v = v) : ⟪v, sigmaE0 hn⟫ * ⟪v, sigmaE0 hn⟫ = 1 := by
  have hv' := eq_of_forall_orthogonalStabilizer_one hn h
  rw [hv', norm_smul, norm_sigmaE0, mul_one, Real.norm_eq_abs] at hv
  rw [real_inner_comm, ← abs_mul_abs_self, hv, one_mul]

theorem smul_mk_one_solidTorusQ (g : Gn) (q : solidTorusQ hn 1) :
    g • BalancedProduct.mk Sn ((1 : Gn) : Gn ⧸ Kn) q = BalancedProduct.mk Sn (g : Gn ⧸ Kn) q := by
  change BalancedProduct.mk Sn (g • ((1 : Gn) : Gn ⧸ Kn)) q = _
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]

theorem conj_smul_eq_of_smul_eq {g A : Gn}
    {z : BalancedProduct Sn (Gn ⧸ Kn) (solidTorusQ hn 1)}
    (h : A • g • z = g • z) : (g⁻¹ * A * g) • z = z := by
  rw [mul_smul, mul_smul, h, inv_smul_smul]

theorem smul_sigmaE0_fixed_of_fixed (g : Gn) (q : solidTorusQ hn 1)
    (hz : ∀ A ∈ Kn, A • (BalancedProduct.mk Sn (g : Gn ⧸ Kn) q) =
      BalancedProduct.mk Sn (g : Gn ⧸ Kn) q) (A : Gn) (hA : A ∈ Kn) :
    A • g • sigmaE0 hn = g • sigmaE0 hn := by
  have hR := (isReduction_solidTorusQ hn 1).hasEquivariantCharts
  have h3 : A • g • BalancedProduct.mk Sn ((1 : Gn) : Gn ⧸ Kn) q =
      g • BalancedProduct.mk Sn ((1 : Gn) : Gn ⧸ Kn) q := by
    rw [smul_mk_one_solidTorusQ]
    exact hz A hA
  have hst : g⁻¹ * A * g ∈ stabilizer Gn (BalancedProduct.mk Sn ((1 : Gn) : Gn ⧸ Kn) q) :=
    mem_stabilizer_iff.2 (conj_smul_eq_of_smul_eq hn h3)
  rw [stabilizer_balancedProduct_mk_one hR q] at hst
  have h := mem_one_smul_sigmaE0 hn hst
  rw [mul_smul, mul_smul, inv_smul_eq_iff] at h
  exact h

theorem mul_sq_eq_of_sq_eq_one {c f w : ℂ} (hc : c ^ 2 = 1) (hf : f ^ 2 = w) :
    (c * f) ^ 2 = w := by
  rw [mul_pow, hc, one_mul, hf]

/-- **On `O(n - 1)`-fixed points of `σ₁`, the square of the invariant is `(y, z) ↦ z`.** -/
theorem singularInvariant_sq_of_fixed (z : BalancedProduct Sn (Gn ⧸ Kn) (solidTorusQ hn 1))
    (hz : ∀ A ∈ Kn, A • z = z) :
    singularInvariant hn 1 z ^ 2 = (((solidTorusSingular hn 1).proj z).2 : ℂ) := by
  induction z using Quotient.inductionOn with
  | h z =>
  obtain ⟨a, q⟩ := z
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
  have hfix := smul_sigmaE0_fixed_of_fixed hn g q hz
  have hc := inner_sq_of_fixed hn (v := g • sigmaE0 hn)
    (by rw [norm_orthogonalGroup_smul, norm_sigmaE0]) hfix
  have hc' : (cosetInner hn (g : Gn ⧸ Kn) : ℂ) ^ 2 = 1 := by
    rw [sq, ← Complex.ofReal_mul, cosetInner_mk, hc, Complex.ofReal_one]
  change (singularInvariantFun hn 1 ((g : Gn ⧸ Kn), q)) ^ 2 =
    (((solidTorusSingular hn 1).proj (BalancedProduct.mk Sn (g : Gn ⧸ Kn) q)).2 : ℂ)
  rw [solidTorusSingular_proj]
  show ((cosetInner hn (g : Gn ⧸ Kn) : ℂ) *
      (normalizerFrame hn (solidTorusCoord (q : RT))⁻¹ : ℂ)) ^ 2 =
    ((regularTopProj solidTorusCollar (hasEquivariantCharts_trivialRegular n) (q : RT)).2 : ℂ)
  exact mul_sq_eq_of_sq_eq_one hc' (normalizerFrame_sq_of_mem hn q)

/-- The section `b ↦ [e K, (1, b)]` of the product `O(n)/O(n - 1) × B`. -/
def productSection (b : SolidTorusBoundary) : Prod :=
  BalancedProduct.mk NK ((1 : Gn) : Gn ⧸ Kn) (TrivialPrincipal.homeomorph (1, b))

theorem continuous_productSection : Continuous (productSection (n := n)) :=
  continuous_quotient_mk'.comp (continuous_const.prodMk
    (TrivialPrincipal.homeomorph.continuous.comp (continuous_const.prodMk continuous_id)))

theorem smul_productSection (b : SolidTorusBoundary) (A : Gn) (hA : A ∈ Kn) :
    A • productSection (n := n) b = productSection b := by
  have h : A • ((1 : Gn) : Gn ⧸ Kn) = ((1 : Gn) : Gn ⧸ Kn) := by
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
    exact QuotientGroup.eq.2 (by rw [mul_one]; exact Subgroup.inv_mem _ hA)
  exact congrArg (fun a => (BalancedProduct.mk NK a
    (TrivialPrincipal.homeomorph ((1 : NK), b)) : Prod)) h

include hn in
/-- **`σ₁` is not trivial**: the singular part of `Y(ρ, τ₁)` is not equivalent over `B` to the
product `O(n)/O(n - 1) × B`. A trivialization would give an `O(n - 1)`-fixed section of `σ₁`, on
which the square of `TopComb.singularInvariant` is `(y, z) ↦ z`: a continuous square root of the
identity of `S¹`, which has odd degree. -/
theorem not_singularBundleTrivial_solidTorusModel_one :
    ¬ SingularBundleTrivial (solidTorusModel hn 1).space := by
  intro h
  obtain ⟨θ, hθ⟩ := h.symm.trans (singularPart_solidTorusModel_equivalent hn 1)
  let ψ : SolidTorusBoundary → ℂ := fun b => singularInvariant hn 1 (θ (productSection b))
  have hψc : Continuous ψ := (continuous_singularInvariant hn 1).comp
    (θ.continuous.comp (continuous_productSection (n := n)))
  have hψ2 : ∀ b, ψ b ^ 2 = (b.2 : ℂ) := by
    intro b
    have hfix : ∀ A ∈ Kn, A • θ (productSection b) = θ (productSection b) := fun A hA =>
      (θ.map_smul A _).symm.trans (congrArg θ (smul_productSection b A hA))
    rw [singularInvariant_sq_of_fixed hn _ hfix, hθ]
    rw [productSection, trivialBundleSpaceOver_proj, TrivialPrincipal.proj_homeomorph]
  have hψn : ∀ b, ψ b ∈ Submonoid.unitSphere ℂ := fun b => by
    have h1 : ‖ψ b‖ ^ 2 = 1 := by
      rw [← norm_pow, hψ2, Circle.norm_coe]
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm]
    nlinarith [norm_nonneg (ψ b)]
  let u : C(SolidTorusBoundary, Circle) := ⟨fun b => ⟨ψ b, hψn b⟩, hψc.subtype_mk _⟩
  have hu : u * u = boundaryPow 1 := by
    ext1 b
    apply Circle.ext
    rw [ContinuousMap.mul_apply, Circle.coe_mul, boundaryPow_apply, zpow_one, ← sq]
    exact hψ2 b
  have hdeg := circleDegree_comp_boundaryCircle_mul u u
  rw [hu, circleDegree_boundaryPow] at hdeg
  omega

/-! ### The spaces with trivial regular bundle -/

section Classification

variable {W W' : Type} [TopologicalSpace W] [MulAction (orthogonalGroup (Fin n) ℝ) W]
  [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W] [T2Space W]
  [TopologicalSpace W'] [MulAction (orthogonalGroup (Fin n) ℝ) W']
  [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W'] [T2Space W']

omit [T2Space W] [T2Space W'] in
/-- **Triviality of `σ` is invariant under equivalence over `D³ × S¹`.** -/
theorem SingularBundleTrivial.of_equivalent {s : SpaceOver (solidTorusOrbitType n) W}
    {s' : SpaceOver (solidTorusOrbitType n) W'} (h : s.Equivalent s')
    (hs : SingularBundleTrivial s') : SingularBundleTrivial s :=
  (h.restrictAlong _).trans hs

omit [T2Space W] [T2Space W'] in
/-- **Triviality of `ρ` is invariant under equivalence over `D³ × S¹`.** -/
theorem RegularBundleTrivial.of_equivalent {s : SpaceOver (solidTorusOrbitType n) W}
    {s' : SpaceOver (solidTorusOrbitType n) W'} (h : s.Equivalent s')
    (hs : RegularBundleTrivial s') : RegularBundleTrivial s :=
  (h.restrict _).trans hs

include hn in
/-- **The models `Y(ρ, τ₀)` and `Y(ρ, τ₁)` are not equivalent** over `D³ × S¹`. -/
theorem not_equivalent_solidTorusModel_zero_one :
    ¬ (solidTorusModel hn 0).space.Equivalent (solidTorusModel hn 1).space := fun h =>
  not_singularBundleTrivial_solidTorusModel_one hn
    ((singularBundleTrivial_solidTorusModel_zero hn).of_equivalent h.symm)

include hn in
/-- **The `O(n)`-spaces over `D³ × S¹` with trivial regular bundle** (Bredon, *Introduction to
Compact Transformation Groups*, Exercise V.1 (p. 293), the half with `ρ` trivial). For
`2 ≤ n`, an `O(n)`-space over `D³ × S¹` with orbit type `O(n)/O(n - 1)` over `S² × S¹`,
`O(n)/O(n - 2)` over the interior, and trivial regular bundle `ρ` is equivalent over `D³ × S¹` to
`Y(ρ, τ₀)` exactly when its singular bundle `σ` is trivial, and to `Y(ρ, τ₁)` exactly when `σ` is
not trivial; both models have trivial `ρ`, and they are not equivalent. -/
theorem equivalent_solidTorusModel_iff {s : SpaceOver (solidTorusOrbitType n) W}
    (h : RegularBundleTrivial s) :
    (s.Equivalent (solidTorusModel hn 0).space ↔ SingularBundleTrivial s) ∧
      (s.Equivalent (solidTorusModel hn 1).space ↔ ¬ SingularBundleTrivial s) := by
  have h0 := singularBundleTrivial_solidTorusModel_zero hn
  have h1 := not_singularBundleTrivial_solidTorusModel_one hn
  refine ⟨⟨fun he => h0.of_equivalent he, fun hs => ?_⟩,
    ⟨fun he hs => h1 (hs.of_equivalent he.symm), fun hs => ?_⟩⟩
  · rcases equivalent_or_of_regularBundleTrivial hn h with he | he
    · exact he
    · exact absurd (hs.of_equivalent he.symm) h1
  · rcases equivalent_or_of_regularBundleTrivial hn h with he | he
    · exact absurd (h0.of_equivalent he) hs
    · exact he

end Classification

end TopComb
