module

public import SymRestr.Lib.SignedCount.Defs
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Extension of equivariant maps by normalization

Let `ν (z)_j = z_j / |z_j|` on the set `U ⊂ (ℂⁿ)ᴶ` where no `z_j` vanishes. For an equivariant map
`F` on the product `S` of the unit spheres the map `F ∘ ν` on `U` satisfies
`F (ν (c z))_l = ∏_j (c_j / |c_j|)^{w_l j} F (ν z)_l` for all `c ∈ (ℂ ∖ 0)ᴶ`. Hence its zeros and
their signs do not change under the action of `(ℂ ∖ 0)ᴶ`.

* `SymRestr.normalize`, `SymRestr.IsTorusEquivariant.normalize_smul`;
* `SymRestr.exists_hasFDerivAt_normalize`: at a point `c z` for a zero `z ∈ S` of `F`, the map
  `F ∘ ν` has a derivative `A`, and `v ↦ (A v, (⟨a_j, v_j⟩)_j)` has the orientation sign
  `SymRestr.zeroSign F z` for all vectors `a_j` with `⟨a_j, z_j⟩ ≠ 0`;
* `SymRestr.zeroSign_smul`: the sign of a zero is constant on the torus orbits;
* `SymRestr.isNondegenerateZero_of_injective`: a criterion for nondegeneracy;
* `SymRestr.zeroSign_eq_of_ker`: computation of the sign with another complex linear map in place of
  `(⟨z_j, ·⟩)_j`, if `DF(z)` vanishes on `⨁ ℂ z_j`.
-/

@[expose] public section

noncomputable section

open Module Topology Filter
open scoped InnerProductSpace

namespace SymRestr

variable {J ι : Type*} {n : ℕ}

local notation "𝔼" n => EuclideanSpace ℂ (Fin n)

/-- `ν (z)_j = z_j / |z_j|`. -/
def normalize (z : J → EuclideanSpace ℂ (Fin n)) : J → EuclideanSpace ℂ (Fin n) :=
  fun j ↦ ((‖z j‖⁻¹ : ℝ) : ℂ) • z j

theorem normalize_mem {z : J → 𝔼 n} (hz : ∀ j, z j ≠ 0) :
    normalize z ∈ unitSpheres J n := fun j ↦ by
  rw [normalize, norm_smul, Complex.norm_real, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (hz j))]

theorem ne_zero_of_mem_unitSpheres {z : J → 𝔼 n} (hz : z ∈ unitSpheres J n) (j : J) : z j ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [hz j]; exact one_ne_zero)

theorem normalize_eq_self {z : J → 𝔼 n} (hz : z ∈ unitSpheres J n) : normalize z = z :=
  funext fun j ↦ by simp [normalize, hz j]

/-- The phase `c / |c|` of a nonzero complex number. -/
def phase (c : ℂ) (hc : c ≠ 0) : Circle :=
  ⟨c / ‖c‖, mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hc)])⟩

theorem coe_phase (c : ℂ) (hc : c ≠ 0) : (phase c hc : ℂ) = c / ‖c‖ := rfl

theorem normalize_smul {c : J → ℂ} (hc : ∀ j, c j ≠ 0) (z : J → 𝔼 n) :
    normalize (c • z) = (fun j ↦ phase (c j) (hc j)) • normalize z := by
  funext j
  simp only [normalize, Pi.smul_apply', Circle.smul_def, coe_phase, norm_smul, smul_smul]
  congr 1
  push_cast
  rw [mul_inv]
  ring

theorem IsTorusEquivariant.normalize_smul [Fintype J] {w : ι → J → ℤ} {F : (J → 𝔼 n) → ι → ℂ}
    (hF : IsTorusEquivariant w F) {c : J → ℂ} (hc : ∀ j, c j ≠ 0) {z : J → 𝔼 n} (hz : ∀ j, z j ≠ 0)
    (l : ι) :
    F (normalize (c • z)) l = (∏ j, (c j / ‖c j‖) ^ w l j) * F (normalize z) l := by
  rw [SymRestr.normalize_smul hc, hF _ _ (normalize_mem hz)]
  rfl

theorem prod_phase_ne_zero [Fintype J] (w : J → ℤ) {c : J → ℂ} (hc : ∀ j, c j ≠ 0) :
    ∏ j, (c j / ‖c j‖) ^ w j ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun j _ ↦ zpow_ne_zero _ (Circle.coe_ne_zero (phase (c j) (hc j)))

/-- The zeros of `F ∘ ν` are invariant under the action of `(ℂ ∖ 0)ᴶ`. -/
theorem IsTorusEquivariant.normalize_smul_eq_zero [Fintype J] {w : ι → J → ℤ}
    {F : (J → 𝔼 n) → ι → ℂ} (hF : IsTorusEquivariant w F) {c : J → ℂ} (hc : ∀ j, c j ≠ 0)
    {z : J → 𝔼 n} (hz : ∀ j, z j ≠ 0) : F (normalize (c • z)) = 0 ↔ F (normalize z) = 0 := by
  simp only [funext_iff, hF.normalize_smul hc hz, Pi.zero_apply, mul_eq_zero,
    prod_phase_ne_zero _ hc, false_or]

/-! ### Derivatives -/

/-- The derivative of the norm of a complex inner product space, as a real linear map. -/
theorem hasFDerivAt_norm_complex {x : 𝔼 n} (hx : x ≠ 0) :
    HasFDerivAt (fun y : 𝔼 n ↦ ‖y‖)
      (‖x‖⁻¹ • (Complex.reCLM ∘L (innerSL ℂ x).restrictScalars ℝ)) x := by
  have h1 : HasFDerivAt (fun y : 𝔼 n ↦ ‖y‖ ^ 2)
      ((2 : ℝ) • (Complex.reCLM ∘L (innerSL ℂ x).restrictScalars ℝ)) x := by
    have h := Complex.reCLM.hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).inner ℂ (hasFDerivAt_id (𝕜 := ℝ) x))
    refine (h.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)).congr_fderiv ?_
    · exact (inner_self_eq_norm_sq (𝕜 := ℂ) y).symm
    · ext v
      simpa [two_mul] using inner_re_symm (𝕜 := ℂ) v x
  have h2 := h1.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.2 hx))
  refine (h2.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)).congr_fderiv ?_
  · exact (Real.sqrt_sq (norm_nonneg y)).symm
  · rw [Real.sqrt_sq (norm_nonneg x), smul_smul]
    congr 1
    field_simp

variable [Fintype J]

theorem differentiableAt_normalize {z : J → 𝔼 n} (hz : ∀ j, z j ≠ 0) :
    DifferentiableAt ℝ (normalize : (J → 𝔼 n) → J → 𝔼 n) z := by
  refine differentiableAt_pi.2 fun j ↦ ?_
  have h0 : DifferentiableAt ℝ (fun y : J → 𝔼 n ↦ y j) z := differentiableAt_apply j z
  have h1 : DifferentiableAt ℝ (fun y : J → 𝔼 n ↦ ‖y j‖⁻¹) z :=
    ((hasFDerivAt_norm_complex (hz j)).differentiableAt.comp z h0).inv (norm_ne_zero_iff.2 (hz j))
  exact (Complex.ofRealCLM.differentiableAt.comp z h1).smul h0

/-- At a point `z` of the product of the spheres, the derivative of `ν` is
`v ↦ (v_j - Re ⟨z_j, v_j⟩ z_j)_j`. -/
theorem fderiv_normalize {z : J → 𝔼 n} (hz : z ∈ unitSpheres J n) (v : J → 𝔼 n) (j : J) :
    fderiv ℝ (normalize : (J → 𝔼 n) → J → 𝔼 n) z v j =
      v j - (((⟪z j, v j⟫_ℂ).re : ℝ) : ℂ) • z j := by
  have hz0 := ne_zero_of_mem_unitSpheres hz j
  have h0 : HasFDerivAt (fun y : J → 𝔼 n ↦ y j) (ContinuousLinearMap.proj (R := ℝ) j) z :=
    hasFDerivAt_apply j z
  have h1 : HasFDerivAt (fun y : J → 𝔼 n ↦ ‖y j‖⁻¹) _ z :=
    ((hasDerivAt_inv (norm_ne_zero_iff.2 hz0)).comp_hasFDerivAt z
      ((hasFDerivAt_norm_complex hz0).comp z h0))
  have h2 := (Complex.ofRealCLM.hasFDerivAt.comp z h1).smul h0
  have h3 := (hasFDerivAt_pi'.1 (differentiableAt_normalize (ne_zero_of_mem_unitSpheres hz)
    ).hasFDerivAt j).unique h2
  have h4 := DFunLike.congr_fun h3 v
  refine h4.trans ?_
  simp [hz j, sub_eq_add_neg]

/-- The subspace `⨁ ℂ z_j` of `(ℂⁿ)ᴶ`. -/
def lineSum (z : J → 𝔼 n) : Submodule ℂ (J → 𝔼 n) :=
  LinearMap.range (LinearMap.pi fun j ↦ (LinearMap.toSpanSingleton ℂ (𝔼 n) (z j)) ∘ₗ
    LinearMap.proj j : (J → ℂ) →ₗ[ℂ] J → 𝔼 n)

omit [Fintype J] in
theorem mem_lineSum {z v : J → 𝔼 n} : v ∈ lineSum z ↔ ∃ c : J → ℂ, c • z = v := Iff.rfl

omit [Fintype J] in
theorem radialMap_bijective {a z : J → 𝔼 n} (h : ∀ j, ⟪a j, z j⟫_ℂ ≠ 0) :
    Function.Bijective ((radialMap a).domRestrict (lineSum z)) := by
  have key (c : J → ℂ) (j : J) : radialMap a (c • z) j = c j * ⟪a j, z j⟫_ℂ := by
    rw [radialMap_apply, Pi.smul_apply', inner_smul_right]
  refine ⟨(injective_iff_map_eq_zero _).2 ?_, fun b ↦ ?_⟩
  · rintro ⟨_, c, rfl⟩ hx
    refine Subtype.ext (funext fun j ↦ ?_)
    have h1 := (key c j).symm.trans (congrFun hx j)
    have h2 : c j = 0 := (mul_eq_zero.1 h1).resolve_right (h j)
    change c j • z j = 0
    rw [h2, zero_smul]
  · refine ⟨⟨(fun j ↦ b j / ⟪a j, z j⟫_ℂ) • z, _, rfl⟩, funext fun j ↦ ?_⟩
    exact (key _ j).trans (div_mul_cancel₀ _ (h j))

/-- The derivative of a map vanishes on `⨁ ℂ z_j` if the map is zero on all `c z`. -/
theorem fderiv_eq_zero_of_lineSum {G : (J → 𝔼 n) → ι → ℂ} {A : (J → 𝔼 n) →L[ℝ] (ι → ℂ)}
    [Fintype ι] {z : J → 𝔼 n} (hA : HasFDerivAt G A z)
    (h : ∀ c : J → ℂ, (∀ j, c j ≠ 0) → G (c • z) = 0) : ∀ v ∈ lineSum z, A v = 0 := by
  rintro _ ⟨c, rfl⟩
  change A (c • z) = 0
  have h1 : HasDerivAt (fun t : ℝ ↦ z + t • (c • z)) (c • z) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const (c • z)).const_add z
    rwa [one_smul] at h
  have h2 : HasDerivAt (fun t : ℝ ↦ G (z + t • (c • z))) (A (c • z)) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hA) h1
  refine h2.unique ((hasDerivAt_const (0 : ℝ) (0 : ι → ℂ)).congr_of_eventuallyEq ?_)
  have h3 : ∀ᶠ t : ℝ in 𝓝 0, ∀ j, 1 + (t : ℂ) * c j ≠ 0 := by
    refine eventually_all.2 fun j ↦ ContinuousAt.eventually_ne (by fun_prop) (by simp)
  filter_upwards [h3] with t ht
  have h4 : z + t • (c • z) = (fun j ↦ 1 + (t : ℂ) * c j) • z := funext fun j ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, Pi.smul_apply', add_smul, one_smul, mul_smul,
      Complex.coe_smul]
  rw [h4, h _ ht]

variable [Fintype ι]

/-- The derivative of `F ∘ ν` at a point of `S` differs from the derivative of `F` by a real linear
function of `(⟨z_j, ·⟩)_j`. -/
theorem orientSign_fderiv_normalize {F : (J → 𝔼 n) → ι → ℂ} {z : J → 𝔼 n}
    (hz : z ∈ unitSpheres J n) :
    orientSign ((((fderiv ℝ F z) ∘L fderiv ℝ normalize z).toLinearMap).prod
      ((radialMap z).restrictScalars ℝ)) = zeroSign F z := by
  let N : (J → ℂ) →ₗ[ℝ] (ι → ℂ) := (fderiv ℝ F z).toLinearMap ∘ₗ LinearMap.pi fun j ↦
    -(((LinearMap.toSpanSingleton ℂ (𝔼 n) (z j)).restrictScalars ℝ) ∘ₗ
      Complex.ofRealCLM.toLinearMap ∘ₗ Complex.reCLM.toLinearMap ∘ₗ LinearMap.proj j)
  have h : ((fderiv ℝ F z) ∘L fderiv ℝ normalize z).toLinearMap =
      (fderiv ℝ F z).toLinearMap + N ∘ₗ (radialMap z).restrictScalars ℝ := by
    refine LinearMap.ext fun v ↦ ?_
    change fderiv ℝ F z (fderiv ℝ normalize z v) = fderiv ℝ F z v + fderiv ℝ F z _
    rw [← map_add]
    congr 1
    funext j
    rw [fderiv_normalize hz]
    exact sub_eq_add_neg _ _
  rw [h, orientSign_add_comp_prod]
  rfl

/-- **The sign at the points `c z`.** Let `F` be equivariant, let `z ∈ S` be a zero of `F`, and let
`F` be differentiable at `z`. If `c_j ≠ 0` and `⟨a_j, z_j⟩ ≠ 0` for all `j`, then `F ∘ ν` has a
derivative `A` at `c z`, and the sign of `v ↦ (A v, (⟨a_j, v_j⟩)_j)` is the sign of the zero `z`. -/
theorem exists_hasFDerivAt_normalize {w : ι → J → ℤ} {F : (J → 𝔼 n) → ι → ℂ}
    (hF : IsTorusEquivariant w F) {z : J → 𝔼 n} (hz : z ∈ unitSpheres J n) (h0 : F z = 0)
    (hd : DifferentiableAt ℝ F z) {c : J → ℂ} (hc : ∀ j, c j ≠ 0) {a : J → 𝔼 n}
    (ha : ∀ j, ⟪a j, z j⟫_ℂ ≠ 0) :
    ∃ A : (J → 𝔼 n) →L[ℝ] (ι → ℂ), HasFDerivAt (F ∘ normalize) A (c • z) ∧
      orientSign (A.toLinearMap.prod ((radialMap a).restrictScalars ℝ)) = zeroSign F z := by
  have hz0 := ne_zero_of_mem_unitSpheres hz
  -- multiplication by `c` on the source, and by the characters on the target
  let μ : (J → 𝔼 n) ≃ₗ[ℂ] (J → 𝔼 n) :=
    LinearEquiv.piCongrRight fun j ↦ LinearEquiv.smulOfNeZero ℂ (𝔼 n) (c j) (hc j)
  have hμ (v) : μ v = c • v := rfl
  let P : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ) := LinearEquiv.piCongrRight fun l ↦
    LinearEquiv.smulOfNeZero ℂ ℂ (∏ j, (c j / ‖c j‖) ^ w l j) (prod_phase_ne_zero _ hc)
  let A₀ : (J → 𝔼 n) →L[ℝ] (ι → ℂ) := (fderiv ℝ F z) ∘L fderiv ℝ normalize z
  have hA₀ : HasFDerivAt (F ∘ normalize) A₀ z :=
    HasFDerivAt.comp z ((normalize_eq_self hz).symm ▸ hd.hasFDerivAt)
      (differentiableAt_normalize hz0).hasFDerivAt
  let μ' : (J → 𝔼 n) →L[ℝ] (J → 𝔼 n) :=
    ((μ.symm : (J → 𝔼 n) →ₗ[ℂ] (J → 𝔼 n)).restrictScalars ℝ).toContinuousLinearMap
  let P' : (ι → ℂ) →L[ℝ] (ι → ℂ) :=
    ((P : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)).restrictScalars ℝ).toContinuousLinearMap
  have hμz : μ' (c • z) = z := μ.symm_apply_apply z
  refine ⟨P' ∘L A₀ ∘L μ', ?_, ?_⟩
  · refine (P'.hasFDerivAt.comp (c • z) (HasFDerivAt.comp (c • z) (hμz.symm ▸ hA₀)
      μ'.hasFDerivAt)).congr_of_eventuallyEq ?_
    have h1 : ∀ᶠ y : J → 𝔼 n in 𝓝 (c • z), ∀ j, y j ≠ 0 := eventually_all.2 fun j ↦
      (continuous_apply j).continuousAt.eventually_ne (smul_ne_zero (hc j) (hz0 j))
    filter_upwards [h1] with y hy
    have h2 : c • μ' y = y := μ.apply_symm_apply y
    funext l
    have h3 := hF.normalize_smul hc (z := μ' y) (fun j h ↦ hy j (by
      rw [← h2, Pi.smul_apply', h, smul_zero])) l
    rw [h2] at h3
    exact h3
  · have hK : ∀ v ∈ lineSum z, A₀.toLinearMap v = 0 := fderiv_eq_zero_of_lineSum hA₀ fun b hb ↦ by
      refine (hF.normalize_smul_eq_zero hb hz0).2 ?_
      rwa [normalize_eq_self hz]
    have h1 : (P' ∘L A₀ ∘L μ').toLinearMap.prod ((radialMap a).restrictScalars ℝ) =
        (((P.prodCongr (LinearEquiv.refl ℂ (J → ℂ)) : ((ι → ℂ) × (J → ℂ)) ≃ₗ[ℂ] _) :
          _ →ₗ[ℂ] _).restrictScalars ℝ) ∘ₗ
        (A₀.toLinearMap.prod ((radialMap a ∘ₗ (μ : (J → 𝔼 n) →ₗ[ℂ] _)).restrictScalars ℝ)) ∘ₗ
          ((μ.symm : (J → 𝔼 n) →ₗ[ℂ] (J → 𝔼 n)).restrictScalars ℝ) := by
      refine LinearMap.ext fun v ↦ Prod.ext rfl ?_
      change radialMap a v = radialMap a (μ (μ.symm v))
      rw [μ.apply_symm_apply]
    rw [h1, orientSign_comp_left, orientSign_comp_right, ← orientSign_fderiv_normalize hz]
    refine orientSign_prod_of_ker hK (radialMap_bijective fun j ↦ ?_) ?_
    · rw [inner_self_ne_zero]
      exact hz0 j
    · have h2 : radialMap a ∘ₗ (μ : (J → 𝔼 n) →ₗ[ℂ] _) =
          radialMap fun j ↦ (starRingEnd ℂ (c j)) • a j := by
        refine LinearMap.ext fun v ↦ funext fun j ↦ ?_
        change ⟪a j, c j • v j⟫_ℂ = ⟪(starRingEnd ℂ (c j)) • a j, v j⟫_ℂ
        rw [inner_smul_left, inner_smul_right, Complex.conj_conj]
      rw [h2]
      refine radialMap_bijective fun j ↦ ?_
      rw [inner_smul_left, Complex.conj_conj]
      exact mul_ne_zero (hc j) (ha j)

/-- The sign of a zero is constant on the orbits of the torus. -/
theorem zeroSign_smul {w : ι → J → ℤ} {F : (J → 𝔼 n) → ι → ℂ} (hF : IsTorusEquivariant w F)
    (hd : ∀ z ∈ unitSpheres J n, DifferentiableAt ℝ F z) {z : J → 𝔼 n} (hz : z ∈ unitSpheres J n)
    (h0 : F z = 0) (t : J → Circle) : zeroSign F (t • z) = zeroSign F z := by
  have htz : t • z ∈ unitSpheres J n := fun j ↦ by
    rw [Pi.smul_apply', Circle.smul_def, norm_smul, Circle.norm_coe, one_mul, hz j]
  have h0' : F (t • z) = 0 := funext fun l ↦ by rw [hF t z hz l, h0]; exact mul_zero _
  have ha (j : J) : ⟪(t • z) j, (t • z) j⟫_ℂ ≠ 0 :=
    inner_self_ne_zero.2 (ne_zero_of_mem_unitSpheres htz j)
  have ha' (j : J) : ⟪(t • z) j, z j⟫_ℂ ≠ 0 := by
    rw [Pi.smul_apply', Circle.smul_def, inner_smul_left]
    exact mul_ne_zero (by simp) (inner_self_ne_zero.2 (ne_zero_of_mem_unitSpheres hz j))
  obtain ⟨A, hA, h1⟩ := exists_hasFDerivAt_normalize hF hz h0 (hd z hz)
    (c := fun j ↦ (t j : ℂ)) (fun j ↦ Circle.coe_ne_zero _) ha'
  obtain ⟨B, hB, h2⟩ := exists_hasFDerivAt_normalize hF htz h0' (hd _ htz)
    (c := fun _ ↦ 1) (fun _ ↦ one_ne_zero) ha
  have h3 : (fun _ : J ↦ (1 : ℂ)) • (t • z) = (fun j ↦ (t j : ℂ)) • z :=
    funext fun j ↦ one_smul ℂ _
  rw [h3] at hB
  rw [← h1, ← h2, hA.unique hB]

/-- Nondegeneracy is constant on the orbits of the torus. -/
theorem IsNondegenerateZero.smul {w : ι → J → ℤ} {F : (J → 𝔼 n) → ι → ℂ}
    (hdim : finrank ℂ (J → 𝔼 n) = finrank ℂ ((ι → ℂ) × (J → ℂ))) (hF : IsTorusEquivariant w F)
    (hd : ∀ z ∈ unitSpheres J n, DifferentiableAt ℝ F z) {z : J → 𝔼 n} (hz : z ∈ unitSpheres J n)
    (h0 : IsNondegenerateZero F z) (t : J → Circle) : IsNondegenerateZero F (t • z) := by
  refine ⟨funext fun l ↦ by rw [hF t z hz l, h0.1]; exact mul_zero _, ?_⟩
  refine (orientSign_ne_zero_iff hdim).1 ?_
  exact (zeroSign_smul hF hd hz h0.1 t).trans_ne ((orientSign_ne_zero_iff hdim).2 h0.2)

omit [Fintype J] [Fintype ι] in
/-- A zero `z` is nondegenerate if `DF(z)` is injective on the space of all `v` with
`⟨z_j, v_j⟩ = 0` for all `j`. -/
theorem isNondegenerateZero_of_injective [Finite J] [Finite ι] {F : (J → 𝔼 n) → ι → ℂ}
    (hdim : finrank ℂ (J → 𝔼 n) = finrank ℂ ((ι → ℂ) × (J → ℂ))) {z : J → 𝔼 n} (h0 : F z = 0)
    (h : ∀ v, (∀ j, ⟪z j, v j⟫_ℂ = 0) → fderiv ℝ F z v = 0 → v = 0) :
    IsNondegenerateZero F z := by
  have hi : Function.Injective (zeroMap F z) := (injective_iff_map_eq_zero _).2 fun v hv ↦
    h v (fun j ↦ congrFun (congrArg Prod.snd hv) j) (congrArg Prod.fst hv)
  refine ⟨h0, hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hi⟩
  rw [← finrank_mul_finrank ℝ ℂ (J → 𝔼 n), hdim, finrank_mul_finrank]

omit [Fintype ι] in
/-- **Other functionals.** If `DF(z)` vanishes on `⨁ ℂ z_j` (for example if the zeros of `F` are
invariant under multiplication of the `z_j` by nonzero complex numbers), the sign can be computed
with any complex linear functionals `⟨a_j, ·⟩` with `⟨a_j, z_j⟩ ≠ 0`. -/
theorem zeroSign_eq_of_ker [Finite ι] {F : (J → 𝔼 n) → ι → ℂ} {A : (J → 𝔼 n) →L[ℝ] (ι → ℂ)}
    {z : J → 𝔼 n} (hz : ∀ j, z j ≠ 0) (hA : HasFDerivAt F A z) (hK : ∀ v ∈ lineSum z, A v = 0)
    {a : J → 𝔼 n} (ha : ∀ j, ⟪a j, z j⟫_ℂ ≠ 0) :
    zeroSign F z = orientSign (A.toLinearMap.prod ((radialMap a).restrictScalars ℝ)) := by
  rw [zeroSign, zeroMap_eq hA]
  exact orientSign_prod_of_ker hK (radialMap_bijective ha)
    (radialMap_bijective fun j ↦ inner_self_ne_zero.2 (hz j))

end SymRestr
