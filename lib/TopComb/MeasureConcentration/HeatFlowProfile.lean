module

public import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
public import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.WholeSpace
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TopComb.MeasureConcentration.GaussianProfile

/-!
# Lipschitz functions and the Gaussian profile, by the heat flow

Let `Φ` and `φ` be the distribution function and the density of the standard Gaussian measure on the
line, let `I = φ ∘ Φ⁻¹`, and let `γ` be the standard Gaussian measure on `ℝⁿ`. For a bounded
continuously differentiable function `g` with `‖Dg‖ ≤ K` this module proves
`I (∫ Φ(g) dγ) ≤ √(1 + K²) ∫ φ(g) dγ`. This is the inequality of Bobkov for functions of this kind,
and it contains the isoperimetric inequality for `γ`.

Let `v` be the solution of the heat equation with the initial values `Φ(g)`. As `I'' = -1 / I`, the
function `I(v)` satisfies `(∂ₜ - Δ) I(v) = ‖Dv‖² / I(v)`. The maximum principle on `[0, T] × ℝⁿ`
gives two estimates, with `k(t) = K / √(1 + 2 K² t)`.

* `‖Dv‖ ≤ k(t) I(v)`, as `k' = -k³`;
* `I(v) ≤ √(1 + 2 K² t) w`, where `w` is the solution with the initial values `φ(g)`.

The second estimate at the time `t = 1 / 2` is the assertion.

* `TopComb.nonpos_of_deriv_le_laplacian_add`: the maximum principle that is used, a special case of
  the comparison principle of TauCeti.
* `TopComb.gaussianProfile_integral_cdf_le`: the inequality.

## References

* S. G. Bobkov, *An isoperimetric inequality on the discrete cube, and an elementary proof of the
  isoperimetric inequality in Gauss space*, Ann. Probab. 25 (1997), 206–214.
* D. Bakry, M. Ledoux, *Lévy–Gromov's isoperimetric inequality for an infinite dimensional
  diffusion generator*, Invent. Math. 123 (1996), 259–281.
-/

@[expose] public section

open InnerProductSpace Laplacian MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability

open scoped Gradient

namespace TopComb

variable {ι : Type*} [Fintype ι]

/-- **The maximum principle** for the heat equation on `[0, T] × ℝⁿ` with a term of order zero. A
function that is bounded above, satisfies `∂ₜ z ≤ Δ z + c z` with `c` bounded above, and is
nonpositive at the time `0` is nonpositive. -/
theorem nonpos_of_deriv_le_laplacian_add {T C : ℝ} {c z : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hc : ∀ t ∈ Ioo 0 T, ∀ x, c t x ≤ C)
    (hcont : ContinuousOn (Function.uncurry z) (Icc 0 T ×ˢ univ)) {M : ℝ}
    (hM : ∀ t ∈ Icc 0 T, ∀ x, z t x ≤ M) (hcd : ∀ t ∈ Ioo 0 T, ∀ x, ContDiffAt ℝ 2 (z t) x)
    (hdiff : ∀ t ∈ Ioo 0 T, ∀ x, DifferentiableAt ℝ (fun s => z s x) t)
    (hz : ∀ t ∈ Ioo 0 T, ∀ x, deriv (fun s => z s x) t ≤ Δ (z t) x + c t x * z t x)
    (h0 : ∀ x, z 0 x ≤ 0) : ∀ t ∈ Icc 0 T, ∀ x, z t x ≤ 0 := by
  classical
  intro t ht x
  have h := PDE.le_exp_mul_mul_add_mul_of_deriv_le_sum_mul_fderiv_fderiv_add_fderiv_add_mul_add
    (u := z) (T := T) (a := fun _ _ => (1 : Matrix ι ι ℝ)) (b := fun _ _ => 0) (c := c)
    (Lam := Fintype.card ι) (β := 0) (γ := max C 0) (M := 0) (F := 0)
    (fun _ _ _ ξ => by
      simp only [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
        Matrix.toLinearMap₂'_apply', Matrix.one_mulVec]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    (fun _ _ x => by
      rw [Matrix.trace_one]
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by nlinarith [sq_nonneg ‖x‖]))
    (fun _ _ _ => by simp) (fun t ht x => (hc t ht x).trans (le_max_left _ _)) (le_max_right _ _)
    le_rfl le_rfl hcont
    ⟨M, by rintro _ ⟨⟨t, x⟩, hp, rfl⟩; exact hM t hp.1 x⟩ (fun t ht x => hcd t ht x)
    (fun t ht x => hdiff t ht x)
    (fun t ht x => by
      have h1 := hz t ht x
      rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (z t) (EuclideanSpace.basisFun ι ℝ)] at h1
      simpa [Matrix.one_apply, iteratedFDeriv_two_apply] using h1)
    h0 ht x
  simpa using h

/-- The heat flow applied to a function with values in an interval has values in this interval. -/
private theorem heatCauchyPotential_mem_Icc {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f : E → ℝ}
    (hf : Continuous f) {a b : ℝ} (h : ∀ x, f x ∈ Icc a b) (t : ℝ) (x : E) :
    heatCauchyPotential f t x ∈ Icc a b := by
  have hint : Integrable (heatKernel 1 : E → ℝ) := integrable_heatKernel one_pos
  have hf1 : Integrable fun y : E => heatKernel 1 y • f (x - √t • y) :=
    integrable_heatKernel_one_smul_sub_smul_of_norm_le hf (M := max |a| |b|)
      (fun y => abs_le_max_abs_abs (h y).1 (h y).2) x _
  have h1 : ∀ c : ℝ, ∫ y : E, heatKernel 1 y * c = c := fun c => by
    rw [integral_mul_const, integral_heatKernel one_pos, one_mul]
  rw [heatCauchyPotential_def, ← h1 a, ← h1 b]
  exact ⟨integral_mono (hint.mul_const a) hf1 fun y =>
      mul_le_mul_of_nonneg_left (h _).1 (heatKernel_pos one_pos y).le,
    integral_mono hf1 (hint.mul_const b) fun y =>
      mul_le_mul_of_nonneg_left (h _).2 (heatKernel_pos one_pos y).le⟩

/-- **Comparison of a solution of the heat equation with the profile of another one.** Let `f` have
values in `[a, b] ⊆ (0, 1)`, let `h` be bounded, and let `v` and `w` be the solutions of the heat
equation with the initial values `f` and `h`. If `h ≤ κ(0) I(f)` and
`-κ' I(v) - κ ‖∇v‖² / I(v) ≤ c (w - κ I(v))` with `c` bounded above, then `w ≤ κ I(v)`. -/
theorem heatCauchyPotential_le_mul_gaussianProfile {T C : ℝ} {f h : EuclideanSpace ℝ ι → ℝ}
    (hf : Continuous f) {a b : ℝ} (ha : 0 < a) (hb : b < 1) (hfab : ∀ x, f x ∈ Icc a b)
    (hh : Continuous h) {B : ℝ} (hB : ∀ x, |h x| ≤ B) {κ κ' : ℝ → ℝ}
    (hκ : ∀ t ∈ Icc 0 T, HasDerivAt κ (κ' t) t) {c : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hc : ∀ t ∈ Ioo 0 T, ∀ x, c t x ≤ C) (h0 : ∀ x, h x ≤ κ 0 * gaussianProfile (f x))
    (hle : ∀ t ∈ Ioo 0 T, ∀ x,
      -(κ' t * gaussianProfile (heatCauchyPotential f t x)) -
        κ t * (‖∇ (heatCauchyPotential f t) x‖ ^ 2 / gaussianProfile (heatCauchyPotential f t x)) ≤
      c t x * (heatCauchyPotential h t x - κ t * gaussianProfile (heatCauchyPotential f t x))) :
    ∀ t ∈ Icc 0 T, ∀ x,
      heatCauchyPotential h t x ≤ κ t * gaussianProfile (heatCauchyPotential f t x) := by
  have hv : ∀ t x, heatCauchyPotential f t x ∈ Ioo (0 : ℝ) 1 := fun t x =>
    ⟨ha.trans_le (heatCauchyPotential_mem_Icc hf hfab t x).1,
      (heatCauchyPotential_mem_Icc hf hfab t x).2.trans_lt hb⟩
  have hfM : ∀ x, ‖f x‖ ≤ max |a| |b| := fun x => abs_le_max_abs_abs (hfab x).1 (hfab x).2
  have hvcont := continuous_heatCauchyPotential hf hfM
  have hwcont := continuous_heatCauchyPotential hh hB
  have hκc : ContinuousOn κ (Icc 0 T) := fun t ht => (hκ t ht).continuousAt.continuousWithinAt
  obtain ⟨Kκ, hKκ⟩ := isCompact_Icc.exists_bound_of_continuousOn hκc
  have hcd : ∀ {g : EuclideanSpace ℝ ι → ℝ} {M : ℝ}, (∀ x, ‖g x‖ ≤ M) → ∀ {t : ℝ}, 0 < t →
      ContDiff ℝ 2 (heatCauchyPotential g t) := fun hM t ht => by
    rw [heatCauchyPotential_eq_convolution_fun _ ht]
    exact (contDiff_heatKernel_convolution ht (.of_forall hM)).of_le (WithTop.coe_le_coe.2 le_top)
  have hdt : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s => (heatCauchyPotential h s -
      κ s • (gaussianProfile ∘ heatCauchyPotential f s)) x) (Δ (heatCauchyPotential h t) x -
        (κ' t * gaussianProfile (heatCauchyPotential f t x) +
          κ t * (-(gaussianReal 0 1).quantile (heatCauchyPotential f t x) *
            Δ (heatCauchyPotential f t) x))) t := fun t ht x =>
    (hasDerivAt_heatCauchyPotential_of_ae_norm_le (.of_forall hB) ht.1 x).sub
      ((hκ t ⟨ht.1.le, ht.2.le⟩).mul ((hasDerivAt_gaussianProfile (hv t x)).comp t
        (hasDerivAt_heatCauchyPotential_of_ae_norm_le (.of_forall hfM) ht.1 x)))
  have key := nonpos_of_deriv_le_laplacian_add (T := T) (C := C) (c := c) (M := B + Kκ)
    (z := fun t => heatCauchyPotential h t -
      κ t • (gaussianProfile ∘ heatCauchyPotential f t)) hc ?_ ?_ ?_ ?_ ?_ ?_
  · intro t ht x
    simpa [sub_nonpos] using key t ht x
  · refine hwcont.continuousOn.sub ((hκc.comp continuousOn_fst
      fun _ hp => (mem_prod.1 hp).1).mul ?_)
    exact continuousOn_gaussianProfile.comp hvcont.continuousOn fun p _ => hv p.1 p.2
  · intro t ht x
    have h1 := norm_heatCauchyPotential_le (g := h) hB t x
    have h2 := hKκ t ht
    rw [Real.norm_eq_abs] at h1 h2
    have h3 : |κ t * gaussianProfile (heatCauchyPotential f t x)| ≤ Kκ * 1 := by
      rw [abs_mul, abs_of_pos (gaussianProfile_pos _)]
      exact mul_le_mul h2 (gaussianProfile_le_one _) (gaussianProfile_pos _).le
        ((abs_nonneg _).trans h2)
    have h4 := (abs_le.1 h3).1
    simp only [Pi.sub_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
    linarith [(abs_le.1 h1).2]
  · intro t ht x
    exact (hcd hB ht.1).contDiffAt.sub (contDiffAt_const.smul
      ((contDiffAt_gaussianProfile (hv t x)).comp x (hcd hfM ht.1).contDiffAt))
  · exact fun t ht x => (hdt t ht x).differentiableAt
  · intro t ht x
    have hvt := (hcd hfM ht.1).contDiffAt (x := x)
    have hIt := contDiffAt_gaussianProfile (hv t x)
    have h1 := hle t ht x
    have hs : ContDiffAt ℝ 2 (κ t • (gaussianProfile ∘ heatCauchyPotential f t)) x :=
      (hIt.comp x hvt).const_smul (κ t)
    rw [(hdt t ht x).deriv, ((hcd hB ht.1).contDiffAt).laplacian_sub hs,
      laplacian_smul _ (hIt.comp x hvt), hIt.laplacian_comp hvt,
      (hasDerivAt_gaussianProfile (hv t x)).deriv,
      deriv_deriv_gaussianProfile (hv t x)]
    simp only [Pi.sub_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
    rw [div_eq_inv_mul] at h1
    linarith
  · intro x
    simpa [sub_nonpos] using h0 x

/-- The integral with respect to the standard Gaussian measure is the value of the heat flow at the
time `1 / 2` and the point `0`. -/
theorem heatCauchyPotential_half_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (f : E → ℝ) :
    heatCauchyPotential f (1 / 2) 0 = ∫ x, f x ∂stdGaussian E := by
  rw [heatCauchyPotential_eq_convolution f (by norm_num), stdGaussian_eq_withDensity_norm,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop) (.of_forall fun _ =>
      ENNReal.ofReal_lt_top), convolution_def, ← integral_neg_eq_self]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [ContinuousLinearMap.lsmul_apply, zero_sub, neg_neg, heatKernel_apply, norm_neg]
  rw [ENNReal.toReal_ofReal (by positivity)]
  congr 3 <;> ring_nf

/-- The heat flow commutes with derivatives in a fixed direction. -/
private theorem fderiv_heatCauchyPotential_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f : E → ℝ}
    (hf : ContDiff ℝ 1 f) {K : ℝ} (hK : ∀ x, ‖fderiv ℝ f x‖ ≤ K) (t : ℝ) (x e : E) :
    fderiv ℝ (heatCauchyPotential f t) x e = heatCauchyPotential (fun y => fderiv ℝ f y e) t x := by
  rw [fderiv_heatCauchyPotential hf hK, heatCauchyPotential_def, heatCauchyPotential_def,
    ContinuousLinearMap.integral_apply (integrable_heatKernel_one_smul_sub_smul_of_norm_le
      (hf.continuous_fderiv one_ne_zero) hK x _)]
  rfl

/-- The derivative of `1 / √(1 + 2 K² t)`. -/
private theorem hasDerivAt_inv_sqrt (K : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => (√(1 + 2 * K ^ 2 * s))⁻¹)
      (-(K ^ 2 * (√(1 + 2 * K ^ 2 * t))⁻¹ ^ 3)) t := by
  have h0 : 0 < 1 + 2 * K ^ 2 * t := by positivity
  have h1 : HasDerivAt (fun s => 1 + 2 * K ^ 2 * s) (2 * K ^ 2) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 * K ^ 2)).const_add 1
  refine ((h1.sqrt h0.ne').inv (Real.sqrt_pos.2 h0).ne').congr_deriv ?_
  have h2 := (Real.sqrt_pos.2 h0).ne'
  field_simp

/-- **The Gaussian profile and Lipschitz functions.** Let `γ` be the standard Gaussian measure on
`ℝⁿ`, let `Φ` and `φ` be the distribution function and the density of the standard Gaussian measure
on the line, and let `I = φ ∘ Φ⁻¹`. If `g` is bounded and continuously differentiable and
`‖Dg‖ ≤ K`, then `I (∫ Φ(g) dγ) ≤ √(1 + K²) ∫ φ(g) dγ`. -/
theorem gaussianProfile_integral_cdf_le {g : EuclideanSpace ℝ ι → ℝ} (hg : ContDiff ℝ 1 g) {M : ℝ}
    (hM : ∀ x, |g x| ≤ M) {K : ℝ} (hK : ∀ x, ‖fderiv ℝ g x‖ ≤ K) :
    gaussianProfile (∫ x, cdf (gaussianReal 0 1) (g x) ∂stdGaussian (EuclideanSpace ℝ ι)) ≤
      √(1 + K ^ 2) * ∫ x, gaussianPDFReal 0 1 (g x) ∂stdGaussian (EuclideanSpace ℝ ι) := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  set f : EuclideanSpace ℝ ι → ℝ := fun x => cdf (gaussianReal 0 1) (g x) with hfdef
  set v := heatCauchyPotential f with hv
  set m : ℝ → ℝ := fun s => (√(1 + 2 * K ^ 2 * s))⁻¹ with hm
  have hf : ContDiff ℝ 1 f := (contDiff_cdf_gaussianReal (n := 1) 0 one_ne_zero).comp hg
  have hmono := (strictMono_cdf_gaussianReal 0 one_ne_zero (v := 1)).monotone
  have ha := cdf_gaussianReal_pos 0 one_ne_zero (v := 1) (-M)
  have hb := cdf_gaussianReal_lt_one 0 one_ne_zero (v := 1) M
  have hfab : ∀ x, f x ∈ Icc (cdf (gaussianReal 0 1) (-M)) (cdf (gaussianReal 0 1) M) := fun x =>
    ⟨hmono (abs_le.1 (hM x)).1, hmono (abs_le.1 (hM x)).2⟩
  have hvab := heatCauchyPotential_mem_Icc hf.continuous hfab
  have hfd : ∀ x e, fderiv ℝ f x e = gaussianPDFReal 0 1 (g x) * fderiv ℝ g x e := fun x e => by
    have h1 : HasFDerivAt f (gaussianPDFReal 0 1 (g x) • fderiv ℝ g x) x :=
      (hasDerivAt_cdf_gaussianReal 0 one_ne_zero (g x)).comp_hasFDerivAt x
        ((hg.differentiable one_ne_zero) x).hasFDerivAt
    rw [h1.fderiv]
    simp
  have hφ := fun x => gaussianPDFReal_nonneg 0 1 (g x)
  have hge : ∀ x e, ‖e‖ ≤ 1 → |fderiv ℝ g x e| ≤ K := fun x e he =>
    ((fderiv ℝ g x).le_of_opNorm_le (hK x) e).trans (mul_le_of_le_one_right hK0 he)
  have hfe : ∀ x e, ‖e‖ ≤ 1 → |fderiv ℝ f x e| ≤ K := fun x e he => by
    rw [hfd, abs_mul, abs_of_nonneg (hφ x)]
    exact (mul_le_mul (gaussianPDFReal_zero_one_le_one _) (hge x e he) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul K)
  have hfK : ∀ x, ‖fderiv ℝ f x‖ ≤ K := fun x => by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm hK0 fun e he => ?_
    exact hfe x e he.le
  -- a positive lower bound for the profile
  obtain ⟨δ, hδ, hδI⟩ : ∃ δ > 0, ∀ t x, δ ≤ gaussianProfile (v t x) := by
    have hsub : Icc (cdf (gaussianReal 0 1) (-M)) (cdf (gaussianReal 0 1) M) ⊆ Ioo 0 1 :=
      fun u hu => ⟨ha.trans_le hu.1, hu.2.trans_lt hb⟩
    obtain ⟨u, -, hu⟩ := isCompact_Icc.exists_isMinOn ⟨f 0, hfab 0⟩
      (continuousOn_gaussianProfile.mono hsub)
    exact ⟨_, gaussianProfile_pos u, fun t x => hu (hvab t x)⟩
  have hmpos : ∀ {t : ℝ}, 0 ≤ t → 0 < m t := fun ht =>
    inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  have hmle : ∀ {t : ℝ}, 0 ≤ t → m t ≤ 1 := fun ht =>
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (le_add_of_nonneg_right (by positivity)))
  have hmd : ∀ t ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt m (-(K ^ 2 * m t ^ 3)) t := fun t ht =>
    hasDerivAt_inv_sqrt K ht.1
  have hgrad : ∀ t x e, fderiv ℝ (v t) x e = inner ℝ (∇ (v t) x) e := fun t x e => by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  -- the estimate for the gradient
  have step1 : ∀ e, ‖e‖ = 1 → ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ x,
      fderiv ℝ (v t) x e ≤ K * m t * gaussianProfile (v t x) := fun e he t ht x => by
    rw [hv, fderiv_heatCauchyPotential_apply hf hfK]
    have hcont : Continuous fun y => fderiv ℝ f y e :=
      (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
    refine heatCauchyPotential_le_mul_gaussianProfile (C := K * K / δ) (B := K) hf.continuous ha hb
      hfab hcont (fun y => hfe y e he.le) (κ := fun t => K * m t)
      (κ' := fun t => K * (-(K ^ 2 * m t ^ 3))) (fun t ht => (hmd t ht).const_mul K)
      (c := fun t x => -(K * m t / gaussianProfile (v t x)) *
        (K * m t * gaussianProfile (v t x) + fderiv ℝ (v t) x e)) ?_ ?_ ?_ t ht x
    · intro t ht x
      have hI := gaussianProfile_pos (v t x)
      have h1 : |fderiv ℝ (v t) x e| ≤ K := by
        rw [hv, fderiv_heatCauchyPotential_apply hf hfK]
        exact norm_heatCauchyPotential_le (g := fun y => fderiv ℝ f y e)
          (fun y => hfe y e he.le) t x
      have h2 : 0 ≤ K * m t := mul_nonneg hK0 (hmpos ht.1.le).le
      have h3 : K * m t ≤ K := mul_le_of_le_one_right hK0 (hmle ht.1.le)
      have h4 : -(K * m t / gaussianProfile (v t x)) *
          (K * m t * gaussianProfile (v t x) + fderiv ℝ (v t) x e) =
          -(K * m t) ^ 2 + K * m t * -fderiv ℝ (v t) x e / gaussianProfile (v t x) := by
        field_simp
        ring
      have h5 : K * m t * -fderiv ℝ (v t) x e / gaussianProfile (v t x) ≤ K * K / δ := by
        refine div_le_div₀ (by positivity) ?_ hδ (hδI t x)
        exact (mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 h1).1]) h2).trans
          (mul_le_mul_of_nonneg_right h3 hK0)
      rw [h4]
      nlinarith [sq_nonneg (K * m t)]
    · intro x
      have h1 : m 0 = 1 := by simp [hm]
      rw [hfd, hfdef, gaussianProfile_cdf, h1, mul_one, mul_comm]
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hge x e he.le)) (hφ x)
    · intro t ht x
      have hI := gaussianProfile_pos (v t x)
      rw [← fderiv_heatCauchyPotential_apply hf hfK]
      have h1 : fderiv ℝ (v t) x e ^ 2 ≤ ‖∇ (v t) x‖ ^ 2 := by
        rw [hgrad, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_real_inner_le_norm _ _).trans_eq (by rw [he, mul_one])) 2
      have h2 := div_le_div_of_nonneg_right h1 hI.le
      have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hK0 (hmpos ht.1.le).le)
      have h4 : -(K * m t / gaussianProfile (v t x)) *
          (K * m t * gaussianProfile (v t x) + fderiv ℝ (v t) x e) *
          (fderiv ℝ (v t) x e - K * m t * gaussianProfile (v t x)) =
          -(K * -(K ^ 2 * m t ^ 3) * gaussianProfile (v t x)) -
            K * m t * (fderiv ℝ (v t) x e ^ 2 / gaussianProfile (v t x)) := by
        field_simp
        ring
      change _ ≤ -(K * m t / gaussianProfile (v t x)) *
          (K * m t * gaussianProfile (v t x) + fderiv ℝ (v t) x e) *
          (fderiv ℝ (v t) x e - K * m t * gaussianProfile (v t x))
      rw [h4]
      exact sub_le_sub_left h3 _
  have step1' : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ x,
      ‖∇ (v t) x‖ ≤ K * m t * gaussianProfile (v t x) := fun t ht x => by
    rcases eq_or_ne (∇ (v t) x) 0 with h0 | h0
    · rw [h0, norm_zero]
      exact mul_nonneg (mul_nonneg hK0 (hmpos ht.1).le) (gaussianProfile_pos _).le
    · have h1 := step1 (‖∇ (v t) x‖⁻¹ • ∇ (v t) x) (norm_smul_inv_norm h0) t ht x
      rwa [hgrad, inner_smul_right, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀
        (norm_ne_zero_iff.2 h0)] at h1
  -- the estimate for the profile
  have hpdf : Continuous fun y => -gaussianPDFReal 0 1 (g y) :=
    ((contDiff_gaussianPDFReal (n := 0) 0 1).continuous.comp hg.continuous).neg
  have step2 := heatCauchyPotential_le_mul_gaussianProfile (T := 1 / 2) (C := 0) (B := 1)
    hf.continuous ha hb hfab hpdf (fun y => by
      rw [abs_neg, abs_of_nonneg (hφ y)]
      exact gaussianPDFReal_zero_one_le_one _) (κ := fun t => -m t)
    (κ' := fun t => -(-(K ^ 2 * m t ^ 3))) (fun t ht => (hmd t ht).neg) (c := fun _ _ => 0)
    (fun _ _ _ => le_rfl) (fun x => by simp [hm, hfdef]) (fun t ht x => by
      have hI := gaussianProfile_pos (v t x)
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (step1' t ⟨ht.1.le, ht.2.le⟩ x) 2
      have h2 : ‖∇ (v t) x‖ ^ 2 / gaussianProfile (v t x) ≤
          (K * m t) ^ 2 * gaussianProfile (v t x) := by
        rw [div_le_iff₀ hI]
        exact h1.trans_eq (by ring)
      have h3 := mul_le_mul_of_nonneg_left h2 (hmpos ht.1.le).le
      rw [zero_mul]
      linarith [show K ^ 2 * m t ^ 3 * gaussianProfile (v t x) =
        m t * ((K * m t) ^ 2 * gaussianProfile (v t x)) by ring]) (1 / 2) (by norm_num) 0
  rw [heatCauchyPotential_half_zero, heatCauchyPotential_half_zero, integral_neg] at step2
  have h1 : m (1 / 2) = (√(1 + K ^ 2))⁻¹ := by
    simp only [hm]
    congr 3
    ring
  rw [h1, neg_mul, neg_le_neg_iff, inv_mul_le_iff₀ (Real.sqrt_pos.2 (by positivity))] at step2
  exact step2

end TopComb
