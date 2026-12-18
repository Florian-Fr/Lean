module

public import TopComb.CompactLie.KernelOperator
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Characteristic functions of a symmetric kernel on a compact group

The facts (a)–(c) of Section 0.4 of G. E. Bredon, *Introduction to Compact Transformation Groups*
(Academic Press, 1972), pp. 15–16, which the book lists without proof. Let `G` be a compact group
with its normalized Haar measure, `E` a finite-dimensional real inner product space (the book takes
`E = ℝⁿ`), `V = C(G, E)` with `(f, g) = ∫ ⟪f x, g x⟫ dx`, and `k : G × G → ℝ` a continuous kernel
with `k(x, y) = k(y, x)`. The operator `(K f)(x) = ∫ k(x, y) f(y) dy` on `V` is
`kernelIntegralOperator k`.

* `integral_inner_kernelIntegralOperator_comm`: `K` is symmetric, `(K f, g) = (f, K g)`.
* `finite_setOf_charValue` (fact (a)): for `c > 0` there are only finitely many characteristic
  values `λ` (values with `K φ = λ φ` for some `φ ≠ 0`) with `|λ| > c`.
* `finiteDimensional_eigenspace_kernelIntegralOperator` (fact (b)): for `λ ≠ 0` the
  characteristic functions belonging to `λ`, together with `0`, form a finite-dimensional space.
* `exists_orthonormal_charFunction_hasSum` (fact (c)): there is a countable orthonormal family of
  characteristic functions `φᵢ` with nonzero characteristic values `cᵢ`, spanning every
  characteristic function belonging to a value `λ ≠ 0` by those `φᵢ` with `cᵢ = λ`, such that for
  every `f ∈ V` the Fourier series `Σ (K f, φᵢ) φᵢ` converges uniformly (unconditionally) to `K f`.

## Method

The operator is first defined on `L²(G, E)`, with values in `C(G, E)` (`kernelIntegral`):
`(K u)(x) = ∫ k(x, y) u(y) dy` is continuous in `x` and bounded by `‖k‖ ‖u‖₂`, because the
sections `y ↦ k(x, y)` depend continuously on `x` in the uniform norm. The image of the unit ball
is uniformly bounded and equicontinuous, so by Arzelà–Ascoli the operator is compact; read in
`L²(G, E)` (`kernelOperatorL2`) it is compact and, for a symmetric kernel, symmetric. The pairing
`(K u, H)` with a continuous `H` is computed as a Bochner integral of continuous `L²`-valued maps
(no product measure on `G × G` is used, so no countability hypothesis on `G` enters) and extends to
all of `L²` by density of the continuous functions.

The spectral theorem for compact symmetric operators
(`ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot`) then gives a countable
orthonormal family of eigenvectors with nonzero eigenvalues spanning all eigenspaces of nonzero
eigenvalues (`exists_orthonormal_eigenvectors_of_isCompactOperator`). An eigenvector `v` with
eigenvalue `c ≠ 0` is the continuous function `c⁻¹ K v`. The Fourier coefficients satisfy
`(K f, φᵢ) φᵢ = K (⟪φᵢ, f⟫ φᵢ)`, the series `Σ ⟪φᵢ, f⟫ φᵢ` converges in `L²` by Bessel's
inequality, and `K : L² → C(G, E)` is continuous, which gives the uniform convergence.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace TopComb

/-! ### Compact symmetric operators on a real Hilbert space -/

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {T : H →L[ℝ] H}

omit [CompleteSpace H] in
/-- **A compact operator on an orthonormal family of eigenvectors**: if `T vᵢ = cᵢ vᵢ` for an
orthonormal family `(vᵢ)`, then for `δ > 0` only finitely many `i` satisfy `δ ≤ |cᵢ|`. -/
theorem finite_setOf_le_abs_of_orthonormal (hT : IsCompactOperator T) {ι : Type*} {v : ι → H}
    (hv : Orthonormal ℝ v) {c : ι → ℝ} (hTv : ∀ i, T (v i) = c i • v i) {δ : ℝ} (hδ : 0 < δ) :
    {i | δ ≤ |c i|}.Finite := by
  by_contra hinf
  let e := Set.Infinite.natEmbedding _ hinf
  obtain ⟨K, hK, hsub⟩ := hT.image_closedBall_subset_compact 1
  have hmem (n : ℕ) : T (v (e n)) ∈ K :=
    hsub ⟨v (e n), by rw [Metric.mem_closedBall, dist_zero_right, hv.1], rfl⟩
  obtain ⟨a, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hlim.cauchySeq δ hδ
  have hd := hN (N + 1) (Nat.le_succ N)
  simp only [Function.comp_apply] at hd
  have hne : (e (φ (N + 1)) : ι) ≠ e (φ N) := fun h =>
    (hφ (Nat.lt_succ_self N)).ne' (e.injective (Subtype.ext h))
  set m : ι := (e (φ (N + 1)) : ι)
  set n : ι := (e (φ N) : ι)
  have hcm : δ ≤ |c m| := (e (φ (N + 1))).2
  have key : |c m| = |⟪v m, T (v m) - T (v n)⟫_ℝ| := by
    rw [inner_sub_right, hTv, hTv, real_inner_smul_right, real_inner_smul_right, hv.2 hne,
      real_inner_self_eq_norm_sq, hv.1]
    simp
  have hle : |⟪v m, T (v m) - T (v n)⟫_ℝ| ≤ dist (T (v m)) (T (v n)) := by
    rw [dist_eq_norm]
    simpa [hv.1] using abs_real_inner_le_norm (v m) (T (v m) - T (v n))
  linarith

omit [CompleteSpace H] in
/-- **Eigenvalues of a compact symmetric operator accumulate only at `0`**: for `c > 0` only
finitely many eigenvalues `μ` satisfy `c ≤ |μ|`. -/
theorem finite_setOf_le_abs_hasEigenvalue (hT : IsCompactOperator T)
    (hT' : (T : H →ₗ[ℝ] H).IsSymmetric) {c : ℝ} (hc : 0 < c) :
    {μ : ℝ | c ≤ |μ| ∧ Module.End.HasEigenvalue (T : Module.End ℝ H) μ}.Finite := by
  set S := {μ : ℝ | c ≤ |μ| ∧ Module.End.HasEigenvalue (T : Module.End ℝ H) μ}
  have hev (μ : S) := μ.2.2.exists_hasEigenvector
  choose w hw using hev
  let v : S → H := fun μ => ‖w μ‖⁻¹ • w μ
  have hmemv (μ : S) : v μ ∈ Module.End.eigenspace (T : Module.End ℝ H) μ :=
    Submodule.smul_mem _ _ (hw μ).1
  have hv : Orthonormal ℝ v := by
    refine ⟨fun μ => ?_, fun μ ν hne => ?_⟩
    · simp only [v, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.2 (hw μ).2)
    · exact hT'.orthogonalFamily_eigenspaces (fun h => hne (Subtype.ext h)) ⟨v μ, hmemv μ⟩
        ⟨v ν, hmemv ν⟩
  have hTv (μ : S) : T (v μ) = (μ : ℝ) • v μ := Module.End.mem_eigenspace_iff.1 (hmemv μ)
  have hfin := finite_setOf_le_abs_of_orthonormal hT hv hTv hc
  have huniv : {μ : S | c ≤ |(μ : ℝ)|} = Set.univ := Set.eq_univ_of_forall fun μ => μ.2.1
  rw [huniv, Set.finite_univ_iff] at hfin
  exact Set.finite_coe_iff.1 hfin

omit [CompleteSpace H] in
/-- The nonzero eigenvalues of a compact symmetric operator form a countable set. -/
theorem countable_setOf_hasEigenvalue_ne_zero (hT : IsCompactOperator T)
    (hT' : (T : H →ₗ[ℝ] H).IsSymmetric) :
    {μ : ℝ | μ ≠ 0 ∧ Module.End.HasEigenvalue (T : Module.End ℝ H) μ}.Countable := by
  refine (Set.countable_iUnion fun n : ℕ =>
    (finite_setOf_le_abs_hasEigenvalue hT hT' (c := 1 / (n + 1)) (by positivity)).countable).mono
    ?_
  rintro μ ⟨hμ, hev⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 hμ)
  exact Set.mem_iUnion.2 ⟨n, hn.le, hev⟩

/-- **An orthonormal system of eigenvectors of a compact symmetric operator.** There is a
countable orthonormal family `vᵢ` of eigenvectors with nonzero eigenvalues `cᵢ`, with `cᵢ → 0`
along the cofinite filter, such that every eigenvector with eigenvalue `μ ≠ 0` lies in the span
of the `vᵢ` with `cᵢ = μ`, and a vector orthogonal to every `vᵢ` and to the kernel of `T`
is `0`. -/
theorem exists_orthonormal_eigenvectors_of_isCompactOperator (hT : IsCompactOperator T)
    (hT' : (T : H →ₗ[ℝ] H).IsSymmetric) :
    ∃ (ι : Type) (_ : Countable ι) (v : ι → H) (c : ι → ℝ), Orthonormal ℝ v ∧
      (∀ i, c i ≠ 0 ∧ T (v i) = c i • v i) ∧ Tendsto c cofinite (𝓝 0) ∧
      (∀ μ : ℝ, μ ≠ 0 → ∀ u : H, T u = μ • u → u ∈ Submodule.span ℝ (v '' {i | c i = μ})) ∧
      ∀ r : H, (∀ i, ⟪v i, r⟫_ℝ = 0) → (∀ u : H, T u = 0 → ⟪u, r⟫_ℝ = 0) → r = 0 := by
  classical
  set Λ : Set ℝ := {μ : ℝ | μ ≠ 0 ∧ Module.End.HasEigenvalue (T : Module.End ℝ H) μ}
  have hfd (μ : Λ) :
      FiniteDimensional ℝ (Module.End.eigenspace (T : Module.End ℝ H) (μ : ℝ)) :=
    ContinuousLinearMap.finite_dimensional_eigenspace hT μ μ.2.1
  let b : ∀ μ : Λ, OrthonormalBasis
      (Fin (Module.finrank ℝ (Module.End.eigenspace (T : Module.End ℝ H) (μ : ℝ)))) ℝ
      (Module.End.eigenspace (T : Module.End ℝ H) (μ : ℝ)) :=
    fun μ => @stdOrthonormalBasis ℝ _ _ _ _ (hfd μ)
  let ι := Σ μ : Λ, Fin (Module.finrank ℝ (Module.End.eigenspace (T : Module.End ℝ H) (μ : ℝ)))
  have : Countable Λ := (countable_setOf_hasEigenvalue_ne_zero hT hT').to_subtype
  let v : ι → H := fun a => (b a.1 a.2 : H)
  let c : ι → ℝ := fun a => (a.1 : ℝ)
  have hv : Orthonormal ℝ v :=
    (hT'.orthogonalFamily_eigenspaces.comp Subtype.val_injective).orthonormal_sigma_orthonormal
      (fun μ => (b μ).orthonormal)
  have hspan (μ : ℝ) (hμ : μ ≠ 0) (u : H) (hu : T u = μ • u) :
      u ∈ Submodule.span ℝ (v '' {i | c i = μ}) := by
    by_cases hu0 : u = 0
    · rw [hu0]; exact Submodule.zero_mem _
    have hue : u ∈ Module.End.eigenspace (T : Module.End ℝ H) μ :=
      Module.End.mem_eigenspace_iff.2 hu
    have hΛ : μ ∈ Λ := ⟨hμ, Module.End.hasEigenvalue_of_hasEigenvector ⟨hue, hu0⟩⟩
    have hsum := congrArg Subtype.val ((b ⟨μ, hΛ⟩).sum_repr' ⟨u, hue⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at hsum
    rw [← hsum]
    refine Submodule.sum_mem _ fun j _ => ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨⟨μ, hΛ⟩, j⟩, rfl, rfl⟩)
  have hTv (a : ι) : T (v a) = c a • v a := Module.End.mem_eigenspace_iff.1 (b a.1 a.2).2
  refine ⟨ι, inferInstance, v, c, hv, fun a => ⟨a.1.2.1, hTv a⟩, ?_, hspan, ?_⟩
  · refine Metric.tendsto_nhds.2 fun ε hε => eventually_cofinite.2 ?_
    simpa only [Real.dist_eq, sub_zero, not_lt] using
      finite_setOf_le_abs_of_orthonormal hT hv hTv hε
  · intro r hr hker
    have hbot := ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hT hT'
    have hmem : r ∈ (⨆ μ, Module.End.eigenspace (T : Module.End ℝ H) μ)ᗮ := by
      rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
      intro μ
      rw [Submodule.mem_orthogonal]
      intro u hu
      rw [Module.End.mem_eigenspace_iff] at hu
      by_cases hμ : μ = 0
      · rw [hμ, zero_smul] at hu
        exact hker u hu
      · have hle : Submodule.span ℝ (v '' {i | c i = μ}) ≤ (ℝ ∙ r)ᗮ := by
          rw [Submodule.span_le]
          rintro - ⟨i, -, rfl⟩
          rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
          exact hr i
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.1 (hle (hspan μ hμ u hu))
    rw [hbot] at hmem
    exact (Submodule.mem_bot ℝ).1 hmem

end Hilbert

/-! ### The integral operator of a continuous kernel -/

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- An `L²` function on a compact group is integrable for the normalized Haar measure. -/
theorem integrable_lpTwo (f : Lp E 2 (TauCeti.haarProb G)) :
    Integrable f (TauCeti.haarProb G) :=
  (Lp.memLp f).integrable one_le_two

omit [FiniteDimensional ℝ E] in
/-- The product of a continuous function and an `L²` function is integrable. -/
theorem integrable_smul_lpTwo (φ : C(G, ℝ)) (f : Lp E 2 (TauCeti.haarProb G)) :
    Integrable (fun y => φ y • f y) (TauCeti.haarProb G) :=
  (integrable_lpTwo f).bdd_smul ‖φ‖ φ.continuous.aestronglyMeasurable
    (ae_of_all _ fun y => φ.norm_coe_le_norm y)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The `L¹` norm is at most the `L²` norm for the normalized Haar measure. -/
theorem integral_norm_le_norm_lpTwo (f : Lp E 2 (TauCeti.haarProb G)) :
    ∫ y, ‖f y‖ ∂TauCeti.haarProb G ≤ ‖f‖ := by
  rw [integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable f),
    ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f), Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)

omit [FiniteDimensional ℝ E] in
/-- `‖∫ φ(y) f(y) dy‖ ≤ ‖φ‖ ‖f‖₂` for a continuous `φ` and an `L²` function `f`. -/
theorem norm_integral_smul_le (φ : C(G, ℝ)) (f : Lp E 2 (TauCeti.haarProb G)) :
    ‖∫ y, φ y • f y ∂TauCeti.haarProb G‖ ≤ ‖φ‖ * ‖f‖ := by
  calc ‖∫ y, φ y • f y ∂TauCeti.haarProb G‖
      ≤ ∫ y, ‖φ‖ * ‖f y‖ ∂TauCeti.haarProb G :=
        norm_integral_le_of_norm_le ((integrable_lpTwo f).norm.const_mul _)
          (ae_of_all _ fun y => by
            rw [norm_smul]
            exact mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm y) (norm_nonneg _))
    _ = ‖φ‖ * ∫ y, ‖f y‖ ∂TauCeti.haarProb G := integral_const_mul _ _
    _ ≤ ‖φ‖ * ‖f‖ := mul_le_mul_of_nonneg_left (integral_norm_le_norm_lpTwo f) (norm_nonneg _)

/-- The pairing `φ ↦ ∫ φ(y) f(y) dy` of continuous functions with a fixed `L²` function. -/
noncomputable def integralSmulCLM (f : Lp E 2 (TauCeti.haarProb G)) : C(G, ℝ) →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun φ => ∫ y, φ y • f y ∂TauCeti.haarProb G
      map_add' := fun φ ψ => by
        simp only [ContinuousMap.add_apply, add_smul]
        exact integral_add (integrable_smul_lpTwo φ f) (integrable_smul_lpTwo ψ f)
      map_smul' := fun a φ => by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
        exact integral_smul a _ }
    ‖f‖ (fun φ => by simpa only [LinearMap.coe_mk, AddHom.coe_mk, mul_comm] using
      norm_integral_smul_le φ f)

omit [FiniteDimensional ℝ E] in
/-- The value of `integralSmulCLM`: `∫ φ(y) f(y) dy`. -/
theorem integralSmulCLM_apply (f : Lp E 2 (TauCeti.haarProb G)) (φ : C(G, ℝ)) :
    integralSmulCLM f φ = ∫ y, φ y • f y ∂TauCeti.haarProb G :=
  rfl

/-- The section `y ↦ k(x, y)` of a kernel, as a continuous map `G → C(G, ℝ)`. -/
noncomputable def kernelSection (k : C(G × G, ℝ)) : C(G, C(G, ℝ)) :=
  ContinuousMap.curry k

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- The value of a kernel section: `k(x, ·)` at `y` is `k(x, y)`. -/
theorem kernelSection_apply (k : C(G × G, ℝ)) (x y : G) : kernelSection k x y = k (x, y) :=
  rfl

omit [Group G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
/-- The uniform norm of a kernel section is at most the uniform norm of the kernel. -/
theorem norm_kernelSection_le (k : C(G × G, ℝ)) (x : G) : ‖kernelSection k x‖ ≤ ‖k‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg k)).2 fun y => k.norm_coe_le_norm (x, y)

/-- The operator `u ↦ (x ↦ ∫ k(x, y) u(y) dy)` from `L²(G, E)` to `C(G, E)`, linear. -/
noncomputable def kernelIntegralₗ (k : C(G × G, ℝ)) :
    Lp E 2 (TauCeti.haarProb G) →ₗ[ℝ] C(G, E) where
  toFun f := ⟨fun x => integralSmulCLM f (kernelSection k x),
    (integralSmulCLM f).continuous.comp (kernelSection k).continuous⟩
  map_add' f g := by
    ext x
    simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, integralSmulCLM_apply]
    rw [← integral_add (integrable_smul_lpTwo _ f) (integrable_smul_lpTwo _ g)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add f g] with y hy
    rw [hy, Pi.add_apply, smul_add]
  map_smul' a f := by
    ext x
    simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, integralSmulCLM_apply,
      RingHom.id_apply]
    rw [← integral_smul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul a f] with y hy
    rw [hy, Pi.smul_apply, smul_comm]

omit [FiniteDimensional ℝ E] in
/-- The bound `‖K u‖ ≤ ‖k‖ ‖u‖₂` behind `kernelIntegral`. -/
theorem norm_kernelIntegralₗ_le (k : C(G × G, ℝ)) (f : Lp E 2 (TauCeti.haarProb G)) :
    ‖kernelIntegralₗ k f‖ ≤ ‖k‖ * ‖f‖ :=
  (ContinuousMap.norm_le _ (by positivity)).2 fun x =>
    (norm_integral_smul_le _ f).trans
      (mul_le_mul_of_nonneg_right (norm_kernelSection_le k x) (norm_nonneg f))

/-- **The integral operator of a continuous kernel**, `(K u)(x) = ∫ k(x, y) u(y) dy`, as a
bounded linear map from `L²(G, E)` (normalized Haar measure) into `C(G, E)` with the uniform
norm. -/
noncomputable def kernelIntegral (k : C(G × G, ℝ)) :
    Lp E 2 (TauCeti.haarProb G) →L[ℝ] C(G, E) :=
  LinearMap.mkContinuous (kernelIntegralₗ k) ‖k‖ (norm_kernelIntegralₗ_le k)

omit [FiniteDimensional ℝ E] in
/-- The value of the integral operator: `(K u)(x) = ∫ k(x, y) u(y) dy`. -/
theorem kernelIntegral_apply (k : C(G × G, ℝ)) (f : Lp E 2 (TauCeti.haarProb G)) (x : G) :
    kernelIntegral k f x = ∫ y, k (x, y) • f y ∂TauCeti.haarProb G :=
  rfl

omit [FiniteDimensional ℝ E] in
/-- The uniform norm of `K u` is at most `‖k‖ ‖u‖₂`. -/
theorem norm_kernelIntegral_apply_le (k : C(G × G, ℝ)) (f : Lp E 2 (TauCeti.haarProb G)) :
    ‖kernelIntegral k f‖ ≤ ‖k‖ * ‖f‖ :=
  norm_kernelIntegralₗ_le k f

omit [FiniteDimensional ℝ E] in
/-- The increment of `K u` between `x` and `x'` is at most
`‖k(x, ·) - k(x', ·)‖ ‖u‖₂`, uniformly in `u` on bounded sets. -/
theorem norm_kernelIntegral_apply_sub_le (k : C(G × G, ℝ)) (f : Lp E 2 (TauCeti.haarProb G))
    (x x' : G) :
    ‖kernelIntegral k f x - kernelIntegral k f x'‖ ≤
      ‖kernelSection k x - kernelSection k x'‖ * ‖f‖ := by
  have h : kernelIntegral k f x - kernelIntegral k f x' =
      integralSmulCLM f (kernelSection k x - kernelSection k x') := by
    rw [map_sub]
    rfl
  rw [h]
  exact norm_integral_smul_le _ f

/-! ### Compactness -/

/-- The image of the closed unit ball of `L²` in the bounded continuous functions. -/
noncomputable def kernelUnitBallImage (k : C(G × G, ℝ)) : Set (BoundedContinuousFunction G E) :=
  (fun f : Lp E 2 (TauCeti.haarProb G) =>
      ContinuousMap.isometryEquivBoundedOfCompact G E (kernelIntegral k f)) ''
    Metric.closedBall 0 1

omit [FiniteDimensional ℝ E] in
/-- The functions of `kernelUnitBallImage k` take values in the closed ball of radius `‖k‖`. -/
theorem kernelUnitBallImage_apply_mem (k : C(G × G, ℝ)) (F : BoundedContinuousFunction G E)
    (x : G) (hF : F ∈ kernelUnitBallImage k) : F x ∈ Metric.closedBall (0 : E) ‖k‖ := by
  obtain ⟨f, hf, rfl⟩ := hF
  rw [Metric.mem_closedBall, dist_zero_right] at hf ⊢
  rw [ContinuousMap.isometryEquivBoundedOfCompact_apply,
    BoundedContinuousFunction.mkOfCompact_apply]
  refine ((kernelIntegral k f).norm_coe_le_norm x).trans ?_
  calc ‖kernelIntegral k f‖ ≤ ‖k‖ * ‖f‖ := norm_kernelIntegral_apply_le k f
    _ ≤ ‖k‖ * 1 := by gcongr
    _ = ‖k‖ := mul_one _

omit [FiniteDimensional ℝ E] in
/-- The functions of `kernelUnitBallImage k` form an equicontinuous family. -/
theorem equicontinuous_kernelUnitBallImage (k : C(G × G, ℝ)) :
    Equicontinuous ((↑) : kernelUnitBallImage (E := E) k → G → E) := by
  intro x₀
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.1 ((kernelSection k).continuous.tendsto x₀) ε hε] with x hx
  rintro ⟨-, f, hf, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hf
  rw [dist_eq_norm] at hx ⊢
  calc ‖kernelIntegral k f x₀ - kernelIntegral k f x‖
      ≤ ‖kernelSection k x₀ - kernelSection k x‖ * ‖f‖ :=
        norm_kernelIntegral_apply_sub_le k f x₀ x
    _ ≤ ‖kernelSection k x₀ - kernelSection k x‖ * 1 := by gcongr
    _ = ‖kernelSection k x - kernelSection k x₀‖ := by rw [mul_one, norm_sub_rev]
    _ < ε := hx

/-- **The integral operator of a continuous kernel is compact** from `L²(G, E)` to `C(G, E)`
(Arzelà–Ascoli). -/
theorem isCompactOperator_kernelIntegral (k : C(G × G, ℝ)) :
    IsCompactOperator (kernelIntegral (E := E) k) := by
  have hcpt : IsCompact (closure (kernelUnitBallImage (E := E) k)) :=
    BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall (0 : E) ‖k‖) _
      (kernelUnitBallImage_apply_mem k) (equicontinuous_kernelUnitBallImage k)
  refine (isCompactOperator_iff_image_closedBall_subset_compact
    (kernelIntegral (E := E) k).toLinearMap one_pos).2
    ⟨(ContinuousMap.isometryEquivBoundedOfCompact G E).symm ''
        closure (kernelUnitBallImage k),
      hcpt.image (ContinuousMap.isometryEquivBoundedOfCompact G E).symm.continuous, ?_⟩
  rintro - ⟨f, hf, rfl⟩
  exact ⟨_, subset_closure ⟨f, hf, rfl⟩,
    (ContinuousMap.isometryEquivBoundedOfCompact G E).symm_apply_apply _⟩

/-- **The integral operator of a continuous kernel on `L²(G, E)`**: `kernelIntegral k` read back
in `L²`. -/
noncomputable def kernelOperatorL2 (k : C(G × G, ℝ)) :
    Lp E 2 (TauCeti.haarProb G) →L[ℝ] Lp E 2 (TauCeti.haarProb G) :=
  (ContinuousMap.toLp 2 (TauCeti.haarProb G) ℝ).comp (kernelIntegral k)

/-- `kernelOperatorL2 k` is `kernelIntegral k` followed by `ContinuousMap.toLp`. -/
theorem kernelOperatorL2_apply (k : C(G × G, ℝ)) (f : Lp E 2 (TauCeti.haarProb G)) :
    kernelOperatorL2 k f = ContinuousMap.toLp 2 (TauCeti.haarProb G) ℝ (kernelIntegral k f) :=
  rfl

/-- The integral operator of a continuous kernel is compact on `L²(G, E)`. -/
theorem isCompactOperator_kernelOperatorL2 (k : C(G × G, ℝ)) :
    IsCompactOperator (kernelOperatorL2 (E := E) k) :=
  (isCompactOperator_kernelIntegral k).clm_comp (ContinuousMap.toLp 2 (TauCeti.haarProb G) ℝ)

/-! ### The operator on continuous functions -/

/-- **The operator `K` of Section 0.4** on `V = C(G, E)`: `(K f)(x) = ∫ k(x, y) f(y) dy` for the
normalized Haar measure. -/
noncomputable def kernelIntegralOperator (k : C(G × G, ℝ)) : C(G, E) →L[ℝ] C(G, E) :=
  (kernelIntegral k).comp (ContinuousMap.toLp 2 (TauCeti.haarProb G) ℝ)

/-- `K` on `C(G, E)` is `ContinuousMap.toLp` followed by `kernelIntegral k`. -/
theorem kernelIntegralOperator_eq (k : C(G × G, ℝ)) (f : C(G, E)) :
    kernelIntegralOperator k f = kernelIntegral k (ContinuousMap.toLp 2 (TauCeti.haarProb G) ℝ f) :=
  rfl

/-- The value of the operator `K`: `(K f)(x) = ∫ k(x, y) f(y) dy`. -/
theorem kernelIntegralOperator_apply (k : C(G × G, ℝ)) (f : C(G, E)) (x : G) :
    kernelIntegralOperator k f x = ∫ y, k (x, y) • f y ∂TauCeti.haarProb G := by
  rw [kernelIntegralOperator_eq, kernelIntegral_apply]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (E := E) (p := 2) (TauCeti.haarProb G) (𝕜 := ℝ) f]
    with y hy
  rw [hy]

/-- `K` on `C(G, E)` and `kernelOperatorL2 k` agree under `ContinuousMap.toLp`. -/
theorem toLp_kernelIntegralOperator (k : C(G × G, ℝ)) (f : C(G, E)) :
    ContinuousMap.toLp 2 (TauCeti.haarProb G) ℝ (kernelIntegralOperator k f) =
      kernelOperatorL2 k (ContinuousMap.toLp 2 (TauCeti.haarProb G) ℝ f) :=
  rfl

/-- The `L²` inner product of two continuous functions is `∫ ⟪f x, g x⟫ dx`. -/
theorem inner_toLp_toLp (f g : C(G, E)) :
    ⟪ContinuousMap.toLp 2 (TauCeti.haarProb G) ℝ f,
      ContinuousMap.toLp 2 (TauCeti.haarProb G) ℝ g⟫_ℝ =
      ∫ x, ⟪f x, g x⟫_ℝ ∂TauCeti.haarProb G := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (E := E) (p := 2) (TauCeti.haarProb G) (𝕜 := ℝ) f,
    ContinuousMap.coeFn_toLp (E := E) (p := 2) (TauCeti.haarProb G) (𝕜 := ℝ) g] with x hf hg
  rw [hf, hg]

/-! ### Symmetry -/

/-- The continuous map `x ↦ (y ↦ k(x, y) H(x))` into `C(G, E)`. -/
noncomputable def weightedKernelSection (k : C(G × G, ℝ)) (H : C(G, E)) : C(G, C(G, E)) :=
  ContinuousMap.curry ⟨fun p : G × G => k p • H p.1, k.continuous.smul (H.continuous.comp
    continuous_fst)⟩

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [FiniteDimensional ℝ E] in
/-- The value of `weightedKernelSection`: `k(x, y) H(x)`. -/
theorem weightedKernelSection_apply (k : C(G × G, ℝ)) (H : C(G, E)) (x y : G) :
    weightedKernelSection k H x y = k (x, y) • H x :=
  rfl

/-- The pairing of `K u` with a continuous `H` is the pairing of `u` with the average of the
weighted kernel sections `x ↦ k(x, ·) H(x)`. -/
theorem inner_kernelOperatorL2_toLp (k : C(G × G, ℝ)) (f : Lp E 2 (TauCeti.haarProb G))
    (H : C(G, E)) :
    ⟪kernelOperatorL2 k f, ContinuousMap.toLp 2 (TauCeti.haarProb G) ℝ H⟫_ℝ =
      ⟪f, ContinuousMap.toLp 2 (TauCeti.haarProb G) ℝ
        (∫ x, weightedKernelSection k H x ∂TauCeti.haarProb G)⟫_ℝ := by
  let L : C(G, E) →L[ℝ] Lp E 2 (TauCeti.haarProb G) :=
    ContinuousMap.toLp 2 (TauCeti.haarProb G) ℝ
  have hint : Integrable (fun x => weightedKernelSection k H x) (TauCeti.haarProb G) :=
    integrable_haarProb (weightedKernelSection k H).continuous
  have hint' : Integrable (fun x => L (weightedKernelSection k H x)) (TauCeti.haarProb G) :=
    integrable_haarProb (L.continuous.comp (weightedKernelSection k H).continuous)
  rw [← L.integral_comp_comm hint, ← integral_inner hint', kernelOperatorL2_apply,
    L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (E := E) (p := 2) (TauCeti.haarProb G) (𝕜 := ℝ)
      (kernelIntegral k f),
    ContinuousMap.coeFn_toLp (E := E) (p := 2) (TauCeti.haarProb G) (𝕜 := ℝ) H] with x h1 h2
  have hi : Integrable (fun y => k (x, y) • f y) (TauCeti.haarProb G) :=
    integrable_smul_lpTwo (kernelSection k x) f
  rw [h1, h2, kernelIntegral_apply, real_inner_comm, ← integral_inner hi, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (E := E) (p := 2) (TauCeti.haarProb G) (𝕜 := ℝ)
    (weightedKernelSection k H x)] with y hy
  rw [hy, weightedKernelSection_apply, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm]

/-- For a symmetric kernel the average of the weighted kernel sections `x ↦ k(x, ·) H(x)` is
`K H`. -/
theorem integral_weightedKernelSection (k : C(G × G, ℝ)) (hk : ∀ x y, k (x, y) = k (y, x))
    (H : C(G, E)) :
    ∫ x, weightedKernelSection k H x ∂TauCeti.haarProb G =
      kernelIntegral k (ContinuousMap.toLp 2 (TauCeti.haarProb G) ℝ H) := by
  ext y
  have hint : Integrable (fun x => weightedKernelSection k H x) (TauCeti.haarProb G) :=
    integrable_haarProb (weightedKernelSection k H).continuous
  have h := (ContinuousMap.evalCLM ℝ y).integral_comp_comm hint
  simp only [ContinuousMap.evalCLM_apply, weightedKernelSection_apply] at h
  rw [← h, kernelIntegral_apply]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (E := E) (p := 2) (TauCeti.haarProb G) (𝕜 := ℝ) H]
    with x hx
  rw [hx, hk]

/-- **The integral operator of a symmetric kernel is symmetric** on `L²(G, E)`. -/
theorem isSymmetric_kernelOperatorL2 (k : C(G × G, ℝ)) (hk : ∀ x y, k (x, y) = k (y, x)) :
    (kernelOperatorL2 (E := E) k : Lp E 2 (TauCeti.haarProb G) →ₗ[ℝ] _).IsSymmetric := by
  intro f g
  simp only [ContinuousLinearMap.coe_coe]
  have key : ∀ H : C(G, E),
      ⟪kernelOperatorL2 k f, ContinuousMap.toLp 2 (TauCeti.haarProb G) ℝ H⟫_ℝ =
        ⟪f, kernelOperatorL2 k (ContinuousMap.toLp 2 (TauCeti.haarProb G) ℝ H)⟫_ℝ := by
    intro H
    rw [inner_kernelOperatorL2_toLp, integral_weightedKernelSection k hk, kernelOperatorL2_apply]
  have hcont₁ : Continuous fun u : Lp E 2 (TauCeti.haarProb G) =>
      ⟪kernelOperatorL2 k f, u⟫_ℝ :=
    continuous_const.inner continuous_id
  have hcont₂ : Continuous fun u : Lp E 2 (TauCeti.haarProb G) =>
      ⟪f, kernelOperatorL2 k u⟫_ℝ :=
    continuous_const.inner (kernelOperatorL2 k).continuous
  exact congrFun
    ((ContinuousMap.toLp_denseRange (E := E) (p := 2) (TauCeti.haarProb G) ℝ
      (by simp)).equalizer hcont₁ hcont₂ (funext key)) g

/-- **The operator `K` is symmetric**, `(K f, g) = (f, K g)` with `(f, g) = ∫ ⟪f x, g x⟫ dx`.
Bredon, *Introduction to Compact Transformation Groups*, Section 0.4 (p. 15). -/
theorem integral_inner_kernelIntegralOperator_comm (k : C(G × G, ℝ))
    (hk : ∀ x y, k (x, y) = k (y, x)) (f g : C(G, E)) :
    ∫ x, ⟪kernelIntegralOperator k f x, g x⟫_ℝ ∂TauCeti.haarProb G =
      ∫ x, ⟪f x, kernelIntegralOperator k g x⟫_ℝ ∂TauCeti.haarProb G := by
  rw [← inner_toLp_toLp, ← inner_toLp_toLp, toLp_kernelIntegralOperator,
    toLp_kernelIntegralOperator]
  exact isSymmetric_kernelOperatorL2 k hk _ _

/-! ### The facts (a)–(c) -/

/-- A function with `K f = t f` in `C(G, E)` gives `K (toLp f) = t toLp f` in `L²`. -/
theorem kernelOperatorL2_toLp_eq_smul (k : C(G × G, ℝ)) {f : C(G, E)} {t : ℝ}
    (h : kernelIntegralOperator k f = t • f) :
    kernelOperatorL2 k (ContinuousMap.toLp 2 (TauCeti.haarProb G) ℝ f) =
      t • ContinuousMap.toLp 2 (TauCeti.haarProb G) ℝ f := by
  rw [← toLp_kernelIntegralOperator, h, map_smul]

/-- **Fact (a) of Section 0.4**: for `c > 0` there are only finitely many characteristic values
`λ` of `K` with `|λ| > c`. Bredon, *Introduction to Compact Transformation Groups*, Section 0.4,
fact (a) (p. 16). -/
theorem finite_setOf_charValue (k : C(G × G, ℝ)) (hk : ∀ x y, k (x, y) = k (y, x)) {c : ℝ}
    (hc : 0 < c) :
    {t : ℝ | c < |t| ∧ ∃ φ : C(G, E), φ ≠ 0 ∧ kernelIntegralOperator k φ = t • φ}.Finite := by
  refine (finite_setOf_le_abs_hasEigenvalue (isCompactOperator_kernelOperatorL2 (E := E) k)
    (isSymmetric_kernelOperatorL2 k hk) hc).subset ?_
  rintro t ⟨ht, φ, hφ, h⟩
  refine ⟨ht.le, Module.End.hasEigenvalue_of_hasEigenvector
    (x := ContinuousMap.toLp 2 (TauCeti.haarProb G) ℝ φ)
    ⟨Module.End.mem_eigenspace_iff.2 (kernelOperatorL2_toLp_eq_smul k h), fun h0 => hφ ?_⟩⟩
  exact ContinuousMap.toLp_injective (TauCeti.haarProb G) (h0.trans (map_zero _).symm)

/-- **Fact (b) of Section 0.4**: for `λ ≠ 0` the characteristic functions of `K` belonging to `λ`
(with `0`) form a finite-dimensional space. Bredon, *Introduction to Compact Transformation
Groups*, Section 0.4, fact (b) (p. 16). -/
theorem finiteDimensional_eigenspace_kernelIntegralOperator (k : C(G × G, ℝ)) {t : ℝ}
    (ht : t ≠ 0) :
    FiniteDimensional ℝ (Module.End.eigenspace
      (kernelIntegralOperator (E := E) k : C(G, E) →ₗ[ℝ] C(G, E)) t) := by
  have := ContinuousLinearMap.finite_dimensional_eigenspace
    (isCompactOperator_kernelOperatorL2 (E := E) k) t ht
  let L := (ContinuousMap.toLp 2 (TauCeti.haarProb G) ℝ :
      C(G, E) →L[ℝ] Lp E 2 (TauCeti.haarProb G)).toLinearMap.restrict
    (p := Module.End.eigenspace (kernelIntegralOperator (E := E) k : C(G, E) →ₗ[ℝ] C(G, E)) t)
    (q := Module.End.eigenspace (kernelOperatorL2 (E := E) k).toLinearMap t)
    (fun f hf => Module.End.mem_eigenspace_iff.2
      (kernelOperatorL2_toLp_eq_smul k (Module.End.mem_eigenspace_iff.1 hf)))
  refine Module.Finite.of_injective L fun f g hfg => Subtype.ext ?_
  exact ContinuousMap.toLp_injective (TauCeti.haarProb G) (congrArg Subtype.val hfg)

/-- **Fact (c) of Section 0.4**: there are a countable family `φᵢ` of characteristic functions of
`K`, orthonormal for `(f, g) = ∫ ⟪f x, g x⟫ dx`, with nonzero characteristic values `cᵢ` tending
to `0`, such that every characteristic function belonging to a value `λ ≠ 0` is a linear
combination of the `φᵢ` with `cᵢ = λ`, and for every `f ∈ C(G, E)` the Fourier series
`Σ (K f, φᵢ) φᵢ` converges to `K f` uniformly (unconditionally, in the uniform norm of
`C(G, E)`). Bredon, *Introduction to Compact Transformation Groups*, Section 0.4, fact (c)
(p. 16). -/
theorem exists_orthonormal_charFunction_hasSum (k : C(G × G, ℝ))
    (hk : ∀ x y, k (x, y) = k (y, x)) :
    ∃ (ι : Type) (_ : Countable ι) (φ : ι → C(G, E)) (c : ι → ℝ),
      (∀ i, c i ≠ 0 ∧ φ i ≠ 0 ∧ kernelIntegralOperator k (φ i) = c i • φ i) ∧
      (∀ i, ∫ x, ⟪φ i x, φ i x⟫_ℝ ∂TauCeti.haarProb G = 1) ∧
      (∀ i j, i ≠ j → ∫ x, ⟪φ i x, φ j x⟫_ℝ ∂TauCeti.haarProb G = 0) ∧
      Tendsto c cofinite (𝓝 0) ∧
      (∀ t : ℝ, t ≠ 0 → ∀ ψ : C(G, E), kernelIntegralOperator k ψ = t • ψ →
        ψ ∈ Submodule.span ℝ (φ '' {i | c i = t})) ∧
      ∀ f : C(G, E), HasSum
        (fun i => (∫ x, ⟪kernelIntegralOperator k f x, φ i x⟫_ℝ ∂TauCeti.haarProb G) • φ i)
        (kernelIntegralOperator k f) := by
  classical
  set L : C(G, E) →L[ℝ] Lp E 2 (TauCeti.haarProb G) :=
    ContinuousMap.toLp 2 (TauCeti.haarProb G) ℝ with hL
  have hTs : (kernelOperatorL2 (E := E) k : Lp E 2 (TauCeti.haarProb G) →ₗ[ℝ] _).IsSymmetric :=
    isSymmetric_kernelOperatorL2 k hk
  have hTs' (x y : Lp E 2 (TauCeti.haarProb G)) :
      ⟪kernelOperatorL2 k x, y⟫_ℝ = ⟪x, kernelOperatorL2 k y⟫_ℝ :=
    hTs x y
  have hLinj : Function.Injective L := ContinuousMap.toLp_injective (TauCeti.haarProb G)
  obtain ⟨ι, hι, v, c, hv, hev, hc0, hspan, hzero⟩ :=
    exists_orthonormal_eigenvectors_of_isCompactOperator
      (isCompactOperator_kernelOperatorL2 (E := E) k) hTs
  let φ : ι → C(G, E) := fun i => (c i)⁻¹ • kernelIntegral k (v i)
  have hLφ (i : ι) : L (φ i) = v i := by
    simp only [φ, map_smul]
    rw [← kernelOperatorL2_apply, (hev i).2, smul_smul, inv_mul_cancel₀ (hev i).1,
      one_smul]
  have hKφ (i : ι) : kernelIntegralOperator k (φ i) = c i • φ i := by
    rw [kernelIntegralOperator_eq, ← hL, hLφ]
    simp only [φ, smul_smul, mul_inv_cancel₀ (hev i).1, one_smul]
  have hinner (i j : ι) : ∫ x, ⟪φ i x, φ j x⟫_ℝ ∂TauCeti.haarProb G = ⟪v i, v j⟫_ℝ := by
    rw [← inner_toLp_toLp, ← hL, hLφ, hLφ]
  refine ⟨ι, hι, φ, c, fun i => ⟨(hev i).1, fun h0 => hv.ne_zero i ?_, hKφ i⟩,
    fun i => ?_, fun i j hij => ?_, hc0, ?_, ?_⟩
  · rw [← hLφ, h0, map_zero]
  · rw [hinner, real_inner_self_eq_norm_sq, hv.1, one_pow]
  · rw [hinner, hv.2 hij]
  · intro t ht ψ hψ
    have hmem := hspan t ht (L ψ) (kernelOperatorL2_toLp_eq_smul k hψ)
    have himg : v '' {i | c i = t} = L '' (φ '' {i | c i = t}) := by
      rw [Set.image_image]
      exact Set.image_congr fun i _ => (hLφ i).symm
    rw [himg, show ⇑L = ⇑(L : C(G, E) →ₗ[ℝ] Lp E 2 (TauCeti.haarProb G)) from rfl,
      Submodule.span_image] at hmem
    obtain ⟨y, hy, hyψ⟩ := hmem
    rwa [← hLinj hyψ]
  · intro f
    set a : ι → ℝ := fun i => ⟪v i, L f⟫_ℝ with ha
    have hsum : Summable fun i => a i • v i := by
      have h := (hv.orthogonalFamily.summable_iff_norm_sq_summable (fun i => a i)).2
        (hv.inner_products_summable (L f))
      simpa only [LinearIsometry.toSpanSingleton_apply] using h
    set p := ∑' i, a i • v i
    have hp : HasSum (fun i => a i • v i) p := hsum.hasSum
    have hpi (i : ι) : ⟪v i, p⟫_ℝ = a i := by
      have h1 := hp.mapL (innerSL ℝ (v i))
      have h2 : HasSum (fun j => (innerSL ℝ (v i)) (a j • v j)) (a i) := by
        convert hasSum_ite_eq i (a i) using 1
        funext j
        rw [innerSL_apply_apply, real_inner_smul_right]
        by_cases hji : j = i
        · subst hji
          simp [hv.1]
        · simp [hji, hv.2 (Ne.symm hji)]
      exact h1.unique h2
    have hTq : kernelOperatorL2 k (L f - p) = 0 := by
      refine hzero _ (fun i => ?_) (fun u hu => ?_)
      · rw [← hTs' (v i), (hev i).2, real_inner_smul_left, inner_sub_right, hpi, ha, sub_self,
          mul_zero]
      · rw [← hTs' u, hu, inner_zero_left]
    have hKp : kernelIntegral k p = kernelIntegralOperator k f := by
      have h0 : kernelIntegral k (L f - p) = 0 :=
        hLinj (by rw [← kernelOperatorL2_apply, hTq, map_zero])
      rw [map_sub, sub_eq_zero] at h0
      rw [kernelIntegralOperator_eq, ← hL, h0]
    have hS := hp.mapL (kernelIntegral k)
    rw [hKp] at hS
    convert hS using 1
    funext i
    have hcoef : ∫ x, ⟪kernelIntegralOperator k f x, φ i x⟫_ℝ ∂TauCeti.haarProb G =
        c i * a i := by
      rw [← inner_toLp_toLp, ← hL, hLφ, toLp_kernelIntegralOperator, ← hL, hTs',
        (hev i).2, real_inner_smul_right, ha, real_inner_comm]
    rw [hcoef, map_smul]
    simp only [φ, smul_smul]
    rw [mul_comm (c i) (a i), mul_assoc, mul_inv_cancel₀ (hev i).1, mul_one]

end TopComb
