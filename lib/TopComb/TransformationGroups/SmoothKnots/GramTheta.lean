module

public import TopComb.TransformationGroups.KnotSpaceGram
public import TopComb.Smooth.WhitneyTheorem
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# The orbit map `θ` of `ℂⁿ`

The orbit map of the action of `O(n)` on `ℂⁿ = ℝⁿ × ℝⁿ` is (G. E. Bredon, *Introduction to Compact
Transformation Groups*, Academic Press, 1972, p. 334)
`θ(z) = (‖z‖⁴ - |z₁² + … + zₙ²|², z₁² + … + zₙ²) ∈ ℝ₊ × ℂ`.
With `z = u + iv` it is `θ(u, v) = (4(|u|²|v|² - ⟨u, v⟩²), |u|² - |v|² + 2i⟨u, v⟩)`.

* `TopComb.gramTheta`: the map `θ`;
* `TopComb.gramTheta_eq_iff`, `TopComb.exists_gramTheta_eq`: its fibres are the orbits, and its
  image is `ℝ₊ × ℂ` for `n ≥ 2`;
* `TopComb.surjective_fderiv_gramTheta`: `θ` is a submersion where the first component is positive;
* `TopComb.exists_fderiv_gramTheta_snd`: the second component is a submersion off the origin.
-/

@[expose] public section

noncomputable section

open Set Function MulAction Matrix Topology Complex

open scoped ContDiff ComplexConjugate InnerProductSpace

namespace TopComb

variable {n : ℕ}

/-- **The orbit map `θ : ℂⁿ → ℝ₊ × ℂ`** (Bredon, *Introduction to Compact Transformation Groups*,
p. 334), `θ(z) = (‖z‖⁴ - |∑ zᵢ²|², ∑ zᵢ²)`, for `z = u + iv` given as the pair `(u, v)`. -/
def gramTheta (M : FramePair n) : ℝ × ℂ :=
  ((pairGram M).1 ^ 2 - normSq (pairGram M).2, (pairGram M).2)

theorem gramTheta_fst (M : FramePair n) :
    (gramTheta M).1 = (pairGram M).1 ^ 2 - normSq (pairGram M).2 := rfl

theorem gramTheta_snd (M : FramePair n) : (gramTheta M).2 = (pairGram M).2 := rfl

theorem pairGram_fst (M : FramePair n) : (pairGram M).1 = ‖M.1‖ ^ 2 + ‖M.2‖ ^ 2 := rfl

theorem pairGram_snd_re (M : FramePair n) : (pairGram M).2.re = ‖M.1‖ ^ 2 - ‖M.2‖ ^ 2 := rfl

theorem pairGram_snd_im (M : FramePair n) : (pairGram M).2.im = 2 * ⟪M.1, M.2⟫_ℝ := rfl

theorem pairGram_fst_nonneg (M : FramePair n) : 0 ≤ (pairGram M).1 := by
  rw [pairGram_fst]
  positivity

/-- The trace of the Gram matrix is `‖z‖² = √(θ₀ + |q|²)`. -/
theorem pairGram_fst_eq (M : FramePair n) :
    (pairGram M).1 = √((gramTheta M).1 + normSq (gramTheta M).2) := by
  rw [gramTheta_fst, gramTheta_snd, sub_add_cancel, Real.sqrt_sq (pairGram_fst_nonneg M)]

theorem gramTheta_nonneg (M : FramePair n) : 0 ≤ (gramTheta M).1 := by
  rw [gramTheta_fst, sub_nonneg, normSq_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (pairGram_mem M) 2

theorem gramTheta_mem (M : FramePair n) : gramTheta M ∈ Whitney.halfSpace ℂ := gramTheta_nonneg M

theorem gramTheta_smul (g : orthogonalGroup (Fin n) ℝ) (M : FramePair n) :
    gramTheta (g • M) = gramTheta M := by
  rw [gramTheta, pairGram_smul, gramTheta]

theorem gramTheta_eq_iff_pairGram {M M' : FramePair n} :
    gramTheta M = gramTheta M' ↔ pairGram M = pairGram M' := by
  refine ⟨fun h ↦ Prod.ext ?_ (congrArg (fun p : ℝ × ℂ ↦ p.2) h : (gramTheta M).2 = _),
    fun h ↦ by rw [gramTheta, h, gramTheta]⟩
  rw [pairGram_fst_eq, h, ← pairGram_fst_eq]

/-- **The fibres of `θ` are the orbits.** -/
theorem gramTheta_eq_iff {M M' : FramePair n} :
    gramTheta M = gramTheta M' ↔ ∃ g : orthogonalGroup (Fin n) ℝ, g • M' = M := by
  refine ⟨fun h ↦ exists_smul_eq_of_pairGram_eq (gramTheta_eq_iff_pairGram.1 h.symm), ?_⟩
  rintro ⟨g, rfl⟩
  exact gramTheta_smul g M'

theorem gramTheta_eq_zero_iff {M : FramePair n} : gramTheta M = 0 ↔ M = 0 := by
  constructor
  · intro h
    have h1 := pairGram_fst_eq M
    rw [h, pairGram_fst] at h1
    have h2 : ‖M.1‖ ^ 2 + ‖M.2‖ ^ 2 = 0 := by simpa using h1
    have h3 : ‖M.1‖ = 0 := by nlinarith [sq_nonneg ‖M.1‖, sq_nonneg ‖M.2‖]
    have h4 : ‖M.2‖ = 0 := by nlinarith [sq_nonneg ‖M.1‖, sq_nonneg ‖M.2‖]
    exact Prod.ext (norm_eq_zero.1 h3) (norm_eq_zero.1 h4)
  · rintro rfl
    refine Prod.ext ?_ ?_
    · simp [gramTheta, pairGram]
    · refine Complex.ext ?_ ?_ <;> simp [gramTheta, pairGram]

/-- **The image of `θ` is `ℝ₊ × ℂ`.** -/
theorem exists_gramTheta_eq (hn : 2 ≤ n) {p : ℝ × ℂ} (hp : 0 ≤ p.1) :
    ∃ M : FramePair n, gramTheta M = p := by
  have h0 : 0 ≤ p.1 + normSq p.2 := add_nonneg hp (normSq_nonneg _)
  have h1 : (√(p.1 + normSq p.2), p.2) ∈ gramCone := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← normSq_eq_norm_sq]
    exact le_add_of_nonneg_left hp
  refine ⟨gramSection hn (√(p.1 + normSq p.2), p.2), ?_⟩
  rw [gramTheta, pairGram_gramSection hn h1]
  exact Prod.ext (by rw [Real.sq_sqrt h0, add_sub_cancel_right]) rfl

/-! ### Smoothness -/

theorem contDiff_pairGram : ContDiff ℝ ∞ (pairGram : FramePair n → ℝ × ℂ) := by
  have h1 : ContDiff ℝ ∞ fun M : FramePair n ↦ ‖M.1‖ ^ 2 := contDiff_fst.norm_sq ℝ
  have h2 : ContDiff ℝ ∞ fun M : FramePair n ↦ ‖M.2‖ ^ 2 := contDiff_snd.norm_sq ℝ
  have h3 : ContDiff ℝ ∞ fun M : FramePair n ↦ 2 * ⟪M.1, M.2⟫_ℝ :=
    contDiff_const.mul (contDiff_fst.inner ℝ contDiff_snd)
  exact (h1.add h2).prodMk
    (Complex.equivRealProdCLM.symm.contDiff.comp ((h1.sub h2).prodMk h3))

theorem contDiff_normSq : ContDiff ℝ ∞ normSq := by
  have h : (normSq : ℂ → ℝ) = fun z ↦ ‖z‖ ^ 2 := funext normSq_eq_norm_sq
  rw [h]
  exact contDiff_norm_sq ℝ

theorem contDiff_gramTheta : ContDiff ℝ ∞ (gramTheta : FramePair n → ℝ × ℂ) :=
  (((contDiff_fst.comp contDiff_pairGram).pow 2).sub
    (contDiff_normSq.comp (contDiff_snd.comp contDiff_pairGram))).prodMk
      (contDiff_snd.comp contDiff_pairGram)

/-- The polar form of the Gram matrix. -/
def pairGramPolar (M N : FramePair n) : ℝ × ℂ :=
  (2 * ⟪M.1, N.1⟫_ℝ + 2 * ⟪M.2, N.2⟫_ℝ,
    ⟨2 * ⟪M.1, N.1⟫_ℝ - 2 * ⟪M.2, N.2⟫_ℝ, 2 * (⟪M.1, N.2⟫_ℝ + ⟪M.2, N.1⟫_ℝ)⟩)

theorem pairGram_add_smul (M N : FramePair n) (t : ℝ) :
    pairGram (M + t • N) = pairGram M + t • pairGramPolar M N + t ^ 2 • pairGram N := by
  have h : ∀ u h : EuclideanSpace ℝ (Fin n),
      ‖u + t • h‖ ^ 2 = ‖u‖ ^ 2 + t * (2 * ⟪u, h⟫_ℝ) + t ^ 2 * ‖h‖ ^ 2 := by
    intro u h
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have h' : ⟪M.1 + t • N.1, M.2 + t • N.2⟫_ℝ =
      ⟪M.1, M.2⟫_ℝ + t * (⟪M.1, N.2⟫_ℝ + ⟪M.2, N.1⟫_ℝ) + t ^ 2 * ⟪N.1, N.2⟫_ℝ := by
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm N.1 M.2]
    ring
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  · simp only [pairGram, pairGramPolar, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, h,
      smul_eq_mul]
    ring
  · simp only [pairGram, pairGramPolar, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, h,
      Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
    ring
  · simp only [pairGram, pairGramPolar, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      h', Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul]
    ring

/-- The derivative in the direction `v` of a map that is a polynomial of degree 2 on the line
`a + t v`. -/
theorem fderiv_apply_of_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {a v : E} (hf : DifferentiableAt ℝ f a)
    {b c : F} (h : ∀ t : ℝ, f (a + t • v) = f a + t • b + t ^ 2 • c) : fderiv ℝ f a v = b := by
  have h1 : HasDerivAt (fun t : ℝ ↦ f (a + t • v)) (fderiv ℝ f a v) 0 :=
    hf.hasFDerivAt.hasLineDerivAt v
  have h2 : HasDerivAt (fun t : ℝ ↦ f a + t • b + t ^ 2 • c) b 0 := by
    have h3 := (((hasDerivAt_id (0 : ℝ)).smul_const b).const_add (f a)).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).smul_const c)
    convert h3 using 1
    · funext t
      simp
    · simp
  rw [funext h] at h1
  exact h1.unique h2

theorem fderiv_pairGram (M N : FramePair n) : fderiv ℝ pairGram M N = pairGramPolar M N :=
  fderiv_apply_of_line (contDiff_pairGram.differentiable (by simp) M) (pairGram_add_smul M N)

/-- The direction of the motion `z ↦ z + t (c z̄)`. -/
theorem pairGramPolar_conj (M : FramePair n) (c : ℂ) :
    pairGramPolar M (c.re • (M.1, -M.2) + c.im • (M.2, M.1)) =
      (2 * (c.re * (pairGram M).2.re + c.im * (pairGram M).2.im),
        (2 * (pairGram M).1 : ℝ) • c) := by
  have h := real_inner_comm M.1 M.2
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  · simp only [pairGramPolar, pairGram, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      inner_add_right, real_inner_smul_right, inner_neg_right, real_inner_self_eq_norm_sq, h]
    ring
  · simp only [pairGramPolar, pairGram, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      inner_add_right, real_inner_smul_right, inner_neg_right, real_inner_self_eq_norm_sq, h,
      Complex.real_smul, Complex.re_ofReal_mul]
    ring
  · simp only [pairGramPolar, pairGram, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      inner_add_right, real_inner_smul_right, inner_neg_right, real_inner_self_eq_norm_sq, h,
      Complex.real_smul, Complex.im_ofReal_mul]
    ring

theorem pairGramPolar_self (M : FramePair n) : pairGramPolar M M = (2 : ℝ) • pairGram M := by
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  · simp only [pairGramPolar, pairGram, real_inner_self_eq_norm_sq, Prod.smul_fst, smul_eq_mul]
    ring
  · simp only [pairGramPolar, pairGram, real_inner_self_eq_norm_sq, Prod.smul_snd,
      Complex.real_smul, Complex.re_ofReal_mul]
    ring
  · simp only [pairGramPolar, pairGram, real_inner_comm M.1 M.2, Prod.smul_snd,
      Complex.real_smul, Complex.im_ofReal_mul]
    ring

theorem fderiv_gramTheta (M N : FramePair n) :
    fderiv ℝ gramTheta M N = (2 * (pairGram M).1 * (pairGramPolar M N).1 -
      2 * ((pairGram M).2.re * (pairGramPolar M N).2.re +
        (pairGram M).2.im * (pairGramPolar M N).2.im), (pairGramPolar M N).2) := by
  let q : ℝ × ℂ → ℝ × ℂ := fun p ↦ (p.1 ^ 2 - normSq p.2, p.2)
  have hq : ContDiff ℝ ∞ q :=
    ((contDiff_fst.pow 2).sub (contDiff_normSq.comp contDiff_snd)).prodMk contDiff_snd
  have h1 : ∀ p v : ℝ × ℂ, fderiv ℝ q p v =
      (2 * p.1 * v.1 - 2 * (p.2.re * v.2.re + p.2.im * v.2.im), v.2) := by
    intro p v
    refine fderiv_apply_of_line (c := (v.1 ^ 2 - normSq v.2, 0)) (hq.differentiable (by simp) p)
      fun t ↦ Prod.ext ?_ ?_
    · simp only [q, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, normSq_apply,
        Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul,
        Complex.im_ofReal_mul, smul_eq_mul]
      ring
    · simp [q]
  have h2 : fderiv ℝ (q ∘ pairGram) M = _ := fderiv_comp M
    (hq.differentiable (by simp) _) (contDiff_pairGram.differentiable (by simp) M)
  have h3 : (gramTheta : FramePair n → ℝ × ℂ) = q ∘ pairGram := rfl
  rw [h3, h2, ContinuousLinearMap.comp_apply, fderiv_pairGram, h1]

/-- **The second component of `θ` is a submersion off the origin.** -/
theorem exists_fderiv_gramTheta_snd {M : FramePair n} (hM : M ≠ 0) (c : ℂ) :
    ∃ N, (fderiv ℝ gramTheta M N).2 = c := by
  have h0 : 2 * (pairGram M).1 ≠ 0 := by
    intro h
    refine hM (gramTheta_eq_zero_iff.1 ?_)
    have h1 : (pairGram M).1 = 0 := by linarith
    have h2 : (pairGram M).2 = 0 := norm_le_zero_iff.1 (h1 ▸ pairGram_mem M)
    refine Prod.ext ?_ h2
    rw [gramTheta_fst, h1, h2]
    simp
  let c' : ℂ := (2 * (pairGram M).1)⁻¹ • c
  refine ⟨c'.re • (M.1, -M.2) + c'.im • (M.2, M.1), ?_⟩
  rw [fderiv_gramTheta, pairGramPolar_conj]
  exact smul_inv_smul₀ h0 c

/-- The first component of `θ` is `0` at a singular point, which is a minimum. -/
theorem fderiv_gramTheta_fst_eq_zero {M : FramePair n} (hM : (gramTheta M).1 = 0)
    (N : FramePair n) : (fderiv ℝ gramTheta M N).1 = 0 := by
  have h1 : IsLocalMin (fun M : FramePair n ↦ (gramTheta M).1) M :=
    Filter.Eventually.of_forall fun M' ↦ by
      beta_reduce
      rw [hM]
      exact gramTheta_nonneg M'
  have h2 := h1.fderiv_eq_zero
  have h3 : HasFDerivAt (fun M : FramePair n ↦ (gramTheta M).1)
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).comp (fderiv ℝ gramTheta M)) M :=
    (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp M
      (contDiff_gramTheta.differentiable (by simp) M).hasFDerivAt
  rw [h3.fderiv] at h2
  exact DFunLike.congr_fun h2 N

/-- **`θ` is a submersion over the interior of `ℝ₊ × ℂ`.** -/
theorem surjective_fderiv_gramTheta {M : FramePair n} (hM : 0 < (gramTheta M).1) :
    Surjective (fderiv ℝ gramTheta M) := by
  have hM0 : M ≠ 0 := by
    rintro rfl
    rw [gramTheta_eq_zero_iff.2 rfl] at hM
    exact lt_irrefl _ hM
  have hr : 0 < (pairGram M).1 := by
    refine (pairGram_fst_nonneg M).lt_of_ne fun h ↦ ?_
    rw [gramTheta_fst, ← h] at hM
    have := normSq_nonneg (pairGram M).2
    linarith
  -- A direction in which only the first component changes.
  have h1 : ∃ N, (fderiv ℝ gramTheta M N).1 ≠ 0 ∧ (fderiv ℝ gramTheta M N).2 = 0 := by
    let c := (pairGram M).2
    let N := (pairGram M).1 • M - (c.re • (M.1, -M.2) + c.im • (M.2, M.1))
    have hN : pairGramPolar M N = (2 * (gramTheta M).1, 0) := by
      rw [← fderiv_pairGram, map_sub, map_smul, fderiv_pairGram, fderiv_pairGram,
        pairGramPolar_self, pairGramPolar_conj]
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul, gramTheta_fst, normSq_apply, c]
        ring
      · simp only [Prod.snd_sub, Prod.smul_snd, c, smul_smul]
        rw [mul_comm, sub_self]
    refine ⟨N, ?_, ?_⟩
    · rw [fderiv_gramTheta, hN]
      simp only [Complex.zero_re, Complex.zero_im, mul_zero, add_zero, sub_zero]
      positivity
    · rw [fderiv_gramTheta, hN]
  intro p
  obtain ⟨N₀, h2, h3⟩ := h1
  obtain ⟨N, hN⟩ := exists_fderiv_gramTheta_snd hM0 p.2
  refine ⟨N + ((p.1 - (fderiv ℝ gramTheta M N).1) / (fderiv ℝ gramTheta M N₀).1) • N₀, ?_⟩
  rw [map_add, map_smul]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_add, Prod.smul_fst, smul_eq_mul, div_mul_cancel₀ _ h2]
    ring
  · rw [Prod.snd_add, Prod.smul_snd, h3, smul_zero, add_zero, hN]

end TopComb
