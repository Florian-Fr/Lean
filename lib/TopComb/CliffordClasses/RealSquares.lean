module

public import TopComb.CliffordClasses.PointModules
public import TopComb.CliffordClasses.SplitClasses

/-!
# The square of a real Clifford bundle

Let `S` be a real Clifford bundle for the real vector bundle `η`, and let `E` be the
complexification of `η`. The graded tensor square of `S ⊗ ℂ` is a Clifford bundle for `η ⊕ η`, the
real bundle that underlies `E`. Its elements are matrices `M`, on which `(v, w)` acts by
`M ↦ c(v) M Γ + M c(w)`, and `M = 1 - i Γ` is a vacuum section.

* `CliffordBundle.IsRealForm`: the real and imaginary parts of the vectors of a complex bundle;
* `CliffordBundle.pair`, `CliffordBundle.pairIso`: the graded tensor product of two complex
  Clifford bundles for `η` as a Clifford bundle for `E`;
* `CliffordBundle.square`: **the Clifford bundle** `S ⊗̂ S` for `E`;
* `CliffordBundle.isVacuum_squareVacuum`: **the vacuum section** `(1 - i Γ)/√(2 rk S)`.
-/

@[expose] public section

noncomputable section

open Matrix Module
open scoped Kronecker ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

namespace TopComb.CliffordBundle

open KTheory ProjectionBundle

variable {B V W ι : Type} [TopologicalSpace B] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [Fintype ι]

/-- **Real forms.** The complex vector bundle `E` is the complexification of the real vector bundle
`η`, with the real and imaginary parts `re`, `im` and the inclusion `incl` of the real vectors. -/
structure IsRealForm (η : ProjectionBundle B W) (E : ComplexProjectionBundle B V)
    (re im : V →L[ℝ] W) (incl : W →L[ℝ] V) : Prop where
  re_incl : ∀ w, re (incl w) = w
  im_incl : ∀ w, im (incl w) = 0
  re_I_smul : ∀ v, re (Complex.I • v) = -im v
  im_I_smul : ∀ v, im (Complex.I • v) = re v
  norm_sq : ∀ v, ‖v‖ ^ 2 = ‖re v‖ ^ 2 + ‖im v‖ ^ 2
  re_pr : ∀ x v, re (E.pr x v) = η.pr x (re v)
  im_pr : ∀ x v, im (E.pr x v) = η.pr x (im v)

variable {η : ProjectionBundle B W} {E : ComplexProjectionBundle B V} {re im : V →L[ℝ] W}
  {incl : W →L[ℝ] V}

namespace IsRealForm

variable (h : IsRealForm η E re im incl)
include h

theorem ext {v w : V} (h₁ : re v = re w) (h₂ : im v = im w) : v = w := by
  have h₃ := h.norm_sq (v - w)
  rw [map_sub, map_sub, h₁, h₂, sub_self, sub_self, norm_zero, zero_pow two_ne_zero, add_zero] at h₃
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h₃))

end IsRealForm

variable (V W) in
/-- The map `v ↦ (re v, im v)`. -/
def reIm (re im : V →L[ℝ] W) : V →L[ℝ] WithLp 2 (W × W) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ W W).symm.toContinuousLinearMap ∘L (re.prod im)

/-- The imaginary multiples of the real vectors. -/
def inclI (incl : W →L[ℝ] V) : W →L[ℝ] V :=
  ((Complex.I • ContinuousLinearMap.id ℂ V).restrictScalars ℝ) ∘L incl

theorem inclI_apply (w : W) : inclI incl w = Complex.I • incl w := rfl

section Pair

variable {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
  (S₁ : CliffordBundle ℂ η ι₁) (S₂ : CliffordBundle ℂ η ι₂) (h : IsRealForm η E re im incl)

/-- **The Clifford bundle** `S₁ ⊗̂ S₂` for the complexification of `η`. -/
def pair : CliffordBundle ℂ E.realify (ι₁ × ι₂) :=
  (S₁.tensor S₂).comap (reIm V W re im) fun x v ↦ by
    have h₁ : ‖(η.sum η).pr x (reIm V W re im v)‖ ^ 2 = ‖E.pr x v‖ ^ 2 := by
      rw [ProjectionBundle.sum_pr, WithLp.prod_norm_sq_eq_of_L2, h.norm_sq, h.re_pr, h.im_pr]
      rfl
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h₁

omit [DecidableEq ι₁] [DecidableEq ι₂] in
theorem pair_cl (x : B) (v : V) : (S₁.pair S₂ h).cl x v =
    S₁.cl x (re v) ⊗ₖ S₂.gr x + S₁.pr x ⊗ₖ S₂.cl x (im v) := rfl

/-- The graded tensor product, along the decomposition of `E` into the real and the imaginary
vectors. -/
def pairIso : TensorIso (S₁.pair S₂ h) S₁ S₂ incl (inclI incl) where
  isSum := {
    mem := fun x v w hv hw ↦ h.ext
      (by
        change re (E.pr x _) = _
        rw [h.re_pr, map_add, h.re_incl, inclI_apply, h.re_I_smul, h.im_incl, neg_zero, add_zero,
          hv])
      (by
        change im (E.pr x _) = _
        rw [h.im_pr, map_add, h.im_incl, inclI_apply, h.im_I_smul, h.re_incl, zero_add, hw])
    norm_sq := fun x v w hv hw ↦ by
      rw [h.norm_sq, map_add, map_add, h.re_incl, h.im_incl, inclI_apply, h.re_I_smul, h.im_I_smul,
        h.re_incl, h.im_incl, neg_zero, add_zero, zero_add] }
  hom := ⟨_, (S₁.pair S₂ h).continuous_pr⟩
  inv := ⟨_, (S₁.pair S₂ h).continuous_pr⟩
  inv_mul_hom := (S₁.pair S₂ h).pr_mul_pr
  hom_mul_inv := (S₁.pair S₂ h).pr_mul_pr
  hom_mul_gr x := ((S₁.pair S₂ h).pr_mul_gr x).trans ((S₁.pair S₂ h).gr_mul_pr x).symm
  hom_mul_cl x v w _ _ := by
    have h₁ : (S₁.pair S₂ h).cl x (incl v + inclI incl w) =
        S₁.cl x v ⊗ₖ S₂.gr x + S₁.pr x ⊗ₖ S₂.cl x w := by
      have h₂ : re (incl v + inclI incl w) = v := by
        rw [map_add, h.re_incl, inclI_apply, h.re_I_smul, h.im_incl, neg_zero, add_zero]
      have h₃ : im (incl v + inclI incl w) = w := by
        rw [map_add, h.im_incl, inclI_apply, h.im_I_smul, h.re_incl, zero_add]
      rw [pair_cl, h₂, h₃]
    rw [← h₁]
    exact ((S₁.pair S₂ h).pr_mul_cl x _).trans ((S₁.pair S₂ h).cl_mul_pr x _).symm

end Pair

variable (S : CliffordBundle ℝ η ι) (h : IsRealForm η E re im incl)

/-- **The Clifford bundle** `S ⊗̂ S` for the complexification of `η`. -/
abbrev square : CliffordBundle ℂ E.realify (ι × ι) := S.complexify.pair S.complexify h

omit [Fintype ι] in
include h in
/-- The pullback of a real form. -/
theorem IsRealForm.pullback {Y : Type} [TopologicalSpace Y] (g : C(Y, B)) :
    IsRealForm (η.pullback g) (E.pullback g) re im incl :=
  { h with re_pr := fun _ ↦ h.re_pr _, im_pr := fun _ ↦ h.im_pr _ }

/-! ### The vacuum section -/

/-- The column of the entries of a matrix. -/
def vecCol (M : Matrix ι ι ℂ) : Matrix (ι × ι) Unit ℂ := .of fun p _ ↦ M p.1 p.2

omit [Fintype ι] in
theorem vecCol_add (M N : Matrix ι ι ℂ) : vecCol (M + N) = vecCol M + vecCol N := rfl

omit [Fintype ι] in
theorem vecCol_smul (a : ℂ) (M : Matrix ι ι ℂ) : vecCol (a • M) = a • vecCol M := rfl

omit [Fintype ι] in
theorem vecCol_neg (M : Matrix ι ι ℂ) : vecCol (-M) = -vecCol M := rfl

theorem kronecker_mul_vecCol (A C M : Matrix ι ι ℂ) :
    (A ⊗ₖ C) * vecCol M = vecCol (A * M * Cᵀ) := by
  ext ⟨i, j⟩ u
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  change ∑ k, ∑ l, A i k * C j l * M k l = (A * M * Cᵀ) i j
  rw [Matrix.mul_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [transpose_apply]; ring

theorem conjTranspose_vecCol_mul (M N : Matrix ι ι ℂ) :
    (vecCol M)ᴴ * vecCol N = (Mᴴ * N).trace • (1 : Matrix Unit Unit ℂ) := by
  ext i j
  rw [Subsingleton.elim i j, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one,
    Matrix.mul_apply,
    Fintype.sum_prod_type, trace, Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ (Matrix.mul_apply (M := Mᴴ) (N := N)).symm

/-- The matrix `1 - i Γ`. -/
def vacuumMat (x : B) : Matrix ι ι ℂ := S.complexify.pr x - Complex.I • S.complexify.gr x

theorem transpose_complexify_gr (x : B) : (S.complexify.gr x)ᵀ = S.complexify.gr x := by
  have h₁ := S.gr_conjTranspose x
  rw [conjTranspose_eq_transpose_of_trivial] at h₁
  exact congrArg (fun A : Matrix ι ι ℝ ↦ A.map ((↑) : ℝ → ℂ)) h₁

theorem transpose_complexify_cl (x : B) (w : W) :
    (S.complexify.cl x w)ᵀ = S.complexify.cl x w := by
  have h₁ := S.cl_conjTranspose x w
  rw [conjTranspose_eq_transpose_of_trivial] at h₁
  exact congrArg (fun A : Matrix ι ι ℝ ↦ A.map ((↑) : ℝ → ℂ)) h₁

variable (r : ℕ)

/-- **The vacuum section** `(1 - i Γ)/√(2 r)`, where `r` is the rank of `S`. -/
def squareVacuum : C(B, Matrix (ι × ι) Unit ℂ) where
  toFun x := ((√(2 * r))⁻¹ : ℝ) • vecCol (S.vacuumMat x)
  continuous_toFun := by
    have h₁ : Continuous S.vacuumMat :=
      S.complexify.continuous_pr.sub (S.complexify.continuous_gr.const_smul Complex.I)
    have h₂ : Continuous fun x ↦ vecCol (S.vacuumMat x) :=
      continuous_matrix fun p _ ↦ h₁.matrix_elem p.1 p.2
    exact h₂.const_smul ((√(2 * r))⁻¹ : ℝ)

variable {r}

theorem trace_complexify_pr (hr : S.HasRank r) (x : B) : (S.complexify.pr x).trace = r := by
  classical
  have h₁ : (S.pr x).trace = r := by
    rw [← hr x, ← Matrix.trace_toLin'_eq]
    have h₂ : IsIdempotentElem (Matrix.toLin' (S.pr x)) := by
      change Matrix.toLin' (S.pr x) * Matrix.toLin' (S.pr x) = _
      rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, S.pr_mul_pr]
    rw [(LinearMap.IsIdempotentElem.isProj_range _ h₂).trace]
    rfl
  have h₂ : (S.complexify.pr x).trace = ((S.pr x).trace : ℂ) := (Complex.ofReal_sum _ _).symm
  rw [h₂, h₁, Complex.ofReal_natCast]

theorem isVacuum_squareVacuum (hr : S.HasRank r) (h0 : 0 < r) :
    IsVacuum (S.square h) (S.squareVacuum r) where
  norm x := by
    change (((√(2 * r))⁻¹ : ℝ) • vecCol (S.vacuumMat x))ᴴ *
      (((√(2 * r))⁻¹ : ℝ) • vecCol (S.vacuumMat x)) = 1
    have h₁ : ((S.vacuumMat x)ᴴ * S.vacuumMat x).trace = 2 * r := by
      rw [vacuumMat, conjTranspose_sub, conjTranspose_smul, S.complexify.pr_conjTranspose,
        S.complexify.gr_conjTranspose, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        S.complexify.pr_mul_pr, Matrix.mul_smul, S.complexify.pr_mul_gr, Matrix.smul_mul,
        S.complexify.gr_mul_pr, Matrix.smul_mul, Matrix.mul_smul, S.complexify.gr_mul_gr, smul_smul]
      rw [← S.trace_complexify_pr hr x]
      simp only [trace_sub, trace_smul, smul_eq_mul]
      simp
      ring
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, conjTranspose_vecCol_mul, h₁,
      star_trivial,
      smul_smul, ← mul_inv, Real.mul_self_sqrt (by positivity), ← Complex.coe_smul, smul_smul]
    have h₂ : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
    rw [← one_smul ℂ (1 : Matrix Unit Unit ℂ), smul_smul]
    congr 1
    push_cast
    field_simp
  gr x := by
    change S.complexify.gr x ⊗ₖ S.complexify.gr x *
      (((√(2 * r))⁻¹ : ℝ) • vecCol (S.vacuumMat x)) = ((√(2 * r))⁻¹ : ℝ) • vecCol (S.vacuumMat x)
    rw [Matrix.mul_smul, kronecker_mul_vecCol, transpose_complexify_gr, vacuumMat, Matrix.mul_sub,
      Matrix.sub_mul, S.complexify.gr_mul_pr, S.complexify.gr_mul_gr, Matrix.mul_smul,
      Matrix.smul_mul, S.complexify.gr_mul_gr, S.complexify.pr_mul_gr]
  ann x v := by
    have key (w : W) : S.complexify.cl x w * S.vacuumMat x * S.complexify.gr x +
        Complex.I • (S.vacuumMat x * S.complexify.cl x w) = 0 := by
      rw [vacuumMat, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, S.complexify.cl_mul_pr,
        S.complexify.pr_mul_cl, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
        S.complexify.gr_mul_cl, Matrix.mul_assoc, S.complexify.gr_mul_gr, S.complexify.cl_mul_pr,
        smul_sub, smul_smul, Complex.I_mul_I]
      module
    have h₁ (u : V) : (S.square h).cl x u * vecCol (S.vacuumMat x) =
        vecCol (S.complexify.cl x (re u) * S.vacuumMat x * S.complexify.gr x) +
          vecCol (S.vacuumMat x * S.complexify.cl x (im u)) := by
      have h₂ : S.complexify.pr x * S.vacuumMat x = S.vacuumMat x := by
        rw [vacuumMat, Matrix.mul_sub, Matrix.mul_smul, S.complexify.pr_mul_pr,
          S.complexify.pr_mul_gr]
      rw [square, pair_cl, Matrix.add_mul, kronecker_mul_vecCol, kronecker_mul_vecCol,
        transpose_complexify_gr, transpose_complexify_cl, h₂]
    change _ * (((√(2 * r))⁻¹ : ℝ) • vecCol (S.vacuumMat x)) = 0
    rw [Matrix.mul_smul, conjTranspose_cre, Matrix.smul_mul, Matrix.add_mul, Matrix.smul_mul, h₁,
      h₁,
      h.re_I_smul, h.im_I_smul, map_neg, Matrix.neg_mul, Matrix.neg_mul]
    have h₃ : vecCol (S.complexify.cl x (re v) * S.vacuumMat x * S.complexify.gr x) +
          vecCol (S.vacuumMat x * S.complexify.cl x (im v)) +
        Complex.I • (vecCol (-(S.complexify.cl x (im v) * S.vacuumMat x * S.complexify.gr x)) +
          vecCol (S.vacuumMat x * S.complexify.cl x (re v))) =
        vecCol (S.complexify.cl x (re v) * S.vacuumMat x * S.complexify.gr x +
          Complex.I • (S.vacuumMat x * S.complexify.cl x (re v))) - Complex.I •
        vecCol (S.complexify.cl x (im v) * S.vacuumMat x * S.complexify.gr x +
          Complex.I • (S.vacuumMat x * S.complexify.cl x (im v))) := by
      rw [vecCol_add, vecCol_add, vecCol_smul, vecCol_smul, vecCol_neg, smul_add Complex.I
        (vecCol _)
        (Complex.I • _), smul_smul, Complex.I_mul_I]
      module
    have h₄ : vecCol (0 : Matrix ι ι ℂ) = 0 := rfl
    rw [h₃, key, key, h₄, smul_zero, sub_zero, smul_zero, smul_zero]

end TopComb.CliffordBundle
