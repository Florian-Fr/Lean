module

public import ThickeningsOrbitopes.Determinant

@[expose] public section

/-!
# The nullspace of `M_{2k}` (Lemma 18)

For angles `t_0, …, t_{2k}` no two of which give equal or antipodal points of the circle
(`t_i − t_j ∉ πℤ` for `i ≠ j`), the nullspace of the `2k × (2k + 1)` matrix
`M_{2k} = momentMatrix k t` with columns `sm_{2k}(t_0), …, sm_{2k}(t_{2k})` is one-dimensional and
spanned by the vector `λ = nullVector k t`,
`λ_i = (−1)^i ∏_{j<l, j,l≠i} sin(t_l − t_j)` (Lemma 18 of arXiv:1907.06276, `lemma_18`).

The proof is the paper's. By Corollary 17, `λ_i = (−1)^i det(M_{2k,i}) / κ`, so the `r`-th entry of
`M_{2k} λ` is `1/κ` times the Laplace expansion along the first row of the matrix `M_{2k}` with its
own row `r` placed on top, which has two equal rows (`momentMatrix_mulVec_nullVector`). The minor
`M_{2k,0}` is invertible, so `M_{2k}` has rank `2k` and nullity one.
-/

noncomputable section

namespace ThickeningsOrbitopes

open TopComb.Circle Matrix Finset

/-- The vector `λ` of Lemma 18 of arXiv:1907.06276:
`λ_i = (−1)^i ∏_{0 ≤ j < l ≤ 2k, j,l ≠ i} sin(t_l − t_j)`. -/
def nullVector (k : ℕ) (t : Fin (2 * k + 1) → ℝ) : Fin (2 * k + 1) → ℝ := fun i =>
  (-1) ^ (i : ℕ) *
    ∏ j : Fin (2 * k + 1), ∏ l : Fin (2 * k + 1) with j < l ∧ j ≠ i ∧ l ≠ i, Real.sin (t l - t j)

/-- `λ` lies in the nullspace of `M_{2k}`, for all angles. -/
theorem momentMatrix_mulVec_nullVector (k : ℕ) (t : Fin (2 * k + 1) → ℝ) :
    momentMatrix k t *ᵥ nullVector k t = 0 := by
  obtain ⟨κ, hκ, hdet⟩ := corollary_17 k
  have hdet := hdet t
  ext r
  set M := momentMatrix k t
  change ∀ i : Fin (2 * k + 1), (M.submatrix id i.succAbove).det = _ at hdet
  set B : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ :=
    Matrix.of (Fin.cons (M r) fun r' => M r')
  have hB : B.det = 0 :=
    det_zero_of_row_eq (Fin.succ_ne_zero r).symm (by funext c; simp [B])
  rw [det_succ_row_zero] at hB
  have hsub : ∀ j : Fin (2 * k + 1),
      B.submatrix Fin.succ j.succAbove = M.submatrix id j.succAbove :=
    fun j => by ext; simp [B]
  simp only [hsub, hdet, B, of_apply, Fin.cons_zero] at hB
  have : κ * (M *ᵥ nullVector k t) r = 0 := by
    rw [← hB, mulVec, dotProduct, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [nullVector]
    ring
  simpa [hκ] using this

/-- The angles `t_i` give pairwise distinct, non-antipodal points of the circle exactly when no
difference `t_i − t_j`, `i ≠ j`, is a multiple of `π`; then all sines of differences are nonzero. -/
theorem sin_sub_ne_zero {n : ℕ} {t : Fin n → ℝ}
    (ht : ∀ i j, i ≠ j → ∀ m : ℤ, t i - t j ≠ m * Real.pi) {i j : Fin n} (h : i ≠ j) :
    Real.sin (t i - t j) ≠ 0 := by
  rw [Real.sin_ne_zero_iff]
  exact fun m hm => ht i j h m hm.symm

/-- **Lemma 18** of arXiv:1907.06276. If no two of the points `t_0, …, t_{2k}` of the circle are
equal or antipodal (`t_i − t_j ∉ πℤ` for `i ≠ j`), the nullspace of the matrix `M_{2k}` with columns
`sm_{2k}(t_0), …, sm_{2k}(t_{2k})` is one-dimensional and spanned by `λ = nullVector k t`. -/
theorem lemma_18 (k : ℕ) (t : Fin (2 * k + 1) → ℝ)
    (ht : ∀ i j, i ≠ j → ∀ m : ℤ, t i - t j ≠ m * Real.pi) :
    LinearMap.ker (momentMatrix k t).mulVecLin = ℝ ∙ nullVector k t ∧
      Module.finrank ℝ (LinearMap.ker (momentMatrix k t).mulVecLin) = 1 := by
  obtain ⟨κ, hκ, hdet⟩ := corollary_17 k
  have hdet := hdet t
  set M := momentMatrix k t
  have hP : ∀ i : Fin (2 * k + 1),
      ∏ j : Fin (2 * k + 1), ∏ l : Fin (2 * k + 1) with j < l ∧ j ≠ i ∧ l ≠ i,
        Real.sin (t l - t j) ≠ 0 := fun i =>
    prod_ne_zero_iff.2 fun j _ => prod_ne_zero_iff.2 fun l hl =>
      sin_sub_ne_zero ht (by simp at hl; exact hl.1.ne')
  -- `λ ≠ 0`, since `λ_0 ≠ 0`.
  have hlam : nullVector k t ≠ 0 := by
    intro h
    have := congrFun h 0
    simp only [nullVector, Fin.val_zero, pow_zero, one_mul, Pi.zero_apply] at this
    exact hP 0 this
  -- The minor `M_{2k,0}` is invertible, so `M_{2k}` is surjective.
  have hM0 : IsUnit (M.submatrix id (Fin.succAbove 0)).det := by
    rw [isUnit_iff_ne_zero, hdet]
    exact mul_ne_zero hκ (hP 0)
  have hrange : LinearMap.range M.mulVecLin = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    set M0 := M.submatrix id (Fin.succAbove 0)
    refine ⟨Fin.cons 0 (M0⁻¹ *ᵥ y), ?_⟩
    have : M *ᵥ Fin.cons 0 (M0⁻¹ *ᵥ y) = M0 *ᵥ (M0⁻¹ *ᵥ y) := by
      ext r
      simp [mulVec, dotProduct, Fin.sum_univ_succ, M0]
    rw [mulVecLin_apply, this, mulVec_mulVec, mul_nonsing_inv _ hM0, one_mulVec]
  have hker : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [hrange, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at h
    omega
  refine ⟨(Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm, hker⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact momentMatrix_mulVec_nullVector k t
  · rw [finrank_span_singleton hlam, hker]

end ThickeningsOrbitopes
