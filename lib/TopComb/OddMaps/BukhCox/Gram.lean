module

public import TopComb.OddMaps.BukhCox.Code
public import TauCeti.Analysis.Matrix.GramFactorization
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-!
# The Bukh–Cox Gram construction

Lemma 16 of arXiv:1803.02949 constructs nearly orthogonal unit vectors from a symmetric matrix
with bounded entries and a large top eigenspace. The positive-semidefinite matrix
`(b * lam - 1)⁻¹ • (b * lam • 1 - C ⊗ J_b)` has unit diagonal and a kernel containing the
constant-on-block copies of the eigenspace of `C` at `lam`. Its rank gives the ambient dimension
of the resulting code. The construction supplies the linear-algebra ingredient of Theorem 6
of arXiv:2106.14677.
-/

noncomputable section

open scoped BigOperators Kronecker
open Matrix

namespace TopComb.OddMaps.BukhCox

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- A spectral upper bound for a matrix with unit diagonal is at least one, as in the
denominator estimate in Lemma 16 of arXiv:1803.02949. -/
theorem one_le_of_psd_gap [Nonempty ι] (C : Matrix ι ι ℝ) (lam : ℝ)
    (hdiag : ∀ i, C i i = 1) (hgap : (lam • 1 - C).PosSemidef) : 1 ≤ lam := by
  have h := hgap.diag_nonneg (i := Classical.arbitrary ι)
  simpa [hdiag, sub_nonneg] using h

/-- The all-ones matrix `J_b` in Lemma 16 of arXiv:1803.02949. -/
def allOnes (b : ℕ) : Matrix (Fin b) (Fin b) ℝ := fun _ _ => 1

private theorem allOnes_posSemidef (b : ℕ) : (allOnes b).PosSemidef := by
  have h : allOnes b = Matrix.vecMulVec (fun _ : Fin b => (1 : ℝ))
      (star fun _ : Fin b => (1 : ℝ)) := by
    ext i j
    simp [allOnes, Matrix.vecMulVec]
  rw [h]
  exact Matrix.posSemidef_vecMulVec_self_star _

private theorem centered_allOnes_posSemidef (b : ℕ) :
    ((b : ℝ) • (1 : Matrix (Fin b) (Fin b) ℝ) - allOnes b).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((Matrix.PosSemidef.one.smul (by positivity : (0 : ℝ) ≤ b)).isHermitian.sub
      (allOnes_posSemidef b).isHermitian) ?_
  intro x
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin b => (1 : ℝ)) x
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul]
  simpa [allOnes, Matrix.mulVec, dotProduct, pow_two, Finset.sum_mul, star_trivial] using
    sub_nonneg.mpr hcs

/-- The matrix used in Lemma 16 of arXiv:1803.02949, indexed by copies of the original indices. -/
def gramMatrix (C : Matrix ι ι ℝ) (lam : ℝ) (b : ℕ) :
    Matrix (ι × Fin b) (ι × Fin b) ℝ :=
  (1 / ((b : ℝ) * lam - 1)) • (((b : ℝ) * lam) • 1 - C ⊗ₖ allOnes b)

omit [Fintype ι] in
private theorem gramMatrix_posSemidef (C : Matrix ι ι ℝ) (lam : ℝ) {b : ℕ}
    (hgap : (lam • 1 - C).PosSemidef) (hlam : 0 ≤ lam) (hbl : 1 < (b : ℝ) * lam) :
    (gramMatrix C lam b).PosSemidef := by
  have hsplit : ((b : ℝ) * lam) • (1 : Matrix (ι × Fin b) (ι × Fin b) ℝ) -
      C ⊗ₖ allOnes b =
      (lam • 1 - C) ⊗ₖ allOnes b +
        lam • ((1 : Matrix ι ι ℝ) ⊗ₖ ((b : ℝ) • 1 - allOnes b)) := by
    ext ⟨i, a⟩ ⟨j, c⟩
    by_cases hij : i = j <;> by_cases hac : a = c <;>
      simp [allOnes, hij, hac] <;> ring
  unfold gramMatrix
  rw [hsplit]
  exact ((hgap.kronecker (allOnes_posSemidef b)).add
    ((Matrix.PosSemidef.one.kronecker (centered_allOnes_posSemidef b)).smul hlam)).smul
      (le_of_lt (one_div_pos.mpr (sub_pos.mpr hbl)))

private theorem gramMatrix_mulVec_const (C : Matrix ι ι ℝ) (lam : ℝ) (b : ℕ)
    {x : ι → ℝ} (hx : (lam • 1 - C) *ᵥ x = 0) :
    gramMatrix C lam b *ᵥ (fun p : ι × Fin b => x p.1) = 0 := by
  have hCx : C *ᵥ x = lam • x := by
    exact (sub_eq_zero.mp (by simpa only [Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec] using hx)).symm
  ext ⟨i, a⟩
  have hi := congrFun hCx i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
  simp only [gramMatrix, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul]
  have hsum : ((C ⊗ₖ allOnes b) *ᵥ fun p : ι × Fin b => x p.1) (i, a) =
      (b : ℝ) * ∑ j, C i j * x j := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      allOnes, Finset.mul_sum]
  rw [hsum, hi]
  ring

private theorem finrank_ker_le_gramMatrix (C : Matrix ι ι ℝ) (lam : ℝ) {b : ℕ}
    (hb : 0 < b) :
    Module.finrank ℝ (LinearMap.ker (lam • 1 - C).mulVecLin) ≤
      Module.finrank ℝ (LinearMap.ker (gramMatrix C lam b).mulVecLin) := by
  let f : LinearMap.ker (lam • 1 - C).mulVecLin →ₗ[ℝ]
      LinearMap.ker (gramMatrix C lam b).mulVecLin :=
    { toFun := fun x => ⟨fun p => x.val p.1,
        gramMatrix_mulVec_const C lam b x.property⟩
      map_add' := fun x y => by rfl
      map_smul' := fun r x => by rfl }
  apply LinearMap.finrank_le_finrank_of_injective (f := f)
  intro x y hxy
  apply Subtype.ext
  funext i
  exact congrArg (fun z : LinearMap.ker (gramMatrix C lam b).mulVecLin =>
    z.val (i, ⟨0, hb⟩)) hxy

private theorem gramMatrix_rank_le (C : Matrix ι ι ℝ) (lam : ℝ) {k b d : ℕ}
    (hker : k ≤ Module.finrank ℝ (LinearMap.ker (lam • 1 - C).mulVecLin))
    (hb : 0 < b) (hdim : d + k = Fintype.card ι * b) :
    (gramMatrix C lam b).rank ≤ d := by
  have hk := hker.trans (finrank_ker_le_gramMatrix C lam hb)
  have hr := (gramMatrix C lam b).mulVecLin.finrank_range_add_finrank_ker
  simp only [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] at hr
  change Module.finrank ℝ (LinearMap.range (gramMatrix C lam b).mulVecLin) ≤ d
  omega

omit [Fintype ι] in
private theorem gramMatrix_diag (C : Matrix ι ι ℝ) (lam : ℝ) {b : ℕ}
    (hdiag : ∀ i, C i i = 1) (hbl : 1 < (b : ℝ) * lam) (p : ι × Fin b) :
    gramMatrix C lam b p p = 1 := by
  simp [gramMatrix, allOnes, hdiag,
    ne_of_gt (sub_pos.mpr hbl)]

omit [Fintype ι] in
private theorem gramMatrix_offdiag (C : Matrix ι ι ℝ) (lam : ℝ) {b : ℕ}
    (hbound : ∀ i j, |C i j| ≤ 1) (hbl : 1 < (b : ℝ) * lam)
    {p q : ι × Fin b} (hpq : p ≠ q) :
    |gramMatrix C lam b p q| ≤ 1 / ((b : ℝ) * lam - 1) := by
  have hε : 0 ≤ 1 / ((b : ℝ) * lam - 1) := (one_div_pos.mpr (sub_pos.mpr hbl)).le
  simpa [gramMatrix, allOnes, hpq, abs_mul, abs_of_pos (sub_pos.mpr hbl)] using
    mul_le_mul_of_nonneg_left (hbound p.1 q.1) hε

/-- The Gram construction of Lemma 16 of arXiv:1803.02949 from a positive-semidefinite spectral
difference and a lower bound on its nullity. The code has `d + k` unit vectors in `ℝ^d`. -/
theorem hasCode_of_psd_gap (C : Matrix ι ι ℝ) (lam : ℝ) {k b d : ℕ}
    (hdiag : ∀ i, C i i = 1) (hbound : ∀ i j, |C i j| ≤ 1)
    (hgap : (lam • 1 - C).PosSemidef)
    (hker : k ≤ Module.finrank ℝ (LinearMap.ker (lam • 1 - C).mulVecLin))
    (hb : 0 < b) (hbl : 1 < (b : ℝ) * lam) (hdim : d + k = Fintype.card ι * b) :
    HasCode d (d + k) (1 / ((b : ℝ) * lam - 1)) := by
  have hlam : 0 < lam := (mul_pos_iff_of_pos_left (by exact_mod_cast hb)).mp
    (lt_trans zero_lt_one hbl)
  have hpos := gramMatrix_posSemidef C lam hgap hlam.le hbl
  obtain ⟨A, hA⟩ := hpos.exists_eq_conjTranspose_mul_self_of_rank_le
      (m := Fin d) (by simpa using gramMatrix_rank_le C lam hker hb hdim)
  let v : ι × Fin b → EuclideanSpace ℝ (Fin d) := fun i => WithLp.toLp 2 (A · i)
  have hv (i j : ι × Fin b) : inner ℝ (v i) (v j) = gramMatrix C lam b i j := by
    rw [hA]
    simp [v, PiLp.inner_apply, Matrix.mul_apply, mul_comm]
  refine HasCode.of_family v (by simpa using hdim.symm) (fun i => ?_)
    (fun i j hij => ?_)
  · have hi := (hv i i).trans (gramMatrix_diag C lam hdiag hbl i)
    rw [real_inner_self_eq_norm_sq] at hi
    have hn := norm_nonneg (v i)
    nlinarith
  · rw [hv]
    exact gramMatrix_offdiag C lam hbound hbl hij

/-- The ambient dimension `nb - k` form of the construction in Lemma 16 of arXiv:1803.02949. -/
theorem hasCode_sub_of_psd_gap (C : Matrix ι ι ℝ) (lam : ℝ) {k b : ℕ}
    (hdiag : ∀ i, C i i = 1) (hbound : ∀ i j, |C i j| ≤ 1)
    (hgap : (lam • 1 - C).PosSemidef)
    (hker : k ≤ Module.finrank ℝ (LinearMap.ker (lam • 1 - C).mulVecLin))
    (hb : 0 < b) (hbl : 1 < (b : ℝ) * lam) (hkb : k ≤ Fintype.card ι * b) :
    HasCode (Fintype.card ι * b - k) (Fintype.card ι * b)
      (1 / ((b : ℝ) * lam - 1)) := by
  simpa only [Nat.sub_add_cancel hkb] using
    hasCode_of_psd_gap C lam hdiag hbound hgap hker hb hbl (Nat.sub_add_cancel hkb)

end TopComb.OddMaps.BukhCox
