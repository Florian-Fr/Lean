module

public import TopComb.OddMaps.BukhCox.Gram
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Ring

/-!
# Codes from real mutually unbiased bases

Definition 19 and Lemma 20 of Bukh–Cox, arXiv:1803.02949, associate a matrix with controlled
entries and a large eigenspace to a family of real mutually unbiased orthonormal bases. The
Gram matrix of the union of `ℓ` bases satisfies `S * S = ℓ • S`. This identity proves that
`λ • 1 - C` is positive semidefinite, where `C = √k • S + (1 - √k) • 1` and
`λ = √k * (ℓ - 1) + 1`. The analysis map of the bases embeds the ambient `k`-dimensional space
into the kernel of this shifted matrix.

The resulting code has `d + k` vectors in `ℝ^d` whenever `k * ℓ` divides `d + k`. Its
coherence is at most `k * ℓ / (λ * (d + k) - k * ℓ)`, the real case of Lemma 20.
-/

@[expose] public section

noncomputable section

open scoped BigOperators InnerProductSpace Matrix

namespace TopComb.OddMaps.BukhCox

variable {k ℓ : ℕ}
variable (B : Fin ℓ → OrthonormalBasis (Fin k) ℝ (EuclideanSpace ℝ (Fin k)))

/-- Definition 19 of arXiv:1803.02949, for real orthonormal bases. Vectors belonging to distinct
bases have inner product of absolute value `1 / √k`. -/
def IsMutuallyUnbiased : Prop :=
  ∀ a b, a ≠ b → ∀ i j, |⟪B a i, B b j⟫_ℝ| = 1 / Real.sqrt (k : ℝ)

/-- The Gram matrix of the union of a finite family of orthonormal bases. -/
def basisUnionGram : Matrix (Fin ℓ × Fin k) (Fin ℓ × Fin k) ℝ :=
  fun p q => ⟪B p.1 p.2, B q.1 q.2⟫_ℝ

/-- The matrix associated to mutually unbiased bases in Lemma 20 of arXiv:1803.02949. -/
def mubMatrix : Matrix (Fin ℓ × Fin k) (Fin ℓ × Fin k) ℝ :=
  Real.sqrt (k : ℝ) • basisUnionGram B + (1 - Real.sqrt (k : ℝ)) • 1

/-- The eigenvalue parameter in the matrix construction of Lemma 20 of arXiv:1803.02949. -/
def mubEigenvalue (k ℓ : ℕ) : ℝ :=
  Real.sqrt (k : ℝ) * ((ℓ : ℝ) - 1) + 1

theorem basisUnionGram_isHermitian : (basisUnionGram B).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro p q
  simp only [basisUnionGram, star_trivial, real_inner_comm]

@[simp]
theorem basisUnionGram_diag (p : Fin ℓ × Fin k) : basisUnionGram B p p = 1 := by
  simp only [basisUnionGram, orthonormal_iff_ite.mp (B p.1).orthonormal, ite_true]

/-- The union of `ℓ` orthonormal bases is a tight frame, as used in the proof of Lemma 20 of
arXiv:1803.02949. -/
theorem basisUnionGram_mul_self :
    basisUnionGram B * basisUnionGram B = (ℓ : ℝ) • basisUnionGram B := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, basisUnionGram]
  rw [Fintype.sum_prod_type]
  simp only [OrthonormalBasis.sum_inner_mul_inner, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

@[simp]
theorem mubMatrix_diag (p : Fin ℓ × Fin k) : mubMatrix B p p = 1 := by
  simp only [mubMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    basisUnionGram_diag, Matrix.one_apply_eq, mul_one]
  ring

/-- The entry bound in the matrix construction of Lemma 20 of arXiv:1803.02949. -/
theorem mubMatrix_abs_le_one (hk : 0 < k) (hB : IsMutuallyUnbiased B)
    (p q : Fin ℓ × Fin k) : |mubMatrix B p q| ≤ 1 := by
  by_cases hpq : p = q
  · subst q
    simp
  simp only [mubMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply_ne hpq, mul_zero, add_zero, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  by_cases hab : p.1 = q.1
  · have hij : p.2 ≠ q.2 := fun h => hpq (Prod.ext hab h)
    rw [basisUnionGram, ← hab, (B p.1).orthonormal.inner_eq_zero hij]
    simp
  · rw [basisUnionGram, hB p.1 q.1 hab p.2 q.2]
    have hs : Real.sqrt (k : ℝ) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.2 (by exact_mod_cast hk))
    simp [div_eq_mul_inv, hs]

private theorem gramComplement_mul_self :
    ((ℓ : ℝ) • 1 - basisUnionGram B) * ((ℓ : ℝ) • 1 - basisUnionGram B) =
      (ℓ : ℝ) • ((ℓ : ℝ) • 1 - basisUnionGram B) := by
  simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, basisUnionGram_mul_self]
  module

/-- The shifted matrix in Lemma 20 of arXiv:1803.02949 is a positive multiple of the
complementary tight-frame projection. -/
theorem mubMatrix_gap_eq :
    mubEigenvalue k ℓ • 1 - mubMatrix B =
      Real.sqrt (k : ℝ) • ((ℓ : ℝ) • 1 - basisUnionGram B) := by
  unfold mubEigenvalue mubMatrix
  module

/-- The positive-semidefinite estimate used by Lemma 20 of arXiv:1803.02949. It holds for the
union of any nonempty family of orthonormal bases. -/
theorem mubMatrix_gap_posSemidef (hℓ : 0 < ℓ) :
    (mubEigenvalue k ℓ • 1 - mubMatrix B).PosSemidef := by
  have hℓR : 0 < (ℓ : ℝ) := by exact_mod_cast hℓ
  let Q : Matrix (Fin ℓ × Fin k) (Fin ℓ × Fin k) ℝ :=
    (ℓ : ℝ) • 1 - basisUnionGram B
  have hQ : Q.IsHermitian :=
    (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)).sub
      (basisUnionGram_isHermitian B)
  have hQsq : Q * Q = (ℓ : ℝ) • Q := gramComplement_mul_self B
  have hQpos := (Matrix.posSemidef_conjTranspose_mul_self Q).smul
    (inv_nonneg.mpr hℓR.le)
  rw [hQ.eq, hQsq, smul_smul, inv_mul_cancel₀ hℓR.ne', one_smul] at hQpos
  rw [mubMatrix_gap_eq]
  exact hQpos.smul (Real.sqrt_nonneg _)

/-- The analysis map collecting the coordinates with respect to all the bases. -/
def basisAnalysis : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] ((Fin ℓ × Fin k) → ℝ) where
  toFun x p := ⟪B p.1 p.2, x⟫_ℝ
  map_add' x y := by ext p; simp only [inner_add_right, Pi.add_apply]
  map_smul' c x := by ext p; simp only [inner_smul_right, RingHom.id_apply, Pi.smul_apply,
    smul_eq_mul]

theorem basisAnalysis_injective (hℓ : 0 < ℓ) : Function.Injective (basisAnalysis B) := by
  intro x y hxy
  apply (B ⟨0, hℓ⟩).repr.injective
  ext i
  simp only [OrthonormalBasis.repr_apply_apply]
  exact congrFun hxy (⟨0, hℓ⟩, i)

private theorem basisUnionGram_mulVec_analysis (x : EuclideanSpace ℝ (Fin k)) :
    basisUnionGram B *ᵥ basisAnalysis B x = (ℓ : ℝ) • basisAnalysis B x := by
  ext p
  change (∑ q : Fin ℓ × Fin k,
    ⟪B p.1 p.2, B q.1 q.2⟫_ℝ * ⟪B q.1 q.2, x⟫_ℝ) =
      (ℓ : ℝ) * ⟪B p.1 p.2, x⟫_ℝ
  rw [Fintype.sum_prod_type]
  simp only [OrthonormalBasis.sum_inner_mul_inner, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

private theorem basisAnalysis_mem_ker (x : EuclideanSpace ℝ (Fin k)) :
    basisAnalysis B x ∈ LinearMap.ker (mubEigenvalue k ℓ • 1 - mubMatrix B).mulVecLin := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, mubMatrix_gap_eq,
    Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    basisUnionGram_mulVec_analysis, sub_self, smul_zero]

/-- The kernel bound used in Lemma 20 of arXiv:1803.02949. The analysis map embeds `ℝ^k` into
the eigenspace with eigenvalue `√k * (ℓ - 1) + 1`. -/
theorem mubMatrix_kernel_finrank (hℓ : 0 < ℓ) :
    k ≤ Module.finrank ℝ (LinearMap.ker (mubEigenvalue k ℓ • 1 - mubMatrix B).mulVecLin) := by
  let T := (basisAnalysis B).codRestrict
    (LinearMap.ker (mubEigenvalue k ℓ • 1 - mubMatrix B).mulVecLin)
    (basisAnalysis_mem_ker B)
  have hT : Function.Injective T := by
    intro x y hxy
    apply basisAnalysis_injective B hℓ
    exact congrArg Subtype.val hxy
  simpa using LinearMap.finrank_le_finrank_of_injective hT

theorem one_le_mubEigenvalue (hℓ : 0 < ℓ) : 1 ≤ mubEigenvalue k ℓ := by
  have hℓR : 1 ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  unfold mubEigenvalue
  nlinarith [mul_nonneg (Real.sqrt_nonneg (k : ℝ)) (sub_nonneg.mpr hℓR)]

theorem mubEigenvalue_pos (hℓ : 0 < ℓ) : 0 < mubEigenvalue k ℓ :=
  lt_of_lt_of_le (by norm_num) (one_le_mubEigenvalue hℓ)

/-- Positivity of the denominator in Lemma 20 of arXiv:1803.02949, including a family
consisting of one orthonormal basis. -/
theorem one_lt_mul_mubEigenvalue {d b : ℕ} (hd : 0 < d) (hk : 0 < k) (hℓ : 0 < ℓ)
    (hdim : d + k = k * ℓ * b) : 1 < (b : ℝ) * mubEigenvalue k ℓ := by
  have hb : 0 < b := by
    by_contra h
    have hb0 : b = 0 := by omega
    simp [hb0] at hdim
    omega
  by_cases hb1 : b = 1
  · have hℓ1 : 1 < ℓ := by
      by_contra h
      have hℓeq : ℓ = 1 := by omega
      simp [hb1, hℓeq] at hdim
      omega
    have hℓR : 1 < (ℓ : ℝ) := by exact_mod_cast hℓ1
    have hs : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk)
    have hp := mul_pos hs (sub_pos.mpr hℓR)
    simp only [hb1, Nat.cast_one, one_mul, mubEigenvalue]
    linarith
  · have hb2 : 2 ≤ b := by omega
    have hbR : 2 ≤ (b : ℝ) := by exact_mod_cast hb2
    have hlam := one_le_mubEigenvalue (k := k) hℓ
    nlinarith

/-- The replicated-matrix form of Lemma 20 of arXiv:1803.02949 over `ℝ`. -/
theorem hasCode_of_mutuallyUnbiased_replicated {d b : ℕ} (hd : 0 < d) (hk : 0 < k)
    (hℓ : 0 < ℓ) (hB : IsMutuallyUnbiased B) (hdim : d + k = k * ℓ * b) :
    HasCode d (d + k) (1 / ((b : ℝ) * mubEigenvalue k ℓ - 1)) := by
  have hbl := one_lt_mul_mubEigenvalue hd hk hℓ hdim
  have hb : 0 < b := by
    by_contra h
    have hb0 : b = 0 := by omega
    norm_num [hb0] at hbl
  apply hasCode_of_psd_gap (mubMatrix B) (mubEigenvalue k ℓ) (mubMatrix_diag B)
    (mubMatrix_abs_le_one B hk hB) (mubMatrix_gap_posSemidef B hℓ)
    (mubMatrix_kernel_finrank B hℓ) hb hbl
  simpa only [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm ℓ k] using hdim

/-- Lemma 20 of arXiv:1803.02949 over `ℝ`: mutually unbiased bases give unit vectors with the
printed coherence bound. Divisibility of `d + k` encodes the congruence in the lemma. -/
theorem hasCode_of_mutuallyUnbiased {d : ℕ} (hd : 0 < d) (hk : 0 < k) (hℓ : 0 < ℓ)
    (hB : IsMutuallyUnbiased B) (hdiv : k * ℓ ∣ d + k) :
    HasCode d (d + k)
      ((k : ℝ) * ℓ / (mubEigenvalue k ℓ * ((d : ℝ) + k) - (k : ℝ) * ℓ)) := by
  obtain ⟨b, hdim⟩ := hdiv
  have H := hasCode_of_mutuallyUnbiased_replicated B hd hk hℓ hB hdim
  have hdimR : (d : ℝ) + k = (k : ℝ) * ℓ * b := by exact_mod_cast hdim
  have hkl : (k : ℝ) * ℓ ≠ 0 := by positivity
  have hden : mubEigenvalue k ℓ * ((d : ℝ) + k) - (k : ℝ) * ℓ =
      ((k : ℝ) * ℓ) * ((b : ℝ) * mubEigenvalue k ℓ - 1) := by
    rw [hdimR]
    ring
  rw [hden]
  have hratio := mul_div_mul_left 1 ((b : ℝ) * mubEigenvalue k ℓ - 1) hkl
  simp only [mul_one] at hratio
  rw [hratio]
  exact H

/-- The projective-code form of the real case of Lemma 20 of arXiv:1803.02949, in the
notation of Theorem 6 of arXiv:2106.14677. -/
theorem arccos_le_projCode_of_mutuallyUnbiased {d : ℕ} (hd : 0 < d) (hk : 0 < k)
    (hℓ : 0 < ℓ) (hB : IsMutuallyUnbiased B) (hdiv : k * ℓ ∣ d + k) :
    Real.arccos ((k : ℝ) * ℓ /
      (mubEigenvalue k ℓ * ((d : ℝ) + k) - (k : ℝ) * ℓ)) ≤ projCode (d - 1) (d + k) :=
  (hasCode_of_mutuallyUnbiased B hd hk hℓ hB hdiv).arccos_le_projCode hd (by omega)

end TopComb.OddMaps.BukhCox
