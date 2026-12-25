module

public import Mathlib.Analysis.Matrix.Spectrum
public import TopComb.CompactLie.HarmonicRepresentation

/-!
# Isotropy groups of the harmonic polynomials of degree one and two

Every linear form and every quadratic form in at least three variables is fixed by a rotation
`g ≠ 1`: by a half turn in a plane which is spanned by two principal axes. Hence no point of the
representation of `SO(n)`, `n ≥ 3`, on the harmonic polynomials of degree `1` or `2` has a trivial
isotropy group.

* `TopComb.Harmonic.exists_rotation_diagonal`: the half turns in the coordinate planes of an
  orthonormal basis;
* `TopComb.Harmonic.exists_ne_one_harmonicRep_eq_of_one`,
  `TopComb.Harmonic.exists_ne_one_harmonicRep_eq_of_two`: the rotations `g ≠ 1` with `g f = f`.
-/

@[expose] public section

noncomputable section

open MvPolynomial Matrix Module Finset

namespace TopComb.Harmonic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The half turn in the plane spanned by the columns `p` and `q` of an orthogonal matrix `U`. -/
theorem exists_rotation_diagonal {U : Matrix ι ι ℝ} (hU : U * Uᵀ = 1) {p q : ι} (hpq : p ≠ q) :
    ∃ (g : specialOrthogonalGroup ι ℝ) (s : ι → ℝ), g ≠ 1 ∧
      (g : Matrix ι ι ℝ) = U * diagonal s * Uᵀ ∧ (∀ i, s i * s i = 1) ∧
        ∀ i, i ≠ p → i ≠ q → s i = 1 := by
  have hU' : Uᵀ * U = 1 := mul_eq_one_comm.1 hU
  let s : ι → ℝ := fun i => (if i = p then -1 else 1) * (if i = q then -1 else 1)
  have hs (i : ι) : s i * s i = 1 := by
    dsimp only [s]
    split_ifs <;> norm_num
  have hdd : diagonal s * diagonal s = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg _ (funext hs)
  have hdet : (U * diagonal s * Uᵀ).det = 1 := by
    have h1 : U.det * Uᵀ.det = 1 := by rw [← det_mul, hU, det_one]
    rw [det_mul, det_mul, mul_right_comm, h1, one_mul, det_diagonal]
    simp only [s, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]
    norm_num
  have horth : (U * diagonal s * Uᵀ)ᵀ * (U * diagonal s * Uᵀ) = 1 := by
    rw [transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose]
    calc _ = U * (diagonal s * (Uᵀ * U) * diagonal s) * Uᵀ := by simp only [mul_assoc]
      _ = 1 := by rw [hU', mul_one, hdd, mul_one, hU]
  refine ⟨⟨_, mem_specialOrthogonalGroup_iff.2 ⟨(mem_orthogonalGroup_iff' ι ℝ).2 horth, hdet⟩⟩, s,
    fun h => ?_, rfl, hs, fun i h1 h2 => by simp [s, h1, h2]⟩
  have h1 : U * diagonal s * Uᵀ = 1 := congrArg Subtype.val h
  have h2 : diagonal s = 1 := by
    calc diagonal s = Uᵀ * U * diagonal s * (Uᵀ * U) := by rw [hU', one_mul, mul_one]
      _ = Uᵀ * (U * diagonal s * Uᵀ) * U := by simp only [mul_assoc]
      _ = 1 := by rw [h1, mul_one, hU']
  have h3 := congrFun (congrFun h2 p) p
  rw [diagonal_apply_eq, one_apply_eq] at h3
  simp only [s, ite_true, hpq, ite_false] at h3
  norm_num at h3

/-- A symmetric real matrix is diagonal in an orthonormal basis. -/
theorem exists_orthogonal_diagonal {M : Matrix ι ι ℝ} (hM : Mᵀ = M) :
    ∃ (U : Matrix ι ι ℝ) (d : ι → ℝ), U * Uᵀ = 1 ∧ M = U * diagonal d * Uᵀ := by
  have h : M.IsHermitian := by rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  refine ⟨h.eigenvectorUnitary, h.eigenvalues, ?_, ?_⟩
  · have h1 := mem_unitaryGroup_iff.1 h.eigenvectorUnitary.2
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h1
  · have h1 := h.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at h1
    exact h1

omit [Fintype ι] [DecidableEq ι] in
theorem eq_C_of_isHomogeneous_zero {p : MvPolynomial ι ℝ} (hp : p.IsHomogeneous 0) :
    p = C (p.coeff 0) :=
  (totalDegree_eq_zero_iff_eq_C (p := p)).1 (Nat.le_zero.1 hp.totalDegree_le)

omit [DecidableEq ι] in
/-- A homogeneous polynomial of degree one is a linear form. -/
theorem exists_eval_eq_of_one {p : MvPolynomial ι ℝ} (hp : p.IsHomogeneous 1) :
    ∃ a : ι → ℝ, ∀ u, eval u p = u ⬝ᵥ a := by
  refine ⟨fun i => (pderiv i p).coeff 0, fun u => ?_⟩
  have h := congrArg (eval u) hp.sum_X_mul_pderiv
  rw [one_smul] at h
  rw [← h, map_sum]
  refine sum_congr rfl fun i _ => ?_
  have h1 : (pderiv i p).IsHomogeneous (1 - 1) := IsHomogeneous.pderiv hp
  rw [map_mul, eval_X, eq_C_of_isHomogeneous_zero h1, eval_C]

omit [DecidableEq ι] in
/-- A homogeneous polynomial of degree two is the quadratic form of a symmetric matrix. -/
theorem exists_eval_eq_of_two {p : MvPolynomial ι ℝ} (hp : p.IsHomogeneous 2) :
    ∃ M : Matrix ι ι ℝ, Mᵀ = M ∧ ∀ u, 2 * eval u p = u ⬝ᵥ M *ᵥ u := by
  have h0 (i j : ι) : (pderiv j (pderiv i p)).IsHomogeneous (2 - 1 - 1) :=
    IsHomogeneous.pderiv (IsHomogeneous.pderiv hp)
  refine ⟨of fun i j => (pderiv j (pderiv i p)).coeff 0, ?_, fun u => ?_⟩
  · ext i j
    rw [transpose_apply, of_apply, of_apply, pderiv_comm]
  have h := congrArg (eval u) hp.sum_X_mul_pderiv
  rw [map_nsmul, nsmul_eq_mul, Nat.cast_two] at h
  rw [← h, map_sum]
  refine sum_congr rfl fun i _ => ?_
  have h1 : (pderiv i p).IsHomogeneous 1 := IsHomogeneous.pderiv hp
  have h2 := congrArg (eval u) h1.sum_X_mul_pderiv
  rw [one_smul, map_sum] at h2
  rw [map_mul, eval_X, ← h2]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul, eval_X, eq_C_of_isHomogeneous_zero (h0 i j), eval_C]
  exact mul_comm _ _

/-- A linear form in at least three variables is fixed by a rotation `g ≠ 1`. -/
theorem exists_ne_one_harmonicRep_eq_of_one (hι : 3 ≤ Fintype.card ι) (f : harmonics ι ℝ 1) :
    ∃ g : specialOrthogonalGroup ι ℝ, g ≠ 1 ∧ harmonicRep ι 1 g f = f := by
  obtain ⟨a, ha⟩ := exists_eval_eq_of_one f.2.1
  -- an orthonormal basis in which `a` is a multiple of a basis vector
  obtain ⟨U, d, hU, hd⟩ := exists_orthogonal_diagonal (M := vecMulVec a a)
    (transpose_vecMulVec a a)
  have hU' : Uᵀ * U = 1 := mul_eq_one_comm.1 hU
  set b := Uᵀ *ᵥ a
  have hb : vecMulVec b b = diagonal d := by
    calc vecMulVec b b = Uᵀ * vecMulVec a a * U := by
          rw [mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose]
      _ = Uᵀ * U * diagonal d * (Uᵀ * U) := by rw [hd]; simp only [mul_assoc]
      _ = _ := by rw [hU', one_mul, mul_one]
  have hb0 {i j : ι} (hij : i ≠ j) : b i = 0 ∨ b j = 0 := by
    have h := congrFun (congrFun hb i) j
    rw [vecMulVec_apply, diagonal_apply_ne _ hij] at h
    exact mul_eq_zero.1 h
  obtain ⟨p, q, hpq, hp, hq⟩ : ∃ p q, p ≠ q ∧ b p = 0 ∧ b q = 0 := by
    obtain ⟨i, j, k, hij, hik, hjk⟩ := Fintype.two_lt_card_iff.1 hι
    by_cases hi : b i = 0
    · rcases hb0 hjk with h | h
      exacts [⟨i, j, hij, hi, h⟩, ⟨i, k, hik, hi, h⟩]
    · exact ⟨j, k, hjk, (hb0 hij).resolve_left hi, (hb0 hik).resolve_left hi⟩
  obtain ⟨g, s, hg1, hg, -, hs1⟩ := exists_rotation_diagonal hU hpq
  refine ⟨g, hg1, Subtype.ext (MvPolynomial.funext fun u => ?_)⟩
  have hga : (g : Matrix ι ι ℝ) *ᵥ a = a := by
    have h : diagonal s *ᵥ b = b := funext fun i => by
      rw [mulVec_diagonal]
      by_cases h1 : i = p
      · rw [h1, hp, mul_zero]
      · by_cases h2 : i = q
        · rw [h2, hq, mul_zero]
        · rw [hs1 i h1 h2, one_mul]
    rw [hg, ← mulVec_mulVec, ← mulVec_mulVec, h, mulVec_mulVec, hU, one_mulVec]
  rw [eval_harmonicRep, BlockTorus.coe_inv_eq, ha, ha, mulVec_transpose, ← dotProduct_mulVec, hga]

/-- A quadratic form in at least two variables is fixed by a rotation `g ≠ 1`. -/
theorem exists_ne_one_harmonicRep_eq_of_two (hι : 2 ≤ Fintype.card ι) (f : harmonics ι ℝ 2) :
    ∃ g : specialOrthogonalGroup ι ℝ, g ≠ 1 ∧ harmonicRep ι 2 g f = f := by
  obtain ⟨M, hM, hf⟩ := exists_eval_eq_of_two f.2.1
  obtain ⟨U, d, hU, hd⟩ := exists_orthogonal_diagonal hM
  have hU' : Uᵀ * U = 1 := mul_eq_one_comm.1 hU
  obtain ⟨p, q, hpq⟩ := Fintype.one_lt_card_iff.1 hι
  obtain ⟨g, s, hg1, hg, hs, -⟩ := exists_rotation_diagonal hU hpq
  refine ⟨g, hg1, Subtype.ext (MvPolynomial.funext fun u => ?_)⟩
  have hgM : (g : Matrix ι ι ℝ) * M * (g : Matrix ι ι ℝ)ᵀ = M := by
    have h : diagonal s * diagonal d * diagonal s = diagonal d := by
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
      exact congrArg _ (funext fun i => by rw [mul_right_comm, hs, one_mul])
    rw [hg, hd, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose]
    calc _ = U * (diagonal s * (Uᵀ * U) * diagonal d * (Uᵀ * U) * diagonal s) * Uᵀ := by
          simp only [mul_assoc]
      _ = _ := by rw [hU', mul_one, mul_one, h]
  refine mul_left_cancel₀ (two_ne_zero (α := ℝ)) ?_
  rw [eval_harmonicRep, BlockTorus.coe_inv_eq, hf, hf]
  conv_rhs => rw [← hgM]
  rw [mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, ← mulVec_transpose, mulVec_mulVec]

end TopComb.Harmonic
