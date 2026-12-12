module

public import TopComb.Embedding.Bilinear
public import PaperLib.LinearAlgebra.QuadraticForm.HurwitzRadon

@[expose] public section

/-!
# Hurwitz--Radon constructions of nonsingular bilinear maps

The sum-of-squares theorem gives norm-multiplicative bilinear maps in Euclidean
coordinates. Its Clifford divisibility criterion supplies the constructions in
Lemma 3.1(b), (c), (d), and (g) of arXiv:2010.11996, including zero-dimensional second factors.
-/

noncomputable section

namespace TopComb.Embedding

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

/-- A sum-of-squares formula in Euclidean coordinates. This is the coordinate bridge for
the Hurwitz--Radon constructions in Lemma 3.1 of arXiv:2010.11996. -/
def sumOfSquaresBilinear {r s n : ℕ} (F : HurwitzRadon.SumOfSquaresFormula r s n) :
    E r →ₗ[ℝ] E s →ₗ[ℝ] E n :=
  (F.bilin.compl₁₂ (WithLp.linearEquiv 2 ℝ _).toLinearMap
    (WithLp.linearEquiv 2 ℝ _).toLinearMap).compr₂
      (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap

/-- Sum-of-squares composition is multiplicativity of the Euclidean norm.
The Hurwitz--Radon input to Lemma 3.1 of arXiv:2010.11996. -/
theorem sumOfSquaresBilinear_norm {r s n : ℕ}
    (F : HurwitzRadon.SumOfSquaresFormula r s n) (x : E r) (y : E s) :
    ‖sumOfSquaresBilinear F x y‖ = ‖x‖ * ‖y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  exact (F.sum_sq x.ofLp y.ofLp).symm

/-- A sum-of-squares formula is nonsingular, as used in Lemma 3.1 of arXiv:2010.11996. -/
theorem sumOfSquaresBilinear_nonsingular {r s n : ℕ}
    (F : HurwitzRadon.SumOfSquaresFormula r s n) : Nonsingular (sumOfSquaresBilinear F) := by
  intro x y hz
  have hmul : ‖x‖ * ‖y‖ = 0 := by
    rw [← sumOfSquaresBilinear_norm F, hz, norm_zero]
  exact (mul_eq_zero.mp hmul).imp norm_eq_zero.mp norm_eq_zero.mp

/-- The Hurwitz--Radon bound gives nonsingular bilinear maps. This specializes to
Lemma 3.1(b), (c), (d), and (g) of arXiv:2010.11996. -/
theorem exists_nonsingular_radonHurwitz {r n : ℕ} (hr : 0 < r) (hn : 0 < n)
    (h : r ≤ TauCeti.radonHurwitz n) :
    ∃ B : E r →ₗ[ℝ] E n →ₗ[ℝ] E n, Nonsingular B := by
  have hadm := (HurwitzRadon.isHurwitzAdmissible_self_iff hr hn).mpr h
  rw [HurwitzRadon.isHurwitzAdmissible_def] at hadm
  obtain ⟨F⟩ := hadm
  exact ⟨sumOfSquaresBilinear F, sumOfSquaresBilinear_nonsingular F⟩

/-- Clifford divisibility supplies a nonsingular map with `r+1` coordinates in its first
factor, including when the second factor is zero-dimensional. This is the arithmetic form
of the Hurwitz--Radon input to Lemma 3.1 of arXiv:2010.11996. -/
theorem exists_nonsingular_of_clifford_dvd {r n : ℕ}
    (h : 2 ^ TauCeti.adamsCliffordExp r ∣ n) :
    ∃ B : E (r+1) →ₗ[ℝ] E n →ₗ[ℝ] E n, Nonsingular B := by
  by_cases hn : n = 0
  · subst n
    exact ⟨0, fun _ y _ => Or.inr (Subsingleton.elim y 0)⟩
  · have hlt := (TauCeti.two_pow_adamsCliffordExp_dvd_iff hn r).mp h
    exact exists_nonsingular_radonHurwitz (by omega) (Nat.pos_of_ne_zero hn) (by omega)

/-- Lemma 3.1(b) of arXiv:2010.11996, obtained from the complex Hurwitz--Radon family. -/
theorem exists_nonsingular_complex_multiple (k : ℕ) :
    ∃ B : E 2 →ₗ[ℝ] E (2*k) →ₗ[ℝ] E (2*k), Nonsingular B := by
  apply exists_nonsingular_of_clifford_dvd (r := 1)
  simp [TauCeti.adamsCliffordExp_one]

/-- Lemma 3.1(c) of arXiv:2010.11996, obtained from the quaternionic Hurwitz--Radon family. -/
theorem exists_nonsingular_quaternion_multiple (k : ℕ) :
    ∃ B : E 4 →ₗ[ℝ] E (4*k) →ₗ[ℝ] E (4*k), Nonsingular B := by
  apply exists_nonsingular_of_clifford_dvd (r := 3)
  simp [TauCeti.adamsCliffordExp_three]

/-- Lemma 3.1(d) of arXiv:2010.11996, obtained from the octonionic Hurwitz--Radon family. -/
theorem exists_nonsingular_octonion_multiple (k : ℕ) :
    ∃ B : E 8 →ₗ[ℝ] E (8*k) →ₗ[ℝ] E (8*k), Nonsingular B := by
  apply exists_nonsingular_of_clifford_dvd (r := 7)
  simp [TauCeti.adamsCliffordExp_seven]

end TopComb.Embedding
