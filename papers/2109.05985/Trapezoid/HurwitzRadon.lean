module

public import Trapezoid.Defs
public import PaperLib.LinearAlgebra.QuadraticForm.HurwitzRadon
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-! # The Hurwitz–Radon bilinear maps in Euclidean coordinates -/

noncomputable section
namespace Trapezoid

open TauCeti

/-- The Hurwitz–Radon number is positive in positive dimension. -/
theorem rho_pos {d : ℕ} (hd : 0 < d) : 0 < radonHurwitz d :=
  one_le_radonHurwitz hd

/-- The Hurwitz–Radon number is bounded by the largest power of two dividing d. -/
theorem rho_le_two_pow_factorization {d : ℕ} (hd : 0 < d) :
    radonHurwitz d ≤ 2^(d.factorization 2) := by
  rw [radonHurwitz_of_ne_zero hd.ne', Nat.padicValNat_def, Nat.multiplicity_eq_factorization Nat.prime_two]
  exact radonHurwitzOfVal_le_two_pow _

/-- A dimension bound gives an injective coordinate linear map. -/
theorem exists_euclidean_inclusion {m n : ℕ} (h : m ≤ n) :
    ∃ i : E m →ₗ[ℝ] E n, Function.Injective i := by
  apply finrank_le_iff_exists_linearMap.mp
  simpa using h

private def euclideanBilinear {r d : ℕ} (F : HurwitzRadon.SumOfSquaresFormula r d d) :
    E r →ₗ[ℝ] E d →ₗ[ℝ] E d :=
  ((F.bilin.comp (WithLp.linearEquiv 2 ℝ _).toLinearMap).compl₂
    (WithLp.linearEquiv 2 ℝ _).toLinearMap).compr₂ (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap

private theorem euclideanBilinear_norm {r d : ℕ} (F : HurwitzRadon.SumOfSquaresFormula r d d)
    (z : E r) (x : E d) : ‖euclideanBilinear F z x‖ = ‖z‖ * ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  exact (F.sum_sq z.ofLp x.ofLp).symm

/-- The Hurwitz–Radon sum-of-squares formula supplies a norm-multiplicative
bilinear map on Euclidean spaces. -/
theorem exists_normMultiplicative_bilinear {d : ℕ} (hd : 0 < d) :
    ∃ B : E (radonHurwitz d) →ₗ[ℝ] E d →ₗ[ℝ] E d, ∀ z x, ‖B z x‖ = ‖z‖ * ‖x‖ := by
  have h := (HurwitzRadon.isHurwitzAdmissible_self_iff (rho_pos hd) hd).mpr le_rfl
  rw [HurwitzRadon.isHurwitzAdmissible_def] at h
  obtain ⟨F⟩ := h
  exact ⟨euclideanBilinear F, euclideanBilinear_norm F⟩

/-- At every nonzero value of its first argument the norm-multiplicative map
is injective in its second argument. -/
theorem normMultiplicative_injective {r d : ℕ} {B : E r →ₗ[ℝ] E d →ₗ[ℝ] E d}
    (hB : ∀ z x, ‖B z x‖ = ‖z‖ * ‖x‖) {z : E r} (hz : z ≠ 0) :
    Function.Injective (B z) := by
  intro x y hxy
  have hz' : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h : ‖z‖ * ‖x-y‖ = 0 := by rw [← hB, map_sub, hxy, sub_self, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hz'.ne'))

end Trapezoid
