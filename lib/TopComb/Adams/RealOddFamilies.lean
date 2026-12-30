module

public import TopComb.Adams.Hopf
public import TopComb.KTheory.StructuredIndex.PoleDivisibility
public import Mathlib.LinearAlgebra.Trace

/-!
# Odd families of invertible real matrices

Let `Φ(n)` be the number of the integers `1 ≤ i ≤ n` with `i ≡ 0, 1, 2, 4` modulo `8`
(`TauCeti.adamsCliffordExp`), and let `λ` be the tautological line bundle over `ℝPⁿ`.

* `TopComb.Adams.exists_trace_eq_sub_two_mul`: the trace of a real `N × N`-matrix `h` with `h² = 1`
  is `N - 2d`, where `d` is the dimension of the eigenspace for `-1`;
* `TopComb.Adams.exists_two_pow_adamsCliffordExp_dvd`: if a continuous family
  `f : Sⁿ → GL_N(ℝ)` satisfies `f(-x) h = f(x)` for a matrix `h` with `h² = 1`, then `2^{Φ(n)}`
  divides `d`. Such a family is a trivialization of the bundle `d λ ⊕ (N - d)` over `ℝPⁿ`;
* `TopComb.Adams.two_pow_adamsCliffordExp_dvd_of_oddGL`: an odd family `Sⁿ → GL_a(ℝ)` exists only
  if `2^{Φ(n)}` divides `a`;
* `TopComb.Adams.lt_radonHurwitz_of_oddGL`: equivalently, `n` is smaller than the Hurwitz–Radon
  number `ρ(a)`, for `a ≠ 0`.

See J. F. Adams, *Vector fields on spheres* (1962), Theorem 7.4, for the order of `λ - 1` in the
real K-theory of `ℝPⁿ`. The proof uses the divisibility of the traces at the poles
(`TopComb.clutchingDivisible_adamsCliffordExp`).
-/

@[expose] public section

noncomputable section

open Matrix Module
open TauCeti (adamsCliffordExp radonHurwitz)

namespace TopComb.Adams

open Examples

/-- The trace of a real matrix with square one is `N - 2d` with `d ≤ N`, and `d = 0` only for the
identity matrix. The number `d` is the rank of `(1 - h) / 2`. -/
theorem exists_trace_eq_sub_two_mul {N : ℕ} {h : Matrix (Fin N) (Fin N) ℝ} (hh : h * h = 1) :
    ∃ d : ℕ, d ≤ N ∧ (h ≠ 1 → 0 < d) ∧ h.trace = N - 2 * d := by
  let p : Matrix (Fin N) (Fin N) ℝ := (2 : ℝ)⁻¹ • (1 - h)
  have hp : IsIdempotentElem p := by
    change p * p = p
    simp only [p, smul_mul_smul_comm, sub_mul, mul_sub, hh, one_mul, mul_one]
    module
  have hp' : IsIdempotentElem (Matrix.toLin' p) := by
    change Matrix.toLin' p * Matrix.toLin' p = _
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hp.eq]
  have ht : p.trace = finrank ℝ (LinearMap.range (Matrix.toLin' p)) := by
    rw [← Matrix.trace_toLin'_eq]
    exact (LinearMap.IsIdempotentElem.isProj_range _ hp').trace
  refine ⟨finrank ℝ (LinearMap.range (Matrix.toLin' p)), ?_, fun h1 => ?_, ?_⟩
  · exact (Submodule.finrank_le _).trans_eq (by simp)
  · refine Nat.pos_of_ne_zero fun h0 => h1 ?_
    have h2 : p = 0 := by
      rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h0
      exact Matrix.toLin'.injective (h0.trans (map_zero _).symm)
    have h3 : (1 : Matrix (Fin N) (Fin N) ℝ) - h = (2 : ℝ) • p := by
      simp only [p, smul_smul]
      norm_num
    rw [h2, smul_zero, sub_eq_zero] at h3
    exact h3.symm
  · rw [← ht]
    simp only [p, trace_smul, trace_sub, trace_one, Fintype.card_fin, smul_eq_mul]
    ring

/-- **Trivializations of `d λ ⊕ (N - d)` over `ℝPⁿ`.** Let `f : Sⁿ → GL_N(ℝ)` be continuous with
`f(-x) h = f(x)` for a matrix `h` with `h² = 1`, and let `d` be the dimension of the eigenspace of
`h` for `-1`, so that `tr h = N - 2d`. Then `2^{Φ(n)}` divides `d`. -/
theorem exists_two_pow_adamsCliffordExp_dvd {n N : ℕ} {f : Sphere n → Matrix (Fin N) (Fin N) ℝ}
    (hf : Continuous f) (hd : ∀ x, (f x).det ≠ 0) {h : Matrix (Fin N) (Fin N) ℝ} (hh : h * h = 1)
    (hodd : ∀ x, f (-x) * h = f x) :
    ∃ d : ℕ, d ≤ N ∧ (h ≠ 1 → 0 < d) ∧ h.trace = N - 2 * d ∧ 2 ^ adamsCliffordExp n ∣ d := by
  obtain ⟨d, hdN, hd0, ht⟩ := exists_trace_eq_sub_two_mul hh
  refine ⟨d, hdN, hd0, ht, ?_⟩
  obtain ⟨z, hz⟩ := clutchingDivisible_adamsCliffordExp
    (E := EuclideanSpace ℝ (Fin (n + 1))) finrank_euclideanSpace_fin N 1 h f hf hd (one_mul 1) hh
    fun x => by rw [hodd, one_mul]
  rw [ht, trace_one, Fintype.card_fin] at hz
  have h1 : (d : ℤ) = (2 ^ adamsCliffordExp n : ℕ) * (-z) := by
    have h2 : (d : ℝ) = ((2 ^ adamsCliffordExp n : ℕ) : ℝ) * (-z) := by
      push_cast at hz ⊢
      linarith
    exact_mod_cast h2
  exact Int.natCast_dvd_natCast.mp ⟨-z, h1⟩

/-- **An odd family `Sⁿ → GL_a(ℝ)` exists only if `2^{Φ(n)}` divides `a`.** -/
theorem two_pow_adamsCliffordExp_dvd_of_oddGL {n a : ℕ} (M : OddGL ℝ n a) :
    2 ^ adamsCliffordExp n ∣ a := by
  obtain ⟨d, -, -, ht, hd⟩ := exists_two_pow_adamsCliffordExp_dvd (h := -1) M.toFun.continuous
    M.det_ne_zero (by simp) fun x => by rw [M.map_neg]; simp
  rw [trace_neg, trace_one, Fintype.card_fin] at ht
  have h1 : (d : ℝ) = a := by linarith
  rwa [← Nat.cast_injective h1]

/-- An odd family `Sⁿ → GL_a(ℝ)`, `a ≠ 0`, exists only for `n < ρ(a)`. -/
theorem lt_radonHurwitz_of_oddGL {n a : ℕ} (ha : a ≠ 0) (M : OddGL ℝ n a) :
    n < radonHurwitz a :=
  (TauCeti.two_pow_adamsCliffordExp_dvd_iff ha n).mp (two_pow_adamsCliffordExp_dvd_of_oddGL M)

end TopComb.Adams
