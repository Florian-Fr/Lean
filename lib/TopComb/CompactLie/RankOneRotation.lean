module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Exponentials of operators on invariant planes

For a bounded operator `A` on a real Banach space and a vector `v` with `A (A v) = -ω² v`, the
exponential series of `s A` applied to `v` splits into its even and odd parts, which are the
cosine and sine series:

`exp (s A) v = cos (ω s) v + (sin (ω s) / ω) A v`.

When `A v = 0` the exponential fixes `v`. These two formulas compute the adjoint action of
one-parameter subgroups on the planes and axes of a compact Lie algebra of rank one.

* `TopComb.RankOne.exp_smul_apply_of_sq`: the rotation formula.
* `TopComb.RankOne.exp_smul_apply_of_eq_zero`: a vector killed by `A` is fixed.
-/

@[expose] public section

noncomputable section

namespace TopComb.RankOne

open scoped Nat

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The even and odd powers of `A` on a vector with `A (A v) = c v`. -/
theorem pow_apply_of_sq (A : V →L[ℝ] V) {v : V} {c : ℝ} (h : A (A v) = c • v) (m : ℕ) :
    (A ^ (2 * m)) v = c ^ m • v ∧ (A ^ (2 * m + 1)) v = c ^ m • A v := by
  have hmul : ∀ (f g : V →L[ℝ] V) (x : V), (f * g) x = f (g x) := fun _ _ _ => rfl
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : (A ^ (2 * (m + 1))) v = c ^ (m + 1) • v := by
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, pow_succ, pow_succ, hmul, hmul, h,
        map_smul, ih.1, smul_smul, pow_succ, mul_comm]
    refine ⟨h1, ?_⟩
    rw [pow_succ', hmul, h1, map_smul]

/-- **Rotation formula**: if `A (A v) = -ω² v` with `ω ≠ 0`, then
`exp (s A) v = cos (ω s) v + (sin (ω s) / ω) A v`. -/
theorem exp_smul_apply_of_sq [CompleteSpace V] (A : V →L[ℝ] V) {v : V} {ω : ℝ} (hω : ω ≠ 0)
    (h : A (A v) = -(ω ^ 2) • v) (s : ℝ) :
    NormedSpace.exp (s • A) v = Real.cos (ω * s) • v + (Real.sin (ω * s) / ω) • A v := by
  set f : ℕ → V := fun n => (((n ! : ℝ)⁻¹ * s ^ n) • (A ^ n) v) with hf
  have hexp : HasSum f (NormedSpace.exp (s • A) v) := by
    have h0 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (s • A)).mapL
      (ContinuousLinearMap.apply ℝ V v)
    refine h0.congr_fun fun n => ?_
    change f n = ((n ! : ℝ)⁻¹ • (s • A) ^ n) v
    rw [smul_pow, smul_apply, smul_apply, smul_smul]
  have he : HasSum (fun k : ℕ => f (2 * k)) (Real.cos (ω * s) • v) := by
    refine ((Real.hasSum_cos (ω * s)).smul_const v).congr_fun fun k => ?_
    simp only [hf]
    rw [(pow_apply_of_sq A h k).1, smul_smul, mul_pow, pow_mul, neg_pow, ← pow_mul,
      ← pow_mul]
    congr 1
    field_simp
  have ho : HasSum (fun k : ℕ => f (2 * k + 1)) ((Real.sin (ω * s) / ω) • A v) := by
    refine (((Real.hasSum_sin (ω * s)).div_const ω).smul_const (A v)).congr_fun fun k => ?_
    simp only [hf]
    rw [(pow_apply_of_sq A h k).2, smul_smul, mul_pow, neg_pow, ← pow_mul]
    congr 1
    field_simp
    ring
  exact ((he.even_add_odd ho).unique hexp).symm

/-- **A vector killed by `A` is fixed by `exp (s A)`.** -/
theorem exp_smul_apply_of_eq_zero [CompleteSpace V] (A : V →L[ℝ] V) {v : V} (h : A v = 0) (s : ℝ) :
    NormedSpace.exp (s • A) v = v := by
  have hexp := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (s • A)).mapL
    (ContinuousLinearMap.apply ℝ V v)
  simp only [ContinuousLinearMap.apply_apply] at hexp
  have hv : HasSum (fun n : ℕ => (((n ! : ℝ)⁻¹ • (s • A) ^ n) v)) v := by
    have h0 : ∀ n, n ≠ 0 → ((n ! : ℝ)⁻¹ • (s • A) ^ n) v = 0 := by
      intro n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [smul_apply, pow_succ, show ((s • A) ^ m * (s • A)) v = ((s • A) ^ m) ((s • A) v)
        from rfl, smul_apply, h, smul_zero, map_zero, smul_zero]
    convert hasSum_single 0 h0 using 1
    simp
  exact hexp.unique hv

end TopComb.RankOne
