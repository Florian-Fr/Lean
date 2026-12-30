module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Integrals of monomials over the standard simplex

The standard simplex with `m + 1` vertices is parametrized by the set `cornerSet m 1` of all
`t : Fin m → ℝ` with `0 ≤ t` and `∑ i, t i ≤ 1`; the barycentric coordinates are
`(1 - ∑ i, t i, t 0, …, t (m - 1))`.

## Main results

* `setIntegral_cornerSet_monomial`: the integral of `(s - ∑ i, t i)^a ∏ i, t i ^ k i` over the
  simplex `∑ i, t i ≤ s`, by induction on the dimension.
* `setIntegral_cornerSet_one_monomial`: the integral of the monomial with exponents `k` in the
  barycentric coordinates is `∏ i, (k i)! / (|k| + m)!`.
* `volume_real_cornerSet_one`: the volume is `1 / m!`.

## References

* M.-C. Brandenburg, J. A. De Loera, C. Meroni, *The Best Ways to Slice a Polytope*,
  arXiv:2304.14239, Section 2.
-/

public section

open Finset MeasureTheory Set
open scoped Nat

namespace TopComb.PolytopeSections

/-- The integral `∫ t in 0..s, t^p (s - t)^q` is `p! q! / (p + q + 1)! s^(p + q + 1)`. -/
theorem integral_pow_mul_sub_pow (p q : ℕ) (s : ℝ) :
    ∫ t in (0 : ℝ)..s, t ^ p * (s - t) ^ q =
      p ! * q ! / (p + q + 1)! * s ^ (p + q + 1) := by
  induction q generalizing p with
  | zero =>
    simp only [pow_zero, mul_one, integral_pow, Nat.factorial_zero, Nat.cast_one, add_zero,
      Nat.factorial_succ]
    have : (p ! : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    simp
  | succ q ih =>
    have hd (t : ℝ) (_ : t ∈ uIcc 0 s) : HasDerivAt (fun t : ℝ ↦ t ^ (p + 1) * (s - t) ^ (q + 1))
        ((p + 1) * (t ^ p * (s - t) ^ (q + 1)) - (q + 1) * (t ^ (p + 1) * (s - t) ^ q)) t := by
      have h1 := (hasDerivAt_pow (p + 1) t).mul (((hasDerivAt_id t).const_sub s).pow (q + 1))
      refine h1.congr_deriv ?_
      simp only [Nat.add_sub_cancel, id, Pi.pow_apply]
      push_cast
      ring
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, ih (p + 1)] at h
    have h2 : p + 1 + q + 1 = p + (q + 1) + 1 := by ring
    simp only [sub_self, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
      zero_pow, mul_zero, zero_mul, h2, Nat.factorial_succ p, Nat.factorial_succ q] at h ⊢
    push_cast at h ⊢
    have h3 : (p : ℝ) + 1 ≠ 0 := by positivity
    refine mul_left_cancel₀ h3 ?_
    linear_combination h

/-- The simplex of the points `t` with nonnegative coordinates and `∑ i, t i ≤ s`. For `s = 1` it
parametrizes the standard simplex with `m + 1` vertices by all barycentric coordinates but one. -/
@[expose]
def cornerSet (m : ℕ) (s : ℝ) : Set (Fin m → ℝ) := {t | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ s}

theorem isClosed_cornerSet (m : ℕ) (s : ℝ) : IsClosed (cornerSet m s) := by
  rw [cornerSet, ofPred_and, ofPred_forall]
  exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (by fun_prop) continuous_const)

theorem isCompact_cornerSet (m : ℕ) (s : ℝ) : IsCompact (cornerSet m s) :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset (isClosed_cornerSet m s)
    fun _ ht i _ ↦ ⟨ht.1 i, (single_le_sum (fun j _ ↦ ht.1 j) (mem_univ i)).trans ht.2⟩

theorem cons_mem_cornerSet {m : ℕ} {s x : ℝ} {y : Fin m → ℝ} :
    (Fin.cons x y : Fin (m + 1) → ℝ) ∈ cornerSet (m + 1) s ↔
      0 ≤ x ∧ y ∈ cornerSet m (s - x) := by
  simp only [cornerSet, mem_ofPred_eq, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.sum_univ_succ, and_assoc, le_sub_iff_add_le']

/-- The integral over the simplex `∑ i, t i ≤ s` by the first coordinate. -/
theorem setIntegral_cornerSet_succ {m : ℕ} {s : ℝ} (hs : 0 ≤ s) {F : (Fin (m + 1) → ℝ) → ℝ}
    (hF : Continuous F) :
    ∫ t in cornerSet (m + 1) s, F t =
      ∫ x in (0 : ℝ)..s, ∫ y in cornerSet m (s - x), F (Fin.cons x y) := by
  have hm := (isClosed_cornerSet (m + 1) s).measurableSet
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
  have hint : Integrable ((cornerSet (m + 1) s).indicator F) :=
    (hF.continuousOn.integrableOn_compact (isCompact_cornerSet _ _)).integrable_indicator hm
  have he (z : ℝ × (Fin m → ℝ)) :
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm z =
        Fin.cons z.1 z.2 := by
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  have hint2 := (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hint
  rw [← integral_indicator hm, ← hmp.integral_comp']
  refine (integral_prod _ hint2).trans ?_
  rw [intervalIntegral.integral_of_le hs, ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [Function.comp_apply, he]
  by_cases hx : x ∈ Icc 0 s
  · rw [indicator_of_mem hx, ← integral_indicator (isClosed_cornerSet m _).measurableSet]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    have hy : (Fin.cons x y : Fin (m + 1) → ℝ) ∈ cornerSet (m + 1) s ↔
        y ∈ cornerSet m (s - x) :=
      cons_mem_cornerSet.trans (and_iff_right hx.1)
    by_cases h : y ∈ cornerSet m (s - x)
    · exact (indicator_of_mem (hy.2 h) F).trans (indicator_of_mem h fun y ↦ F (Fin.cons x y)).symm
    · exact (indicator_of_notMem (hy.not.2 h) F).trans
        (indicator_of_notMem h fun y ↦ F (Fin.cons x y)).symm
  · rw [indicator_of_notMem hx]
    refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
    refine indicator_of_notMem (fun h ↦ hx ?_) _
    rw [cons_mem_cornerSet] at h
    exact ⟨h.1, sub_nonneg.1 ((sum_nonneg fun i _ ↦ h.2.1 i).trans h.2.2)⟩

/-- The integral of `(s - ∑ i, t i)^a ∏ i, t i ^ k i` over the simplex `∑ i, t i ≤ s`. -/
theorem setIntegral_cornerSet_monomial {m : ℕ} (a : ℕ) (k : Fin m → ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ∫ t in cornerSet m s, (s - ∑ i, t i) ^ a * ∏ i, t i ^ k i =
      a ! * (∏ i, (k i)! : ℕ) / (a + ∑ i, k i + m)! * s ^ (a + ∑ i, k i + m) := by
  induction m generalizing s with
  | zero =>
    have h : cornerSet 0 s = univ := by
      ext t
      simp [cornerSet, hs]
    have h1 : (a ! : ℝ) ≠ 0 := by positivity
    simp [h, h1, measureReal_def, volume_pi]
  | succ m ih =>
    rw [setIntegral_cornerSet_succ hs (by fun_prop)]
    set N := a + ∑ i, k (Fin.succ i) + m with hN
    set c : ℝ := a ! * (∏ i, (k (Fin.succ i))! : ℕ) / N ! with hc
    have h1 : ∫ x in (0 : ℝ)..s, ∫ y in cornerSet m (s - x),
        (s - ∑ i, (Fin.cons x y : Fin (m + 1) → ℝ) i) ^ a *
          ∏ i, (Fin.cons x y : Fin (m + 1) → ℝ) i ^ k i =
        ∫ x in (0 : ℝ)..s, c * (x ^ k 0 * (s - x) ^ N) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hs] at hx
      rw [mul_left_comm, ← ih (fun i ↦ k i.succ) (sub_nonneg.2 hx.2), ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      simp only [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      ring
    rw [h1, intervalIntegral.integral_const_mul, integral_pow_mul_sub_pow]
    have h2 : a + ∑ i, k i + (m + 1) = k 0 + N + 1 := by
      rw [Fin.sum_univ_succ, hN]
      ring
    have h3 : (N ! : ℝ) ≠ 0 := by positivity
    rw [h2, hc, Fin.prod_univ_succ]
    push_cast
    field_simp

/-- **Integrals of monomials over the standard simplex** (Dirichlet). In terms of the barycentric
coordinates `(1 - ∑ i, t i, t 0, …, t (m - 1))`, the integral of the monomial with exponents
`k 0, …, k m` is `∏ i, (k i)! / (|k| + m)!`. -/
theorem setIntegral_cornerSet_one_monomial {m : ℕ} (k : Fin (m + 1) → ℕ) :
    ∫ t in cornerSet m 1, ∏ i, (Fin.cons (1 - ∑ i, t i) t : Fin (m + 1) → ℝ) i ^ k i =
      (∏ i, (k i)! : ℕ) / (∑ i, k i + m)! := by
  have h := setIntegral_cornerSet_monomial (k 0) (fun i ↦ k (Fin.succ i)) zero_le_one
  rw [one_pow, mul_one] at h
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_succ k]
  rw [h]
  push_cast
  ring

/-- The volume of the simplex `{t | 0 ≤ t, ∑ i, t i ≤ 1}` in dimension `m` is `1 / m!`. -/
theorem volume_real_cornerSet_one (m : ℕ) : volume.real (cornerSet m 1) = 1 / m ! := by
  have h := setIntegral_cornerSet_one_monomial (m := m) 0
  simpa using h

end TopComb.PolytopeSections
