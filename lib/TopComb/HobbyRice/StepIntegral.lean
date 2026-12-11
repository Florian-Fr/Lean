module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Integrating a finite interval step function

The constancy conditions below only concern open partition intervals. Values at
the finitely many cut points do not affect Lebesgue integration, and repeated
cuts contribute empty intervals. In particular the statements do not impose
strict inequalities between consecutive cuts.

From the formalization of arXiv:1906.04417 (`papers/1906.04417`), Theorem 1.1.
-/

noncomputable section

open Set MeasureTheory
open scoped BigOperators

namespace TopComb.HobbyRice

/-- A finite chain of interval-integrable pieces is integrable on the whole
interval, and its integral is the sum of the piece integrals. -/
theorem intervalIntegrable_sum_fin_adjacent {m : ℕ} (c : Fin (m + 1) → ℝ)
    {u : ℝ → ℝ}
    (hu : ∀ i : Fin m, IntervalIntegrable u volume (c i.castSucc) (c i.succ)) :
    IntervalIntegrable u volume (c 0) (c (Fin.last m)) ∧
      (∑ i : Fin m, ∫ x in c i.castSucc..c i.succ, u x) =
        ∫ x in c 0..c (Fin.last m), u x := by
  induction m with
  | zero => simp
  | succ m ih =>
      obtain ⟨hint, hsum⟩ := ih (fun i => c i.castSucc) (fun i => hu i.castSucc)
      have hlast := hu (Fin.last m)
      refine ⟨?_, ?_⟩
      · simpa using hint.trans hlast
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.succ_castSucc]
        rw [hsum]
        simpa using intervalIntegral.integral_add_adjacent_intervals hint hlast

/-- Integration against a step function specified on the open cells of a
monotone finite partition. The weighted function is integrable as part of the
conclusion; no integrability assumption on the step function is needed. -/
theorem integral_mul_eq_sum_of_eqOn_partition {n : ℕ}
    (c : Fin (n + 2) → ℝ) (hc : Monotone c)
    (hc0 : c 0 = 0) (hc1 : c (Fin.last (n + 1)) = 1)
    (a : Fin (n + 1) → ℝ) (h : ℝ → ℝ)
    (hh : ∀ i : Fin (n + 1), ∀ x ∈ Ioo (c i.castSucc) (c i.succ), h x = a i)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) :
    IntervalIntegrable (fun x => f x * h x) volume 0 1 ∧
      (∫ x in (0 : ℝ)..1, f x * h x) =
        ∑ i : Fin (n + 1), a i * ∫ x in c i.castSucc..c i.succ, f x := by
  have horder (i : Fin (n + 1)) : c i.castSucc ≤ c i.succ := hc i.castSucc_le_succ
  have hpart (i : Fin (n + 1)) :
      IntervalIntegrable f volume (c i.castSucc) (c i.succ) := by
    apply hf.mono_set
    rw [uIcc_of_le (horder i), uIcc_of_le zero_le_one]
    apply Icc_subset_Icc
    · simpa only [hc0] using hc (Fin.zero_le i.castSucc)
    · simpa only [hc1] using hc (Fin.le_last i.succ)
  have hmul (i : Fin (n + 1)) :
      IntervalIntegrable (fun x => f x * h x) volume (c i.castSucc) (c i.succ) := by
    apply ((hpart i).mul_const (a i)).congr_uIoo
    intro x hx
    rw [uIoo_of_le (horder i)] at hx
    change f x * a i = f x * h x
    rw [hh i x hx]
  obtain ⟨hint, hsum⟩ := intervalIntegrable_sum_fin_adjacent c hmul
  rw [hc0, hc1] at hint hsum
  refine ⟨hint, hsum.symm.trans ?_⟩
  apply Finset.sum_congr rfl
  intro i _
  calc
    (∫ x in c i.castSucc..c i.succ, f x * h x) =
        ∫ x in c i.castSucc..c i.succ, f x * a i :=
      intervalIntegral.integral_congr_Ioo_of_le (horder i) (fun x hx => by rw [hh i x hx])
    _ = a i * ∫ x in c i.castSucc..c i.succ, f x := by
      rw [intervalIntegral.integral_mul_const, mul_comm]

end TopComb.HobbyRice
