module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Tactic.Linarith

/-!
# Continuous necklace partitions

Cut sequences, class increments, and their telescoping identities for Theorem 2.2 of
arXiv:1806.02484. Repeated cuts represent empty intervals.
-/

@[expose] public section

noncomputable section
open Set Finset
namespace TopComb.Necklace

/-- A cut sequence of the unit interval with `n` interior cuts. Repetitions are allowed. -/
def IsCutSeq {n : ℕ} (t : Fin (n + 2) → ℝ) : Prop :=
  Monotone t ∧ t 0 = 0 ∧ t (Fin.last (n + 1)) = 1

/-- Total increment on the intervals assigned to class `i`. -/
def classIncr {n r : ℕ} (g : ℝ → ℝ) (t : Fin (n + 2) → ℝ)
    (T : Fin (n + 1) → Fin r) (i : Fin r) : ℝ :=
  ∑ j ∈ univ.filter (fun j ↦ T j = i), (g (t j.succ) - g (t j.castSucc))

/-- Continuous necklace splitting into `r` classes with `(r − 1)m` cuts. -/
def Splits (r : ℕ) : Prop :=
  ∀ (m : ℕ) (f : Fin m → ℝ → ℝ), (∀ k, ContinuousOn (f k) (Icc 0 1)) →
    ∃ t : Fin ((r - 1) * m + 2) → ℝ, IsCutSeq t ∧
      ∃ T : Fin ((r - 1) * m + 1) → Fin r,
        ∀ k i i', classIncr (f k) t T i = classIncr (f k) t T i'

/-- The cuts in the partitions of Theorem 2.2 of arXiv:1806.02484 lie in the unit interval. -/
theorem IsCutSeq.mem_Icc {n : ℕ} {t : Fin (n + 2) → ℝ} (ht : IsCutSeq t)
    (i : Fin (n + 2)) : t i ∈ Icc (0 : ℝ) 1 := by
  exact ⟨ht.2.1 ▸ ht.1 (Fin.zero_le i), ht.2.2 ▸ ht.1 (Fin.le_last i)⟩

/-- Summing class increments gives the total increment, as in the proof of Theorem 2.2 of
arXiv:1806.02484. -/
theorem sum_classIncr {n r : ℕ} (g : ℝ → ℝ) (t : Fin (n + 2) → ℝ)
    (ht : IsCutSeq t) (T : Fin (n + 1) → Fin r) :
    ∑ i, classIncr g t T i = g 1 - g 0 := by
  classical
  unfold classIncr
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_sub_distrib]
  have h₀ := Fin.sum_univ_succ (fun i ↦ g (t i))
  have h₁ := Fin.sum_univ_castSucc (fun i ↦ g (t i))
  rw [ht.2.1] at h₀
  rw [ht.2.2] at h₁
  linarith

/-- Equal class increments each equal the total increment divided by the number of classes,
as in the proof of Theorem 2.2 of arXiv:1806.02484. -/
theorem classIncr_eq_div {n r : ℕ} (hr : 1 ≤ r) (g : ℝ → ℝ)
    (t : Fin (n + 2) → ℝ) (ht : IsCutSeq t) (T : Fin (n + 1) → Fin r)
    (heq : ∀ i i', classIncr g t T i = classIncr g t T i') (i : Fin r) :
    classIncr g t T i = (g 1 - g 0) / r := by
  have hsum := sum_classIncr g t ht T
  have hconst : (∑ j, classIncr g t T j) = r * classIncr g t T i := by
    simp_rw [heq _ i]
    simp
  rw [hconst] at hsum
  apply (eq_div_iff (show (r : ℝ) ≠ 0 by exact_mod_cast (by omega : r ≠ 0))).2
  nlinarith

end TopComb.Necklace
