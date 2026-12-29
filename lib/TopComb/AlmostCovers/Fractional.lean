module

public import TopComb.AlmostCovers.Weights
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

/-!
# Fractional almost covers

The same layer weights give a cover and a lower bound by weighted incidence
counting. The lower bound allows an arbitrary indexing type and infinite costs.
-/

noncomputable section

namespace TopComb.AlmostCovers

open Finset
open scoped ENNReal

variable {n k : ℕ} {ι : Type*}

/-- A family of normalized hyperplanes with nonnegative weights. An empty
equation has weight zero. -/
structure Fractional (k : ℕ) (a : ι → Fin n → ℝ) (w : ι → ℝ≥0∞) : Prop where
  valid : ∀ i, a i = 0 → w i = 0
  many : ∀ S : Finset (Fin n), S.Nonempty → (k : ℝ≥0∞) ≤
    ∑' i, if hits S (a i) then w i else 0

/-- Layer weights for extended nonnegative sums. -/
def mass (n t : ℕ) := ENNReal.ofReal (weight n t)

lemma mass_total (n : ℕ) :
    ∑' S : Finset (Fin n), mass n S.card = ENNReal.ofReal (H n) := by
  rw [tsum_fintype, ← weight_total n, ENNReal.ofReal_sum_of_nonneg]
  · rfl
  · exact fun _ _ => weight_nonneg _ _

lemma mass_section (a : Fin n → ℝ) :
    ∑' S : Finset (Fin n), (if hits S a then mass n S.card else 0) ≤ 1 := by
  have h := ENNReal.ofReal_le_ofReal (weight_section a)
  rw [ENNReal.ofReal_one, ENNReal.ofReal_sum_of_nonneg (fun _ _ => weight_nonneg _ _),
    sectionAt, sum_filter] at h
  simpa [hits, mass, tsum_fintype] using h

lemma Fractional.lower {a : ι → Fin n → ℝ} {w : ι → ℝ≥0∞} (h : Fractional k a w) :
    k * ENNReal.ofReal (H n) ≤ ∑' i, w i := by
  rw [← mass_total n, ← ENNReal.tsum_mul_left]
  calc
    _ ≤ ∑' S : Finset (Fin n), ∑' i, (if hits S (a i) then w i else 0) * mass n S.card := by
      apply tsum_le_tsum
      intro S
      dsimp only
      rw [ENNReal.tsum_mul_right]
      by_cases hs : S.Nonempty
      · exact mul_le_mul_left (h.many S hs) _
      · simp [not_nonempty_iff_eq_empty.mp hs, mass, weight]
    _ ≤ _ := by
      rw [tsum_comm]
      apply tsum_le_tsum
      intro i
      calc
        _ = w i * ∑' S : Finset (Fin n), if hits S (a i) then mass n S.card else 0 := by
          rw [← ENNReal.tsum_mul_left]
          apply tsum_congr
          intro S
          split <;> simp
        _ ≤ w i * 1 := mul_le_mul_right (mass_section (a i)) _
        _ = _ := mul_one _

lemma fractional_normal (n k : ℕ) :
    Fractional k (normal (n := n)) (fun T => k * mass n T.card) := by
  constructor
  · intro T e
    have : ¬T.Nonempty := fun h => normal_ne h e
    simp [not_nonempty_iff_eq_empty.mp this, mass, weight]
  · intro S hs
    have h := congrArg ENNReal.ofReal (support_mass hs)
    rw [ENNReal.ofReal_sum_of_nonneg, ENNReal.ofReal_one] at h
    · rw [tsum_fintype]
      simpa [apply_ite ENNReal.ofReal, mul_sum, mul_ite, mass] using
        (congrArg (fun x => (k : ℝ≥0∞) * x) h.symm).le
    · intro T _
      split
      · exact weight_nonneg _ _
      · exact le_rfl

/-- Theorem 1.2. The optimum is attained by weights on binary normals. -/
theorem fractional_minimum (n k : ℕ) :
    IsLeast {c : ℝ≥0∞ | ∃ (I : Type) (a : I → Fin n → ℝ) (w : I → ℝ≥0∞),
      Fractional k a w ∧ ∑' i, w i = c} (k * ENNReal.ofReal (H n)) := by
  constructor
  · exact ⟨Finset (Fin n), normal, _, fractional_normal n k,
      ENNReal.tsum_mul_left.trans (congrArg _ (mass_total n))⟩
  · rintro c ⟨I, a, w, h, rfl⟩
    exact h.lower

lemma list_mass (L : List (Fin n → ℝ)) :
    ∑ S : Finset (Fin n), weight n S.card * L.countP (hits S) ≤ (L.length : ℝ) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have h := weight_section a
    rw [sectionAt, sum_filter] at h
    simp only [List.length_cons, List.countP_cons, Nat.cast_add, Nat.cast_one, mul_add,
      sum_add_distrib]
    apply add_le_add ih
    simpa [hits, mul_ite] using h

lemma integral_lower (n k : ℕ) : H n * k ≤ (minimum n k : ℝ) := by
  obtain ⟨L, h, e⟩ := exists_minimum n k
  rw [← e, ← weight_total, sum_mul]
  apply le_trans _ (list_mass L)
  apply sum_le_sum
  intro S _
  by_cases hs : S.Nonempty
  · exact mul_le_mul_of_nonneg_left (by exact_mod_cast h.many S hs) (weight_nonneg _ _)
  · simp [not_nonempty_iff_eq_empty.mp hs, weight]

end TopComb.AlmostCovers
