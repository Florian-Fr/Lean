module

public import TopComb.GridVacancy.Orbits
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Separating a pair of points on a simplicial complex

Subtract the common mass and renormalize each remaining part. For
distinct points both normalizing factors are positive.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex Finset
open scoped Classical

namespace TopComb.GridVacancy

variable {V : Type} {K : AbstractSimplicialComplex V} {α : Type} {n m : ℕ}

variable [Fintype V]

/-- Positive part of the coordinatewise difference. -/
def excess (x y : K.Realization) (v : V) := max 0 (x.val v - y.val v)

/-- Total excess of the first point over the second. -/
def norm (x y : K.Realization) := ∑ v, excess x y v

theorem larger {x y : K.Realization} (h : x ≠ y) : ∃ v, y.val v < x.val v := by
  by_contra! hn
  have he : ∑ v, (y.val v - x.val v) = 0 := by rw [sum_sub_distrib,total,total,sub_self]
  exact h (Subtype.ext (Finsupp.ext fun v => (sub_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.mpr (hn i))).mp he v (mem_univ _))).symm))

theorem positive {x y : K.Realization} (h : x ≠ y) : 0 < norm x y := by
  obtain ⟨v,hv⟩ := larger h
  exact sum_pos' (fun i _ => le_max_left _ _)
    ⟨v,mem_univ _,(sub_pos.mpr hv).trans_le (le_max_right _ _)⟩

/-- Coordinates after deletion of the common mass. -/
def cut (x y : K.Realization) (v : V) := excess x y v / norm x y

theorem cut_sum {x y : K.Realization} (h : x ≠ y) : ∑ v, cut x y v = 1 := by
  unfold cut
  simp only [div_eq_mul_inv,← sum_mul]
  exact mul_inv_cancel₀ (positive h).ne'

theorem absent {x y : K.Realization} {v : V} (h : x.val v ≤ y.val v) : cut x y v = 0 := by
  rw [cut,excess,max_eq_left (sub_nonpos.mpr h),zero_div]

theorem retained {x y : K.Realization} (h : ∀ v, x.val v = 0 ∨ y.val v = 0) (v : V) :
    cut x y v = x.val v := by
  have he (w : V) : excess x y w = x.val w := by
    rcases h w with he|he
    · rw [excess,he,max_eq_left (by linarith [Realization.nonneg K y w])]
    rw [excess,he,sub_zero,max_eq_right (Realization.nonneg K x w)]
  simp only [cut,norm,he,total,div_one]

omit [Fintype V] in
theorem excess_continuous (v : V) :
    Continuous fun z : K.Realization × K.Realization => excess z.1 z.2 v := by
  have hc : Continuous fun z : K.Realization => z.val v :=
    (continuous_apply v).comp (continuous_realization_coe K)
  exact continuous_const.max ((hc.comp continuous_fst).sub (hc.comp continuous_snd))

end TopComb.GridVacancy
