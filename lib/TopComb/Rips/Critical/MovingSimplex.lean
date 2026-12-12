module

public import TopComb.Rips.Critical.RegularSimplex
public import TopComb.Rips.Critical.SimplexLower

/-! # Equivariant weights on a circle of inscribed regular simplices -/

@[expose] public section

noncomputable section
namespace TopComb.Rips

open TopComb.Rips
open scoped RealInnerProductSpace

/-- A circle of labelled simplices. At the antipodal parameter their vertices are
the negatives of the old ones, permuted by the fixed permutation `σ`. -/
structure MovingSimplex (n : ℕ) where
  v : Fin (n+2) → C(S 1,S n)
  σ : Equiv.Perm (Fin (n+2))
  odd : ∀ i z, v i (-z) = -v (σ i) z
  diam : ∀ z i j, θ (v i z) (v j z) ≤ simplexAngle n
  support : ∀ x : S n, ∀ z, ∃ i, 0 ≤ ⟪x.val,(v i z).val⟫

namespace MovingSimplex

variable {n : ℕ} (M : MovingSimplex n)

/-- Truncate the inner products at the cosine of the simplex edge length. -/
def rawWeight (x : S n) (z : S 1) (i : Fin (n+2)) : ℝ :=
  max 0 (⟪x.val,(M.v i z).val⟫ + 1/((n:ℝ)+1))

private theorem raw_nonneg (x : S n) (z : S 1) (i : Fin (n+2)) : 0 ≤ M.rawWeight x z i := le_max_left _ _

private theorem total_pos (x : S n) (z : S 1) : 0 < ∑ i, M.rawWeight x z i := by
  obtain ⟨i,hi⟩ := M.support x z
  have h : 0 < M.rawWeight x z i := lt_of_lt_of_le (add_pos_of_nonneg_of_pos hi (by positivity)) (le_max_right _ _)
  exact h.trans_le (Finset.single_le_sum (fun j _ => M.raw_nonneg x z j) (Finset.mem_univ i))

/-- Probability weights carried by vertices at angular distance at most `simplexAngle n` from x. -/
def weight (x : S n) (z : S 1) (i : Fin (n+2)) : ℝ := M.rawWeight x z i / ∑ j, M.rawWeight x z j

private theorem raw_continuous (i : Fin (n+2)) : Continuous (fun p : S n × S 1 => M.rawWeight p.1 p.2 i) := by
  unfold rawWeight
  fun_prop

theorem weight_continuous (i : Fin (n+2)) : Continuous (fun p : S n × S 1 => M.weight p.1 p.2 i) :=
  (M.raw_continuous i).div (continuous_finsetSum _ fun j _ => M.raw_continuous j)
    (fun p => (M.total_pos p.1 p.2).ne')

theorem weight_nonneg (x : S n) (z : S 1) (i : Fin (n+2)) : 0 ≤ M.weight x z i :=
  div_nonneg (M.raw_nonneg x z i) (M.total_pos x z).le

theorem weight_sum (x : S n) (z : S 1) : ∑ i, M.weight x z i = 1 := by
  simp only [weight, ← Finset.sum_div, div_self (M.total_pos x z).ne']

theorem weight_neg (x : S n) (z : S 1) (i : Fin (n+2)) :
    M.weight (-x) (-z) i = M.weight x z (M.σ i) := by
  have e (j : Fin (n+2)) : M.rawWeight (-x) (-z) j = M.rawWeight x z (M.σ j) := by
    simp [rawWeight, M.odd]
  simp only [weight, e, Equiv.sum_comp]

theorem angle_le_of_weight_ne_zero {x : S n} {z : S 1} {i : Fin (n+2)} (h : M.weight x z i ≠ 0) :
    θ x (M.v i z) ≤ simplexAngle n := by
  have hr : M.rawWeight x z i ≠ 0 := fun e => h (by simp [weight,e])
  have hp := lt_of_le_of_ne (M.raw_nonneg x z i) (Ne.symm hr)
  change 0 < max 0 _ at hp
  rw [lt_max_iff] at hp
  have := hp.resolve_left (lt_irrefl _)
  rw [angle_formula]
  apply Real.arccos_le_arccos
  rw [neg_div]
  linarith

end MovingSimplex
end TopComb.Rips
