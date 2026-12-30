module

public import TopComb.TowerAlgorithm.Presentation

/-!
# Combining the matrix reductions with the preceding steps

For every exponent at least two, one power charge per principal
submatrix covers the additional dense calls in Reduce. The operation
counts of the unreduced calculation are kept in the same estimate.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open TopComb.TowerBases TopComb.ForestResolution TopComb.TowerWork
open TopComb.TowerScatter TopComb.TowerTraversal TopComb.TowerEvents
open scoped Classical

universe u

namespace TopComb.TowerAlgorithm

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X : Diagram P k}

variable [Fintype P]

/-- Padding the actual matrices to the size of the full input bound. -/
theorem dense_le (B : Presentation X) {N : ℕ} (hg : generators B.basis ≤ N)
    (ω : ℝ) (hω : 0 ≤ ω) :
    ∑ s, (side B s : ℝ)^ω ≤ (N : ℝ)^ω * (size P : ℝ)^(ω+1) := by
  have h (s : P) : (side B s : ℝ)^ω ≤ ((N : ℝ) * size P)^ω := by
    refine Real.rpow_le_rpow (by positivity) ?_ hω
    exact_mod_cast (side_le B s).trans (Nat.mul_le_mul_right _ hg)
  have ht : (Fintype.card P : ℝ) ≤ size P := by
    exact_mod_cast (show Fintype.card P ≤ size P by
      rw [size,Nat.card_eq_fintype_card]
      omega)
  refine (Finset.sum_le_sum fun s _ => h s).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right ht (by positivity))
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.rpow_add_of_nonneg (by positivity) hω (by norm_num),Real.rpow_one]
  exact le_of_eq (by ring)

theorem absorb {N t : ℕ} (hn : 1 ≤ N) {ω : ℝ} (hω : 2 ≤ ω) :
    (N : ℝ)^2 * t ≤ (N : ℝ)^ω * (t : ℝ)^(ω+1) := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hx : (N : ℝ)^2 ≤ (N : ℝ)^ω := by
    simpa using Real.rpow_le_rpow_of_exponent_le hN hω
  have hy : (t : ℝ) ≤ (t : ℝ)^(ω+1) := by
    by_cases ht : t = 0
    · rw [ht,Nat.cast_zero]
      positivity
    have hu : (1 : ℝ) ≤ t := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ht
    simpa using Real.rpow_le_rpow_of_exponent_le hu (show 1 ≤ ω+1 by linarith)
  exact mul_le_mul hx hy (by positivity) (by positivity)

universe v

variable {α : Type v} {V : P → Type u} [∀ x, LinearOrder (V x)] [∀ x, Finite (V x)]
    (k) [CharP k 2] (T : Tower V) (lab : ∀ x, V x ↪ α) (j : ℕ)
    (O : Order (degree k T j)) {L : List P}

/-- The minimal output and the operation count with a dense reduction
of side r charged at r to the power ω. -/
theorem reduced_matrix (hl : Events.Order Finset.univ L) {ω : ℝ} (hω : 2 ≤ ω) :
    let D := encode T lab
    let N := max 1 D.size
    let B := O.run
    Minimal B.minimal ∧
      ∃ F : ∀ s, List (Pivot B s), (∀ s, Solves B s (F s)) ∧
        (((Events.sweep D L).2 + O.first + O.second F : ℕ) : ℝ) +
          ∑ s, (side B s : ℝ)^ω ≤ 54 * (N : ℝ)^ω * (size P : ℝ)^(ω+1) := by
  intro D N B
  obtain ⟨_,_,_,_,_,F,hF,hc⟩ := second_matrix k T lab j O hl
  refine ⟨O.minimal,F,hF,?_⟩
  have hd : generators B.basis ≤ N := (degree_le k T lab j).trans (le_max_right _ _)
  have hu : (((Events.sweep D L).2 + O.first + O.second F : ℕ) : ℝ) ≤
      53 * (N : ℝ)^2 * size P := by exact_mod_cast hc
  have ht := absorb (t := size P) (show 1 ≤ N from le_max_left _ _) hω
  linarith only [hu,ht,dense_le B hd ω (by linarith)]

end TopComb.TowerAlgorithm
