module

public import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.Linarith

/-!
# Matrices with row sums and column sums at most one

A nonnegative matrix `X` with rows `m` and columns `n` whose row sums and column sums are at most
`1` is a convex combination of matrices of the same kind with entries `0` and `1`. This follows from
the theorem of Birkhoff and von Neumann for the doubly stochastic matrix with the blocks `D`, `X`,
`Xᵀ`, `D'`, where `D` and `D'` are the diagonal matrices with the missing parts of the row sums and
column sums of `X`: a permutation matrix has in the block of `X` at most one entry `1` in each row
and in each column.

## Main results

* `substochasticMatrices m n`, `partialPermutationMatrices m n`.
* `substochasticMatrices_eq_convexHull`: the first set is the convex hull of the second.

## References

* G. Birkhoff, *Three observations on linear algebra*, 1946.
* J. Matoušek, *Lectures on Discrete Geometry* (2002), Section 12.1, remarks.
-/

@[expose] public section

open Finset Matrix

namespace TopComb.Polytopes

variable {m n : Type*} [Fintype m] [Fintype n]

variable (m n) in
/-- The nonnegative matrices whose row sums and column sums are at most `1`. -/
def substochasticMatrices : Set (Matrix m n ℝ) :=
  {X | (∀ i j, 0 ≤ X i j) ∧ (∀ i, ∑ j, X i j ≤ 1) ∧ ∀ j, ∑ i, X i j ≤ 1}

variable (m n) in
/-- The matrices with entries `0` and `1` that have at most one entry `1` in each row and in each
column. -/
def partialPermutationMatrices : Set (Matrix m n ℝ) :=
  {X | (∀ i j, X i j = 0 ∨ X i j = 1) ∧ (∀ i, ∑ j, X i j ≤ 1) ∧ ∀ j, ∑ i, X i j ≤ 1}

theorem convex_substochasticMatrices : Convex ℝ (substochasticMatrices m n) := by
  intro X hX Y hY a b ha hb hab
  refine ⟨fun i j => add_nonneg (mul_nonneg ha (hX.1 i j)) (mul_nonneg hb (hY.1 i j)),
    fun i => ?_, fun j => ?_⟩
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
    nlinarith [hX.2.1 i, hY.2.1 i]
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
    nlinarith [hX.2.2 j, hY.2.2 j]

/-- In a matrix of `partialPermutationMatrices` two entries `1` in a row are in the same column. -/
theorem eq_of_mem_partialPermutationMatrices_row {X : Matrix m n ℝ}
    (hX : X ∈ partialPermutationMatrices m n) {i : m} {j j' : n} (h : X i j = 1)
    (h' : X i j' = 1) : j = j' := by
  classical
  by_contra hne
  have h0 (k : n) : 0 ≤ X i k := (hX.1 i k).elim (fun h => h.ge) fun h => h ▸ zero_le_one
  have := (sum_le_sum_of_subset_of_nonneg (subset_univ {j, j'}) fun k _ _ => h0 k).trans (hX.2.1 i)
  rw [sum_pair hne, h, h'] at this
  norm_num at this

/-- In a matrix of `partialPermutationMatrices` two entries `1` in a column are in the same row. -/
theorem eq_of_mem_partialPermutationMatrices_col {X : Matrix m n ℝ}
    (hX : X ∈ partialPermutationMatrices m n) {i i' : m} {j : n} (h : X i j = 1)
    (h' : X i' j = 1) : i = i' :=
  eq_of_mem_partialPermutationMatrices_row (X := Xᵀ)
    ⟨fun i j => hX.1 j i, hX.2.2, hX.2.1⟩ h h'

/-- **Birkhoff's theorem for row sums and column sums at most `1`**: the nonnegative matrices with
row sums and column sums at most `1` form the convex hull of the matrices with entries `0` and `1`
that have at most one entry `1` in each row and in each column. -/
theorem substochasticMatrices_eq_convexHull :
    substochasticMatrices m n = convexHull ℝ (partialPermutationMatrices m n) := by
  classical
  refine Set.Subset.antisymm (fun X hX => ?_) (convexHull_min (fun X hX => ⟨fun i j => ?_, hX.2⟩)
    convex_substochasticMatrices)
  swap
  · exact (hX.1 i j).elim (fun h => h.ge) fun h => h ▸ zero_le_one
  let D : Matrix (m ⊕ n) (m ⊕ n) ℝ := fromBlocks (diagonal fun i => 1 - ∑ j, X i j) X Xᵀ
    (diagonal fun j => 1 - ∑ i, X i j)
  have hD : D ∈ doublyStochastic ℝ (m ⊕ n) := by
    refine mem_doublyStochastic_iff_sum.2 ⟨?_, ?_, ?_⟩
    · rintro (i | j) (i' | j')
      · by_cases h : i = i'
        · subst h
          simpa [D] using hX.2.1 i
        · simp [D, h]
      · exact hX.1 i j'
      · exact hX.1 i' j
      · by_cases h : j = j'
        · subst h
          simpa [D] using hX.2.2 j
        · simp [D, h]
    · rintro (i | j) <;> simp [D, diagonal_apply]
    · rintro (i | j) <;> simp [D, diagonal_apply]
  let φ : Matrix (m ⊕ n) (m ⊕ n) ℝ →ₗ[ℝ] Matrix m n ℝ :=
    { toFun := toBlocks₁₂
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hφ : φ D = X := toBlocks_fromBlocks₁₂ _ _ _ _
  rw [← SetLike.mem_coe, doublyStochastic_eq_convexHull_permMatrix] at hD
  refine hφ ▸ convexHull_mono ?_ ((φ.image_convexHull _).le (Set.mem_image_of_mem φ hD))
  rintro _ ⟨_, ⟨σ, rfl⟩, rfl⟩
  have hσ := mem_doublyStochastic_iff_sum.1 (permMatrix_mem_doublyStochastic (R := ℝ) (σ := σ))
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · change σ.permMatrix ℝ (.inl i) (.inr j) = 0 ∨ σ.permMatrix ℝ (.inl i) (.inr j) = 1
    rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
    split_ifs <;> simp
  · rw [← hσ.2.1 (.inl i), Fintype.sum_sum_type]
    exact le_add_of_nonneg_left (sum_nonneg fun _ _ => hσ.1 _ _)
  · rw [← hσ.2.2 (.inr j), Fintype.sum_sum_type]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => hσ.1 _ _)

end TopComb.Polytopes
