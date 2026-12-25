module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Combinatorics.Configuration
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import TauCeti.Data.Matrix.Scaling.Support
import PaperLib.Combinatorics.Configuration.DesignMatrixRank

/-!
# Rank bounds for design matrices

Let `A` be a matrix over a field of characteristic zero with `n` columns. If the supports of any two
columns have a small intersection, the rank of `A` is close to `n`, whatever the values of the
nonzero entries are. This file proves a bound with weights on the rows and derives from it the rank
bounds for `(q, k, t)`-design matrices of Dvir, Saraf and Wigderson.

## Main results

* `card_sq_le_rank_mul`: let `Q` be a nonnegative matrix with the support of `A` and with column
  sums `1`, and let the rows have weights `τ i` such that the sum of `1 / τ i` over the common rows
  of two columns is at most `1`. If the rows have at most `q` nonzero entries, then `n ^ 2 ≤ rank A
  * (n + (1 - 1 / q) * ∑ i, τ i * (∑ j, Q i j) ^ 2)`.
* `IsDesign.div_le_rank`, `IsDesign.sub_le_rank`: rank bounds for `(q, k, t)`-design matrices.
* `IsDesign.div_le_rank_of_columns`, `IsDesign.sub_le_rank_of_columns`: bounds without `q`.
* `IsDesign.le_rank_of_card_le`: the bound `k ^ 2 / (t + 1) ^ 2` for square matrices.
* `IsDesign.isMonotonicallyRigid`, `isMonotonicallyRigid_projectivePlane`: design matrices, among
  them the incidence matrices of projective planes, are monotonically rigid.

The choice of `Q` for the bounds without `q` is `Q i j = (1 / r i) / ∑ i', 1 / r i'` with the number
`r i` of nonzero entries of row `i`, where the sum is over the support of column `j`.

## References

* Z. Dvir, S. Saraf, A. Wigderson, *Improved rank bounds for design matrices and a new proof of
  Kelly's theorem*, Forum of Mathematics, Sigma 2 (2014), e4, arXiv:1211.0330.
-/

@[expose] public section

open Finset Matrix

namespace TopComb.Configuration

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

section Complex

theorem sum_normSq_eq_sum_eigenvalues_sq [DecidableEq κ] {M : Matrix κ κ ℂ} (hM : M.IsHermitian) :
    ∑ i, ∑ j, Complex.normSq (M i j) = ∑ i, hM.eigenvalues i ^ 2 := by
  have h1 : (M * M).trace = ((∑ i, ∑ j, Complex.normSq (M i j) : ℝ) : ℂ) := by
    rw [Matrix.trace, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hM.apply j i, Complex.star_def, Complex.mul_conj]
  let U : Matrix κ κ ℂ := (hM.eigenvectorUnitary : Matrix κ κ ℂ)
  let D : Matrix κ κ ℂ := Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues)
  have hMU : M = U * D * Uᴴ := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hM.spectral_theorem
  have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hM.eigenvectorUnitary.2
  have h2 : M * M = U * (D * D) * Uᴴ := by
    calc M * M = U * D * Uᴴ * (U * D * Uᴴ) := by rw [← hMU]
      _ = U * D * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (D * D) * Uᴴ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have h3 : (M * M).trace = ((∑ i, hM.eigenvalues i ^ 2 : ℝ) : ℂ) := by
    rw [h2, Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
    simp only [Matrix.trace, Matrix.diag_apply, D, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply_eq, Function.comp_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sq]
    exact (Complex.ofReal_mul _ _).symm
  exact_mod_cast h1.symm.trans h3

/-- The square of the trace of a Hermitian matrix is at most its rank times the sum of the squares
of the absolute values of its entries. -/
theorem trace_sq_le_rank_mul [DecidableEq κ] {M : Matrix κ κ ℂ} (hM : M.IsHermitian) :
    M.trace.re ^ 2 ≤ M.rank * ∑ i, ∑ j, Complex.normSq (M i j) := by
  classical
  rw [sum_normSq_eq_sum_eigenvalues_sq hM, hM.trace_eq_sum_eigenvalues,
    hM.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have h1 : (∑ i, ((hM.eigenvalues i : ℝ) : ℂ)).re =
      ∑ i with hM.eigenvalues i ≠ 0, hM.eigenvalues i := by
    rw [Complex.re_sum, Finset.sum_filter_ne_zero]
    exact Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
  refine (le_of_eq (congrArg (· ^ 2) h1)).trans (sq_sum_le_card_mul_sum_sq.trans ?_)
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun i _ _ => sq_nonneg _

theorem card_sq_le_rank_mul_complex (A : Matrix ι κ ℂ) (Q : Matrix ι κ ℝ) (τ : ι → ℝ) {q : ℕ}
    (hq : ∀ i, Nat.card {j // A i j ≠ 0} ≤ q) (hQ0 : ∀ i j, 0 ≤ Q i j)
    (hQ : ∀ i j, Q i j = 0 ↔ A i j = 0) (hQ1 : ∀ j, ∑ i, Q i j = 1) (hτ0 : ∀ i, 0 ≤ τ i)
    (hτp : ∀ i j₁ j₂, j₁ ≠ j₂ → A i j₁ ≠ 0 → A i j₂ ≠ 0 → 0 < τ i)
    (hτ : ∀ j₁ j₂, j₁ ≠ j₂ → ∑ i with A i j₁ ≠ 0 ∧ A i j₂ ≠ 0, (τ i)⁻¹ ≤ 1) :
    (Fintype.card κ : ℝ) ^ 2 ≤ A.rank *
      (Fintype.card κ + (1 - 1 / (q : ℝ)) * ∑ i, τ i * (∑ j, Q i j) ^ 2) := by
  classical
  -- scale the squares of the absolute values of the entries to the row and column sums of `Q`
  let N₀ : Matrix ι κ ℝ := Matrix.of fun i j => Complex.normSq (A i j)
  have hQN : ∀ i j, Q i j = 0 ↔ N₀ i j = 0 := fun i j => by rw [hQ i j]; simp [N₀]
  obtain ⟨u, v, hu, hv, hrow, hcol⟩ :=
    (Matrix.exists_sinkhorn_scaling_iff (K := N₀) (fun i j => Complex.normSq_nonneg (A i j))).2
      ⟨Q, hQ0, hQN, (Matrix.hasMarginals_def Q (fun i => ∑ j, Q i j) (fun _ => 1)).2
        ⟨fun _ => rfl, hQ1⟩⟩
  let B : Matrix ι κ ℂ := Matrix.diagonal (fun i => (Real.sqrt (u i) : ℂ)) * A *
    Matrix.diagonal fun j => (Real.sqrt (v j) : ℂ)
  have hB : ∀ i j, B i j = Real.sqrt (u i) * A i j * Real.sqrt (v j) := fun i j => by
    simp [B, Matrix.mul_apply, Matrix.diagonal_apply]
  let N : ι → κ → ℝ := fun i j => Complex.normSq (B i j)
  have hN0 : ∀ i j, 0 ≤ N i j := fun i j => Complex.normSq_nonneg _
  have hN : ∀ i j, N i j = u i * N₀ i j * v j := fun i j => by
    simp only [N, hB, Complex.normSq_mul, Complex.normSq_ofReal, Real.mul_self_sqrt (hu i).le,
      Real.mul_self_sqrt (hv j).le, N₀, Matrix.of_apply]
  have hNrow : ∀ i, ∑ j, N i j = ∑ j, Q i j := fun i => by
    simpa only [hN] using hrow i
  have hNcol : ∀ j, ∑ i, N i j = 1 := fun j => by
    simpa only [hN] using hcol j
  have hNA : ∀ i j, A i j = 0 → N i j = 0 := fun i j h => by simp [N, hB, h]
  let M : Matrix κ κ ℂ := Bᴴ * B
  have hMrank : (M.rank : ℝ) ≤ A.rank := by
    refine Nat.cast_le.2 ((Matrix.rank_mul_le_right _ _).trans ?_)
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hM : ∀ j₁ j₂, M j₁ j₂ = ∑ i, starRingEnd ℂ (B i j₁) * B i j₂ := fun j₁ j₂ => by
    simp only [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def]
  have hdiag : ∀ j, M j j = 1 := fun j => by
    rw [hM, ← Complex.ofReal_one, ← hNcol j, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm, Complex.mul_conj]
  have hoff : ∀ j₁ j₂, j₁ ≠ j₂ → Complex.normSq (M j₁ j₂) ≤ ∑ i, τ i * (N i j₁ * N i j₂) := by
    intro j₁ j₂ hj
    let S : Finset ι := univ.filter fun i => A i j₁ ≠ 0 ∧ A i j₂ ≠ 0
    have h1 : M j₁ j₂ = ∑ i ∈ S, starRingEnd ℂ (B i j₁) * B i j₂ := by
      rw [hM]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hi
      rcases hi with h0 | h0 <;> simp [hB, h0]
    have h2 : ∀ i ∈ S, ‖starRingEnd ℂ (B i j₁) * B i j₂‖ ^ 2 =
        (τ i)⁻¹ * (τ i * (N i j₁ * N i j₂)) := fun i hi => by
      have hi' := (Finset.mem_filter.1 hi).2
      rw [inv_mul_cancel_left₀ (hτp i j₁ j₂ hj hi'.1 hi'.2).ne', norm_mul, mul_pow,
        Complex.norm_conj, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    have h3 : ∀ i, 0 ≤ τ i * (N i j₁ * N i j₂) := fun i =>
      mul_nonneg (hτ0 i) (mul_nonneg (hN0 _ _) (hN0 _ _))
    calc Complex.normSq (M j₁ j₂) = ‖M j₁ j₂‖ ^ 2 := Complex.normSq_eq_norm_sq _
      _ ≤ (∑ i ∈ S, ‖starRingEnd ℂ (B i j₁) * B i j₂‖) ^ 2 := by
        rw [h1]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (∑ i ∈ S, (τ i)⁻¹) * ∑ i ∈ S, τ i * (N i j₁ * N i j₂) :=
        Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun i _ => inv_nonneg.2 (hτ0 i))
          (fun i _ => h3 i) fun i hi => (h2 i hi).le
      _ ≤ 1 * ∑ i, τ i * (N i j₁ * N i j₂) :=
        mul_le_mul (hτ j₁ j₂ hj)
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => h3 i)
          (Finset.sum_nonneg fun i _ => h3 i) zero_le_one
      _ = _ := one_mul _
  have hrowq : ∀ i, (∑ j, Q i j) ^ 2 - ∑ j, N i j ^ 2 ≤
      (1 - 1 / (q : ℝ)) * (∑ j, Q i j) ^ 2 := by
    intro i
    let R : Finset κ := univ.filter fun j => A i j ≠ 0
    have hR : (R.card : ℝ) ≤ q := by
      have h := hq i
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
      exact_mod_cast h
    have h1 : ∑ j, Q i j = ∑ j ∈ R, N i j := by
      rw [← hNrow]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
      exact hNA i j hj
    have h2 : ∑ j ∈ R, N i j ^ 2 ≤ ∑ j, N i j ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun j => sq_nonneg _
    have h3 : (∑ j, Q i j) ^ 2 ≤ q * ∑ j, N i j ^ 2 := by
      rw [h1]
      exact sq_sum_le_card_mul_sum_sq.trans
        (mul_le_mul hR h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
    have h4 : 1 / (q : ℝ) * (∑ j, Q i j) ^ 2 ≤ ∑ j, N i j ^ 2 := by
      rw [one_div]
      exact inv_mul_le_of_le_mul₀ (Nat.cast_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) h3
    linarith
  have hfrob : ∑ j₁, ∑ j₂, Complex.normSq (M j₁ j₂) ≤
      Fintype.card κ + (1 - 1 / (q : ℝ)) * ∑ i, τ i * (∑ j, Q i j) ^ 2 := by
    calc ∑ j₁, ∑ j₂, Complex.normSq (M j₁ j₂)
        ≤ ∑ j₁, ∑ j₂, ((if j₁ = j₂ then 1 - ∑ i, τ i * (N i j₁ * N i j₂) else 0) +
            ∑ i, τ i * (N i j₁ * N i j₂)) := by
          refine Finset.sum_le_sum fun j₁ _ => Finset.sum_le_sum fun j₂ _ => ?_
          by_cases h : j₁ = j₂
          · subst h
            rw [ite_eq_left rfl, hdiag, Complex.normSq_one]
            linarith
          · rw [ite_eq_right h, zero_add]
            exact hoff j₁ j₂ h
      _ = Fintype.card κ + ∑ i, τ i * ((∑ j, Q i j) ^ 2 - ∑ j, N i j ^ 2) := by
          have h1 : ∑ j₁, ∑ j₂, ∑ i, τ i * (N i j₁ * N i j₂) = ∑ i, τ i * (∑ j, Q i j) ^ 2 := by
            calc _ = ∑ j₁, ∑ i, ∑ j₂, τ i * (N i j₁ * N i j₂) :=
                  Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
              _ = ∑ i, ∑ j₁, ∑ j₂, τ i * (N i j₁ * N i j₂) := Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun i _ => by
                  rw [← hNrow, sq, Finset.sum_mul_sum, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
          have h2 : ∑ j, ∑ i, τ i * (N i j * N i j) = ∑ i, τ i * ∑ j, N i j ^ 2 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by rw [sq]
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
            Finset.sum_sub_distrib, h1, h2, mul_sub, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, mul_one]
          ring
      _ ≤ _ := by
          rw [Finset.mul_sum]
          refine add_le_add_right (Finset.sum_le_sum fun i _ => ?_) _
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (hrowq i) (hτ0 i)
  have htr : M.trace.re = Fintype.card κ := by simp [Matrix.trace, hdiag]
  have h := trace_sq_le_rank_mul (Matrix.isHermitian_conjTranspose_mul_self B)
  rw [show (Bᴴ * B).trace.re = Fintype.card κ from htr] at h
  exact h.trans (mul_le_mul hMrank hfrob
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
    (Nat.cast_nonneg _))

end Complex

variable {K : Type*} [Field K]

omit [Fintype ι] in
theorem exists_eq_mul_of_rank (A : Matrix ι κ K) :
    ∃ (B : Matrix ι (Fin A.rank) K) (C : Matrix (Fin A.rank) κ K), A = B * C := by
  classical
  let b := Module.finBasis K (LinearMap.range A.mulVecLin)
  refine ⟨Matrix.of fun i k => (b k : ι → K) i, Matrix.of fun k j =>
    b.repr ⟨A.mulVec (Pi.single j 1), LinearMap.mem_range_self A.mulVecLin _⟩ k, ?_⟩
  ext i j
  have h := congrArg (fun x : LinearMap.range A.mulVecLin => (x : ι → K) i)
    (b.sum_repr ⟨A.mulVec (Pi.single j 1), LinearMap.mem_range_self A.mulVecLin _⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec_single_one, Matrix.col_apply] at h
  rw [Matrix.mul_apply, ← h]
  simp only [Matrix.of_apply, Matrix.mulVec_single_one, mul_comm]
  rfl

/-- A finite matrix over a field of characteristic zero can be replaced by a complex matrix with
the same support and with at most the same rank. -/
theorem exists_complex_matrix [CharZero K] (A : Matrix ι κ K) :
    ∃ A' : Matrix ι κ ℂ, (∀ i j, A' i j = 0 ↔ A i j = 0) ∧ A'.rank ≤ A.rank := by
  classical
  obtain ⟨B, C, hBC⟩ := exists_eq_mul_of_rank A
  obtain ⟨L, hL, ⟨φ⟩⟩ := PaperLib.Configuration.exists_subfield_ringHom_complex
    ((univ.image fun p : ι × Fin A.rank => B p.1 p.2) ∪
      univ.image fun p : Fin A.rank × κ => C p.1 p.2)
  have hB : ∀ i k, B i k ∈ L := fun i k => hL (Finset.mem_coe.2 (Finset.mem_union_left _
    (Finset.mem_image.2 ⟨(i, k), Finset.mem_univ _, rfl⟩)))
  have hC : ∀ k j, C k j ∈ L := fun k j => hL (Finset.mem_coe.2 (Finset.mem_union_right _
    (Finset.mem_image.2 ⟨(k, j), Finset.mem_univ _, rfl⟩)))
  let B' : Matrix ι (Fin A.rank) L := Matrix.of fun i k => ⟨B i k, hB i k⟩
  let C' : Matrix (Fin A.rank) κ L := Matrix.of fun k j => ⟨C k j, hC k j⟩
  have hA : ∀ i j, (((B' * C') i j : L) : K) = A i j := fun i j => by
    conv_rhs => rw [hBC]
    simp [Matrix.mul_apply, B', C']
  refine ⟨(B' * C').map φ, fun i j => ?_, ?_⟩
  · rw [Matrix.map_apply, map_eq_zero, ← hA i j, ZeroMemClass.coe_eq_zero]
  · rw [Matrix.map_mul]
    refine (Matrix.rank_mul_le_right _ _).trans ((Matrix.rank_le_card_height _).trans ?_)
    rw [Fintype.card_fin]

open scoped Classical in
/-- **Rank bound for matrices whose columns have few common rows, with weights.** Let `A` have at
most `q` nonzero entries in each row, let `Q` be a nonnegative matrix with the support of `A` and
column sums `1`, and let `τ i ≥ 0` be weights of the rows, positive on common rows, with `∑ 1 / τ i
≤ 1` over the common rows of any two columns. Then `n ^ 2 ≤ rank A * (n + (1 - 1 / q) * ∑ i, τ i *
(∑ j, Q i j) ^ 2)` for the number `n` of columns. For constant `τ` this is the bound in the proof of
Theorem 1.3 of arXiv:1211.0330. -/
theorem card_sq_le_rank_mul [CharZero K] (A : Matrix ι κ K) (Q : Matrix ι κ ℝ) (τ : ι → ℝ) {q : ℕ}
    (hq : ∀ i, Nat.card {j // A i j ≠ 0} ≤ q) (hQ0 : ∀ i j, 0 ≤ Q i j)
    (hQ : ∀ i j, Q i j = 0 ↔ A i j = 0) (hQ1 : ∀ j, ∑ i, Q i j = 1) (hτ0 : ∀ i, 0 ≤ τ i)
    (hτp : ∀ i j₁ j₂, j₁ ≠ j₂ → A i j₁ ≠ 0 → A i j₂ ≠ 0 → 0 < τ i)
    (hτ : ∀ j₁ j₂, j₁ ≠ j₂ → ∑ i with A i j₁ ≠ 0 ∧ A i j₂ ≠ 0, (τ i)⁻¹ ≤ 1) :
    (Fintype.card κ : ℝ) ^ 2 ≤ A.rank *
      (Fintype.card κ + (1 - 1 / (q : ℝ)) * ∑ i, τ i * (∑ j, Q i j) ^ 2) := by
  classical
  obtain ⟨A', hA', hr⟩ := exists_complex_matrix A
  have h := card_sq_le_rank_mul_complex A' Q τ (q := q)
    (fun i => by simpa only [ne_eq, hA'] using hq i) hQ0
    (fun i j => (hQ i j).trans (hA' i j).symm) hQ1 hτ0
    (fun i j₁ j₂ hj h1 h2 => hτp i j₁ j₂ hj (fun h => h1 ((hA' _ _).2 h))
      fun h => h2 ((hA' _ _).2 h))
    (fun j₁ j₂ hj => by simpa only [ne_eq, hA'] using hτ j₁ j₂ hj)
  refine h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hr) ?_)
  have h1 : (0 : ℝ) ≤ 1 - 1 / (q : ℝ) := by
    rcases Nat.eq_zero_or_pos q with rfl | h0
    · simp
    · rw [sub_nonneg, div_le_one (Nat.cast_pos.2 h0)]
      exact_mod_cast h0
  exact add_nonneg (Nat.cast_nonneg _) (mul_nonneg h1
    (Finset.sum_nonneg fun i _ => mul_nonneg (hτ0 i) (sq_nonneg _)))

/-- A `(q, k, t)`-design matrix (Definition 1.1 of arXiv:1211.0330): each row has at most `q`
nonzero entries, each column has at least `k` nonzero entries, and the supports of two columns have
at most `t` common elements. -/
structure IsDesign (A : Matrix ι κ K) (q k t : ℕ) : Prop where
  row_le : ∀ i, Nat.card {j // A i j ≠ 0} ≤ q
  le_col : ∀ j, k ≤ Nat.card {i // A i j ≠ 0}
  inter_le : ∀ j₁ j₂, j₁ ≠ j₂ → Nat.card {i // A i j₁ ≠ 0 ∧ A i j₂ ≠ 0} ≤ t

/-- The bound `card_sq_le_rank_mul` for equal weights of the rows. -/
theorem IsDesign.card_sq_le [CharZero K] {A : Matrix ι κ K} {q k t : ℕ} (h : IsDesign A q k t)
    {Q : Matrix ι κ ℝ} (hQ0 : ∀ i j, 0 ≤ Q i j) (hQ : ∀ i j, Q i j = 0 ↔ A i j = 0)
    (hQ1 : ∀ j, ∑ i, Q i j = 1) :
    (Fintype.card κ : ℝ) ^ 2 ≤ A.rank *
      (Fintype.card κ + (1 - 1 / (q : ℝ)) * (t * ∑ i, (∑ j, Q i j) ^ 2)) := by
  classical
  have h1 : ∀ j₁ j₂, j₁ ≠ j₂ → (univ.filter fun i => A i j₁ ≠ 0 ∧ A i j₂ ≠ 0).card ≤ t := by
    intro j₁ j₂ hj
    have := h.inter_le j₁ j₂ hj
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
  rw [Finset.mul_sum]
  refine card_sq_le_rank_mul A Q (fun _ => (t : ℝ)) h.row_le hQ0 hQ hQ1
    (fun _ => Nat.cast_nonneg _) (fun i j₁ j₂ hj hi₁ hi₂ => ?_) fun j₁ j₂ hj => ?_
  · exact Nat.cast_pos.2 (lt_of_lt_of_le (Finset.card_pos.2 ⟨i, by simp [hi₁, hi₂]⟩) (h1 j₁ j₂ hj))
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_le_one_of_le₀ (Nat.cast_le.2 (by convert h1 j₁ j₂ hj)) (Nat.cast_nonneg _)

omit [Fintype ι] [Fintype κ] in
theorem IsDesign.one_sub_nonneg {A : Matrix ι κ K} {q k t : ℕ} (_ : IsDesign A q k t) :
    (0 : ℝ) ≤ 1 - 1 / (q : ℝ) := by
  rcases Nat.eq_zero_or_pos q with rfl | h0
  · simp
  · rw [sub_nonneg, div_le_one (Nat.cast_pos.2 h0)]
    exact_mod_cast h0

theorem div_le_of_sq_le {n r x : ℝ} (hn : 0 ≤ n) (hr : 0 ≤ r) (hx : 0 ≤ x)
    (h : n ^ 2 ≤ r * (n + x)) : n / (1 + x / n) ≤ r ∧ n - x ≤ r := by
  rcases hn.eq_or_lt with rfl | hn
  · rw [zero_div, zero_sub]
    exact ⟨hr, by linarith⟩
  · have h1 : n / (1 + x / n) = n ^ 2 / (n + x) := by field_simp
    have h2 : n / (1 + x / n) ≤ r := by
      rw [h1, div_le_iff₀ (by positivity)]
      exact h
    refine ⟨h2, le_trans ?_ h2⟩
    rw [h1, le_div_iff₀ (by positivity)]
    nlinarith

/-- The bound `card_sq_le_rank_mul` with the weights `1 / c j` for the number `c j` of nonzero
entries of column `j`. -/
theorem IsDesign.div_le_rank_and [CharZero K] {A : Matrix ι κ K} {q k t : ℕ} (h : IsDesign A q k t)
    (hk : 0 < k) :
    (Fintype.card κ : ℝ) /
        (1 + q * (q - 1) * Fintype.card ι * t / (Fintype.card κ * (k : ℝ) ^ 2)) ≤ A.rank ∧
      Fintype.card κ - Fintype.card ι * t * q * (q - 1) / (k : ℝ) ^ 2 ≤ A.rank ∧
      (Fintype.card κ : ℝ) / (1 + (q - 1) * t / k) ≤ A.rank := by
  classical
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  let c : κ → ℕ := fun j => (univ.filter fun i => A i j ≠ 0).card
  have hc : ∀ j, (k : ℝ) ≤ c j := fun j => by
    have := h.le_col j
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
    exact_mod_cast this
  let Q : Matrix ι κ ℝ := Matrix.of fun i j => if A i j ≠ 0 then ((c j : ℝ))⁻¹ else 0
  have hQrow : ∀ i, ∑ j, Q i j ≤ q / k := by
    intro i
    have h1 := h.row_le i
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
    calc ∑ j, Q i j ≤ ∑ j, if A i j ≠ 0 then ((k : ℝ))⁻¹ else 0 := by
          refine Finset.sum_le_sum fun j _ => ?_
          simp only [Q, Matrix.of_apply]
          split_ifs
          · exact inv_anti₀ hk' (hc j)
          · exact le_rfl
      _ = (univ.filter fun j => A i j ≠ 0).card * (k : ℝ)⁻¹ := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ q / k := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 h1) (inv_nonneg.2 hk'.le)
  have hQ0 : ∀ i j, 0 ≤ Q i j := fun i j => by
    simp only [Q, Matrix.of_apply]
    split_ifs
    · exact inv_nonneg.2 (Nat.cast_nonneg _)
    · exact le_rfl
  have hQ1 : ∀ j, ∑ i, Q i j = 1 := fun j => by
    simp only [Q, Matrix.of_apply]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (hk'.trans_le (hc j)).ne'
  have hmain := h.card_sq_le hQ0
    (fun i j => by
      have : (c j : ℝ) ≠ 0 := (hk'.trans_le (hc j)).ne'
      by_cases hij : A i j = 0 <;> simp [Q, hij, this])
    hQ1
  have hsum : ∑ i, ∑ j, Q i j = Fintype.card κ := by
    refine Finset.sum_comm.trans ((Finset.sum_congr rfl fun j _ => hQ1 j).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hy : (1 - 1 / (q : ℝ)) * (t * ∑ i, (∑ j, Q i j) ^ 2) ≤
      Fintype.card κ * ((q - 1) * t / k) := by
    calc (1 - 1 / (q : ℝ)) * (t * ∑ i, (∑ j, Q i j) ^ 2)
        ≤ (1 - 1 / (q : ℝ)) * (t * (q / k * Fintype.card κ)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
            h.one_sub_nonneg
          rw [← hsum, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hQrow i) (Finset.sum_nonneg fun j _ => hQ0 i j)
      _ = Fintype.card κ * (((1 - 1 / (q : ℝ)) * q) * t / k) := by ring
      _ ≤ _ := by
          rcases eq_or_ne (q : ℝ) 0 with h0 | h0
          · have hκ : IsEmpty κ := by
              by_contra hne
              obtain ⟨j⟩ := not_isEmpty_iff.1 hne
              have h1 := hQ1 j
              have h2 : ∀ i, Q i j = 0 := fun i => le_antisymm
                ((Finset.single_le_sum (fun j' _ => hQ0 i j') (Finset.mem_univ j)).trans
                  ((hQrow i).trans (by rw [h0, zero_div]))) (hQ0 i j)
              simp [h2] at h1
            rw [Fintype.card_eq_zero]
            simp
          · rw [sub_mul, one_mul, one_div, inv_mul_cancel₀ h0]
  have hx : (1 - 1 / (q : ℝ)) * (t * ∑ i, (∑ j, Q i j) ^ 2) ≤
      Fintype.card ι * t * q * (q - 1) / (k : ℝ) ^ 2 := by
    calc (1 - 1 / (q : ℝ)) * (t * ∑ i, (∑ j, Q i j) ^ 2)
        ≤ (1 - 1 / (q : ℝ)) * (t * ∑ _i : ι, ((q : ℝ) / k) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)) h.one_sub_nonneg
          exact pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => hQ0 i j) (hQrow i) 2
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rcases eq_or_ne (q : ℝ) 0 with h0 | h0
          · simp [h0]
          · field_simp
  have hx0 : 0 ≤ Fintype.card ι * t * q * (q - 1) / (k : ℝ) ^ 2 :=
    le_trans (mul_nonneg h.one_sub_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))) hx
  have := div_le_of_sq_le (Nat.cast_nonneg _) (Nat.cast_nonneg A.rank) hx0
    (hmain.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)))
  refine ⟨le_of_eq_of_le ?_ this.1, this.2, ?_⟩
  · congr 2
    rw [div_div, mul_comm ((k : ℝ) ^ 2)]
    ring
  · rcases isEmpty_or_nonempty κ with hκ | hκ
    · rw [Fintype.card_eq_zero, Nat.cast_zero, zero_div]
      exact Nat.cast_nonneg _
    have hn : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
    have hy0 := le_trans (mul_nonneg h.one_sub_nonneg (mul_nonneg (Nat.cast_nonneg t)
      (Finset.sum_nonneg fun i _ => sq_nonneg (∑ j, Q i j)))) hy
    refine le_of_eq_of_le ?_ (div_le_of_sq_le hn.le (Nat.cast_nonneg A.rank) hy0
      (hmain.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)))).1
    rw [mul_div_cancel_left₀ _ hn.ne']

/-- **Rank bound for design matrices** (Theorem 1.3 of arXiv:1211.0330): a `(q, k, t)`-design matrix
with `m` rows and `n` columns over a field of characteristic zero has rank at least
`n / (1 + q (q - 1) m t / (n k ^ 2))`. -/
theorem IsDesign.div_le_rank [CharZero K] {A : Matrix ι κ K} {q k t : ℕ} (h : IsDesign A q k t)
    (hk : 0 < k) :
    (Fintype.card κ : ℝ) /
      (1 + q * (q - 1) * Fintype.card ι * t / (Fintype.card κ * (k : ℝ) ^ 2)) ≤ A.rank :=
  (h.div_le_rank_and hk).1

/-- **Rank bound for design matrices** (Theorem 1.3 of arXiv:1211.0330, second bound): a
`(q, k, t)`-design matrix with `m` rows and `n` columns over a field of characteristic zero has rank
at least `n - m t q (q - 1) / k ^ 2`. -/
theorem IsDesign.sub_le_rank [CharZero K] {A : Matrix ι κ K} {q k t : ℕ} (h : IsDesign A q k t)
    (hk : 0 < k) :
    Fintype.card κ - Fintype.card ι * t * q * (q - 1) / (k : ℝ) ^ 2 ≤ A.rank :=
  (h.div_le_rank_and hk).2.1

/-- A rank bound for design matrices that does not depend on the number of rows: a `(q, k,
t)`-design matrix with `n` columns has rank at least `n / (1 + (q - 1) t / k)`. Corollary 1.4 of
arXiv:1211.0330 is the bound with `q (q - 1) t / k` in place of `(q - 1) t / k`. -/
theorem IsDesign.div_le_rank' [CharZero K] {A : Matrix ι κ K} {q k t : ℕ} (h : IsDesign A q k t)
    (hk : 0 < k) : (Fintype.card κ : ℝ) / (1 + (q - 1) * t / k) ≤ A.rank :=
  (h.div_le_rank_and hk).2.2

/-- The bound `card_sq_le_rank_mul` with weights proportional to `1 / r i` for the number `r i` of
nonzero entries of row `i`. The row sums of `Q` are then at most
`β = (k + (n - 1) t) / k ^ 2`. -/
theorem IsDesign.card_sq_le_of_columns [CharZero K] {A : Matrix ι κ K} {q k t : ℕ}
    (h : IsDesign A q k t) (hk : 0 < k) :
    (Fintype.card κ : ℝ) ^ 2 ≤ A.rank * (Fintype.card κ +
        t * ((k + (Fintype.card κ - 1) * t) / (k : ℝ) ^ 2) * Fintype.card κ) ∧
      (Fintype.card κ : ℝ) ^ 2 ≤ A.rank * (Fintype.card κ +
        Fintype.card ι * t * ((k + (Fintype.card κ - 1) * t) / (k : ℝ) ^ 2) ^ 2) := by
  classical
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · rw [Fintype.card_eq_zero]
    refine ⟨by simp, ?_⟩
    rw [Nat.cast_zero, zero_pow two_ne_zero, zero_add]
    positivity
  have hn : (1 : ℝ) ≤ Fintype.card κ := Nat.one_le_cast.2 Fintype.card_pos
  set β : ℝ := (k + (Fintype.card κ - 1) * t) / (k : ℝ) ^ 2 with hβ
  have hβ0 : 0 ≤ β := div_nonneg
    (add_nonneg hk'.le (mul_nonneg (by linarith) (Nat.cast_nonneg _))) (sq_nonneg _)
  let r : ι → ℕ := fun i => (univ.filter fun j => A i j ≠ 0).card
  have hr : ∀ i j, A i j ≠ 0 → (0 : ℝ) < r i := fun i j hij =>
    Nat.cast_pos.2 (Finset.card_pos.2 ⟨j, by simp [hij]⟩)
  let C : κ → Finset ι := fun j => univ.filter fun i => A i j ≠ 0
  let D : κ → ℝ := fun j => ∑ i ∈ C j, ((r i : ℝ))⁻¹
  have hc : ∀ j, (k : ℝ) ≤ (C j).card := fun j => by
    have := h.le_col j
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
    exact_mod_cast this
  have hD : ∀ j, 0 < D j ∧ (D j)⁻¹ ≤ β := by
    intro j
    have hcj : (0 : ℝ) < (C j).card := hk'.trans_le (hc j)
    have h1 : ∑ i ∈ C j, (r i : ℝ) ≤ (C j).card + (Fintype.card κ - 1) * t := by
      have h2 : ∑ i ∈ C j, (r i : ℝ) =
          ∑ j', ((univ.filter fun i => A i j ≠ 0 ∧ A i j' ≠ 0).card : ℝ) := by
        simp only [r, C, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter,
          Finset.sum_comm (s := (univ : Finset κ))]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : A i j ≠ 0 <;> simp [hi]
      rw [h2, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      refine add_le_add (le_of_eq (by simp [C])) ?_
      calc _ ≤ ∑ _j' ∈ univ.erase j, (t : ℝ) := by
            refine Finset.sum_le_sum fun j' hj' => Nat.cast_le.2 ?_
            have := h.inter_le j j' (Finset.ne_of_mem_erase hj').symm
            rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
        _ = _ := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
              nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    have h2 : ((C j).card : ℝ) ^ 2 ≤ D j * ((C j).card + (Fintype.card κ - 1) * t) := by
      have h3 := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (C j) (r := fun _ => (1 : ℝ))
        (f := fun i => ((r i : ℝ))⁻¹) (g := fun i => (r i : ℝ))
        (fun i _ => inv_nonneg.2 (Nat.cast_nonneg _)) (fun i _ => Nat.cast_nonneg _)
        fun i hi => by
          rw [inv_mul_cancel₀ (hr i j (Finset.mem_filter.1 hi).2).ne', one_pow]
      rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h3
      exact h3.trans (mul_le_mul_of_nonneg_left h1
        (Finset.sum_nonneg fun i _ => inv_nonneg.2 (Nat.cast_nonneg _)))
    have h4 : (0 : ℝ) ≤ (Fintype.card κ - 1) * t := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    have hDj : 0 < D j := by
      by_contra hc'
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc') (add_nonneg hcj.le h4)
      have := pow_pos hcj 2
      linarith
    refine ⟨hDj, ?_⟩
    calc (D j)⁻¹ ≤ ((C j).card + (Fintype.card κ - 1) * t) / ((C j).card : ℝ) ^ 2 := by
          rw [inv_eq_one_div, div_le_div_iff₀ hDj (by positivity), one_mul, mul_comm]
          exact h2
      _ = ((C j).card : ℝ)⁻¹ + (Fintype.card κ - 1) * t * (((C j).card : ℝ)⁻¹) ^ 2 := by
          field_simp
      _ ≤ (k : ℝ)⁻¹ + (Fintype.card κ - 1) * t * ((k : ℝ)⁻¹) ^ 2 :=
          add_le_add (inv_anti₀ hk' (hc j)) (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (inv_nonneg.2 hcj.le) (inv_anti₀ hk' (hc j)) 2) h4)
      _ = β := by
          rw [hβ]
          field_simp
  let Q : Matrix ι κ ℝ := Matrix.of fun i j => if A i j ≠ 0 then ((r i : ℝ))⁻¹ * (D j)⁻¹ else 0
  have hQ0 : ∀ i j, 0 ≤ Q i j := fun i j => by
    simp only [Q, Matrix.of_apply]
    split_ifs
    · exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (inv_nonneg.2 (hD j).1.le)
    · exact le_rfl
  have hQ1 : ∀ j, ∑ i, Q i j = 1 := fun j => by
    simp only [Q, Matrix.of_apply]
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    exact mul_inv_cancel₀ (hD j).1.ne'
  have hrow0 : ∀ i, 0 ≤ ∑ j, Q i j := fun i => Finset.sum_nonneg fun j _ => hQ0 i j
  have hrow : ∀ i, ∑ j, Q i j ≤ β := by
    intro i
    calc ∑ j, Q i j ≤ ∑ j, if A i j ≠ 0 then ((r i : ℝ))⁻¹ * β else 0 := by
          refine Finset.sum_le_sum fun j _ => ?_
          simp only [Q, Matrix.of_apply]
          split_ifs
          · exact mul_le_mul_of_nonneg_left (hD j).2 (inv_nonneg.2 (Nat.cast_nonneg _))
          · exact le_rfl
      _ = r i * (r i : ℝ)⁻¹ * β := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ 1 * β := mul_le_mul_of_nonneg_right mul_inv_le_one hβ0
      _ = β := one_mul β
  have hmain := h.card_sq_le hQ0
    (fun i j => by
      by_cases hij : A i j = 0
      · simp [Q, hij]
      · simp [Q, hij, (hr i j hij).ne', (hD j).1.ne'])
    hQ1
  have hS0 : 0 ≤ (t : ℝ) * ∑ i, (∑ j, Q i j) ^ 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hle : (1 - 1 / (q : ℝ)) * (t * ∑ i, (∑ j, Q i j) ^ 2) ≤ t * ∑ i, (∑ j, Q i j) ^ 2 :=
    mul_le_of_le_one_left hS0 (sub_le_self _ (by positivity))
  have hsum : ∑ i, ∑ j, Q i j = Fintype.card κ := by
    refine Finset.sum_comm.trans ((Finset.sum_congr rfl fun j _ => hQ1 j).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  constructor
  · refine hmain.trans (mul_le_mul_of_nonneg_left (add_le_add_right (hle.trans ?_) _)
      (Nat.cast_nonneg _))
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [← hsum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hrow i) (hrow0 i)
  · refine hmain.trans (mul_le_mul_of_nonneg_left (add_le_add_right (hle.trans ?_) _)
      (Nat.cast_nonneg _))
    rw [mul_comm (Fintype.card ι : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    calc ∑ i, (∑ j, Q i j) ^ 2 ≤ ∑ _i : ι, β ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hrow0 i) (hrow i) 2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- A rank bound without the numbers of rows and of nonzero entries of the rows: if every column has
at least `k` nonzero entries and the supports of two columns have at most `t` common elements, the
rank is at least `n / (1 + t (k + (n - 1) t) / k ^ 2)`. -/
theorem IsDesign.div_le_rank_of_columns [CharZero K] {A : Matrix ι κ K} {q k t : ℕ}
    (h : IsDesign A q k t) (hk : 0 < k) :
    (Fintype.card κ : ℝ) / (1 + t * (k + (Fintype.card κ - 1) * t) / (k : ℝ) ^ 2) ≤ A.rank := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · rw [Fintype.card_eq_zero, Nat.cast_zero, zero_div]
    exact Nat.cast_nonneg _
  have hn : (1 : ℝ) ≤ Fintype.card κ := Nat.one_le_cast.2 Fintype.card_pos
  have h0 : (0 : ℝ) ≤ (Fintype.card κ - 1) * t := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  refine le_of_eq_of_le ?_ (div_le_of_sq_le (Nat.cast_nonneg _) (Nat.cast_nonneg A.rank)
    (by positivity) (h.card_sq_le_of_columns hk).1).1
  rw [mul_div_cancel_right₀ _ (by linarith : (Fintype.card κ : ℝ) ≠ 0), mul_div_assoc]

/-- **Rank bound without the size of the rows** (Theorem 1.5 of arXiv:1211.0330): if `k ≤ n t`, a
`(q, k, t)`-design matrix with `m` rows and `n` columns has rank at least
`n - 6 m n ^ 2 t ^ 3 / k ^ 4`. -/
theorem IsDesign.sub_le_rank_of_columns [CharZero K] {A : Matrix ι κ K} {q k t : ℕ}
    (h : IsDesign A q k t) (hk : 0 < k) (hkn : k ≤ Fintype.card κ * t) :
    Fintype.card κ - 6 * Fintype.card ι * (Fintype.card κ : ℝ) ^ 2 * t ^ 3 / (k : ℝ) ^ 4 ≤
      A.rank := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hkn' : (k : ℝ) ≤ Fintype.card κ * t := by exact_mod_cast hkn
  have h1 : (1 : ℝ) ≤ Fintype.card κ :=
    Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hkn; omega)
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  refine le_trans ?_ (div_le_of_sq_le (Nat.cast_nonneg _) (Nat.cast_nonneg A.rank) (by positivity)
    (h.card_sq_le_of_columns hk).2).2
  refine sub_le_sub_left ?_ _
  have h2 : ((k : ℝ) + (Fintype.card κ - 1) * t) ^ 2 ≤ (2 * (Fintype.card κ * t)) ^ 2 := by
    refine pow_le_pow_left₀ (add_nonneg hk'.le (mul_nonneg (by linarith) ht)) ?_ 2
    nlinarith
  calc (Fintype.card ι : ℝ) * t * ((k + (Fintype.card κ - 1) * t) / (k : ℝ) ^ 2) ^ 2
      = Fintype.card ι * t * ((k + (Fintype.card κ - 1) * t) ^ 2 / (k : ℝ) ^ 4) := by ring
    _ ≤ Fintype.card ι * t * ((2 * (Fintype.card κ * t)) ^ 2 / (k : ℝ) ^ 4) := by gcongr
    _ = 4 * (Fintype.card ι * (Fintype.card κ : ℝ) ^ 2 * t ^ 3 / (k : ℝ) ^ 4) := by ring
    _ ≤ 6 * (Fintype.card ι * (Fintype.card κ : ℝ) ^ 2 * t ^ 3 / (k : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring

/-- If `k ≤ n t`, a `(q, k, t)`-design matrix with `n` columns has rank at least
`n - 2 n ^ 2 t ^ 2 / k ^ 2`. Corollary 1.6 of arXiv:1211.0330 is the bound
`n - 6 n ^ 3 t ^ 3 / k ^ 3`. -/
theorem IsDesign.sub_le_rank_of_columns' [CharZero K] {A : Matrix ι κ K} {q k t : ℕ}
    (h : IsDesign A q k t) (hk : 0 < k) (hkn : k ≤ Fintype.card κ * t) :
    Fintype.card κ - 2 * (Fintype.card κ : ℝ) ^ 2 * t ^ 2 / (k : ℝ) ^ 2 ≤ A.rank := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hkn' : (k : ℝ) ≤ Fintype.card κ * t := by exact_mod_cast hkn
  have h1 : (1 : ℝ) ≤ Fintype.card κ :=
    Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hkn; omega)
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have h0 : (0 : ℝ) ≤ (Fintype.card κ - 1) * t := mul_nonneg (by linarith) ht
  refine le_trans ?_ (div_le_of_sq_le (Nat.cast_nonneg _) (Nat.cast_nonneg A.rank) (by positivity)
    (h.card_sq_le_of_columns hk).1).2
  refine sub_le_sub_left ?_ _
  calc (t : ℝ) * ((k + (Fintype.card κ - 1) * t) / (k : ℝ) ^ 2) * Fintype.card κ
      ≤ t * (2 * (Fintype.card κ * t) / (k : ℝ) ^ 2) * Fintype.card κ := by
        gcongr
        nlinarith
    _ = _ := by ring

/-- **Square design matrices** (Theorem 4.1 of arXiv:1211.0330, with explicit constants): a matrix
with at most as many rows as columns whose columns have at least `k` nonzero entries and pairwise at
most `t` common nonzero rows has rank at least `k ^ 2 / (t + 1) ^ 2`, and this is at least
`k ^ 4 / (n (t + 1) ^ 3)` for the number `n` of columns. -/
theorem IsDesign.le_rank_of_card_le [CharZero K] [Nonempty κ] {A : Matrix ι κ K} {q k t : ℕ}
    (h : IsDesign A q k t) (hm : Fintype.card ι ≤ Fintype.card κ) :
    (k : ℝ) ^ 2 / (t + 1) ^ 2 ≤ A.rank ∧
      (k : ℝ) ^ 4 / (Fintype.card κ * (t + 1) ^ 3) ≤ (k : ℝ) ^ 2 / (t + 1) ^ 2 := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hn : (1 : ℝ) ≤ Fintype.card κ := Nat.one_le_cast.2 Fintype.card_pos
  have hm' : (Fintype.card ι : ℝ) ≤ Fintype.card κ := Nat.cast_le.2 hm
  have hkn : (k : ℝ) ≤ Fintype.card κ := by
    obtain ⟨j⟩ := ‹Nonempty κ›
    refine (Nat.cast_le.2 ((h.le_col j).trans ?_)).trans hm'
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_le _
  set n : ℝ := (Fintype.card κ : ℝ) with hndef
  -- count the pairs of nonzero entries in a common row
  have hsq : (k : ℝ) ^ 2 ≤ k + (n - 1) * t := by
    let a : ι → κ → ℝ := fun i j => if A i j ≠ 0 then 1 else 0
    have ha : ∀ j j', ∑ i, a i j * a i j' =
        ((univ.filter fun i => A i j ≠ 0 ∧ A i j' ≠ 0).card : ℝ) := fun j j' => by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h1 : A i j = 0 <;> by_cases h2 : A i j' = 0 <;> simp [a, h1, h2]
    have hc : ∀ j, ∑ i, a i j = ((univ.filter fun i => A i j ≠ 0).card : ℝ) := fun j => by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      simp [a]
    set N : ℝ := ∑ i, ∑ j, a i j with hN
    have hNc : N = ∑ j, ∑ i, a i j := Finset.sum_comm
    have h1 : n * k ≤ N := by
      rw [hNc, hndef, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
      refine Finset.sum_le_sum fun j _ => ?_
      have := h.le_col j
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
      rw [hc]
      exact_mod_cast this
    have h2 : N ^ 2 ≤ n * ∑ i, (∑ j, a i j) ^ 2 := by
      have h3 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset ι)) (f := fun i => ∑ j, a i j)
      rw [Finset.card_univ] at h3
      exact h3.trans (mul_le_mul_of_nonneg_right hm' (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have h4 : ∑ i, (∑ j, a i j) ^ 2 ≤ N + n * ((n - 1) * t) := by
      calc ∑ i, (∑ j, a i j) ^ 2 = ∑ j, ∑ j', ∑ i, a i j * a i j' := by
            simp only [sq, Finset.sum_mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ ≤ ∑ j, (∑ i, a i j + (n - 1) * t) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
            refine add_le_add (le_of_eq ?_) ?_
            · refine Finset.sum_congr rfl fun i _ => ?_
              by_cases h1 : A i j = 0 <;> simp [a, h1]
            · calc _ ≤ ∑ _j' ∈ univ.erase j, (t : ℝ) := by
                    refine Finset.sum_le_sum fun j' hj' => ?_
                    have := h.inter_le j j' (Finset.ne_of_mem_erase hj').symm
                    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
                    rw [ha]
                    exact_mod_cast this
                _ = _ := by
                    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
                      Finset.card_univ, nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
        _ = _ := by
            rw [Finset.sum_add_distrib, ← hNc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    -- the average `x = N / n` satisfies `x ^ 2 ≤ x + (n - 1) t`
    have h5 : N ^ 2 ≤ n * (N + n * ((n - 1) * t)) :=
      h2.trans (mul_le_mul_of_nonneg_left h4 (by linarith))
    have h6 : 0 ≤ (N - n * k) * (N + n * k - n) := by
      refine mul_nonneg (by linarith) ?_
      nlinarith
    have h7 : n ^ 2 * (k : ℝ) ^ 2 ≤ n ^ 2 * (k + (n - 1) * t) := by nlinarith
    exact le_of_mul_le_mul_left h7 (by positivity)
  have h0 : 0 ≤ (n - 1) * t := mul_nonneg (by linarith) ht
  have hs : k + (n - 1) * t ≤ n * (t + 1) := by nlinarith
  constructor
  · refine le_trans ?_ (h.div_le_rank_of_columns hk)
    have h1 : n / (1 + t * (k + (n - 1) * t) / (k : ℝ) ^ 2) =
        n * (k : ℝ) ^ 2 / ((k : ℝ) ^ 2 + t * (k + (n - 1) * t)) := by field_simp
    rw [← hndef, h1, div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : (k : ℝ) ^ 2 + t * (k + (n - 1) * t) ≤ n * (t + 1) ^ 2 := by
      calc (k : ℝ) ^ 2 + t * (k + (n - 1) * t) ≤ (k + (n - 1) * t) * (t + 1) := by nlinarith
        _ ≤ n * (t + 1) * (t + 1) := mul_le_mul_of_nonneg_right hs (by positivity)
        _ = _ := by ring
    calc (k : ℝ) ^ 2 * ((k : ℝ) ^ 2 + t * (k + (n - 1) * t)) ≤ (k : ℝ) ^ 2 * (n * (t + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = _ := by ring
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (k : ℝ) ^ 4 * (t + 1) ^ 2 = (k : ℝ) ^ 2 * (t + 1) ^ 2 * (k : ℝ) ^ 2 := by ring
      _ ≤ (k : ℝ) ^ 2 * (t + 1) ^ 2 * (n * (t + 1)) :=
          mul_le_mul_of_nonneg_left (hsq.trans hs) (by positivity)
      _ = _ := by ring

/-- **Monotone rigidity** (Definition 4.3 of arXiv:1211.0330): `A` is not the sum of a matrix of
rank at most `r` and of a matrix with at most `s` nonzero entries in each column whose support is
contained in the support of `A`. -/
def IsMonotonicallyRigid (A : Matrix ι κ K) (r s : ℕ) : Prop :=
  ¬ ∃ L S : Matrix ι κ K, A = L + S ∧ L.rank ≤ r ∧ (∀ j, Nat.card {i // S i j ≠ 0} ≤ s) ∧
    ∀ i j, S i j ≠ 0 → A i j ≠ 0

/-- **Design matrices are monotonically rigid** (Corollary 4.4 of arXiv:1211.0330, with explicit
constants): if `A` has at most as many rows as columns, its columns have at least `k` nonzero
entries and pairwise at most `t` common nonzero rows, then `A` is `(r, s)`-monotonically rigid for
`(t + 1) ^ 2 r < (k - s) ^ 2`, `s ≤ k`. -/
theorem IsDesign.isMonotonicallyRigid [CharZero K] [Nonempty κ] {A : Matrix ι κ K} {q k t : ℕ}
    (h : IsDesign A q k t) (hm : Fintype.card ι ≤ Fintype.card κ) {r s : ℕ} (hs : s ≤ k)
    (hr : (t + 1) ^ 2 * r < (k - s) ^ 2) : IsMonotonicallyRigid A r s := by
  classical
  rintro ⟨L, S, hA, hL, hS, hsupp⟩
  have hLA : ∀ i j, L i j ≠ 0 → A i j ≠ 0 := by
    intro i j hij h0
    have h1 : S i j = 0 := by
      by_contra h1
      exact hsupp i j h1 h0
    rw [hA, Matrix.add_apply, h1, add_zero] at h0
    exact hij h0
  have hdes : IsDesign L q (k - s) t := by
    refine ⟨fun i => le_trans ?_ (h.row_le i), fun j => ?_,
      fun j₁ j₂ hj => le_trans ?_ (h.inter_le j₁ j₂ hj)⟩
    · exact Nat.card_le_card_of_injective (fun j => ⟨j.1, hLA i _ j.2⟩) fun a b hab =>
        Subtype.ext (Subtype.mk.inj hab)
    · have h1 := h.le_col j
      have h2 := hS j
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h1 h2 ⊢
      have h3 : (univ.filter fun i => A i j ≠ 0) ⊆
          (univ.filter fun i => L i j ≠ 0) ∪ univ.filter fun i => S i j ≠ 0 := by
        intro i hi
        rw [Finset.mem_filter, hA, Matrix.add_apply] at hi
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        by_contra hc
        rw [not_or] at hc
        simp only [Finset.mem_univ, true_and, not_not] at hc
        exact hi.2 (by rw [hc.1, hc.2, add_zero])
      have h4 := (Finset.card_le_card h3).trans (Finset.card_union_le _ _)
      omega
    · exact Nat.card_le_card_of_injective (fun i => ⟨i.1, hLA _ _ i.2.1, hLA _ _ i.2.2⟩)
        fun a b hab => Subtype.ext (Subtype.mk.inj hab)
  have h1 := (hdes.le_rank_of_card_le hm).1
  rw [div_le_iff₀ (by positivity)] at h1
  have h2 : (k - s) ^ 2 ≤ L.rank * (t + 1) ^ 2 := by exact_mod_cast h1
  have h3 : L.rank * (t + 1) ^ 2 ≤ r * (t + 1) ^ 2 := Nat.mul_le_mul_right _ hL
  rw [mul_comm] at hr
  omega

/-- **Incidence matrices of projective planes are monotonically rigid**: a matrix over a field of
characteristic zero with the zero pattern of the incidence matrix of a projective plane of order `p`
is `(r, s)`-monotonically rigid for `4 r < (p + 1 - s) ^ 2`, `s ≤ p + 1`. -/
theorem isMonotonicallyRigid_projectivePlane [CharZero K] {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] [Fintype P] [Fintype L] {A : Matrix P L K}
    (hA : ∀ p l, A p l ≠ 0 ↔ p ∈ l) {r s : ℕ} (hs : s ≤ Configuration.ProjectivePlane.order P L + 1)
    (hr : 4 * r < (Configuration.ProjectivePlane.order P L + 1 - s) ^ 2) :
    IsMonotonicallyRigid A r s := by
  obtain ⟨-, -, -, l, -⟩ := Configuration.ProjectivePlane.exists_config (P := P) (L := L)
  have : Nonempty L := ⟨l⟩
  have h : IsDesign A (Configuration.ProjectivePlane.order P L + 1)
      (Configuration.ProjectivePlane.order P L + 1) 1 := by
    refine ⟨fun p => ?_, fun l => ?_, fun l₁ l₂ hl => ?_⟩
    · simp only [hA]
      exact (Configuration.ProjectivePlane.lineCount_eq (L := L) p).le
    · simp only [hA]
      exact (Configuration.ProjectivePlane.pointCount_eq (P := P) l).ge
    · simp only [hA]
      rw [Finite.card_le_one_iff_subsingleton]
      exact ⟨fun a b => Subtype.ext
        ((Configuration.Nondegenerate.eq_or_eq a.2.1 b.2.1 a.2.2 b.2.2).resolve_right hl)⟩
  exact h.isMonotonicallyRigid
    (Configuration.ProjectivePlane.card_points_eq_card_lines (P := P) (L := L)).le hs
    (by simpa using hr)

end TopComb.Configuration
