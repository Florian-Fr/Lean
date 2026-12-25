module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import TopComb.Probability.MatrixBernstein
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.InnerProductSpace.CourantFischer

@[expose] public section

/-!
# The spectra of random graphs with independent edges

Let `A` be the adjacency matrix of a random graph on `n` vertices whose edges are independent, with
edge probabilities `p i j` that may differ, or more generally the matrix of independent random edge
weights in `[0, 1]`, and let `Ā` be its mean.

* If all expected degrees are at most `Δ` and `4 / 9 * log (2 n / ε) ≤ Δ`, then with probability at
  least `1 - ε` the eigenvalues of `A` and `Ā`, in decreasing order, differ by less than
  `√(4 Δ log (2 n / ε))` (`TopComb.RandomGraphSpectra.adjacency_eigenvalues`).
* If all expected degrees are at least `δ > 0`, then with probability at least `1 - ε` the
eigenvalues of the normalized Laplacians `1 - D^(-1/2) A D^(-1/2)` of `A` and `Ā` differ by at most
`3 √(3 log (4 n / ε) / δ)` (`TopComb.RandomGraphSpectra.laplacian_eigenvalues`).

The versions for a random `SimpleGraph` are `simpleGraph_adjacency_eigenvalues` and
`simpleGraph_laplacian_eigenvalues`; there the independence is stated for the events
`e ∈ (G ω).edgeSet` for all unordered pairs `e`, where the events for the pairs `{i, i}` are empty.

Reference: F. Chung and M. Radcliffe, *On the spectra of general random graphs*, Electron. J.
Combin. 18 (2011), no. 1, Paper 215.
-/

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

namespace TopComb

namespace RandomGraphSpectra

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Matrices of edge weights -/

/-- The symmetric matrix with entries `w {i, j}`. -/
def edgeMatrix (w : Sym2 n → ℝ) : Matrix n n ℝ := Matrix.of fun i j => w s(i, j)

/-- The matrix of a single edge, scaled by `r i * r j`. -/
private def edge (r : n → ℝ) (e : Sym2 n) : Matrix n n ℝ :=
  Matrix.of fun i j => r i * (if s(i, j) = e then 1 else 0) * r j

omit [Fintype n] in
private theorem transpose_edge (r : n → ℝ) (e : Sym2 n) : (edge r e)ᵀ = edge r e := by
  ext i j
  simp only [edge, transpose_apply, of_apply, Sym2.eq_swap (a := j)]
  ring

private theorem sum_smul_edge (r : n → ℝ) (c : Sym2 n → ℝ) :
    ∑ e, c e • edge r e = diagonal r * edgeMatrix c * diagonal r := by
  ext i j
  rw [Matrix.sum_apply, mul_diagonal, diagonal_mul]
  simp only [edge, edgeMatrix, Matrix.smul_apply, of_apply, smul_eq_mul]
  rw [Finset.sum_eq_single s(i, j)]
  · simp
    ring
  · intro e _ he
    simp [he.symm]
  · simp

private theorem sum_smul_edge_mul_edge (r : n → ℝ) (c : Sym2 n → ℝ) :
    ∑ e, c e • (edge r e * edge r e) =
      diagonal fun i => r i ^ 2 * ∑ j, c s(i, j) * r j ^ 2 := by
  ext i k
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, Matrix.mul_apply, edge, of_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 : ∀ j, ∑ e, c e * (r i * (if s(i, j) = e then 1 else 0) * r j *
      (r j * (if s(j, k) = e then 1 else 0) * r k)) =
      if i = k then r i * r k * (c s(i, j) * r j ^ 2) else 0 := by
    intro j
    rw [Finset.sum_eq_single s(i, j)]
    · have h2 : s(j, k) = s(i, j) ↔ i = k := by
        rw [Sym2.eq_swap (a := i), Sym2.congr_right]
        exact eq_comm
      by_cases h : i = k
      · rw [ite_eq_left rfl, ite_eq_left (h2.2 h), ite_eq_left h]
        ring
      · rw [ite_eq_left rfl, ite_eq_right (h2.not.2 h), ite_eq_right h]
        ring
    · intro e _ he
      simp [he.symm]
    · simp
  simp only [h1]
  by_cases h : i = k
  · subst h
    simp only [ite_true, diagonal_apply_eq]
    exact Finset.sum_congr rfl fun j _ => by ring
  · simp [h]

/-- The diagonal matrix of the degrees of a single edge, scaled by `r i ^ 2`. -/
private def edgeDeg (r : n → ℝ) (e : Sym2 n) : Matrix n n ℝ :=
  diagonal fun i => r i ^ 2 * ∑ j, if s(i, j) = e then 1 else 0

private theorem edgeDeg_sum (i : n) (e : Sym2 n) :
    (∑ j, if s(i, j) = e then (1 : ℝ) else 0) = if i ∈ e then 1 else 0 := by
  by_cases h : i ∈ e
  · obtain ⟨k, rfl⟩ := Sym2.mem_iff_exists.1 h
    simp only [Sym2.congr_right, h, ite_true]
    simp
  · rw [Finset.sum_eq_zero, ite_eq_right h]
    intro j _
    refine ite_eq_right fun h' => h ?_
    rw [← h']
    exact Sym2.mem_mk_left _ _

private theorem sum_smul_edgeDeg (r : n → ℝ) (c : Sym2 n → ℝ) :
    ∑ e, c e • edgeDeg r e = diagonal fun i => r i ^ 2 * ∑ j, c s(i, j) := by
  ext i k
  rw [Matrix.sum_apply]
  by_cases h : i = k
  · subst h
    simp only [Matrix.smul_apply, edgeDeg, diagonal_apply_eq, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single s(i, j)]
    · simp
      ring
    · intro e _ he
      simp [he.symm]
    · simp
  · simp [edgeDeg, h]

private theorem sum_smul_edgeDeg_mul (r : n → ℝ) (c : Sym2 n → ℝ) :
    ∑ e, c e • (edgeDeg r e * edgeDeg r e) = diagonal fun i => r i ^ 4 * ∑ j, c s(i, j) := by
  have h1 : ∀ e, edgeDeg r e * edgeDeg r e = edgeDeg (fun i => r i ^ 2) e := fun e => by
    rw [edgeDeg, edgeDeg, diagonal_mul_diagonal]
    congr 1
    funext i
    rw [edgeDeg_sum]
    split_ifs <;> ring
  simp only [h1]
  rw [sum_smul_edgeDeg]
  congr 1
  funext i
  ring

private theorem norm_diagonal_le {d : n → ℝ} {c : ℝ} (hc : 0 ≤ c) (h0 : ∀ i, 0 ≤ d i)
    (h : ∀ i, d i ≤ c) : ‖(diagonal d : Matrix n n ℝ)‖ ≤ c := by
  rw [l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hc).2 fun i => by
    rw [Real.norm_of_nonneg (h0 i)]
    exact h i

/-! ### Deviation from the mean -/

section Random

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Bernstein's inequality for `∑ e, (ξ e - E ξ e) • B e` with independent random variables `ξ e` in
`[0, 1]` and symmetric matrices `B e`. -/
theorem bernstein_weighted {ι : Type*} [Fintype ι] {ξ : ι → Ω → ℝ} (hξ : ∀ e, Measurable (ξ e))
    (h01 : ∀ e ω, ξ e ω ∈ Set.Icc (0 : ℝ) 1) (hind : iIndepFun ξ μ) {B : ι → Matrix n n ℝ}
    (hBt : ∀ e, (B e)ᵀ = B e) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ e, ‖B e‖ ≤ M) {v : ℝ} (hv0 : 0 < v)
    (hv : ∀ c : ι → ℝ, (∀ e, 0 ≤ c e) → (∀ e, c e ≤ ∫ ω, ξ e ω ∂μ) →
      ‖∑ e, c e • (B e * B e)‖ ≤ v) {a : ℝ} (ha : 0 < a) :
    μ.real {ω | a ≤ ‖∑ e, (ξ e ω - ∫ ω, ξ e ω ∂μ) • B e‖} ≤
      2 * Fintype.card n * Real.exp (-(a ^ 2 / (2 * v + 2 * M * a / 3))) := by
  let p : ι → ℝ := fun e => ∫ ω, ξ e ω ∂μ
  have hi : ∀ e, Integrable (ξ e) μ := fun e =>
    .of_bound (hξ e).aestronglyMeasurable 1 (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (h01 e ω).1]
      exact (h01 e ω).2)
  have hp0 : ∀ e, 0 ≤ p e := fun e => integral_nonneg_of_ae (.of_forall fun ω => (h01 e ω).1)
  have hp1 : ∀ e, p e ≤ 1 := fun e => by
    have := integral_mono (hi e) (integrable_const (1 : ℝ)) fun ω => (h01 e ω).2
    simpa using this
  have habs : ∀ e ω, |ξ e ω - p e| ≤ 1 := fun e ω => abs_le.2
    ⟨by linarith [(h01 e ω).1, hp1 e], by linarith [(h01 e ω).2, hp0 e]⟩
  have hm : ∀ e, Measurable fun ω => ξ e ω - p e := fun e => (hξ e).sub_const _
  have hi2 : ∀ e, Integrable (fun ω => (ξ e ω - p e) ^ 2) μ := fun e =>
    .of_bound ((hm e).pow_const 2).aestronglyMeasurable 1 (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one]
      exact habs e ω)
  have hvar : ∀ e, ∫ ω, (ξ e ω - p e) ^ 2 ∂μ ≤ p e := fun e => by
    have h1 : ∫ ω, (ξ e ω - p e) ^ 2 ∂μ ≤ ∫ ω, ((1 - 2 * p e) * ξ e ω + p e ^ 2) ∂μ := by
      refine integral_mono (hi2 e) (((hi e).const_mul _).add (integrable_const _)) fun ω => ?_
      have := h01 e ω
      simp only
      nlinarith [this.1, this.2]
    rw [integral_add ((hi e).const_mul _) (integrable_const _), integral_const_mul] at h1
    have h2 : ∫ ω, ξ e ω ∂μ = p e := rfl
    rw [h2] at h1
    simp only [integral_const, probReal_univ, one_smul] at h1
    nlinarith [sq_nonneg (p e)]
  refine matrix_bernstein (X := fun e ω => (ξ e ω - p e) • B e) (fun e => ?_) (fun e ω => ?_)
    (hind.comp (fun e x => (x - p e) • B e) fun e => ?_) hM0 (fun e ω => ?_) (fun e i j => ?_) hv0
    ?_ ha
  · exact (by fun_prop : Continuous fun x : ℝ => x • B e).measurable.comp (hm e)
  · rw [transpose_smul, hBt]
  · exact (by fun_prop : Continuous fun x : ℝ => (x - p e) • B e).measurable
  · rw [norm_smul, Real.norm_eq_abs]
    calc |ξ e ω - p e| * ‖B e‖ ≤ 1 * M :=
          mul_le_mul (habs e ω) (hM e) (norm_nonneg _) zero_le_one
      _ = M := one_mul M
  · simp only [Matrix.smul_apply, smul_eq_mul]
    rw [integral_mul_const, integral_sub (hi e) (integrable_const _)]
    simp [p]
  · have h1 : ∀ e, meanSq μ (fun ω => (ξ e ω - p e) • B e) =
        (∫ ω, (ξ e ω - p e) ^ 2 ∂μ) • (B e * B e) := fun e => by
      ext i j
      simp only [meanSq, of_apply, smul_mul_smul_comm, Matrix.smul_apply, smul_eq_mul]
      rw [integral_mul_const]
      simp only [pow_two]
    simp only [h1]
    exact hv _ (fun e => integral_nonneg_of_ae (.of_forall fun ω => sq_nonneg _)) hvar

private theorem norm_edge_le {r : n → ℝ} {c : ℝ} (hc : 0 ≤ c) (hr : ∀ i, r i ^ 2 ≤ c) (e : Sym2 n) :
    ‖edge r e‖ ≤ c := by
  have h1 : edge r e * edge r e = diagonal fun i => r i ^ 2 * ∑ j,
      (if s(i, j) = e then (1 : ℝ) else 0) * r j ^ 2 := by
    have := sum_smul_edge_mul_edge r fun e' => if e' = e then 1 else 0
    simpa using this
  have h2 : ‖edge r e‖ * ‖edge r e‖ ≤ c * c := by
    rw [← l2_opNorm_conjTranspose_mul_self, conjTranspose_eq_transpose_of_trivial, transpose_edge,
      h1]
    refine norm_diagonal_le (mul_nonneg hc hc) (fun i => mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun j _ => mul_nonneg (by split_ifs <;> norm_num) (sq_nonneg _)))
      fun i => mul_le_mul (hr i) ?_ (Finset.sum_nonneg fun j _ =>
        mul_nonneg (by split_ifs <;> norm_num) (sq_nonneg _)) hc
    calc ∑ j, (if s(i, j) = e then (1 : ℝ) else 0) * r j ^ 2
        ≤ ∑ j, (if s(i, j) = e then (1 : ℝ) else 0) * c := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hr j) (by split_ifs <;> norm_num)
      _ ≤ 1 * c := by
          rw [← Finset.sum_mul, edgeDeg_sum]
          exact mul_le_mul_of_nonneg_right (by split_ifs <;> norm_num) hc
      _ = c := one_mul c
  exact (sq_le_sq₀ (norm_nonneg _) hc).1 (by simpa only [pow_two] using h2)

variable {ξ : Sym2 n → Ω → ℝ} {A : Ω → Matrix n n ℝ} {Abar : Matrix n n ℝ}

/-- The deviation of the scaled matrix of random edge weights from its mean. -/
private theorem deviation_edge (hξ : ∀ e, Measurable (ξ e)) (h01 : ∀ e ω, ξ e ω ∈ Set.Icc (0 : ℝ) 1)
    (hind : iIndepFun ξ μ) (hA : ∀ ω i j, A ω i j = ξ s(i, j) ω)
    (hAbar : ∀ i j, Abar i j = ∫ ω, A ω i j ∂μ) {r : n → ℝ} {M v : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ i, r i ^ 2 ≤ M) (hv0 : 0 < v) (hv : ∀ i, r i ^ 2 * ∑ j, Abar i j * r j ^ 2 ≤ v) {a : ℝ}
    (ha : 0 < a) :
    μ.real {ω | a ≤ ‖diagonal r * (A ω - Abar) * diagonal r‖} ≤
      2 * Fintype.card n * Real.exp (-(a ^ 2 / (2 * v + 2 * M * a / 3))) := by
  have h := bernstein_weighted hξ h01 hind (B := edge r) (transpose_edge r) hM0
    (norm_edge_le hM0 hM) hv0 (fun c hc0 hc => ?_) ha
  · have h1 : ∀ ω, ∑ e, (ξ e ω - ∫ ω, ξ e ω ∂μ) • edge r e =
        diagonal r * (A ω - Abar) * diagonal r := fun ω => by
      rw [sum_smul_edge]
      congr 2
      ext i j
      simp only [edgeMatrix, of_apply, Matrix.sub_apply, hAbar, hA]
    simpa only [h1] using h
  · rw [sum_smul_edge_mul_edge]
    refine norm_diagonal_le hv0.le (fun i => mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun j _ => mul_nonneg (hc0 _) (sq_nonneg _))) fun i => le_trans ?_ (hv i)
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (sq_nonneg _)
    simp only [hAbar, hA]
    exact hc _

/-- The deviation of the scaled degrees from their means. -/
private theorem deviation_degree (hξ : ∀ e, Measurable (ξ e))
    (h01 : ∀ e ω, ξ e ω ∈ Set.Icc (0 : ℝ) 1)
    (hind : iIndepFun ξ μ) (hA : ∀ ω i j, A ω i j = ξ s(i, j) ω)
    (hAbar : ∀ i j, Abar i j = ∫ ω, A ω i j ∂μ) {r : n → ℝ} {M v : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ i, r i ^ 2 ≤ M) (hv0 : 0 < v) (hv : ∀ i, r i ^ 4 * ∑ j, Abar i j ≤ v) {a : ℝ}
    (ha : 0 < a) :
    μ.real {ω | ∃ i, a ≤ |r i ^ 2 * ∑ j, (A ω i j - Abar i j)|} ≤
      2 * Fintype.card n * Real.exp (-(a ^ 2 / (2 * v + 2 * M * a / 3))) := by
  have h := bernstein_weighted hξ h01 hind (B := edgeDeg r) (fun e => diagonal_transpose _) hM0
    (fun e => ?_) hv0 (fun c hc0 hc => ?_) ha
  · refine (measureReal_mono fun ω hω => ?_).trans h
    obtain ⟨i, hi⟩ := hω
    change a ≤ ‖∑ e, (ξ e ω - ∫ ω, ξ e ω ∂μ) • edgeDeg r e‖
    rw [sum_smul_edgeDeg, l2_opNorm_diagonal]
    refine le_trans (le_of_le_of_eq hi ?_) (norm_le_pi_norm _ i)
    simp only [Real.norm_eq_abs, hAbar, hA]
  · refine norm_diagonal_le hM0 (fun i => ?_) fun i => ?_
    · rw [edgeDeg_sum]
      exact mul_nonneg (sq_nonneg _) (by split_ifs <;> norm_num)
    · rw [edgeDeg_sum]
      calc r i ^ 2 * (if i ∈ e then (1 : ℝ) else 0) ≤ r i ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (sq_nonneg _)
        _ ≤ M := by rw [mul_one]; exact hM i
  · rw [sum_smul_edgeDeg_mul]
    have h4 : ∀ i, 0 ≤ r i ^ 4 := fun i => by positivity
    refine norm_diagonal_le hv0.le (fun i => mul_nonneg (h4 i)
      (Finset.sum_nonneg fun j _ => hc0 _)) fun i => le_trans ?_ (hv i)
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (h4 i)
    simp only [hAbar, hA]
    exact hc _

/-! ### The adjacency matrix -/

/-- **Concentration of the adjacency matrix.** If all expected degrees are at most `Δ` and
`4 / 9 * log (2 n / ε) ≤ Δ`, then `P (√(4 Δ log (2 n / ε)) ≤ ‖A - Ā‖) ≤ ε`. -/
theorem adjacency_norm [Nonempty n] (hξ : ∀ e, Measurable (ξ e))
    (h01 : ∀ e ω, ξ e ω ∈ Set.Icc (0 : ℝ) 1) (hind : iIndepFun ξ μ)
    (hA : ∀ ω i j, A ω i j = ξ s(i, j) ω) (hAbar : ∀ i j, Abar i j = ∫ ω, A ω i j ∂μ) {Δ ε : ℝ}
    (hΔ : ∀ i, ∑ j, Abar i j ≤ Δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hΔε : 4 / 9 * Real.log (2 * Fintype.card n / ε) ≤ Δ) :
    μ.real {ω | √(4 * Δ * Real.log (2 * Fintype.card n / ε)) ≤ ‖A ω - Abar‖} ≤ ε := by
  have hn : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos
  set l := Real.log (2 * Fintype.card n / ε) with hl
  have hl0 : 0 < l := Real.log_pos (by rw [lt_div_iff₀ hε0]; linarith)
  have hΔ0 : 0 < Δ := by linarith
  set a := √(4 * Δ * l) with ha
  have ha0 : 0 < a := Real.sqrt_pos.2 (by positivity)
  have ha2 : a ^ 2 = 4 * Δ * l := Real.sq_sqrt (by positivity)
  have ha3 : a ≤ 3 * Δ := by
    rw [ha, Real.sqrt_le_left (by positivity)]
    nlinarith
  have h := deviation_edge hξ h01 hind hA hAbar (r := fun _ => 1) (M := 1) (v := Δ) zero_le_one
    (fun i => by simp) hΔ0 (fun i => by simpa using hΔ i) ha0
  have h1 : (diagonal fun _ => 1 : Matrix n n ℝ) = 1 := diagonal_one
  simp only [h1, one_mul, mul_one] at h
  refine h.trans ?_
  have h2 : l ≤ a ^ 2 / (2 * Δ + 2 * a / 3) := by
    rw [le_div_iff₀ (by positivity), ha2]
    nlinarith
  calc 2 * Fintype.card n * Real.exp (-(a ^ 2 / (2 * Δ + 2 * a / 3)))
      ≤ 2 * Fintype.card n * Real.exp (-l) := by gcongr
    _ = ε := by
        rw [Real.exp_neg, hl, Real.exp_log (by positivity)]
        field_simp

private theorem abs_eigenvalues₀_sub_le {S T : Matrix n n ℝ} (hS : S.IsHermitian)
    (hT : T.IsHermitian) (k : Fin (Fintype.card n)) :
    |hS.eigenvalues₀ k - hT.eigenvalues₀ k| ≤ ‖S - T‖ := by
  simp only [Matrix.IsHermitian.eigenvalues₀]
  simpa only [coe_toEuclideanCLM_eq_toEuclideanLin, ← map_sub, l2_opNorm_toEuclideanCLM] using
    LinearMap.IsSymmetric.abs_eigenvalue_sub_eigenvalue_le_norm
      (T := toEuclideanCLM (𝕜 := ℝ) S) (S := toEuclideanCLM (𝕜 := ℝ) T)
      (isSymmetric_toEuclideanLin_iff.mpr hS) (isSymmetric_toEuclideanLin_iff.mpr hT)
      finrank_euclideanSpace k

/-- **The spectrum of the adjacency matrix.** If all expected degrees are at most `Δ` and
`4 / 9 * log (2 n / ε) ≤ Δ`, then with probability at least `1 - ε` the eigenvalues of `A` and of
its mean `Ā`, in decreasing order, differ by less than `√(4 Δ log (2 n / ε))`. -/
theorem adjacency_eigenvalues [Nonempty n] (hξ : ∀ e, Measurable (ξ e))
    (h01 : ∀ e ω, ξ e ω ∈ Set.Icc (0 : ℝ) 1) (hind : iIndepFun ξ μ)
    (hA : ∀ ω i j, A ω i j = ξ s(i, j) ω) (hAbar : ∀ i j, Abar i j = ∫ ω, A ω i j ∂μ) {Δ ε : ℝ}
    (hΔ : ∀ i, ∑ j, Abar i j ≤ Δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hΔε : 4 / 9 * Real.log (2 * Fintype.card n / ε) ≤ Δ) (hAh : ∀ ω, (A ω).IsHermitian)
    (hAbarh : Abar.IsHermitian) :
    1 - ε ≤ μ.real {ω | ∀ k, |(hAh ω).eigenvalues₀ k - hAbarh.eigenvalues₀ k| <
      √(4 * Δ * Real.log (2 * Fintype.card n / ε))} := by
  have h1 := adjacency_norm hξ h01 hind hA hAbar hΔ hε0 hε1 hΔε
  set a := √(4 * Δ * Real.log (2 * Fintype.card n / ε))
  have hAm : Measurable A := Matrix.measurable_iff.2 fun i j => by
    simpa only [hA] using hξ s(i, j)
  have h2 : MeasurableSet {ω | a ≤ ‖A ω - Abar‖} :=
    measurableSet_le measurable_const (hAm.sub_const _).norm
  have h3 := probReal_compl_eq_one_sub (μ := μ) h2
  calc 1 - ε ≤ μ.real {ω | a ≤ ‖A ω - Abar‖}ᶜ := by rw [h3]; linarith
    _ ≤ _ := measureReal_mono (Set.ofPred_subset_ofPred.2 fun ω hω k =>
      (abs_eigenvalues₀_sub_le (hAh ω) hAbarh k).trans_lt (not_le.1 hω))

end Random

/-! ### The normalized Laplacian -/

/-- The normalized Laplacian `1 - D^(-1/2) A D^(-1/2)` of a symmetric matrix `A` of edge weights,
`D` the diagonal matrix of the row sums of `A`; the inverse of zero is zero. -/
noncomputable def normalizedLaplacian (A : Matrix n n ℝ) : Matrix n n ℝ :=
  1 - diagonal (fun i => (√(∑ j, A i j))⁻¹) * A * diagonal (fun i => (√(∑ j, A i j))⁻¹)

theorem isHermitian_normalizedLaplacian {A : Matrix n n ℝ} (hA : Aᵀ = A) :
    (normalizedLaplacian A).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, normalizedLaplacian]
  simp only [transpose_sub, transpose_one, transpose_mul, diagonal_transpose, hA, mul_assoc]

private theorem norm_le_one_of_quadratic {N : Matrix n n ℝ} (hN : Nᵀ = N)
    (h : ∀ v : n → ℝ, |v ⬝ᵥ (N *ᵥ v)| ≤ v ⬝ᵥ v) : ‖N‖ ≤ 1 := by
  obtain ⟨U, a, hU, hU', rfl⟩ := exists_orthogonal_diagonal hN
  rw [l2_opNorm_orthogonal_diagonal hU hU']
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  have h1 := h (U *ᵥ Pi.single i 1)
  have h2 : ∀ w : n → ℝ, (U *ᵥ Pi.single i 1) ⬝ᵥ (U *ᵥ w) = w i := fun w => by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hU, one_mulVec, single_dotProduct,
      one_mul]
  have h3 : (U * diagonal a * Uᵀ) *ᵥ (U *ᵥ Pi.single i 1) = U *ᵥ (diagonal a *ᵥ Pi.single i 1) := by
    rw [mulVec_mulVec, mul_assoc, hU, mul_one, mulVec_mulVec]
  rw [h3, h2, h2, mulVec_diagonal] at h1
  simpa using h1

private theorem norm_normalized_le_one {A : Matrix n n ℝ} (hA : Aᵀ = A) (h0 : ∀ i j, 0 ≤ A i j) :
    ‖diagonal (fun i => (√(∑ j, A i j))⁻¹) * A * diagonal (fun i => (√(∑ j, A i j))⁻¹)‖ ≤ 1 := by
  set q : n → ℝ := fun i => (√(∑ j, A i j))⁻¹ with hq
  have hAs : ∀ i j, A i j = A j i := fun i j => congrFun (congrFun hA j) i |>.symm ▸ rfl
  refine norm_le_one_of_quadratic (by
    simp only [transpose_mul, diagonal_transpose, hA, mul_assoc]) fun v => ?_
  have h1 : v ⬝ᵥ ((diagonal q * A * diagonal q) *ᵥ v) =
      ∑ i, ∑ j, A i j * ((q i * v i) * (q j * v j)) := by
    simp only [dotProduct, mulVec, mul_diagonal, diagonal_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∀ i, (∑ j, A i j) * (q i * v i) ^ 2 ≤ v i * v i := fun i => by
    have hd : 0 ≤ ∑ j, A i j := Finset.sum_nonneg fun j _ => h0 i j
    rcases hd.eq_or_lt with h | h
    · rw [← h, zero_mul]
      exact mul_self_nonneg _
    · have : (∑ j, A i j) * q i ^ 2 = 1 := by
        simp only [hq]
        rw [inv_pow, Real.sq_sqrt hd, mul_inv_cancel₀ h.ne']
      rw [mul_pow, ← mul_assoc, this, one_mul, pow_two]
  rw [h1]
  calc |∑ i, ∑ j, A i j * ((q i * v i) * (q j * v j))|
      ≤ ∑ i, ∑ j, |A i j * ((q i * v i) * (q j * v j))| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, (A i j * (q i * v i) ^ 2 / 2 + A j i * (q j * v j) ^ 2 / 2) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_of_nonneg (h0 i j), ← hAs i j]
        have h3 : |(q i * v i) * (q j * v j)| ≤ (q i * v i) ^ 2 / 2 + (q j * v j) ^ 2 / 2 :=
          abs_le.2 ⟨by nlinarith [sq_nonneg (q i * v i + q j * v j)],
            by nlinarith [sq_nonneg (q i * v i - q j * v j)]⟩
        calc A i j * |(q i * v i) * (q j * v j)|
            ≤ A i j * ((q i * v i) ^ 2 / 2 + (q j * v j) ^ 2 / 2) :=
              mul_le_mul_of_nonneg_left h3 (h0 i j)
          _ = _ := by ring
    _ = ∑ i, (∑ j, A i j) * (q i * v i) ^ 2 := by
        simp only [Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun i j => A j i * (q j * v j) ^ 2 / 2), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ i, v i * v i := Finset.sum_le_sum fun i _ => h2 i
    _ = v ⬝ᵥ v := rfl

/-- The normalized Laplacians of two matrices of nonnegative edge weights differ by at most two. -/
theorem norm_normalizedLaplacian_sub_le_two {A B : Matrix n n ℝ} (hA : Aᵀ = A)
    (hA0 : ∀ i j, 0 ≤ A i j) (hB : Bᵀ = B) (hB0 : ∀ i j, 0 ≤ B i j) :
    ‖normalizedLaplacian A - normalizedLaplacian B‖ ≤ 2 := by
  rw [normalizedLaplacian, normalizedLaplacian, sub_sub_sub_cancel_left]
  exact (norm_sub_le _ _).trans (by
    linarith [norm_normalized_le_one hA hA0, norm_normalized_le_one hB hB0])

/-- The comparison of two normalized Laplacians: if `a < 2 / 3`, the row sums `t i` of `B` are
positive, the row sums of `A` differ from `t i` by less than `a * t i`, and
`‖T^(-1/2) (A - B) T^(-1/2)‖ ≤ a`, then the normalized Laplacians differ by at most `3 a`. -/
theorem norm_normalizedLaplacian_sub_le {A B : Matrix n n ℝ} (hA : Aᵀ = A)
    (hA0 : ∀ i j, 0 ≤ A i j) (hB0 : ∀ i, 0 < ∑ j, B i j) {a : ℝ} (ha : a < 2 / 3)
    (h1 : ‖diagonal (fun i => (√(∑ j, B i j))⁻¹) * (A - B) *
      diagonal (fun i => (√(∑ j, B i j))⁻¹)‖ ≤ a)
    (h2 : ∀ i, |(√(∑ j, B i j))⁻¹ ^ 2 * ∑ j, (A i j - B i j)| ≤ a) :
    ‖normalizedLaplacian A - normalizedLaplacian B‖ ≤ 3 * a := by
  have ha0 : 0 ≤ a := (norm_nonneg _).trans h1
  set r : n → ℝ := fun i => (√(∑ j, B i j))⁻¹ with hr
  set q : n → ℝ := fun i => (√(∑ j, A i j))⁻¹ with hq
  have hr2 : ∀ i, r i ^ 2 * ∑ j, B i j = 1 := fun i => by
    simp only [hr]
    rw [inv_pow, Real.sq_sqrt (hB0 i).le, inv_mul_cancel₀ (hB0 i).ne']
  let x : n → ℝ := fun i => r i ^ 2 * ∑ j, A i j
  have hx : ∀ i, |x i - 1| ≤ a := fun i => by
    have := h2 i
    rwa [Finset.sum_sub_distrib, mul_sub, hr2] at this
  have hx1 : ∀ i, 1 / 3 < x i := fun i => by linarith [(abs_le.1 (hx i)).1]
  let S : Matrix n n ℝ := diagonal fun i => √(x i)
  let N : Matrix n n ℝ := diagonal q * A * diagonal q
  have hN : ‖N‖ ≤ 1 := norm_normalized_le_one hA hA0
  have hS1 : ‖S - 1‖ ≤ 2 * a / 3 := by
    have : S - 1 = diagonal fun i => √(x i) - 1 := by
      rw [← diagonal_one, diagonal_sub]
    rw [this, l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    have h3 : 1 / 2 ≤ √(x i) := Real.le_sqrt_of_sq_le (by linarith [hx1 i])
    have h4 : |√(x i) - 1| * (√(x i) + 1) = |x i - 1| := by
      have h5 : x i - 1 = (√(x i) - 1) * (√(x i) + 1) := by
        nlinarith [Real.sq_sqrt (show 0 ≤ x i by linarith [hx1 i])]
      rw [h5, abs_mul, abs_of_pos (show 0 < √(x i) + 1 by linarith)]
    nlinarith [hx i, abs_nonneg (√(x i) - 1)]
  have hS : ‖S‖ ≤ 1 + 2 * a / 3 := by
    have h3 : ‖(1 : Matrix n n ℝ)‖ ≤ 1 := by
      rw [← diagonal_one]
      exact norm_diagonal_le zero_le_one (fun _ => zero_le_one) fun _ => le_rfl
    calc ‖S‖ = ‖(S - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖S - 1‖ + ‖(1 : Matrix n n ℝ)‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have hSN : diagonal r * A * diagonal r = S * N * S := by
    ext i j
    have h3 : ∀ i, √(x i) * q i = r i := fun i => by
      have h4 : 0 < ∑ j, A i j := by
        by_contra! h
        have : x i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h
        linarith [hx1 i]
      have h5 : 0 ≤ r i := inv_nonneg.2 (Real.sqrt_nonneg _)
      simp only [x, hq]
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h5, mul_assoc,
        mul_inv_cancel₀ (Real.sqrt_pos.2 h4).ne', mul_one]
    simp only [S, N, mul_diagonal, diagonal_mul]
    rw [← h3 i, ← h3 j]
    ring
  have h6 : normalizedLaplacian A - normalizedLaplacian B =
      ((S - 1) * N * S + N * (S - 1)) - diagonal r * (A - B) * diagonal r := by
    have h7 : normalizedLaplacian A - normalizedLaplacian B =
        diagonal r * B * diagonal r - N := by
      rw [normalizedLaplacian, normalizedLaplacian, sub_sub_sub_cancel_left]
    have h10 : diagonal r * (A - B) * diagonal r = S * N * S - diagonal r * B * diagonal r := by
      rw [mul_sub, sub_mul, hSN]
    rw [h7, h10]
    noncomm_ring
  have h8 : ‖(S - 1) * N * S‖ ≤ 2 * a / 3 * (1 + 2 * a / 3) :=
    calc ‖(S - 1) * N * S‖ ≤ ‖(S - 1) * N‖ * ‖S‖ := norm_mul_le _ _
      _ ≤ ‖S - 1‖ * ‖N‖ * ‖S‖ := by
          gcongr
          exact norm_mul_le _ _
      _ ≤ 2 * a / 3 * 1 * (1 + 2 * a / 3) := by gcongr
      _ = _ := by ring
  have h9 : ‖N * (S - 1)‖ ≤ 2 * a / 3 :=
    calc ‖N * (S - 1)‖ ≤ ‖N‖ * ‖S - 1‖ := norm_mul_le _ _
      _ ≤ 1 * (2 * a / 3) := by gcongr
      _ = _ := one_mul _
  rw [h6]
  calc _ ≤ ‖(S - 1) * N * S + N * (S - 1)‖ + ‖diagonal r * (A - B) * diagonal r‖ := norm_sub_le _ _
    _ ≤ ‖(S - 1) * N * S‖ + ‖N * (S - 1)‖ + a := add_le_add (norm_add_le _ _) h1
    _ ≤ 3 * a := by nlinarith

section Random

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {ξ : Sym2 n → Ω → ℝ} {A : Ω → Matrix n n ℝ} {Abar : Matrix n n ℝ}

/-- **Concentration of the normalized Laplacian.** If all expected degrees are at least `δ > 0`,
then `P (3 √(3 log (4 n / ε) / δ) < ‖L - L̄‖) ≤ ε`, `L` and `L̄` the normalized Laplacians of `A`
and `Ā`. -/
theorem laplacian_norm [Nonempty n] (hξ : ∀ e, Measurable (ξ e))
    (h01 : ∀ e ω, ξ e ω ∈ Set.Icc (0 : ℝ) 1) (hind : iIndepFun ξ μ)
    (hA : ∀ ω i j, A ω i j = ξ s(i, j) ω) (hAbar : ∀ i j, Abar i j = ∫ ω, A ω i j ∂μ) {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδ : ∀ i, δ ≤ ∑ j, Abar i j) (hε0 : 0 < ε) (hε1 : ε < 1) :
    μ.real {ω | 3 * √(3 * Real.log (4 * Fintype.card n / ε) / δ) <
      ‖normalizedLaplacian (A ω) - normalizedLaplacian Abar‖} ≤ ε := by
  have hn : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos
  set l := Real.log (4 * Fintype.card n / ε) with hl
  have hl0 : 0 < l := Real.log_pos (by rw [lt_div_iff₀ hε0]; linarith)
  set a := √(3 * l / δ) with ha
  have ha0 : 0 < a := Real.sqrt_pos.2 (by positivity)
  have ha2 : a ^ 2 = 3 * l / δ := Real.sq_sqrt (by positivity)
  have hAt : ∀ ω, (A ω)ᵀ = A ω := fun ω => by
    ext i j
    rw [transpose_apply, hA, hA, Sym2.eq_swap]
  have hA0 : ∀ ω i j, 0 ≤ A ω i j := fun ω i j => by
    rw [hA]
    exact (h01 _ ω).1
  have hBt : Abarᵀ = Abar := by
    ext i j
    simp only [transpose_apply, hAbar, hA, Sym2.eq_swap (a := j)]
  have hB0 : ∀ i j, 0 ≤ Abar i j := fun i j => by
    rw [hAbar]
    exact integral_nonneg_of_ae (.of_forall fun ω => hA0 ω i j)
  rcases le_or_gt (2 / 3) a with h23 | h23
  · have : {ω | 3 * a < ‖normalizedLaplacian (A ω) - normalizedLaplacian Abar‖} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
      have h1 := norm_normalizedLaplacian_sub_le_two (hAt ω) (hA0 ω) hBt hB0
      have h2 : 3 * a < ‖normalizedLaplacian (A ω) - normalizedLaplacian Abar‖ := hω
      linarith
    rw [this, measureReal_empty]
    exact hε0.le
  let r : n → ℝ := fun i => (√(∑ j, Abar i j))⁻¹
  have ht0 : ∀ i, 0 < ∑ j, Abar i j := fun i => hδ0.trans_le (hδ i)
  have hr2 : ∀ i, r i ^ 2 * ∑ j, Abar i j = 1 := fun i => by
    simp only [r]
    rw [inv_pow, Real.sq_sqrt (ht0 i).le, inv_mul_cancel₀ (ht0 i).ne']
  have hrM : ∀ i, r i ^ 2 ≤ 1 / δ := fun i => by
    rw [le_div_iff₀ hδ0, ← hr2 i]
    exact mul_le_mul_of_nonneg_left (hδ i) (sq_nonneg _)
  have hδ' : 0 < 1 / δ := by positivity
  have hb1 := deviation_edge hξ h01 hind hA hAbar (r := r) hδ'.le hrM hδ' (fun i => by
    calc r i ^ 2 * ∑ j, Abar i j * r j ^ 2 ≤ r i ^ 2 * ∑ j, Abar i j * (1 / δ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hrM j) (hB0 i j)) (sq_nonneg _)
      _ = 1 / δ := by rw [← Finset.sum_mul, ← mul_assoc, hr2, one_mul]) ha0
  have hb2 := deviation_degree hξ h01 hind hA hAbar (r := r) hδ'.le hrM hδ' (fun i => by
    calc r i ^ 4 * ∑ j, Abar i j = r i ^ 2 * (r i ^ 2 * ∑ j, Abar i j) := by ring
      _ = r i ^ 2 := by rw [hr2, mul_one]
      _ ≤ 1 / δ := hrM i) ha0
  have h2 : l ≤ a ^ 2 / (2 * (1 / δ) + 2 * (1 / δ) * a / 3) := by
    have : a ^ 2 / (2 * (1 / δ) + 2 * (1 / δ) * a / 3) = 3 * l / (2 + 2 * a / 3) := by
      rw [ha2]
      field_simp
    rw [this, le_div_iff₀ (by positivity)]
    nlinarith
  have h3 : 2 * Fintype.card n * Real.exp (-(a ^ 2 / (2 * (1 / δ) + 2 * (1 / δ) * a / 3))) ≤
      ε / 2 :=
    calc _ ≤ 2 * Fintype.card n * Real.exp (-l) := by gcongr
      _ = ε / 2 := by
        rw [Real.exp_neg, hl, Real.exp_log (by positivity)]
        field_simp
        norm_num
  have h4 : {ω | 3 * a < ‖normalizedLaplacian (A ω) - normalizedLaplacian Abar‖} ⊆
      {ω | a ≤ ‖diagonal r * (A ω - Abar) * diagonal r‖} ∪
        {ω | ∃ i, a ≤ |r i ^ 2 * ∑ j, (A ω i j - Abar i j)|} := by
    intro ω hω
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, not_exists] at h
    have := norm_normalizedLaplacian_sub_le (hAt ω) (hA0 ω) ht0 h23 h.1.le fun i => (h.2 i).le
    exact absurd hω (not_lt.2 this)
  linarith [measureReal_mono (μ := μ) h4, measureReal_union_le (μ := μ)
    {ω | a ≤ ‖diagonal r * (A ω - Abar) * diagonal r‖}
    {ω | ∃ i, a ≤ |r i ^ 2 * ∑ j, (A ω i j - Abar i j)|}]

/-- **The spectrum of the normalized Laplacian.** If all expected degrees are at least `δ > 0`, then
with probability at least `1 - ε` the eigenvalues of the normalized Laplacians of `A` and of its
mean `Ā`, in decreasing order, differ by at most `3 √(3 log (4 n / ε) / δ)`. -/
theorem laplacian_eigenvalues [Nonempty n] (hξ : ∀ e, Measurable (ξ e))
    (h01 : ∀ e ω, ξ e ω ∈ Set.Icc (0 : ℝ) 1) (hind : iIndepFun ξ μ)
    (hA : ∀ ω i j, A ω i j = ξ s(i, j) ω) (hAbar : ∀ i j, Abar i j = ∫ ω, A ω i j ∂μ) {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδ : ∀ i, δ ≤ ∑ j, Abar i j) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hAh : ∀ ω, (normalizedLaplacian (A ω)).IsHermitian)
    (hAbarh : (normalizedLaplacian Abar).IsHermitian) :
    1 - ε ≤ μ.real {ω | ∀ k, |(hAh ω).eigenvalues₀ k - hAbarh.eigenvalues₀ k| ≤
      3 * √(3 * Real.log (4 * Fintype.card n / ε) / δ)} := by
  have h1 := laplacian_norm hξ h01 hind hA hAbar hδ0 hδ hε0 hε1
  set a := 3 * √(3 * Real.log (4 * Fintype.card n / ε) / δ)
  have h2 : Set.univ ⊆ {ω | ∀ k, |(hAh ω).eigenvalues₀ k - hAbarh.eigenvalues₀ k| ≤ a} ∪
      {ω | a < ‖normalizedLaplacian (A ω) - normalizedLaplacian Abar‖} := by
    intro ω _
    by_cases h : a < ‖normalizedLaplacian (A ω) - normalizedLaplacian Abar‖
    · exact .inr h
    · exact .inl fun k => (abs_eigenvalues₀_sub_le (hAh ω) hAbarh k).trans (not_lt.1 h)
  have h3 := measureReal_mono (μ := μ) h2
  have h4 := measureReal_union_le (μ := μ)
    {ω | ∀ k, |(hAh ω).eigenvalues₀ k - hAbarh.eigenvalues₀ k| ≤ a}
    {ω | a < ‖normalizedLaplacian (A ω) - normalizedLaplacian Abar‖}
  rw [probReal_univ] at h3
  linarith

/-! ### Random simple graphs -/

variable {G : Ω → SimpleGraph n} [∀ ω, DecidableRel (G ω).Adj]

omit [Fintype n] [DecidableEq n] in
private theorem adjMatrix_eq_indicator (ω : Ω) (i j : n) : (G ω).adjMatrix ℝ i j =
    {ω | s(i, j) ∈ (G ω).edgeSet}.indicator (fun _ => (1 : ℝ)) ω := by
  by_cases h : (G ω).Adj i j <;> simp [SimpleGraph.adjMatrix_apply, h]

omit [Fintype n] [DecidableEq n] [IsProbabilityMeasure μ] in
private theorem mean_adjMatrix (hG : ∀ e : Sym2 n, MeasurableSet {ω | e ∈ (G ω).edgeSet})
    (i j : n) :
    μ.real {ω | (G ω).Adj i j} = ∫ ω, (G ω).adjMatrix ℝ i j ∂μ := by
  simp only [adjMatrix_eq_indicator]
  rw [integral_indicator_const _ (hG _)]
  simp

private theorem indicator_mem_Icc (s : Set Ω) (ω : Ω) :
    s.indicator (fun _ => (1 : ℝ)) ω ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h : ω ∈ s <;> simp [h]

/-- **The spectrum of the adjacency matrix of a random graph with independent edges.** If all
expected degrees are at most `Δ` and `4 / 9 * log (2 n / ε) ≤ Δ`, then with probability at least
`1 - ε` the eigenvalues of the adjacency matrix and of its mean, in decreasing order, differ by less
than `√(4 Δ log (2 n / ε))`. -/
theorem simpleGraph_adjacency_eigenvalues [Nonempty n]
    (hG : ∀ e : Sym2 n, MeasurableSet {ω | e ∈ (G ω).edgeSet})
    (hind : iIndepSet (fun e : Sym2 n => {ω | e ∈ (G ω).edgeSet}) μ)
    (hAbar : ∀ i j, Abar i j = μ.real {ω | (G ω).Adj i j}) {Δ ε : ℝ} (hΔ : ∀ i, ∑ j, Abar i j ≤ Δ)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hΔε : 4 / 9 * Real.log (2 * Fintype.card n / ε) ≤ Δ)
    (hAh : ∀ ω, ((G ω).adjMatrix ℝ).IsHermitian) (hAbarh : Abar.IsHermitian) :
    1 - ε ≤ μ.real {ω | ∀ k, |(hAh ω).eigenvalues₀ k - hAbarh.eigenvalues₀ k| <
      √(4 * Δ * Real.log (2 * Fintype.card n / ε))} :=
  adjacency_eigenvalues (fun e => measurable_const.indicator (hG e))
    (fun _ ω => indicator_mem_Icc _ ω) hind.iIndepFun_indicator adjMatrix_eq_indicator
    (fun i j => (hAbar i j).trans (mean_adjMatrix hG i j)) hΔ hε0 hε1 hΔε hAh hAbarh

/-- **The spectrum of the normalized Laplacian of a random graph with independent edges.** If all
expected degrees are at least `δ > 0`, then with probability at least `1 - ε` the eigenvalues of the
normalized Laplacians of the random graph and of the matrix of edge probabilities, in decreasing
order, differ by at most `3 √(3 log (4 n / ε) / δ)`. -/
theorem simpleGraph_laplacian_eigenvalues [Nonempty n]
    (hG : ∀ e : Sym2 n, MeasurableSet {ω | e ∈ (G ω).edgeSet})
    (hind : iIndepSet (fun e : Sym2 n => {ω | e ∈ (G ω).edgeSet}) μ)
    (hAbar : ∀ i j, Abar i j = μ.real {ω | (G ω).Adj i j}) {δ ε : ℝ} (hδ0 : 0 < δ)
    (hδ : ∀ i, δ ≤ ∑ j, Abar i j) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hAh : ∀ ω, (normalizedLaplacian ((G ω).adjMatrix ℝ)).IsHermitian)
    (hAbarh : (normalizedLaplacian Abar).IsHermitian) :
    1 - ε ≤ μ.real {ω | ∀ k, |(hAh ω).eigenvalues₀ k - hAbarh.eigenvalues₀ k| ≤
      3 * √(3 * Real.log (4 * Fintype.card n / ε) / δ)} :=
  laplacian_eigenvalues (fun e => measurable_const.indicator (hG e))
    (fun _ ω => indicator_mem_Icc _ ω) hind.iIndepFun_indicator adjMatrix_eq_indicator
    (fun i j => (hAbar i j).trans (mean_adjMatrix hG i j)) hδ0 hδ hε0 hε1 hAh hAbarh

end Random

end RandomGraphSpectra

end TopComb
