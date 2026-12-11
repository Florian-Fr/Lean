module

public import TopComb.MW.LinearFrame.Stiefel
public import TopComb.Homotopy.LowConn
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

/-!
# LF3, continuous form: injectivity of `π_j(GL⁺_n) → π_j(GL⁺_{n+1})`

The linear-frame lemma LF3, proved for continuous maps (continuous first; PL approximation makes
the results PL). In the cube model (`TopComb.Cube k = [-1,1]^k`, sup norm, boundary
`TopComb.CubeBd k ≅ S^{k−1}`):

`TopComb.MW.LinearFrame.exists_glPos_extension_of_stab`: let `k < n`. If `g : ∂[-1,1]^k → GL⁺_n` is
continuous and `diag(g, 1) : ∂[-1,1]^k → GL⁺_{n+1}` extends continuously over `[-1,1]^k` into
`GL⁺_{n+1}`, then `g` extends over `[-1,1]^k` into `GL⁺_n`.

With `k = j + 1` this is LF3 (stated for `j ≤ 2`, `n ≥ j + 2`) without the restriction `j ≤ 2`:
the argument only uses `π_{j+1}(S^n) = 0`.

*Proof (continuous).* Let `H` extend `diag(g, 1)`.
1. Its last column `c = H e_{n+1} : [-1,1]^k → ℝ^{n+1} − 0` equals `e_{n+1}` on the boundary.
   Since `k + 1 < n + 1`, `c` is homotopic rel `∂` to the constant `e_{n+1}` in `ℝ^{n+1} − 0`:
   this is the library's `TopComb.lowConnStmt` for `r = 2` (`(ℝ^{n+1})² − Δ ≃ ℝ^{n+1} − 0`).
2. Lift that homotopy (`TopComb.MW.LinearFrame.exists_lift`, one column): `G : [-1,1]^k → GL⁺_{n+1}`
   with `G c = e_{n+1}` and `G = 1` on `∂`. Then `G H` extends `diag(g, 1)` and has last column
   `e_{n+1}`.
3. A matrix with last column `e_{n+1}` has the determinant of its top-left block
   (`TopComb.MW.LinearFrame.det_eq_det_topLeft`), so the top-left block of `G H` extends `g` into
   `GL⁺_n`. (No straight line killing the bottom row is needed.)

Three points of the argument, none of which restricts `j`: (i) the null-homotopy of the last
column is relative to the whole boundary of `[-1,1]^k × [0,1]` (it is `c` at time `0`, `e_{n+1}`
at time `1`, and `e_{n+1}` on the sides: `lowConnStmt`); (ii) step 2 is the lifting lemma (covering
homotopy for one column), not an instance of the Stiefel extension LF1; (iii) there is no
straight line in the bottom row.
-/

namespace TopComb.MW.LinearFrame

open Matrix Set Metric

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {n : ℕ}

/-! ### Blocks -/

/-- `diag(g, 1)`. -/
def stab (g : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j => Fin.lastCases (Fin.lastCases 1 (fun _ => 0) j)
    (fun i' => Fin.lastCases 0 (fun j' => g i' j') j) i

/-- The top-left `n × n` block. -/
def topLeft (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  M.submatrix Fin.castSucc Fin.castSucc

/-- The last standard basis vector `e_{n+1}`. -/
def eLast (n : ℕ) : Fin (n + 1) → ℝ := Pi.single (Fin.last n) 1

/-- The last column of a square matrix. -/
def lastColumn (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Fin (n + 1) → ℝ :=
  fun i => M i (Fin.last n)

@[simp] theorem topLeft_stab (g : Matrix (Fin n) (Fin n) ℝ) : topLeft (stab g) = g := by
  ext i j
  simp [topLeft, stab]

theorem lastColumn_stab (g : Matrix (Fin n) (Fin n) ℝ) : lastColumn (stab g) = eLast n := by
  funext i
  induction i using Fin.lastCases <;> simp [lastColumn, stab, eLast]

/-- A matrix whose last column is `e_{n+1}` has the determinant of its top-left block. -/
theorem det_eq_det_topLeft {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hM : lastColumn M = eLast n) : M.det = (topLeft M).det := by
  rw [Matrix.det_succ_column M (Fin.last n), Finset.sum_eq_single (Fin.last n)]
  · have h1 : M (Fin.last n) (Fin.last n) = 1 := by
      simpa [lastColumn, eLast] using congr_fun hM (Fin.last n)
    rw [h1, Fin.succAbove_last]
    simp [topLeft, ← two_mul, pow_mul]
  · intro i _ hi
    have : M i (Fin.last n) = 0 := by
      simpa [lastColumn, eLast, Pi.single_apply, hi] using congr_fun hM i
    simp [this]
  · simp

theorem lastColumn_ne_zero {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hM : M.det ≠ 0) :
    lastColumn M ≠ 0 := by
  intro h
  apply hM
  rw [Matrix.det_succ_column M (Fin.last n)]
  refine Finset.sum_eq_zero fun i _ => ?_
  have : M i (Fin.last n) = 0 := congr_fun h i
  simp [this]

theorem lastColumn_mul (G M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    lastColumn (G * M) = G *ᵥ lastColumn M := by
  funext i
  simp only [lastColumn, mulVec, dotProduct]
  exact Matrix.mul_apply

/-- A vector as a one-column matrix. -/
def colMat (v : Fin n → ℝ) : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i _ => v i

theorem colMat_mem_stief {v : Fin n → ℝ} (hv : v ≠ 0) : colMat v ∈ Stief n 1 := by
  intro c c' h
  have h' : c 0 • v = c' 0 • v := by
    funext i
    have := congr_fun h i
    simpa [colMat, mulVec, dotProduct, mul_comm] using this
  have h0 : c 0 = c' 0 := by
    by_contra hne
    apply hv
    have : (c 0 - c' 0) • v = 0 := by rw [sub_smul, h', sub_self]
    exact (smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)
  funext i
  rw [Subsingleton.elim i 0, h0]

theorem mul_colMat (G : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    G * colMat v = colMat (G *ᵥ v) := by
  ext i j
  rw [Matrix.mul_apply]
  simp [colMat, mulVec, dotProduct]

theorem continuous_colMat : Continuous (colMat (n := n)) :=
  continuous_matrix fun i _ => continuous_apply i

theorem continuous_topLeft : Continuous (topLeft (n := n)) :=
  continuous_matrix fun _ _ => continuous_id.matrix_elem _ _

theorem continuous_lastColumn : Continuous (lastColumn (n := n)) :=
  continuous_pi fun i => continuous_id.matrix_elem i _

/-! ### LF3 -/

/-- Two distinct entries of a pair are the two entries. -/
theorem ne_of_mem_offDiag_two {N : ℕ} {y : Fin 2 → Fin N → ℝ} (hy : y ∈ OffDiag 2 N univ) :
    y 0 ≠ y 1 := by
  obtain ⟨-, i, j, hij⟩ := hy
  intro h
  apply hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- **LF3, continuous**: for `k < n`, if `diag(g, 1)` extends from `∂[-1,1]^k` over `[-1,1]^k` into
`GL⁺_{n+1}`, then `g` extends into `GL⁺_n`. -/
theorem exists_glPos_extension_of_stab {k : ℕ} (hkn : k < n)
    (g : (Fin k → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (H : (Fin k → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hH : ContinuousOn H (Cube k))
    (hHS : MapsTo H (Cube k) (GLPos (n + 1))) (hHe : EqOn H (fun p => stab (g p)) (CubeBd k)) :
    ∃ g' : (Fin k → ℝ) → Matrix (Fin n) (Fin n) ℝ, ContinuousOn g' (Cube k) ∧
      MapsTo g' (Cube k) (GLPos n) ∧ EqOn g' g (CubeBd k) := by
  -- 1. the last column, contracted rel `∂` in `ℝ^{n+1} − 0`
  set c : (Fin k → ℝ) → Fin (n + 1) → ℝ := fun p => lastColumn (H p) with hc
  have hcc : ContinuousOn c (Cube k) := continuous_lastColumn.comp_continuousOn hH
  have hc0 : ∀ p ∈ Cube k, c p ≠ 0 := fun p hp => lastColumn_ne_zero (hHS hp).ne'
  have hce : ∀ p ∈ CubeBd k, c p = eLast n := fun p hp => by
    simp only [hc, hHe hp, lastColumn_stab]
  have hΨ0c : ContinuousOn (fun p => ![c p, 0]) (Cube k) := by
    refine continuousOn_pi.2 fun i => ?_
    fin_cases i
    · simpa using hcc
    · simpa using (continuousOn_const : ContinuousOn (fun _ : Fin k → ℝ => (0 : Fin (n + 1) → ℝ)) _)
  have he0 : eLast n ≠ 0 := by
    intro h
    have := congr_fun h (Fin.last n)
    simp [eLast] at this
  have hΨ0m : MapsTo (fun p => ![c p, 0]) (Cube k) (OffDiag 2 (n + 1) univ) := fun p hp =>
    ⟨fun _ => mem_univ _, 0, 1, by simpa using hc0 p hp⟩
  have hΨ1m : MapsTo (fun _ => ![eLast n, 0]) (Cube k) (OffDiag 2 (n + 1) univ) := fun p _ =>
    ⟨fun _ => mem_univ _, 0, 1, by simpa using he0⟩
  have hΨe : EqOn (fun p => ![c p, 0]) (fun _ => ![eLast n, 0]) (CubeBd k) := fun p hp => by
    simp [hce p hp]
  obtain ⟨Gh, hGc, hGm, hG0, hG1⟩ := TopComb.lowConnStmt 2 (n + 1) k (by omega) _ _ hΨ0c
    continuousOn_const hΨ0m hΨ1m hΨe
  -- 2. lift the contraction
  set ct : ℝ → (Fin k → ℝ) → Matrix (Fin (n + 1)) (Fin 1) ℝ :=
    fun t p => colMat (Gh t p 0 - Gh t p 1) with hct
  have hctc : ContinuousOn (fun q : ℝ × (Fin k → ℝ) => ct q.1 q.2) (Icc 0 1 ×ˢ Cube k) :=
    continuous_colMat.comp_continuousOn
      (((continuous_apply 0).comp_continuousOn hGc).sub ((continuous_apply 1).comp_continuousOn hGc))
  have hctS : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ Cube k, ct t p ∈ Stief (n + 1) 1 := fun t ht p hp =>
    colMat_mem_stief (sub_ne_zero.2 (ne_of_mem_offDiag_two ((hGm t ht).1 hp)))
  have hct0 : ∀ p ∈ Cube k, ct 0 p = colMat (c p) := fun p hp => by simp [hct, hG0 hp]
  have hct1 : ∀ p ∈ Cube k, ct 1 p = colMat (eLast n) := fun p hp => by simp [hct, hG1 hp]
  have hctb : ∀ p ∈ CubeBd k, ∀ t ∈ Icc (0 : ℝ) 1, ct t p = ct 0 p := fun p hp t ht => by
    simp [hct, (hGm t ht).2 hp, hG0 (cubeBd_subset_cube k hp)]
  obtain ⟨G, hGc', hGd, hGm', hG1'⟩ := exists_lift (isCompact_closedBall (0 : Fin k → ℝ) 1) ct
    hctc hctS
  -- 3. the top-left block of `G H`
  refine ⟨fun p => topLeft (G p * H p), continuous_topLeft.comp_continuousOn (hGc'.matMul hH),
    fun p hp => ?_, fun p hp => ?_⟩
  · have hlast : lastColumn (G p * H p) = eLast n := by
      rw [lastColumn_mul]
      have := hGm' p hp
      rw [hct0 p hp, hct1 p hp, mul_colMat] at this
      funext i
      simpa [colMat] using congr_fun (congr_fun this i) 0
    show 0 < (topLeft (G p * H p)).det
    rw [← det_eq_det_topLeft hlast, det_mul]
    exact mul_pos (hGd p hp) (hHS hp)
  · simp only
    rw [hG1' p (cubeBd_subset_cube k hp) (hctb p hp), Matrix.one_mul, hHe hp, topLeft_stab]

end TopComb.MW.LinearFrame
