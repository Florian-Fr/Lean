module

public import TopComb.MW.LinearFrame.Extension
public import TopComb.MW.LinearFrame.GLStab
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

/-!
# Lower block matrices

The lower block matrices `[[A, 0], [ρ, 1]]` of the column compression (`GLCompress.lean`) and a
constant of `GL⁺_{n+1}` moving `e_{n+1}` to a given nonzero vector. Moved here from
`GLCompress.lean` unchanged, so that `GLPath.lean` (`GL⁺_n` is path-connected) does not import
`π₂(GL⁺₃) = 0` (`TopComb/Homotopy/GLPos.lean`).
-/

namespace TopComb.MW.LinearFrame

open Matrix Set Metric Module

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {n : ℕ}

/-! ### Lower block matrices -/

/-- `[[A, 0], [ρ, 1]]`. -/
def lowerBlock (A : Matrix (Fin n) (Fin n) ℝ) (ρ : Fin n → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j => Fin.lastCases (Fin.lastCases 1 ρ j)
    (fun i' => Fin.lastCases 0 (fun j' => A i' j') j) i

/-- The bottom row without its last entry. -/
def bottomRow (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Fin n → ℝ :=
  fun j => M (Fin.last n) j.castSucc

@[simp] theorem topLeft_lowerBlock (A : Matrix (Fin n) (Fin n) ℝ) (ρ : Fin n → ℝ) :
    topLeft (lowerBlock A ρ) = A := by
  ext i j
  simp [topLeft, lowerBlock]

theorem lastColumn_lowerBlock (A : Matrix (Fin n) (Fin n) ℝ) (ρ : Fin n → ℝ) :
    lastColumn (lowerBlock A ρ) = eLast n := by
  funext i
  induction i using Fin.lastCases <;> simp [lastColumn, lowerBlock, eLast]

theorem det_lowerBlock (A : Matrix (Fin n) (Fin n) ℝ) (ρ : Fin n → ℝ) :
    (lowerBlock A ρ).det = A.det := by
  rw [det_eq_det_topLeft (lastColumn_lowerBlock A ρ), topLeft_lowerBlock]

theorem eq_lowerBlock {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hM : lastColumn M = eLast n) :
    M = lowerBlock (topLeft M) (bottomRow M) := by
  ext i j
  have hc := fun i => congr_fun hM i
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simpa [lastColumn, eLast, lowerBlock] using hc (Fin.last n)
    | cast j => simp [lowerBlock, bottomRow]
  | cast i =>
    induction j using Fin.lastCases with
    | last => simpa [lastColumn, eLast, lowerBlock] using hc i.castSucc
    | cast j => simp [lowerBlock, topLeft]

theorem continuous_lowerBlock :
    Continuous fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) => lowerBlock p.1 p.2 := by
  refine continuous_matrix fun i j => ?_
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simpa [lowerBlock] using continuous_const
    | cast j =>
      simp only [lowerBlock, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
      fun_prop
  | cast i =>
    induction j using Fin.lastCases with
    | last => simpa [lowerBlock] using continuous_const
    | cast j => simpa [lowerBlock] using continuous_fst.matrix_elem i j

theorem continuous_bottomRow : Continuous (bottomRow (n := n)) :=
  continuous_pi fun _ => continuous_id.matrix_elem _ _

/-- A constant `A₀ ∈ GL⁺_{n+1}` moving `e_{n+1}` to any nonzero `v` (`n ≥ 1`). -/
theorem exists_glPos_mulVec_eLast (hn : 1 ≤ n) {v : Fin (n + 1) → ℝ} (hv : v ≠ 0) :
    ∃ A₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, 0 < A₀.det ∧ A₀ *ᵥ eLast n = v := by
  have he : eLast n ≠ 0 := by
    intro h
    have := congr_fun h (Fin.last n)
    simp [eLast] at this
  have hrank : 1 < Module.rank ℝ (Fin (n + 1) → ℝ) := by
    rw [rank_fin_fun]
    exact_mod_cast (by omega : 1 < n + 1)
  have hpc := isPathConnected_compl_singleton_of_one_lt_rank hrank (0 : Fin (n + 1) → ℝ)
  have hJ := hpc.joinedIn (eLast n) he v hv
  set γ := hJ.somePath
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ.extend t ≠ 0 := fun t ht => by
    rw [γ.extend_apply ht]
    exact hJ.somePath_mem _
  obtain ⟨G, -, hGd, hGm, -⟩ := exists_lift (S := ({0} : Set ℝ)) isCompact_singleton
    (fun t (_ : ℝ) => colMat (γ.extend t))
    (continuous_colMat.comp (γ.continuous_extend.comp continuous_fst)).continuousOn
    (fun t ht _ _ => colMat_mem_stief (hγ t ht))
  refine ⟨G 0, hGd 0 rfl, ?_⟩
  have h := hGm 0 rfl
  simp only [Path.extend_zero, Path.extend_one, mul_colMat] at h
  funext i
  simpa [colMat] using congr_fun (congr_fun h i) 0

end TopComb.MW.LinearFrame
