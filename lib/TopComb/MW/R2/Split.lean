module

public import TopComb.MW.R2.Basic

@[expose] public section

/-!
# The splitting `ℝ^{p+c} ≅ ℝ^p × ℝ^c` (sup norms)

`TopComb.MW.R2.split` sends `y : Fin (p + c) → ℝ` to its first `p` and last `c` coordinates. Its inverse
is `TopComb.MW.R2.append` (`Fin.append`). Both preserve the sup norm, for the max norm on the product
(`TopComb.MW.R2.norm_split`). So the cube `[-1,1]^{p+c}` corresponds to `[-1,1]^p × [-1,1]^c`, the
product model `Q × R`, in which the fixed ball is `Q × 0`.
-/

namespace TopComb.MW

namespace R2

open Set Metric

variable {p c : ℕ}

/-- The splitting `y ↦ (first p coordinates, last c coordinates)`. -/
def split (y : Fin (p + c) → ℝ) : (Fin p → ℝ) × (Fin c → ℝ) :=
  (fun i => y (Fin.castAdd c i), fun j => y (Fin.natAdd p j))

@[simp] theorem split_append (x : Fin p → ℝ) (z : Fin c → ℝ) : split (append x z) = (x, z) := by
  simp [split, append]

@[simp] theorem append_split (y : Fin (p + c) → ℝ) : append (split y).1 (split y).2 = y :=
  Fin.append_castAdd_natAdd

theorem split_sub (y y' : Fin (p + c) → ℝ) : split (y - y') = split y - split y' := rfl

theorem split_add (y y' : Fin (p + c) → ℝ) : split (y + y') = split y + split y' := rfl

theorem split_smul (a : ℝ) (y : Fin (p + c) → ℝ) : split (a • y) = a • split y := rfl

theorem append_sub (x x' : Fin p → ℝ) (z z' : Fin c → ℝ) :
    append (x - x') (z - z') = append x z - append x' z' := by
  rw [← append_split (append x z - append x' z'), split_sub]
  simp

theorem continuous_split : Continuous (split : (Fin (p + c) → ℝ) → _) := by
  unfold split
  fun_prop

theorem continuous_append :
    Continuous (fun w : (Fin p → ℝ) × (Fin c → ℝ) => append w.1 w.2) := by
  refine continuous_pi fun k => ?_
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp only [append, Fin.append_left]
    fun_prop
  · simp only [append, Fin.append_right]
    fun_prop

/-- **The splitting preserves the sup norm.** -/
theorem norm_split (y : Fin (p + c) → ℝ) : ‖split y‖ = ‖y‖ := by
  apply le_antisymm
  · rw [Prod.norm_def]
    refine max_le ?_ ?_
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg y)).2 fun i => norm_le_pi_norm y _
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg y)).2 fun j => norm_le_pi_norm y _
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => ?_
    rw [Prod.norm_def]
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · exact (norm_le_pi_norm (split y).1 i).trans (le_max_left _ _)
    · exact (norm_le_pi_norm (split y).2 j).trans (le_max_right _ _)

theorem norm_append (x : Fin p → ℝ) (z : Fin c → ℝ) : ‖append x z‖ = max ‖x‖ ‖z‖ := by
  rw [← norm_split, split_append, Prod.norm_def]

theorem append_mem_cube_iff {x : Fin p → ℝ} {z : Fin c → ℝ} :
    append x z ∈ Cube (p + c) ↔ (x, z) ∈ closedBall (0 : (Fin p → ℝ) × (Fin c → ℝ)) 1 := by
  simp only [Cube, mem_closedBall_zero_iff, norm_append, Prod.norm_def]

theorem mem_cube_iff_split {y : Fin (p + c) → ℝ} :
    y ∈ Cube (p + c) ↔ split y ∈ closedBall (0 : (Fin p → ℝ) × (Fin c → ℝ)) 1 := by
  simp only [Cube, mem_closedBall_zero_iff, norm_split]

theorem mem_cubeBd_iff_split {y : Fin (p + c) → ℝ} :
    y ∈ CubeBd (p + c) ↔ split y ∈ sphere (0 : (Fin p → ℝ) × (Fin c → ℝ)) 1 := by
  simp only [CubeBd, mem_sphere_zero_iff_norm, norm_split]

end R2

end TopComb.MW
