module

public import TopComb.Index.Dihedral.Join

@[expose] public section

/-!
# The angle chart of the cell `θ₀`

The top cell `θ₀ = {0 < x₀ < y₀}` of the join `(S^n)^{*2} ⊆ ℝ^{n+1} × ℝ^{n+1}` is parametrized
by the **angle chart**
`(α, w) ↦ (r cos α, w₀; r sin α, w₁)`, `r = √(1 − |w|²)`,
where `w = (w₀, w₁) ∈ (ℝ^n)²` lies in the open unit ball and `α ∈ (π/4, π/2)`. The angle runs
between the two walls of `θ₀`: `α = π/4` is the wall `x₀ = y₀`, `α = π/2` is the wall `x₀ = 0`.
The chart is defined and continuous on all of `ℝ × (ℝ^n)²`; on the unit sphere `|w| = 1` it is
independent of `α` and lands in the corner `x₀ = y₀ = 0`.

* `Dom n = ℝ × (Fin 2 → Fin n → ℝ)`, `sqn w = |w|²`, `rad w = √(1 − |w|²)`;
* `col a v ∈ ℝ^{n+1}`: the column with first coordinate `a` and the others `v`;
* `chart₀`, `cellDom₀` and their basic properties.
-/

noncomputable section

open Finset Real

namespace TopComb.Dihedral

/-- Coordinates `(α, w)` of the angle chart. -/
abbrev Dom (n : ℕ) := ℝ × (Fin 2 → Fin n → ℝ)

/-- The squared Euclidean norm `|w|²` of `w ∈ (ℝ^n)²`. -/
def sqn {n : ℕ} (w : Fin 2 → Fin n → ℝ) : ℝ := ∑ i, ∑ j, w i j ^ 2

/-- `r = √(1 − |w|²)`. -/
def rad {n : ℕ} (w : Fin 2 → Fin n → ℝ) : ℝ := √(1 - sqn w)

/-- The column `(a, v) ∈ ℝ^{n+1}`. -/
def col {n : ℕ} (a : ℝ) (v : Fin n → ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.cons a v)

/-- The **angle chart** `(α, w) ↦ (r cos α, w₀; r sin α, w₁)`. -/
def chart₀ {n : ℕ} (z : Dom n) : Amb n :=
  ![col (rad z.2 * cos z.1) (z.2 0), col (rad z.2 * sin z.1) (z.2 1)]

/-- The chart domain of `θ₀`: `π/4 < α < π/2`, `|w| < 1`. -/
def cellDom₀ (n : ℕ) : Set (Dom n) := {z | π / 4 < z.1 ∧ z.1 < π / 2 ∧ sqn z.2 < 1}

theorem sqn_nonneg {n : ℕ} (w : Fin 2 → Fin n → ℝ) : 0 ≤ sqn w :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem continuous_sqn {n : ℕ} : Continuous (sqn (n := n)) := by
  unfold sqn; fun_prop

theorem continuous_rad {n : ℕ} : Continuous (rad (n := n)) := by
  unfold rad; exact (continuous_const.sub continuous_sqn).sqrt

theorem col_zero {n : ℕ} (a : ℝ) (v : Fin n → ℝ) : col a v 0 = a := by
  simp [col]

theorem col_succ {n : ℕ} (a : ℝ) (v : Fin n → ℝ) (j : Fin n) : col a v j.succ = v j := by
  simp [col]

theorem norm_col_sq {n : ℕ} (a : ℝ) (v : Fin n → ℝ) :
    ‖col a v‖ ^ 2 = a ^ 2 + ∑ j, v j ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  simp [col]

theorem continuous_col {n : ℕ} : Continuous fun p : ℝ × (Fin n → ℝ) => col p.1 p.2 := by
  unfold col
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using continuous_fst
  · simp only [Fin.cons_succ]
    fun_prop

theorem continuous_chart₀ {n : ℕ} : Continuous (chart₀ (n := n)) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_col.comp ((continuous_rad.comp continuous_snd).mul
      (continuous_cos.comp continuous_fst) |>.prodMk ((continuous_apply 0).comp continuous_snd))
  · exact continuous_col.comp ((continuous_rad.comp continuous_snd).mul
      (continuous_sin.comp continuous_fst) |>.prodMk ((continuous_apply 1).comp continuous_snd))

theorem rad_sq {n : ℕ} {w : Fin 2 → Fin n → ℝ} (hw : sqn w ≤ 1) : rad w ^ 2 = 1 - sqn w := by
  rw [rad, sq_sqrt (by linarith)]

/-- The chart lands in the join: `|x|² + |y|² = 1` for `|w| ≤ 1`. -/
theorem norm_chart₀_sq {n : ℕ} {z : Dom n} (hz : sqn z.2 ≤ 1) :
    ‖chart₀ z 0‖ ^ 2 + ‖chart₀ z 1‖ ^ 2 = 1 := by
  simp only [chart₀, Matrix.cons_val_zero, Matrix.cons_val_one, norm_col_sq, mul_pow,
    rad_sq hz]
  have : sqn z.2 = ∑ j, z.2 0 j ^ 2 + ∑ j, z.2 1 j ^ 2 := by simp [sqn, Fin.sum_univ_two]
  rw [this]
  nlinarith [sin_sq_add_cos_sq z.1]

theorem chart₀_apply_zero_zero {n : ℕ} (z : Dom n) : chart₀ z 0 0 = rad z.2 * cos z.1 := by
  simp [chart₀, col_zero]

theorem chart₀_apply_one_zero {n : ℕ} (z : Dom n) : chart₀ z 1 0 = rad z.2 * sin z.1 := by
  simp [chart₀, col_zero]

theorem rad_pos {n : ℕ} {w : Fin 2 → Fin n → ℝ} (hw : sqn w < 1) : 0 < rad w :=
  sqrt_pos.2 (by linarith)

/-- On the cell domain the chart lands in `θ₀ = {0 < x₀ < y₀}`. -/
theorem chart₀_mem_cell {n : ℕ} {z : Dom n} (hz : z ∈ cellDom₀ n) :
    0 < chart₀ z 0 0 ∧ chart₀ z 0 0 < chart₀ z 1 0 := by
  obtain ⟨h1, h2, h3⟩ := hz
  rw [chart₀_apply_zero_zero, chart₀_apply_one_zero]
  have hr := rad_pos h3
  have hc : 0 < cos z.1 := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h2⟩
  have hcs : cos z.1 < sin z.1 := by
    rw [← cos_pi_div_two_sub]
    exact cos_lt_cos_of_nonneg_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  exact ⟨mul_pos hr hc, mul_lt_mul_of_pos_left hcs hr⟩

end TopComb.Dihedral
