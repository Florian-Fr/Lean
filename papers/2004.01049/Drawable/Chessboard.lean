module

public import Drawable.Dissection

/-! # The two-by-two chessboard

Remark 4.7 and Theorem 1.1 of arXiv:2004.01049.
-/

@[expose] public section

noncomputable section

open Set Metric

namespace Drawable

/-- The two closed diagonal squares of side length `c`. -/
def scaledChessboard (c : ℝ) : Set P :=
  {x | (x 0 ∈ Icc (-c) 0 ∧ x 1 ∈ Icc (-c) 0) ∨
    (x 0 ∈ Icc 0 c ∧ x 1 ∈ Icc 0 c)}

/-- The closed two-by-two chessboard of Theorem 1.1 of arXiv:2004.01049. -/
def chessboard : Set P := scaledChessboard 1

private def chessDirection : Fin 4 → P := ![pt 1 0, pt 0 1, pt (-1) 0, pt 0 (-1)]

private def chessColor : Fin 4 → Bool := ![true, false, true, false]

private theorem chessDirection_unit (i : Fin 4) : ‖chessDirection i‖ = 1 := by
  have hsq : ‖chessDirection i‖ ^ 2 = 1 := by
    rw [norm_sq_coordinates]
    fin_cases i <;> norm_num [chessDirection, pt]
  nlinarith [norm_nonneg (chessDirection i)]

private theorem chess_positive {c u v : ℝ} (hu : u ∈ Ioo 0 c) (hv : v ∈ Ioo 0 c)
    (i : Fin 4) : frame 0 (chessDirection i) u v ∈ scaledChessboard c ↔ chessColor i = true := by
  have hu0 := hu.1
  have huc := hu.2
  have hv0 := hv.1
  have hvc := hv.2
  fin_cases i <;>
    simp [chessDirection, chessColor, scaledChessboard, frame, perp, pt,
      show ¬u ≤ 0 by linarith, show ¬v ≤ 0 by linarith,
      show 0 ≤ u by linarith, show 0 ≤ v by linarith,
      show u ≤ c by linarith, show v ≤ c by linarith]

private theorem chess_negative {c u v : ℝ} (hu : u ∈ Ioo 0 c) (hv : v ∈ Ioo 0 c)
    (i : Fin 4) :
    frame 0 (chessDirection i) u (-v) ∈ scaledChessboard c ↔ chessColor i = false := by
  have hu0 := hu.1
  have huc := hu.2
  have hv0 := hv.1
  have hvc := hv.2
  fin_cases i <;>
    simp [chessDirection, chessColor, scaledChessboard, frame, perp, pt,
      show ¬u ≤ 0 by linarith, show ¬v ≤ 0 by linarith,
      show 0 ≤ u by linarith, show 0 ≤ v by linarith,
      show u ≤ c by linarith, show v ≤ c by linarith]

/-- Remark 4.7 of arXiv:2004.01049. The four coordinate rays dissect every scaled
closed chessboard at `(0, c)` with thickness `c`. -/
theorem remark_4_7 {c : ℝ} (hc : 0 < c) :
    TotallyDissected (scaledChessboard c) 4 0 c c := by
  refine ⟨by decide, by decide,
    ⟨⟨le_rfl, hc, hc, 0, chessDirection, chessColor, ?_, ?_, ?_⟩⟩⟩
  · intro i
    have hang : 2 * Real.pi / (4 : ℝ) = Real.pi / 2 := by ring
    norm_num only [Nat.cast_ofNat]
    rw [hang]
    fin_cases i <;> norm_num [finRotate_apply, chessDirection, rotate, pt]
  · intro i
    fin_cases i <;> norm_num [finRotate_apply, chessColor]
  · intro i
    refine ⟨chessDirection_unit i, ?_, ?_⟩
    · rintro x ⟨u, hu, v, hv, rfl⟩
      exact chess_positive hu hv i
    · rintro x ⟨u, hu, v, hv, rfl⟩
      exact chess_negative hu hv i

/-- Theorem 1.1 of arXiv:2004.01049. The closed two-by-two chessboard is drawable
neither with open unit disks nor with closed unit disks. -/
theorem theorem_1_1 : ¬ Drawable chessboard ∧ ¬ DrawableLe chessboard := by
  have hc : 0 < Real.cot (Real.pi / 4) := by
    rw [Real.cot_eq_cos_div_sin]
    exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],
      by linarith [Real.pi_pos]⟩)
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))
  have hA : TotallyDissected chessboard 4 0 1 1 := remark_4_7 (by norm_num)
  exact ⟨theorem_4_6 (by decide) (by decide) hA hc,
    theorem_4_6_le (by decide) (by decide) hA hc⟩

/-- The two open diagonal squares of side length `c`. -/
def scaledOpenChessboard (c : ℝ) : Set P :=
  {x | (x 0 ∈ Ioo (-c) 0 ∧ x 1 ∈ Ioo (-c) 0) ∨
    (x 0 ∈ Ioo 0 c ∧ x 1 ∈ Ioo 0 c)}

/-- The open two-by-two chessboard of Figure 1 of arXiv:2004.01049. -/
def openChessboard : Set P := scaledOpenChessboard 1

private theorem openChess_positive {c u v : ℝ} (hu : u ∈ Ioo 0 c) (hv : v ∈ Ioo 0 c)
    (i : Fin 4) :
    frame 0 (chessDirection i) u v ∈ scaledOpenChessboard c ↔ chessColor i = true := by
  have hu0 := hu.1
  have huc := hu.2
  have hv0 := hv.1
  have hvc := hv.2
  fin_cases i <;>
    simp [chessDirection, chessColor, scaledOpenChessboard, frame, perp, pt,
      show ¬u < 0 by linarith, show ¬v < 0 by linarith,
      show 0 < u by linarith, show 0 < v by linarith,
      show u < c by linarith, show v < c by linarith]

private theorem openChess_negative {c u v : ℝ} (hu : u ∈ Ioo 0 c) (hv : v ∈ Ioo 0 c)
    (i : Fin 4) :
    frame 0 (chessDirection i) u (-v) ∈ scaledOpenChessboard c ↔ chessColor i = false := by
  have hu0 := hu.1
  have huc := hu.2
  have hv0 := hv.1
  have hvc := hv.2
  fin_cases i <;>
    simp [chessDirection, chessColor, scaledOpenChessboard, frame, perp, pt,
      show ¬u < 0 by linarith, show ¬v < 0 by linarith,
      show 0 < u by linarith, show 0 < v by linarith,
      show u < c by linarith, show v < c by linarith]

/-- Remark 4.7 of arXiv:2004.01049 for the open chessboard: the four coordinate rays
dissect every scaled open chessboard at `(0, c)` with thickness `c`. -/
theorem remark_4_7_open {c : ℝ} (hc : 0 < c) :
    TotallyDissected (scaledOpenChessboard c) 4 0 c c := by
  refine ⟨by decide, by decide,
    ⟨⟨le_rfl, hc, hc, 0, chessDirection, chessColor, ?_, ?_, ?_⟩⟩⟩
  · intro i
    have hang : 2 * Real.pi / (4 : ℝ) = Real.pi / 2 := by ring
    norm_num only [Nat.cast_ofNat]
    rw [hang]
    fin_cases i <;> norm_num [finRotate_apply, chessDirection, rotate, pt]
  · intro i
    fin_cases i <;> norm_num [finRotate_apply, chessColor]
  · intro i
    refine ⟨chessDirection_unit i, ?_, ?_⟩
    · rintro x ⟨u, hu, v, hv, rfl⟩
      exact openChess_positive hu hv i
    · rintro x ⟨u, hu, v, hv, rfl⟩
      exact openChess_negative hu hv i

/-- Theorem 1.1 of arXiv:2004.01049 for the open chessboard of Figure 1, which "can be open or
closed": it is drawable neither with open unit disks nor with closed unit disks. -/
theorem theorem_1_1_open : ¬ Drawable openChessboard ∧ ¬ DrawableLe openChessboard := by
  have hc : 0 < Real.cot (Real.pi / 4) := by
    rw [Real.cot_eq_cos_div_sin]
    exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],
      by linarith [Real.pi_pos]⟩)
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))
  have hA : TotallyDissected openChessboard 4 0 1 1 := remark_4_7_open (by norm_num)
  exact ⟨theorem_4_6 (by decide) (by decide) hA hc,
    theorem_4_6_le (by decide) (by decide) hA hc⟩

end Drawable
