module

public import TopComb.MW.R2.Basic
public import TopComb.Unknot.CubeForms
public import TopComb.MW.PLB.Statements

@[expose] public section

/-!
# Bridges: `ZeemanU1Stmt` and `L4.ZeemanU1PLStmt` from `Pₚ`

`TopComb.MW.R2.zeemanU1Stmt_of_unknotBall` proves the input `TopComb.MW.R2.ZeemanU1Stmt` (unknotting
of a proper PL ball pair in codimension `≥ 3`, cube model, pointwise form) from the statements
`Pₚ` (`TopComb.UnknotBallStmt p`) for all `p`, through `TopComb.exists_cubeUnknot`
(`TopComb.Unknot.CubeForms`). The only translation is `zeroExt = Fin.append · 0`.

`TopComb.MW.L4.ZeemanU1PLStmt` is the PL cube form of U1, the form in which the local theorems
for `r ≥ 3` use it. `TopComb.MW.L4.zeemanU1PLStmt_of_unknotBall` proves it from `Pₚ` through
`TopComb.exists_cubeUnknotPL`.
-/

namespace TopComb.MW

namespace R2

open Set Metric

/-- The coordinate inclusion `ℝ^p → ℝ^{p+c}` is `x ↦ Fin.append x 0`. -/
theorem zeroExt_eq_append {p c : ℕ} (x : Fin p → ℝ) :
    zeroExt (Nat.le_add_right p c) x = append x (0 : Fin c → ℝ) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [append, Fin.append_left, zeroExt_apply]
    simp
  · rw [append, Fin.append_right, zeroExt_apply]
    simp

/-- **U1 from `Pₚ`.** If proper ball pairs of codimension `≥ 3` are standard (`Pₚ` for every `p`),
then `ZeemanU1Stmt` holds. -/
theorem zeemanU1Stmt_of_unknotBall (hP : ∀ p, UnknotBallStmt p) : ZeemanU1Stmt := by
  intro p c hc φ hprop hφ hinj
  obtain ⟨-, hφm, hφb⟩ := hprop
  obtain ⟨H, H', h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    exists_cubeUnknot (hP p) hc hφm hφb hφ hinj
  exact ⟨H, H', h1, h2, h3, h4, h5, h6, h7, fun x hx => by rw [h8 x hx, zeroExt_eq_append]⟩

end R2

namespace L4

open Set Metric R2

/-- **U1-PL from `Pₚ`.** -/
theorem zeemanU1PLStmt_of_unknotBall (hP : ∀ p, UnknotBallStmt p) : ZeemanU1PLStmt := by
  intro p c hc φ hprop hφ hinj
  obtain ⟨-, hφm, hφb⟩ := hprop
  obtain ⟨H, H', h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    exists_cubeUnknotPL (hP p) hc hφm hφb hφ hinj
  exact ⟨H, H', h1, h2, h3, h4, h5, h6, h7, fun x hx => by
    rw [h8 x hx, R2.zeroExt_eq_append]⟩

end L4

end TopComb.MW
