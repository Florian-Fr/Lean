module

public import TopComb.PLTop.DisjBase
public import TopComb.PLTop.DisjMiddle
public import TopComb.PLTop.DisjLast

@[expose] public section

/-!
# Thm 6.1 from the PL inputs: the assembly

`globalDisjunctionStmt_of_inputs`: the PL inputs C1♭, C4′, C5 (`SurgeryCone`, `GPExtendStatement`,
`GPApproxRelStatement`; see `PLTop/SurgeryInputs.lean`) imply `GlobalDisjunctionStmt r d`
([paper, Thm. 6.1] in point form): `StepInv D 0 f` (`DisjData.base`), the middle steps
`1, …, r - 2` (`DisjData.step`), and the last step (`DisjData.final`). The route is described in
`docs/routes.tex`. `globalDisjunction_of_inputs` is the counting form `GlobalDisjunction r d`
that the codimension-2 theorems of `Results/Codim2.lean` take as a hypothesis.

All three inputs are proved (`surgeryCone`, `exists_pl_extension_into_ball`,
`exists_gpOn_approx_rel`), and C2♭ and C3(b) enter through their proofs `whitneyCone` and
`exists_regNbhd_of_isConeDisk`. The final forms, without hypotheses, are `Final.theorem_6_1_stmt`
and `Final.theorem_6_1` (`Results/Final.lean`).
-/

noncomputable section

open Set Filter Topology Module Finset

namespace TopComb

namespace DisjData

variable {r d : ℕ}

/-- The invariants hold at every level `n ≤ r - 2`. -/
theorem exists_stepInv (D : DisjData r d) (hC1 : SurgeryCone d) (hC4 : GPExtendStatement d) : ∀ n, n + 2 ≤ r → ∃ g, D.StepInv n g
  | 0, _ => ⟨D.f, D.base⟩
  | n + 1, hn => by
    obtain ⟨g, hg⟩ := exists_stepInv D hC1 hC4 n (by omega)
    exact step hC1 hC4 (by omega) hg

end DisjData

/-- **Thm 6.1 (global disjunction) from the PL inputs** C1♭, C4′, C5 (proved: `surgeryCone`,
`exists_pl_extension_into_ball`, `exists_gpOn_approx_rel`). The final form is
`Final.theorem_6_1_stmt`. -/
theorem globalDisjunctionStmt_of_inputs {r d : ℕ} (hC1 : SurgeryCone d)
    (hC4 : GPExtendStatement d) (hC5 : GPApproxRelStatement d) :
    GlobalDisjunctionStmt r d := by
  intro dd hr hd hmono hdd h3 hsum N K hK f hgp hsgp σ hσ x hx y hy hxs hys
  let D : DisjData r d :=
    { dd := dd, two_le := hr, five_le := hd, mono := hmono, le_sub_two := hdd, three_le := h3,
      sum_eq := hsum, N := N, K := K, faces_le := hK, f := f, gp := hgp, sgp := hsgp, σ := σ,
      exact := hσ, x := x, y := y, hx := hx, hy := hy, sign_x := hxs, sign_y := hys }
  obtain ⟨g, hg⟩ := D.exists_stepInv hC1 hC4 (r - 2) (by omega)
  obtain ⟨f', hf'⟩ := DisjData.final (D := D) hC5 (by omega) hg
  exact ⟨f', hf'⟩

/-- **Thm 6.1** in the counting form `GlobalDisjunction` of `PL/Moves.lean`, from the PL inputs
C1♭, C4′, C5. The final form is `Final.theorem_6_1`. -/
theorem globalDisjunction_of_inputs {r d : ℕ} (hC1 : SurgeryCone d)
    (hC4 : GPExtendStatement d) (hC5 : GPApproxRelStatement d) :
    GlobalDisjunction r d :=
  globalDisjunction_of_stmt (globalDisjunctionStmt_of_inputs hC1 hC4 hC5)

end TopComb
