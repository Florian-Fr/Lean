module

public import TopComb.ColoredTverberg.Sign

@[expose] public section

/-! # Evaluation on the finite BMZ cycle -/

noncomputable section

open Finset
open scoped Classical

namespace TopComb

def bmzTopCells (r d : ℕ) : Finset (Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))) :=
  univ.filter (IsBMZTop r d)

def bmzStarCells (r d : ℕ) : Finset (Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))) :=
  univ.filter (IsBMZStar r d)

@[simp] theorem mem_bmzTopCells {r d : ℕ}
    {μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))} :
    μ ∈ bmzTopCells r d ↔ IsBMZTop r d μ := by simp [bmzTopCells]

@[simp] theorem mem_bmzStarCells {r d : ℕ}
    {μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))} :
    μ ∈ bmzStarCells r d ↔ IsBMZStar r d μ := by simp [bmzStarCells]

/-- The integer evaluation whose coboundaries are divisible by `r * r!`. -/
def bmzEval (r d : ℕ) (ψ : Cochain r ((r - 1) * (d + 1))) : ℤ :=
  ∑ μ ∈ bmzTopCells r d, bmzSign r d μ * ψ μ

end TopComb
