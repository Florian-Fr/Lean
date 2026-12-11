module

public import TopComb.ColoredTverberg.CycleDefs
public import TopComb.ColoredTverberg.Orbit

@[expose] public section

/-! # Divisibility of the star-face sum by the permutation group order -/

noncomputable section

open Finset

namespace TopComb

variable {r d : ℕ}

theorem isBMZStar_tupAct_iff (π : Equiv.Perm (Fin r))
    {τ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))} :
    IsBMZStar r d (tupAct π τ) ↔ IsBMZStar r d τ := by
  unfold IsBMZStar IsBMZCodimOne
  rw [isCell_tupAct_iff, cellVerts_tupAct]

/-- The twist in the star orientation cancels the twist in an equivariant cochain.
The resulting invariant sum is over free `S_r`-orbits and is therefore divisible by `r!`. -/
theorem factorial_dvd_bmzStarSum
    {c : Cochain r ((r - 1) * (d + 1))} (hc : IsEquivariant d c) :
    (r.factorial : ℤ) ∣ ∑ τ ∈ bmzStarCells r d, bmzStarSign r d τ * c τ := by
  classical
  apply factorial_dvd_sum_of_invariant
  · intro π τ hτ
    exact mem_bmzStarCells.mpr ((isBMZStar_tupAct_iff π).mpr (mem_bmzStarCells.mp hτ))
  · intro π τ hτ hfix
    have hpi := (mem_bmzStarCells.mp hτ).1.1
    exact tupAct_eq_self_imp_eq_one hpi.nonempty hpi.2.1 hfix
  · intro π τ hτ
    have hpi := (mem_bmzStarCells.mp hτ).1.1
    rw [bmzStarSign_tupAct π hpi.nonempty hpi.2.1, hc]
    calc
      _ = (twist d π τ * twist d π τ) * (bmzStarSign r d τ * c τ) := by ring
      _ = _ := by rw [twist_mul_self, one_mul]

end TopComb
