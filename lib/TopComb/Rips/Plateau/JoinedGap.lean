module

public import TopComb.Rips.Plateau.FirstPlateau
public import TopComb.Rips.Plateau.FourthHomology
public import TopComb.Rips.Plateau.JoinCoindexValues
public import TopComb.Rips.Plateau.SimplexFrames

/-!
# The coindex of `J_4`

The join `J_4 = S⁴ ∗ F_4` satisfies `coind J_4 = 8` (`coind_simplexJoin_four`), so that `q_4 = 8`
(`cutoff_four`): one has `c_{4,n} = ζ_4` exactly for `5 ≤ n ≤ 8`
(`threshold_four_eq_simplexAngle_iff`), and there is `ε > 0` with `c_{4,n} ≥ ζ_4 + ε` for all `n ≥ 9`
(`exists_add_le_threshold_four`).

The upper bound combines `w₁(J_4)^{10} = 0` with `H_9(J_4; ℤ₍₂₎) = 0`.

## References

* S. Lim, F. Mémoli, Q. Wang, *The First Plateau for the Vietoris–Rips Coindex of Spheres*,
  arXiv:2612.10355, Theorem 5.6.
-/

@[expose] public section

open Set

namespace TopComb.Rips.Plateau

/-- **`coind J_4 = 8`.** -/
theorem coind_simplexJoin_four : Z2.coind (SimplexJoin 4) = 8 :=
  le_antisymm (coind_simplexJoin_four_le_of_heightLE heightLE_simplexSpace_four)
    (Z2.le_coind_iff.2 (coindexGE_simplexJoin_add_four (m := 4) (by norm_num)))

/-- **`q_4 = 8`.** -/
theorem cutoff_four : cutoff 4 = 8 := by
  have h := (coind_simplexJoin (m := 4) (by norm_num)).symm.trans coind_simplexJoin_four
  exact_mod_cast h

/-- `c_{4,n} = ζ_4` if and only if `5 ≤ n ≤ 8`. -/
theorem threshold_four_eq_simplexAngle_iff (n : ℕ) :
    threshold 4 n = simplexAngle 4 ↔ 5 ≤ n ∧ n ≤ 8 := by
  rw [threshold_eq_simplexAngle_iff (by norm_num), cutoff_four]

/-- There is `ε > 0` with `c_{4,n} ≥ ζ_4 + ε` for all `n ≥ 9`. -/
theorem exists_add_le_threshold_four :
    ∃ ε > 0, ∀ n, 9 ≤ n → simplexAngle 4 + ε ≤ threshold 4 n := by
  obtain ⟨ε, hε, -, -, -, -, -, -, h⟩ := first_plateau (m := 4) (by norm_num)
  exact ⟨ε, hε, fun n hn => h n (by rw [cutoff_four]; exact hn)⟩

end TopComb.Rips.Plateau
