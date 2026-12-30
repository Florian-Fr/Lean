module

public import TopComb.Rips.Plateau.FiveSimplexHeight
public import TopComb.Rips.Plateau.SimplexFrames

/-!
# The heights of `F₄` and `J₄`

For the space `F₄` of regular `5`-simplices inscribed in `S⁴` the Stiefel–Whitney class `ω`
satisfies `ω(F₄)⁴ ≠ 0` and `ω(F₄)⁵ = 0`, i.e. `ht F₄ = 4` (`ht_simplexSpace_four`). The join
`J₄ = S⁴ ∗ F₄` has the height `ht J₄ = 9` (`ht_simplexJoin_four`).

This is Proposition 5.9 of S. Lim, F. Mémoli, Q. Wang, *The First Plateau for the Vietoris–Rips
Coindex of Spheres*, arXiv:2612.10355, and its consequence in the proof of Theorem 5.6.
-/

public section

namespace TopComb.Rips.Plateau

/-- **`ht F₄ = 4`**, Proposition 5.9 of arXiv:2612.10355. -/
theorem ht_simplexSpace_four : Z2.ht (SimplexSpace 4) = ((4 : ℕ) : WithBot ℕ∞) :=
  le_antisymm (Z2.ht_le_iff.2 heightLE_simplexSpace_four) four_le_ht_simplexSpace_four

/-- **`ht J₄ = 9`** for the join `J₄ = S⁴ ∗ F₄`. -/
theorem ht_simplexJoin_four : Z2.ht (SimplexJoin 4) = ((9 : ℕ) : WithBot ℕ∞) := by
  rw [ht_simplexJoin (by norm_num), ht_simplexSpace_four]
  rfl

end TopComb.Rips.Plateau
