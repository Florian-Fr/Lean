module

public import TopComb.Rips.Critical.RegularSimplexCritical
public import TopComb.Rips.Critical.RotatingSimplex
public import TopComb.Rips.Critical.SimplexJoin

@[expose] public section

/-! # The two regular simplex thresholds (Theorem 5.2 of arXiv:2301.00246) -/

noncomputable section
namespace TopComb.Rips

/-- The critical scale is zero exactly when the source dimension is at most the target dimension. -/
theorem cnk_eq_zero_iff (n k : ℕ) : cnk n k = 0 ↔ k ≤ n := by
  refine ⟨fun h => ?_, cnk_eq_zero_of_le⟩
  by_contra! hk
  have hp : 0 < Real.pi / 2 := by positivity
  have hl := (half_pi_le_simplexAngle n).trans (simplexAngle_le_cnk hk)
  rw [h] at hl
  exact hp.not_ge hl

/-- The critical scale for an odd map into a two-point sphere in positive source dimension. -/
theorem cnk_zero_target {k : ℕ} (hk : 0 < k) : cnk 0 k = Real.pi := by
  refine le_antisymm (cnk_le_pi 0 k) ?_
  have hl := simplexAngle_le_cnk (n := 0) hk
  simpa [simplexAngle] using hl

/-- A moving regular simplex in the weak Rips realization gives the upper
bound in dimension n+2 without a metric-thickening homotopy computation. -/
theorem cnk_succ_succ_eq_simplexAngle (n : ℕ) :
    cnk n (n+2) = simplexAngle n := by
  refine le_antisymm ?_ (simplexAngle_le_cnk (by omega))
  by_contra! h
  obtain ⟨r, hr, hlt⟩ := exists_between h
  have hπ : r < Real.pi := hlt.trans_le (cnk_le_pi n (n+2))
  obtain ⟨M⟩ := exists_movingSimplex n
  exact hlt.not_ge (cnk_le_of_coindex ((Real.arccos_nonneg _).trans hr.le) hπ
    (coindex_succ_succ_of_movingSimplex M hr hπ))

/-- The two consecutive higher critical scales equal the regular simplex angle. -/
theorem cnk_simplex {n : ℕ} (hn : 1 ≤ n) :
    cnk n (n+2) = simplexAngle n ∧ cnk n (n+1) = simplexAngle n :=
  ⟨cnk_succ_succ_eq_simplexAngle n, cnk_succ_eq_simplexAngle hn⟩

end TopComb.Rips
