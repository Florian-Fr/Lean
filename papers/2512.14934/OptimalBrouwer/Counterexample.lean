module

public import OptimalBrouwer.Basic

@[expose] public section

namespace OptimalBrouwer

/-- The origin is a `1`-fixed point of every self-map of the unit ball. -/
theorem exists_dist_self_le_one {n : ℕ} (f : Ball n → Ball n) :
    ∃ x, dist x (f x) ≤ 1 := by
  refine ⟨origin n, ?_⟩
  change dist (0 : EuclideanSpace ℝ (Fin n)) (f (origin n) : EuclideanSpace ℝ (Fin n)) ≤ 1
  rw [dist_zero_left]
  exact norm_coe_le_one _

/-- In dimensions at least two, the optimality range `0 < ε ≤ 2` of arXiv:2512.14934v1 does
not hold: at `ε = 2` it excludes `1`-fixed points, although the origin is always such a
point. The sharp threshold is `min (ε / R n) 1`. -/
theorem not_optimality_as_printed {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∀ ε ε' : ℝ, 0 < ε → ε ≤ 2 → ε' < ε / R n →
      ∃ f : Ball n → Ball n, IsEpsContinuous ε f ∧ ∀ x, ε' < dist x (f x) := by
  intro h
  have hR : 0 < R n := R_pos (by omega)
  have hthreshold : (1 : ℝ) < 2 / R n := by
    apply (lt_div_iff₀ hR).2
    simpa only [one_mul] using R_lt_two hn
  obtain ⟨f, _, hf⟩ := h 2 1 (by norm_num) le_rfl hthreshold
  obtain ⟨x, hx⟩ := exists_dist_self_le_one f
  exact (not_lt_of_ge hx) (hf x)

end OptimalBrouwer
