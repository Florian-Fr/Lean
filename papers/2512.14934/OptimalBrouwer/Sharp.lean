module

public import OptimalBrouwer.Main
public import OptimalBrouwer.Optimality
public import OptimalBrouwer.Counterexample

@[expose] public section

namespace OptimalBrouwer

/-- The optimal approximation threshold, including saturation at the ball radius. -/
noncomputable def threshold (n : ℕ) (ε : ℝ) : ℝ := min (ε / R n) 1

/-- Every tolerance strictly above the sharp threshold is attained. -/
theorem sharp_upper {n : ℕ} (hn : 1 ≤ n) {ε ε' : ℝ} (hε : 0 ≤ ε)
    {f : Ball n → Ball n} (hf : IsEpsContinuous ε f)
    (hε' : threshold n ε < ε') : ∃ x, dist x (f x) ≤ ε' := by
  rcases min_lt_iff.mp hε' with hsmall | hone
  · exact main_theorem hn hε hf hsmall
  · obtain ⟨x, hx⟩ := exists_dist_self_le_one f
    exact ⟨x, hx.trans hone.le⟩

/-- Every tolerance strictly below the sharp threshold is obstructed by
an epsilon-continuous self-map. This includes `ε = 0`. -/
theorem sharp_lower {n : ℕ} (hn : 1 ≤ n) {ε ε' : ℝ} (hε : 0 ≤ ε)
    (hε' : ε' < threshold n ε) :
    ∃ f : Ball n → Ball n, IsEpsContinuous ε f ∧ ∀ x, ε' < dist x (f x) := by
  by_cases hzero : ε = 0
  · subst ε
    have hneg : ε' < 0 := by simpa [threshold] using hε'
    refine ⟨fun _ => origin n, isEpsContinuous_of_dist_le (by intros; simp), ?_⟩
    intro x
    exact hneg.trans_le dist_nonneg
  · have hpos : 0 < ε := lt_of_le_of_ne hε (Ne.symm hzero)
    by_cases hle : ε ≤ R n
    · exact optimality hn hpos hle (hε'.trans_le (min_le_left _ _))
    · exact optimality_of_R_le hn (le_of_not_ge hle)
        (hε'.trans_le (min_le_right _ _))

/-- Section 2: the one-dimensional main theorem, with constant `1/2`. -/
theorem main_theorem_one {ε ε' : ℝ} (hε : 0 ≤ ε)
    {f : Ball 1 → Ball 1} (hf : IsEpsContinuous ε f) (hε' : ε / 2 < ε') :
    ∃ x, dist x (f x) ≤ ε' :=
  main_theorem (by decide) hε hf (by simpa only [R_one] using hε')

/-- Section 2: the full printed optimality range holds in dimension one. -/
theorem optimality_one {ε ε' : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 2)
    (hε' : ε' < ε / 2) :
    ∃ f : Ball 1 → Ball 1, IsEpsContinuous ε f ∧ ∀ x, ε' < dist x (f x) :=
  optimality (by decide) hε (by simpa only [R_one] using hε2)
    (by simpa only [R_one] using hε')

end OptimalBrouwer
