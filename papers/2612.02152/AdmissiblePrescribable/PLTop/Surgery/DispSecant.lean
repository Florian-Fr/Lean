module

public import AdmissiblePrescribable.PLTop.PLKit.StepFrame

@[expose] public section

/-!
# Secants and `s`-variation of the step displacement (C1♭)

The chart `Ξ(b, z) = G(b) + ε₁ · Disp(σ(b), z)` of C1♭ must be injective on a thin tube. Two
facts about `Steps.disp` (`PLKit/StepFrame.lean`) reduce this to a uniform invertibility
margin:
* `Steps.exists_disp_sub`: for fixed `s`, a difference `Disp(s, z') - Disp(s, z)` is
  `M (z' - z)` for a frame `M ∈ frames s` (`clampS a` is monotone and 1-Lipschitz);
* `Steps.norm_disp_sub_le`: `‖Disp(s, z) - Disp(s', z)‖ ≤ ∑ₖ |ramp k s - ramp k s'| ‖w k‖`.
-/

noncomputable section

open Set Matrix

namespace AdmissiblePrescribable

/-- `clampS a` is monotone. -/
theorem clampS_mono (a : ℝ) {x x' : ℝ} (h : x ≤ x') : clampS a x ≤ clampS a x' :=
  max_le_max le_rfl (min_le_min h le_rfl)

/-- `clampS a` is 1-Lipschitz. -/
theorem abs_clampS_sub_le (a x x' : ℝ) : |clampS a x' - clampS a x| ≤ |x' - x| := by
  unfold clampS
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le le_rfl (by simp))

/-- `clampS` is 1-Lipschitz in the threshold. -/
theorem abs_clampS_sub_le_left (a a' x : ℝ) : |clampS a' x - clampS a x| ≤ |a' - a| := by
  unfold clampS
  calc |max (-a') (min x a') - max (-a) (min x a)|
      ≤ max |-a' - -a| |min x a' - min x a| := abs_max_sub_max_le_max _ _ _ _
    _ ≤ |a' - a| := by
        refine max_le (by rw [neg_sub_neg, abs_sub_comm]) ?_
        exact (abs_min_sub_min_le_max x a' x a).trans (max_le (by simp) le_rfl)

/-- **Secant of `clampS a`.** The difference quotient lies in `[0, 1]`. -/
theorem exists_clampS_sub_eq_mul (a x x' : ℝ) :
    ∃ μ ∈ Icc (0 : ℝ) 1, clampS a x' - clampS a x = μ * (x' - x) := by
  rcases eq_or_ne x' x with rfl | hne
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  have hd : x' - x ≠ 0 := sub_ne_zero.2 hne
  refine ⟨(clampS a x' - clampS a x) / (x' - x), ⟨?_, ?_⟩, by field_simp⟩
  · rcases lt_or_gt_of_ne hne with h | h
    · exact div_nonneg_of_nonpos (by linarith [clampS_mono a h.le]) (by linarith)
    · exact div_nonneg (by linarith [clampS_mono a h.le]) (by linarith)
  · have hlip := abs_clampS_sub_le a x x'
    rcases lt_or_gt_of_ne hne with h | h
    · have hm := clampS_mono a h.le
      rw [div_le_one_of_neg (by linarith)]
      rw [abs_of_nonpos (by linarith), abs_of_neg (by linarith)] at hlip
      linarith
    · have hm := clampS_mono a h.le
      rw [div_le_one (by linarith)]
      rw [abs_of_nonneg (by linarith), abs_of_pos (by linarith)] at hlip
      exact hlip

namespace Steps

variable {d p : ℕ} (S : Steps d p)

/-- **Secant of the displacement.** For fixed `s` and `z, z'` in the unit box, the difference
`Disp(s, z') - Disp(s, z)` is `M (z' - z)` for a frame `M ∈ frames s`. -/
theorem exists_disp_sub (hab : ∀ k, S.a k < S.b k) (s : ℝ) {z z' : Fin p → ℝ}
    (hz : ∀ i, |z i| ≤ 1) (hz' : ∀ i, |z' i| ≤ 1) :
    ∃ M ∈ S.frames s, S.disp s z' - S.disp s z = M *ᵥ (z' - z) := by
  classical
  have hμ : ∀ k, ∃ μ ∈ Icc (0 : ℝ) 1, (S.b k ≤ s → μ = 1) ∧ (s ≤ S.a k → μ = 0) ∧
      clampS (S.ramp k s) (z' (S.col k)) - clampS (S.ramp k s) (z (S.col k)) =
        μ * (z' (S.col k) - z (S.col k)) := by
    intro k
    by_cases hb : S.b k ≤ s
    · refine ⟨1, ⟨zero_le_one, le_rfl⟩, fun _ => rfl,
        fun ha => absurd (ha.trans_lt (hab k)) (not_lt.2 hb), ?_⟩
      rw [S.ramp_of_ge k (hab k) hb, clampS_of_abs_le (hz' _), clampS_of_abs_le (hz _), one_mul]
    by_cases ha : s ≤ S.a k
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, fun h => absurd h hb, fun _ => rfl, ?_⟩
      rw [S.ramp_of_le k (hab k) ha, clampS_zero_left, clampS_zero_left, zero_mul, sub_self]
    obtain ⟨μ, hμ, h⟩ := exists_clampS_sub_eq_mul (S.ramp k s) (z (S.col k)) (z' (S.col k))
    exact ⟨μ, hμ, fun h' => absurd h' hb, fun h' => absurd h' ha, h⟩
  choose μ hμ hb ha heq using hμ
  refine ⟨S.mix μ, ⟨μ, hμ, hb, ha, rfl⟩, ?_⟩
  rw [mix_mulVec, disp, disp, mulVec_sub]
  have hsum : ∑ k, clampS (S.ramp k s) (z' (S.col k)) • S.w k -
      ∑ k, clampS (S.ramp k s) (z (S.col k)) • S.w k =
      ∑ k, (μ k * (z' - z) (S.col k)) • S.w k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← sub_smul, heq k, Pi.sub_apply]
  rw [← hsum]
  abel

/-- **Variation of the displacement in `s`.** -/
theorem norm_disp_sub_le (s s' : ℝ) (z : Fin p → ℝ) :
    ‖S.disp s z - S.disp s' z‖ ≤ ∑ k, |S.ramp k s - S.ramp k s'| * ‖S.w k‖ := by
  rw [disp, disp, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [← sub_smul, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_clampS_sub_le_left _ _ _) (norm_nonneg _)

end Steps

end AdmissiblePrescribable
