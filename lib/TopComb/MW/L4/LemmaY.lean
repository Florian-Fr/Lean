module

public import TopComb.MW.L4.Flat
public import TopComb.MW.R2.AgreeAlong

@[expose] public section

/-!
# Lemma Y_r: configurations versus differences

A configuration `y : Fin (q₀ + 1) → ℝ^s` is off the diagonal iff its difference vector
`diffs y = (y_j − y_last)_{j < q₀}` is nonzero (`TopComb.MW.L4.mem_offDiag_iff`). Conversely, from a
nonzero difference vector `w` we build the configuration `conf w = (μ w • w, 0)`, with
`μ w = 1/(2 max(1, ‖w‖))`, which lies in the cube, off the diagonal, and has difference vector a
positive multiple of `w`.

`TopComb.MW.L4.exists_offDiag_of_diffs` (Lemma Y_r, generalizing `TopComb.MW.R2.Chart.rho`; used
for `PDrInjStmt`): if `f` maps the unit sphere into `OffDiag (q₀+1) s (Cube s)` and its difference
vector extends over the ball into `ℝ^{q₀ s} − 0`, then `f` extends over the ball into
`OffDiag (q₀+1) s (Cube s)`. Proof: `conf ∘ Φ` is an extension of a map homotopic to `f` on the
sphere (straight line; the difference stays a positive multiple of `Φ`), then homotopy extension.
-/

noncomputable section

open Set Metric

namespace TopComb.MW.L4

variable {q₀ s : ℕ}

/-- The difference vector `(y_j − y_last)_j` of a configuration of `q₀ + 1` points. -/
def diffs (y : Fin (q₀ + 1) → Fin s → ℝ) : Fin q₀ → Fin s → ℝ :=
  fun j => y j.castSucc - y (Fin.last q₀)

theorem diffs_eq_zero_iff {y : Fin (q₀ + 1) → Fin s → ℝ} :
    diffs y = 0 ↔ ∀ i, y i = y (Fin.last q₀) := by
  constructor
  · intro h i
    induction i using Fin.lastCases with
    | last => rfl
    | cast j => exact sub_eq_zero.1 (congrFun h j)
  · intro h
    funext j
    exact sub_eq_zero.2 (h _)

theorem mem_offDiag_iff {B : Set (Fin s → ℝ)} {y : Fin (q₀ + 1) → Fin s → ℝ} :
    y ∈ OffDiag (q₀ + 1) s B ↔ (∀ i, y i ∈ B) ∧ diffs y ≠ 0 := by
  constructor
  · rintro ⟨hB, i, j, hij⟩
    refine ⟨hB, fun h => hij ?_⟩
    rw [diffs_eq_zero_iff] at h
    rw [h i, h j]
  · rintro ⟨hB, h⟩
    refine ⟨hB, ?_⟩
    by_contra hc
    push Not at hc
    exact h (diffs_eq_zero_iff.2 fun i => hc i _)

theorem continuous_diffs : Continuous (diffs : (Fin (q₀ + 1) → Fin s → ℝ) → _) := by
  unfold diffs
  fun_prop

/-- The scaling factor `1/(2 max(1, ‖w‖))`. -/
def μ (w : Fin q₀ → Fin s → ℝ) : ℝ := (2 * max 1 ‖w‖)⁻¹

theorem μ_pos (w : Fin q₀ → Fin s → ℝ) : 0 < μ w :=
  inv_pos.2 (mul_pos two_pos (lt_max_of_lt_left one_pos))

theorem μ_mul_norm_le (w : Fin q₀ → Fin s → ℝ) : μ w * ‖w‖ ≤ 1 / 2 := by
  have h1 : 0 < max 1 ‖w‖ := lt_max_of_lt_left one_pos
  rw [μ, inv_mul_le_iff₀ (mul_pos two_pos h1)]
  nlinarith [le_max_right 1 ‖w‖]

theorem continuous_μ : Continuous (μ : (Fin q₀ → Fin s → ℝ) → ℝ) := by
  unfold μ
  exact (continuous_const.mul (continuous_const.max continuous_norm)).inv₀ fun w =>
    (mul_pos two_pos (lt_max_of_lt_left one_pos)).ne'

/-- The configuration `(μ w • w, 0)` with difference vector `μ w • w`. -/
def conf (w : Fin q₀ → Fin s → ℝ) : Fin (q₀ + 1) → Fin s → ℝ :=
  Fin.snoc (fun j => μ w • w j) 0

theorem diffs_conf (w : Fin q₀ → Fin s → ℝ) : diffs (conf w) = μ w • w := by
  funext j
  simp [diffs, conf]

theorem continuous_conf : Continuous (conf : (Fin q₀ → Fin s → ℝ) → _) := by
  refine continuous_pi fun i => ?_
  induction i using Fin.lastCases with
  | last => simp only [conf, Fin.snoc_last]; exact continuous_const
  | cast j =>
    simp only [conf, Fin.snoc_castSucc]
    exact continuous_μ.smul (continuous_apply j)

theorem conf_mem_cube (w : Fin q₀ → Fin s → ℝ) (i : Fin (q₀ + 1)) : conf w i ∈ R2.Cube s := by
  rw [R2.Cube, mem_closedBall_zero_iff]
  induction i using Fin.lastCases with
  | last => simp [conf]
  | cast j =>
    simp only [conf, Fin.snoc_castSucc, norm_smul, Real.norm_eq_abs, abs_of_pos (μ_pos w)]
    calc μ w * ‖w j‖ ≤ μ w * ‖w‖ := by
          gcongr
          · exact (μ_pos w).le
          · exact norm_le_pi_norm w j
      _ ≤ 1 / 2 := μ_mul_norm_le w
      _ ≤ 1 := by norm_num

/-- **Lemma Y_r.** If `f` maps the sphere into the off-diagonal of the cube and its difference
vector extends over the ball into `ℝ^{q₀ s} − 0`, then `f` extends over the ball into the
off-diagonal of the cube. -/
theorem exists_offDiag_of_diffs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Fin (q₀ + 1) → Fin s → ℝ} (hf : ContinuousOn f (sphere 0 1))
    (hfm : MapsTo f (sphere 0 1) (OffDiag (q₀ + 1) s (R2.Cube s)))
    {Φ : E → Fin q₀ → Fin s → ℝ} (hΦc : ContinuousOn Φ (closedBall 0 1))
    (hΦ0 : MapsTo Φ (closedBall 0 1) {0}ᶜ) (hΦb : ∀ x ∈ sphere (0 : E) 1, Φ x = diffs (f x)) :
    ∃ G : E → Fin (q₀ + 1) → Fin s → ℝ, ContinuousOn G (closedBall 0 1) ∧
      MapsTo G (closedBall 0 1) (OffDiag (q₀ + 1) s (R2.Cube s)) ∧ EqOn G f (sphere 0 1) := by
  -- `conf ∘ Φ` on the ball
  have hf₀c : ContinuousOn (fun x => conf (Φ x)) (closedBall 0 1) :=
    continuous_conf.comp_continuousOn hΦc
  have hconf : ∀ w : Fin q₀ → Fin s → ℝ, w ≠ 0 → conf w ∈ OffDiag (q₀ + 1) s (R2.Cube s) :=
    fun w hw => mem_offDiag_iff.2 ⟨conf_mem_cube w, by
      rw [diffs_conf]; exact smul_ne_zero (μ_pos w).ne' hw⟩
  have hf₀m : MapsTo (fun x => conf (Φ x)) (closedBall 0 1) (OffDiag (q₀ + 1) s (R2.Cube s)) :=
    fun x hx => hconf _ (hΦ0 hx)
  -- the straight line from `conf ∘ Φ` to `f` on the sphere
  set H : ℝ → E → Fin (q₀ + 1) → Fin s → ℝ := fun t x => (1 - t) • conf (Φ x) + t • f x with hH
  have hHc : ContinuousOn (fun p : ℝ × E => H p.1 p.2) (Icc 0 1 ×ˢ sphere 0 1) := by
    have h1 : ContinuousOn (fun p : ℝ × E => conf (Φ p.2)) (Icc 0 1 ×ˢ sphere 0 1) :=
      hf₀c.comp continuous_snd.continuousOn fun p hp => sphere_subset_closedBall hp.2
    have h2 : ContinuousOn (fun p : ℝ × E => f p.2) (Icc 0 1 ×ˢ sphere 0 1) :=
      hf.comp continuous_snd.continuousOn fun p hp => hp.2
    have t1 : ContinuousOn (fun p : ℝ × E => (1 - p.1) • conf (Φ p.2)) (Icc 0 1 ×ˢ sphere 0 1) :=
      (continuous_const.sub continuous_fst).continuousOn.smul h1
    have t2 : ContinuousOn (fun p : ℝ × E => p.1 • f p.2) (Icc 0 1 ×ˢ sphere 0 1) :=
      continuous_fst.continuousOn.smul h2
    exact t1.add t2
  have hHm : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (H t) (sphere 0 1) (OffDiag (q₀ + 1) s (R2.Cube s)) := by
    intro t ht x hx
    obtain ⟨hfB, hfd⟩ := mem_offDiag_iff.1 (hfm hx)
    have hw : Φ x ≠ 0 := hΦ0 (sphere_subset_closedBall hx)
    refine mem_offDiag_iff.2 ⟨fun i => ?_, ?_⟩
    · exact (convex_closedBall (0 : Fin s → ℝ) 1) (conf_mem_cube _ i) (hfB i)
        (by linarith [ht.2]) ht.1 (by ring)
    · have hd : diffs (H t x) = ((1 - t) * μ (Φ x) + t) • Φ x := by
        have e1 : diffs (H t x) = (1 - t) • diffs (conf (Φ x)) + t • diffs (f x) := by
          funext j
          simp only [diffs, hH, Pi.add_apply, Pi.smul_apply]
          module
        rw [e1, diffs_conf, ← hΦb x hx, smul_smul, ← add_smul]
      rw [hd]
      refine smul_ne_zero ?_ hw
      have := μ_pos (Φ x)
      rcases ht.1.lt_or_eq with h0 | h0
      · nlinarith [ht.2]
      · rw [← h0]; simp [this.ne']
  have hH0 : EqOn (H 0) (fun x => conf (Φ x)) (sphere 0 1) := fun x _ => by
    simp [hH]
  obtain ⟨G, hGc, hGm, -, hGb⟩ := R2.exists_hep_ball hf₀c hf₀m hHc hHm hH0
  refine ⟨G 1, ?_, hGm 1 ⟨zero_le_one, le_rfl⟩, fun x hx => ?_⟩
  · exact hGc.comp (f := fun x : E => ((1 : ℝ), x)) (Continuous.continuousOn (by fun_prop))
      fun x hx => ⟨⟨zero_le_one, le_rfl⟩, hx⟩
  · rw [hGb 1 ⟨zero_le_one, le_rfl⟩ hx]
    simp [hH]

end TopComb.MW.L4
