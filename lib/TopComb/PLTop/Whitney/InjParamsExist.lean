module

public import TopComb.PLTop.Whitney.InjSweep
public import TopComb.PLTop.Whitney.Proof

@[expose] public section

/-!
# The scale of the core exists

`InjSetup.exists_params`: for the data `InjSetup` of the injective Whitney move
(`PLTop/Whitney/InjSetup.lean`) a scale `InjParams` exists: the planar width `x₁` and the slab
thickness `M` are chosen small (the distance `δ` from the middle of the slab curve to the points of
`F` is positive by compactness, the thin slab is injective by `exists_thin_slab`). With
`InjParams.exists_move` (`PLTop/Whitney/InjSweep.lean`) this gives `InjSetup.exists_move`: the
injective move from the data alone.
-/

noncomputable section

open Set Metric Matrix

namespace TopComb

namespace InjMove

namespace InjSetup

variable {d p' q : ℕ} (S : InjSetup d p' q)

/-- **A scale for the core exists.** -/
theorem exists_params : Nonempty (InjParams S) := by
  set gg := ‖S.AG₀ *ᵥ S.u₀‖ + ‖S.AG₁ *ᵥ S.u₁‖ with hgg
  set nn := ‖S.P₀ *ᵥ e₀ p'‖ + ‖S.P₁ *ᵥ e₀ p'‖ with hnn
  have hgg0 : 0 ≤ gg := by positivity
  have hnn0 : 0 ≤ nn := by positivity
  have hL := S.hL
  have hη := S.hη
  have hδh := S.hδh
  -- the planar width
  set x₁ := min (min S.xX (1 / 4)) (min (S.η / (4 * (gg + 1))) (S.δh / (32 * (gg + 1))))
    with hx₁
  have hx₁0 : 0 < x₁ := lt_min (lt_min S.hxX (by norm_num)) (lt_min (by positivity)
    (by positivity))
  have hx₁X : x₁ ≤ S.xX := (min_le_left _ _).trans (min_le_left _ _)
  have hx₁4 : x₁ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hx₁a : x₁ ≤ S.η / (4 * (gg + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hx₁b : x₁ ≤ S.δh / (32 * (gg + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hx₁η : x₁ * gg < S.η / 2 := by
    have : x₁ * (gg + 1) ≤ S.η / 4 := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (gg + 1))] at hx₁a; nlinarith
    nlinarith
  have hx₁h : x₁ * gg < S.δh / 16 := by
    have : x₁ * (gg + 1) ≤ S.δh / 32 := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 32 * (gg + 1))] at hx₁b; nlinarith
    nlinarith
  -- the distance of the middle of the slab curve to the points of `F`
  have hFA : IsClosed (S.F '' S.A) := (S.hA.image_of_continuousOn S.hFc).isClosed
  have hFne : (S.F '' S.A).Nonempty :=
    ⟨_, S.χ (0, 0), (S.hχA 0 ⟨by linarith [S.hT₀T, S.hT₀], by linarith [S.hT₀T, S.hT₀]⟩ 0
      (mem_closedBall_self S.hε₁.le)).1, rfl⟩
  have hsub : Icc x₁ (1 - x₁) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hx₁0.le (by linarith)
  obtain ⟨δ, hδ, hδle⟩ := exists_pos_le_of_isCompact (isCompact_Icc (a := x₁) (b := 1 - x₁))
    (((continuous_infDist_pt _).comp_continuousOn S.hβc).mono hsub)
    (fun x hx => (hFA.notMem_iff_infDist_pos hFne).1 (S.hβF x ⟨by linarith [hx.1],
      by linarith [hx.2]⟩))
  -- the thin slab
  obtain ⟨M₀, hM₀, hinj⟩ := exists_thin_slab S.hβc S.hβi S.hNL S.hNb S.hρS S.hCS S.hsec
    (norm_e₀ p')
  obtain ⟨M, hM, hMl⟩ := exists_small [x₁, S.T₀, S.r₀, M₀, S.η / (4 * (nn + 1)),
    δ / (2 * (S.L + 1)), S.δh / (32 * (S.L + 1)), 1 / (8 * (S.CS + 1) * (S.L + 1))]
    (by
      have := S.hT₀; have := S.hr₀; have := S.hCS
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> positivity)
  have h1 : M < x₁ := hMl _ (by simp)
  have h2 : M < S.T₀ := hMl _ (by simp)
  have h3 : M < S.r₀ := hMl _ (by simp)
  have h4 : M < M₀ := hMl _ (by simp)
  have h5 : M < S.η / (4 * (nn + 1)) := hMl _ (by simp)
  have h6 : M < δ / (2 * (S.L + 1)) := hMl _ (by simp)
  have h7 : M < S.δh / (32 * (S.L + 1)) := hMl _ (by simp)
  have h8 : M < 1 / (8 * (S.CS + 1) * (S.L + 1)) := hMl _ (by simp)
  have hCS := S.hCS
  refine ⟨⟨x₁, M, δ, hx₁0, hx₁X, hx₁4, hx₁η, hx₁h, hδ, fun x hx w hw => (hδle x hx).trans
    (infDist_le_dist_of_mem hw), hM, h1.le, h2.le, h3.le,
    hinj.mono (prod_mono le_rfl (Icc_subset_Icc (by linarith) (by linarith))), ?_, ?_, ?_, ?_⟩⟩
  · rw [lt_div_iff₀ (by positivity)] at h5; nlinarith
  · rw [lt_div_iff₀ (by positivity)] at h6; nlinarith
  · rw [lt_div_iff₀ (by positivity)] at h7; nlinarith
  · rw [lt_div_iff₀ (by positivity)] at h8; nlinarith

/-- **The injective move from the data.** -/
theorem exists_move : ∃ F' : (Fin (p' + 1) → ℝ) → Fin d → ℝ,
    ContinuousOn F' S.A ∧ InjOn F' S.A ∧ (∀ u ∈ S.A, S.h (S.F u) = 0 → F' u = S.F u) ∧
    (∀ u ∈ S.A, S.h (F' u) ≤ 0) ∧ (∀ u ∈ S.A, ∀ v ∈ S.K, F' u ≠ S.G v) :=
  (S.exists_params.some).exists_move

end InjSetup

end InjMove

end TopComb
