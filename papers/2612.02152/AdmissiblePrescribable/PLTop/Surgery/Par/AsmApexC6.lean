module

public import AdmissiblePrescribable.PLTop.Surgery.Par.AsmApex

@[expose] public section

/-!
# C1♭ assembly: the clause-6 data of the apex step

`SBox.Pre.exists_pre_apex_c6`: `exists_pre_apex` together with `Pre.C6OK` (the slab turn itself is
chosen later, by `exists_slab_C6` in `late_clause6`). The path apex `cg` is the midpoint
(`q = d − 2`) or close to it (`q ≤ d − 3`), which gives
* `L_GX (cg − v_X) ∉ V_X`, `L_GY (cg − v_Y) ∉ V_Y` (weak (a⁺): `L_GX (v_Y − v_X) ∉ V_X`, an open
  condition at the midpoint);
* `G(apexPath s) ∉ Q` for `s ∈ (0, 1)`: near the ends `G` is affine and `Q ⊆ X + V_X`, in the
  middle the path is uniformly close to `[v_X, v_Y]`, whose image misses `Q` (`hP2`) at a positive
  distance.
-/

noncomputable section

open Set Filter Topology Metric

namespace AdmissiblePrescribable

namespace SBox

namespace Pre

/-- Near an end, the bent path is `v + a • (cg − v)` with small `a`. -/
theorem apexPath_lo {q : ℕ} (a c b : Fin q → ℝ) {s : ℝ} (hs : s ≤ 1 / 2) :
    apexPath a c b s = a + (2 * s) • (c - a) := by
  unfold apexPath
  split_ifs with h
  · rw [S5.lineMap_eq_add]
  · exact absurd hs h

theorem apexPath_hi {q : ℕ} (a c b : Fin q → ℝ) {s : ℝ} (hs : 1 / 2 < s) :
    apexPath a c b s = b + (2 - 2 * s) • (c - b) := by
  unfold apexPath
  split_ifs with h
  · exact absurd h (not_le.2 hs)
  · rw [S5.lineMap_eq_add']; congr 2; ring

set_option maxHeartbeats 1000000 in
/-- **The clause-6 data.** -/
theorem exists_pre_apex_c6 {d p q k : ℕ} (H : ConeHyp d p q k) :
    ∃ P : Pre k (d - q - 1) q d p, P.Fits H ∧ P.C6OK H ∧ ∃ c' δ, P.ApexOK H c' δ := by
  classical
  obtain ⟨VX, -, hVXF, hQVX, hvVX⟩ := H.hVX
  obtain ⟨VY, -, hVYF, hQVY, hvVY⟩ := H.hVY
  set mid := midpoint ℝ H.vX H.vY
  have hGc : ContinuousOn H.G (unitCube q) := H.hG.continuousOn
  have hsegGi : segment ℝ H.vX H.vY ⊆ interior (unitCube q) :=
    (convex_unitCube q).interior.segment_subset H.hvX H.hvY
  have hVXc : IsClosed (VX : Set (Fin d → ℝ)) := VX.isClosed_of_finiteDimensional
  have hVYc : IsClosed (VY : Set (Fin d → ℝ)) := VY.isClosed_of_finiteDimensional
  -- the subspace conditions are open at the midpoint
  have hmidX : H.AGX.linear (mid - H.vX) ∉ VX := by
    intro h
    apply hvVX
    have : H.vY - H.vX = (2 : ℝ) • (mid - H.vX) := by
      simp only [mid, midpoint_eq_smul_add, invOf_eq_inv]; module
    rw [this, map_smul]; exact VX.smul_mem _ h
  have hmidY : H.AGY.linear (mid - H.vY) ∉ VY := by
    intro h
    apply hvVY
    have : H.vY - H.vX = (-2 : ℝ) • (mid - H.vY) := by
      simp only [mid, midpoint_eq_smul_add, invOf_eq_inv]; module
    rw [this, map_smul]; exact VY.smul_mem _ h
  obtain ⟨ε₁, hε₁, hε₁'⟩ := Metric.isOpen_iff.1 (hVXc.isOpen_compl.preimage
    ((AffineMap.continuous_of_finiteDimensional H.AGX.linear.toAffineMap).comp
      (continuous_id.sub continuous_const) : Continuous fun c => H.AGX.linear (c - H.vX)))
    mid hmidX
  obtain ⟨ε₂, hε₂, hε₂'⟩ := Metric.isOpen_iff.1 (hVYc.isOpen_compl.preimage
    ((AffineMap.continuous_of_finiteDimensional H.AGY.linear.toAffineMap).comp
      (continuous_id.sub continuous_const) : Continuous fun c => H.AGY.linear (c - H.vY)))
    mid hmidY
  -- the affine balls at the ends, mapped into the `ρ`-balls
  have hself : ∀ Z : Fin d → ℝ, dist Z Z < H.ρ := fun Z => by rw [dist_self]; exact H.hρ
  have hAX := H.hAGX _ (interior_subset H.hvX) (by rw [H.hGX]; exact hself _)
  have hAY := H.hAGY _ (interior_subset H.hvY) (by rw [H.hGY]; exact hself _)
  have hAX0 : H.AGX H.vX = H.X := hAX.self_of_nhds ▸ H.hGX
  have hAY0 : H.AGY H.vY = H.Y := hAY.self_of_nhds ▸ H.hGY
  obtain ⟨σX₁, hσX₁, hσX₁'⟩ := Metric.eventually_nhds_iff_ball.1 hAX
  obtain ⟨σY₁, hσY₁, hσY₁'⟩ := Metric.eventually_nhds_iff_ball.1 hAY
  obtain ⟨σX₂, hσX₂, hσX₂'⟩ := Metric.continuousAt_iff.1
    (H.AGX.linear.continuous_of_finiteDimensional.continuousAt (x := 0)) H.ρ H.hρ
  obtain ⟨σY₂, hσY₂, hσY₂'⟩ := Metric.continuousAt_iff.1
    (H.AGY.linear.continuous_of_finiteDimensional.continuousAt (x := 0)) H.ρ H.hρ
  set σ := min (min σX₁ σY₁) (min σX₂ σY₂)
  have hσ : 0 < σ := lt_min (lt_min hσX₁ hσY₁) (lt_min hσX₂ hσY₂)
  set M₀ := ‖mid - H.vX‖ + ‖mid - H.vY‖ + 1
  have hM₀ : 0 < M₀ := by positivity
  set s₀ := min (1 / 4) (σ / (4 * M₀))
  have hs₀ : 0 < s₀ := lt_min (by norm_num) (by positivity)
  have hs₀4 : s₀ ≤ 1 / 4 := min_le_left _ _
  -- the middle of the segment is at positive distance from `Q`
  have hlseg : ∀ s ∈ Icc (0 : ℝ) 1, AffineMap.lineMap H.vX H.vY s ∈ segment ℝ H.vX H.vY :=
    fun s hs => by rw [segment_eq_image_lineMap]; exact ⟨s, hs, rfl⟩
  set Kmid := (fun s => H.G (AffineMap.lineMap H.vX H.vY s)) '' Icc s₀ (1 - s₀)
  have hKmid : IsCompact Kmid := isCompact_Icc.image_of_continuousOn
    (hGc.comp (AffineMap.continuous_of_finiteDimensional
      (AffineMap.lineMap H.vX H.vY : ℝ →ᵃ[ℝ] _)).continuousOn
      (fun s hs => interior_subset (hsegGi (hlseg s ⟨hs₀.le.trans hs.1,
        hs.2.trans (by linarith)⟩))))
  obtain ⟨m, hm, hmQ⟩ := S5.exists_pos_dist_of_disjoint hKmid H.hQc.isClosed (by
    rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ hQ
    have hP2 := H.hP2
    refine (Set.eq_empty_iff_forall_notMem.1 hP2) _ ⟨⟨_, ?_, rfl⟩, hQ⟩
    rw [openSegment_eq_image_lineMap]
    exact ⟨s, ⟨hs₀.trans_le hs.1, hs.2.trans_lt (by linarith)⟩, rfl⟩)
  obtain ⟨η, hη, hηu⟩ := exists_unif (isCompact_unitCube q) hGc (ε := m) hm
  obtain ⟨θc, hθc, hθcI⟩ :=
    exists_thick (S5.isCompact_segment_fin H.vX H.vY) isOpen_interior hsegGi
  set εg' := min (min ε₁ ε₂) (min (min η θc) 1)
  have hεg' : 0 < εg' := lt_min (lt_min hε₁ hε₂) (lt_min (lt_min hη hθc) one_pos)
  obtain ⟨P, hP, hcg, hapex⟩ := exists_pre_apex_gen H hεg'
  have hcgd : dist P.cg mid < εg' := by
    rcases hcg with h | h
    · rw [h, dist_self]; exact hεg'
    · exact h
  refine ⟨P, hP, ⟨?_⟩, hapex⟩
  have hcgX : H.AGX.linear (P.cg - H.vX) ∉ VX :=
    hε₁' (lt_of_lt_of_le hcgd ((min_le_left _ _).trans (min_le_left _ _)))
  have hcgY : H.AGY.linear (P.cg - H.vY) ∉ VY :=
    hε₂' (lt_of_lt_of_le hcgd ((min_le_left _ _).trans (min_le_right _ _)))
  have hcg1 : dist P.cg mid < 1 := lt_of_lt_of_le hcgd ((min_le_right _ _).trans (min_le_right _ _))
  have hgX : P.LGX (P.cg - P.vX) ∉ VX := by rw [hP.LGX, hP.vX]; exact hcgX
  have hgY : P.LGY (P.cg - P.vY) ∉ VY := by rw [hP.LGY, hP.vY]; exact hcgY
  refine ⟨VX, VY, hQVX, hQVY, by rw [hP.LFX]; exact hVXF, by rw [hP.LFY]; exact hVYF, hgX, hgY, ?_⟩
  -- the path misses `Q`
  intro s hs hsQ
  rw [hP.G, hP.vX, hP.vY] at hsQ
  have hnX : ‖P.cg - H.vX‖ < M₀ := by
    calc ‖P.cg - H.vX‖ = ‖(P.cg - mid) + (mid - H.vX)‖ := by congr 1; abel
      _ ≤ ‖P.cg - mid‖ + ‖mid - H.vX‖ := norm_add_le _ _
      _ < M₀ := by rw [← dist_eq_norm]; simp only [M₀]; linarith [norm_nonneg (mid - H.vY)]
  have hnY : ‖P.cg - H.vY‖ < M₀ := by
    calc ‖P.cg - H.vY‖ = ‖(P.cg - mid) + (mid - H.vY)‖ := by congr 1; abel
      _ ≤ ‖P.cg - mid‖ + ‖mid - H.vY‖ := norm_add_le _ _
      _ < M₀ := by rw [← dist_eq_norm]; simp only [M₀]; linarith [norm_nonneg (mid - H.vX)]
  have hs₀M : s₀ * M₀ ≤ σ / 4 := by
    have := min_le_right (1 / 4 : ℝ) (σ / (4 * M₀))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  rcases le_or_gt s s₀ with hsl | hsl
  · -- near `X`
    rw [apexPath_lo _ _ _ (by linarith)] at hsQ
    set w := (2 * s) • (P.cg - H.vX)
    have hw : ‖w‖ < σ := by
      simp only [w]
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hs.1])]
      nlinarith [norm_nonneg (P.cg - H.vX), hs.1]
    have hw1 : ‖w‖ < σX₁ := lt_of_lt_of_le hw ((min_le_left _ _).trans (min_le_left _ _))
    have hw2 : ‖w‖ < σX₂ := lt_of_lt_of_le hw ((min_le_right _ _).trans (min_le_left _ _))
    have hmb : H.vX + w ∈ ball H.vX σX₁ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hw1
    have hGw : H.G (H.vX + w) = H.X + H.AGX.linear w := by
      rw [hσX₁' _ hmb, S5.Loc.A_apply, hAX0]
    have hd : dist (H.G (H.vX + w)) H.X < H.ρ := by
      rw [hGw, dist_eq_norm, add_sub_cancel_left]
      have hw0 : dist w 0 < σX₂ := by rw [dist_zero_right]; exact hw2
      have := hσX₂' hw0
      rwa [map_zero, dist_zero_right] at this
    have hin := hQVX _ hsQ hd
    rw [hGw, add_sub_cancel_left] at hin
    apply hcgX
    have h2s : (2 * s) ≠ 0 := by linarith [hs.1]
    have := VX.smul_mem (2 * s)⁻¹ hin
    rwa [show w = (2 * s) • (P.cg - H.vX) from rfl, map_smul, smul_smul, inv_mul_cancel₀ h2s,
      one_smul] at this
  rcases le_or_gt (1 - s₀) s with hsh | hsh
  · -- near `Y`
    rw [apexPath_hi _ _ _ (by linarith)] at hsQ
    set w := (2 - 2 * s) • (P.cg - H.vY)
    have hw : ‖w‖ < σ := by
      simp only [w]
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hs.2])]
      nlinarith [norm_nonneg (P.cg - H.vY), hs.2]
    have hw1 : ‖w‖ < σY₁ := lt_of_lt_of_le hw ((min_le_left _ _).trans (min_le_right _ _))
    have hw2 : ‖w‖ < σY₂ := lt_of_lt_of_le hw ((min_le_right _ _).trans (min_le_right _ _))
    have hmb : H.vY + w ∈ ball H.vY σY₁ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hw1
    have hGw : H.G (H.vY + w) = H.Y + H.AGY.linear w := by
      rw [hσY₁' _ hmb, S5.Loc.A_apply, hAY0]
    have hd : dist (H.G (H.vY + w)) H.Y < H.ρ := by
      rw [hGw, dist_eq_norm, add_sub_cancel_left]
      have hw0 : dist w 0 < σY₂ := by rw [dist_zero_right]; exact hw2
      have := hσY₂' hw0
      rwa [map_zero, dist_zero_right] at this
    have hin := hQVY _ hsQ hd
    rw [hGw, add_sub_cancel_left] at hin
    apply hcgY
    have h2s : (2 - 2 * s) ≠ 0 := by linarith [hs.2]
    have := VY.smul_mem (2 - 2 * s)⁻¹ hin
    rwa [show w = (2 - 2 * s) • (P.cg - H.vY) from rfl, map_smul, smul_smul, inv_mul_cancel₀ h2s,
      one_smul] at this
  · -- the middle
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
    have hap : dist (apexPath H.vX P.cg H.vY s) (AffineMap.lineMap H.vX H.vY s) < min η θc := by
      refine (dist_apexPath_le _ _ _ hsI).trans_lt ?_
      rw [← dist_eq_norm]
      exact lt_of_lt_of_le hcgd ((min_le_right _ _).trans (min_le_left _ _))
    have hain : apexPath H.vX P.cg H.vY s ∈ unitCube q :=
      interior_subset (hθcI _ _ (hlseg s hsI) (hap.trans_le (min_le_right _ _)))
    have hG := hηu _ hain _ (interior_subset (hsegGi (hlseg s hsI)))
      (hap.trans_le (min_le_left _ _))
    have := hmQ _ ⟨s, ⟨hsl.le, hsh.le⟩, rfl⟩ _ hsQ
    rw [dist_comm] at this
    linarith

end Pre

end SBox

end AdmissiblePrescribable
