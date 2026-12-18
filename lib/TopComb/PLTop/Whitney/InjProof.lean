module

public import TopComb.PLTop.Whitney.InjParamsExist
public import TopComb.PLTop.Whitney.InjStatement
public import TopComb.PLTop.Whitney.FBoxEnds
public import TopComb.PLTop.Whitney.Slab
public import TopComb.PLTop.Whitney.SlabArc
public import TopComb.PLTop.Whitney.Cells

@[expose] public section

/-!
# The proof of the injective Whitney move: `whitneyConeInj : WhitneyConeInj d`

The hypotheses of `WhitneyConeInj` (`PLTop/Whitney/InjStatement.lean`) give the data `InjSetup`
of the injective move (`PLTop/Whitney/InjSetup.lean`), with `p = p' + 1`, `A = b_F`, `K = b_G`:

1. the cone over the Whitney circle and its margin `δh` in `{h < 0}` (as in `whitneyCone`);
2. the open set `U = O_F ∩` (a thickening of `[u_X, u_Y]`), so that the core arc of the box of `F`
   stays within `δh / 8` of the Whitney circle (uniform continuity of `F`);
3. the box of `F` with its end frames, `exists_fbox_ends` (`PLTop/Whitney/FBoxEnds.lean`), which
   also gives the transversality of the core arc, its Lipschitz constant, the continuity of the
   chart and the piecewise affine core arc;
4. the slab along `G` with these end frames, `exists_slab` (`PLTop/Whitney/Slab.lean`), whose
   curve `β = G ∘ apexPath` is injective, piecewise affine, affine near its ends and misses
   `F(b_F)` off its ends;
5. the local sheets of `F(b_F)` at `X` and `Y` (`exists_sheet`, `PLTop/Whitney/SlabArc.lean`) and
   the Lipschitz constants and bounds of `F`, `G` and of the box frame.

`InjSetup.exists_move` (`PLTop/Whitney/InjParamsExist.lean`) then gives the moved sheet. With
`whitneyMoveCells_of_whitneyConeInj` (`PLTop/Whitney/Cells.lean`) this proves the Whitney move for
two embedded cells, `whitneyMoveCells : WhitneyMoveCells d`.
-/

noncomputable section

open Set Filter Topology Metric Matrix Module

namespace TopComb

namespace InjMove

/-- A linear map bounded on a ball is bounded with the scaled constant. -/
theorem norm_linearMap_le_of_ball {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (f : E →ₗ[ℝ] W) {ε B : ℝ} (hε : 0 < ε)
    (h : ∀ w, ‖w‖ ≤ ε → ‖f w‖ ≤ B) (w : E) : ‖f w‖ ≤ B / ε * ‖w‖ := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hw' : ‖(ε / ‖w‖) • w‖ ≤ ε := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_cancel₀ _ hn.ne']
  have h1 := h _ hw'
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ hε]
  calc ‖f w‖ * ε = (ε / ‖w‖ * ‖f w‖) * ‖w‖ := by field_simp
    _ ≤ B * ‖w‖ := by gcongr

variable {q : ℕ}

/-- The two-segment path with its apex near the midpoint is injective. -/
theorem apexPath_injOn {a c b : Fin q → ℝ} (hab : a ≠ b)
    (hc : ‖c - midpoint ℝ a b‖ ≤ ‖b - a‖ / 4) : InjOn (apexPath a c b) (Icc 0 1) := by
  have hba : 0 < ‖b - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hab.symm)
  have key : ∀ s s' : ℝ, s ≤ s' → apexPath a c b s = apexPath a c b s' → s = s' := by
    intro s s' hss he
    obtain ⟨θ, hθ, he'⟩ := apexPath_sub a c b hss
    rw [he, sub_self] at he'
    have hm := norm_apexPath_dir_ge hc hθ
    rcases smul_eq_zero.1 he'.symm with h0 | h0
    · linarith
    · rw [h0, norm_zero] at hm; linarith
  intro s _ s' _ he
  rcases le_total s s' with h | h
  · exact key s s' h he
  · exact (key s' s h he.symm).symm

theorem apex_ne_left {a c b : Fin q → ℝ} (hab : a ≠ b)
    (hc : ‖c - midpoint ℝ a b‖ ≤ ‖b - a‖ / 4) : c ≠ a := by
  rintro rfl
  have h1 : ‖c - midpoint ℝ c b‖ = ‖b - c‖ / 2 := by
    rw [← dist_eq_norm, dist_left_midpoint, Real.norm_two, dist_comm, dist_eq_norm]; ring
  have hba : 0 < ‖b - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hab.symm)
  linarith

theorem apex_ne_right {a c b : Fin q → ℝ} (hab : a ≠ b)
    (hc : ‖c - midpoint ℝ a b‖ ≤ ‖b - a‖ / 4) : c ≠ b := by
  rintro rfl
  have h1 : ‖c - midpoint ℝ a c‖ = ‖c - a‖ / 2 := by
    rw [← dist_eq_norm, dist_right_midpoint, Real.norm_two, dist_eq_norm, norm_sub_rev]; ring
  have hba : 0 < ‖c - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hab.symm)
  linarith

end InjMove

open InjMove

set_option maxHeartbeats 1600000 in
/-- **The injective Whitney move** (`WhitneyConeInj`). -/
theorem whitneyConeInj (d : ℕ) : WhitneyConeInj d := by
  intro p q hpd hpq hqd h hh F G hF hFinj hG hGinj X Y hXY uX uY vX vY huX huY hvX hvY
    hFX hFY hGX hGY hmeet AFX AFY AGX AGY hAFX hAFY hAGX hAGY htX htY hsign c hcone
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  have hp' : 2 ≤ p' := by omega
  have hq3 : 3 ≤ q := by omega
  have hhc : Continuous h := continuousOn_univ.1 hh.continuousOn
  have hFc : ContinuousOn F (unitCube (p' + 1)) := hF.continuousOn
  have hGc : ContinuousOn G (unitCube q) := hG.continuousOn
  have huXc : uX ∈ unitCube (p' + 1) := interior_subset huX
  have huYc : uY ∈ unitCube (p' + 1) := interior_subset huY
  have hvXc : vX ∈ unitCube q := interior_subset hvX
  have hvYc : vY ∈ unitCube q := interior_subset hvY
  -- the cone over the Whitney circle and its margin in `{h < 0}`
  set Λ : Set (Fin d → ℝ) := F '' segment ℝ uX uY ∪ G '' segment ℝ vX vY with hΛdef
  have hsegF : segment ℝ uX uY ⊆ unitCube (p' + 1) := (convex_unitCube _).segment_subset huXc huYc
  have hsegG : segment ℝ vX vY ⊆ unitCube q := (convex_unitCube _).segment_subset hvXc hvYc
  have hΛ : IsCompact Λ :=
    ((isCompact_segment' uX uY).image_of_continuousOn (hFc.mono hsegF)).union
      ((isCompact_segment' vX vY).image_of_continuousOn (hGc.mono hsegG))
  have hΛZ : Λ ⊆ coneOver c Λ := subset_coneOver c Λ
  obtain ⟨δh, hδh, hZh⟩ := exists_thick (isCompact_coneOver c hΛ)
    (isOpen_lt hhc continuous_const) hcone
  have hXΛ : X ∈ Λ := .inl ⟨uX, left_mem_segment ℝ uX uY, hFX⟩
  have hYΛ : Y ∈ Λ := .inl ⟨uY, right_mem_segment ℝ uX uY, hFY⟩
  have hhΛ : ∀ w ∈ Λ, h w < 0 := fun w hw => hcone (hΛZ hw)
  -- `b_F` and `b_G`
  set bF : Set (Fin (p' + 1) → ℝ) := {u | u ∈ unitCube (p' + 1) ∧ h (F u) ≤ 0} with hbFdef
  set bG : Set (Fin q → ℝ) := {v | v ∈ unitCube q ∧ h (G v) ≤ 0} with hbGdef
  have hbFc : bF ⊆ unitCube (p' + 1) := fun u hu => hu.1
  have hbGc : bG ⊆ unitCube q := fun v hv => hv.1
  have hbF : IsCompact bF := by
    refine (isCompact_unitCube _).of_isClosed_subset ?_ hbFc
    exact (hhc.comp_continuousOn hFc).preimage_isClosed_of_isClosed
      (isCompact_unitCube _).isClosed isClosed_Iic
  have hbG : IsCompact bG := by
    refine (isCompact_unitCube q).of_isClosed_subset ?_ hbGc
    exact (hhc.comp_continuousOn hGc).preimage_isClosed_of_isClosed
      (isCompact_unitCube q).isClosed isClosed_Iic
  have huXb : uX ∈ bF := ⟨huXc, by rw [hFX]; exact (hhΛ X hXΛ).le⟩
  have huYb : uY ∈ bF := ⟨huYc, by rw [hFY]; exact (hhΛ Y hYΛ).le⟩
  -- the open set `U` around `[u_X, u_Y]`
  set OF : Set (Fin (p' + 1) → ℝ) := interior (unitCube (p' + 1)) ∩ (fun u => h (F u)) ⁻¹' Iio 0
    with hOFdef
  have hOF : IsOpen OF := ((hhc.comp_continuousOn hFc).mono interior_subset).isOpen_inter_preimage
    isOpen_interior isOpen_Iio
  have hsegOF : segment ℝ uX uY ⊆ OF := fun u hu =>
    ⟨(convex_unitCube _).interior.segment_subset huX huY hu, hhΛ _ (.inl ⟨u, hu, rfl⟩)⟩
  obtain ⟨θF, hθF, hθFO⟩ := exists_thick (isCompact_segment' uX uY) hOF hsegOF
  obtain ⟨ωF, hωF, hωFu⟩ := exists_unif (isCompact_unitCube (p' + 1)) hFc
    (show 0 < δh / 8 by positivity)
  set U : Set (Fin (p' + 1) → ℝ) := OF ∩ thickening ωF (segment ℝ uX uY) with hUdef
  have hUo : IsOpen U := hOF.inter isOpen_thickening
  have hUI : U ⊆ interior (unitCube (p' + 1)) := fun u hu => hu.1.1
  have hUc : U ⊆ unitCube (p' + 1) := fun u hu => interior_subset hu.1.1
  have hUε : ∀ t ∈ Icc (0 : ℝ) 1, ball (AffineMap.lineMap uX uY t) (min θF ωF) ⊆ U :=
    fun t ht w hw => ⟨hθFO w _ (lineMap_mem_segment' uX uY ht)
      (lt_of_lt_of_le (mem_ball.1 hw) (min_le_left _ _)),
      mem_thickening_iff.2 ⟨_, lineMap_mem_segment' uX uY ht,
        lt_of_lt_of_le (mem_ball.1 hw) (min_le_right _ _)⟩⟩
  -- affine radii
  obtain ⟨ρX, hρX, hρXF⟩ := Metric.eventually_nhds_iff_ball.1 hAFX
  obtain ⟨ρY, hρY, hρYF⟩ := Metric.eventually_nhds_iff_ball.1 hAFY
  obtain ⟨σX, hσX, hσXG⟩ := Metric.eventually_nhds_iff_ball.1 hAGX
  obtain ⟨σY, hσY, hσYG⟩ := Metric.eventually_nhds_iff_ball.1 hAGY
  have huXY : uX ≠ uY := fun he => hXY (by rw [← hFX, ← hFY, he])
  have hvXY : vX ≠ vY := fun he => hXY (by rw [← hGX, ← hGY, he])
  -- the box of `F`
  obtain ⟨Q, cF, ℓ, T, ρ, D, ε₁, T₀, -, -, -, hT, hε₁, hT₀, hT₀T, hdP₀, hdP₁, hbox, hχi, hEX,
      hEY, htr, ⟨Lα, hLα, hαL⟩, hχc, hαPL⟩ :=
    exists_fbox_ends (q := q) hpq (by omega) hF hUo hUI huXY (lt_min hθF hωF) hUε hρX hρY
      hρXF hρYF (AGX := AGX.linear) (AGY := AGY.linear) htX htY hsign
  set P₀ := LinearMap.toMatrix' AFX.linear * consCols ((2 : ℝ) • (cF - uX)) Q * reflM _ 0
    with hP₀
  set P₁ := LinearMap.toMatrix' AFY.linear *
    (bendMat (uY - (2 : ℝ) • cF + uX) ℓ * consCols ((2 : ℝ) • (cF - uX)) Q) with hP₁
  -- the slab along `G`
  set OG : Set (Fin q → ℝ) := interior (unitCube q) ∩ (fun v => h (G v)) ⁻¹' Iio 0 with hOGdef
  have hOG : IsOpen OG := ((hhc.comp_continuousOn hGc).mono interior_subset).isOpen_inter_preimage
    isOpen_interior isOpen_Iio
  have hsegOG : segment ℝ vX vY ⊆ OG := fun v hv =>
    ⟨(convex_unitCube q).interior.segment_subset hvX hvY hv, hhΛ _ (.inr ⟨v, hv, rfl⟩)⟩
  obtain ⟨θG, hθG, hθGO⟩ := exists_thick (isCompact_segment' vX vY) hOG hsegOG
  obtain ⟨ωG, hωG, hωGu⟩ := exists_unif (isCompact_unitCube q) hGc
    (show 0 < δh / 8 by positivity)
  have hUεG : ∀ t ∈ Icc (0 : ℝ) 1, ball (AffineMap.lineMap vX vY t) (min θG ωG) ⊆ OG :=
    fun t ht w hw => hθGO w _ (lineMap_mem_segment' vX vY ht)
      (lt_of_lt_of_le (mem_ball.1 hw) (min_le_left _ _))
  have hOGI : OG ⊆ interior (unitCube q) := inter_subset_left
  have hOGb : OG ⊆ bG := fun v hv => ⟨interior_subset hv.1, le_of_lt hv.2⟩
  set CAX : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ) := ⟨AGX, AGX.continuous_of_finiteDimensional⟩
  set CAY : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ) := ⟨AGY, AGY.continuous_of_finiteDimensional⟩
  obtain ⟨cs, hcs, hcsm, hγU, Nf, ⟨s₀, hs₀, hN0, hN1⟩, ⟨LN, hLN, hNL⟩, ⟨CN, hCN, hNb⟩,
      ⟨r₀, hr₀, hslab⟩, ⟨ρS, hρS, CS, hCS, hsec⟩, hNPL⟩ :=
    InjMove.exists_slab (p := p' + 1) hpq (Nat.succ_pos _) hG hbG hbGc hGinj hOG hOGI hOGb hvXY
      (lt_min hθG hωG) hUεG (Aa := CAX) (Ab := CAY) hσX hσY (fun x hx => hσXG x hx)
      (fun x hx => hσYG x hx) (P₀ := P₀) (P₁ := P₁) hdP₀ hdP₁
  -- the curve of the slab
  have hγinj : InjOn (apexPath vX cs vY) (Icc 0 1) := apexPath_injOn hvXY hcsm
  have hβpl : TauCeti.IsPiecewiseAffineOn (fun s => G (apexPath vX cs vY s)) (Icc 0 1) :=
    hG.comp ((isPL_apexPath vX cs vY).mono (subset_univ _)) fun s hs => (hOGb (hγU s hs)).1
  have hβi : InjOn (fun s => G (apexPath vX cs vY s)) (Icc 0 1) := fun s hs s' hs' he =>
    hγinj hs hs' (hGinj (hOGb (hγU s hs)) (hOGb (hγU s' hs')) he)
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hβF : ∀ x ∈ Ioo (0 : ℝ) 1, G (apexPath vX cs vY x) ∉ F '' bF := by
    rintro x hx ⟨u, hu, he⟩
    have hx' : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
    have hvb := hOGb (hγU x hx')
    rcases hmeet u hu.1 hu.2 _ hvb.1 hvb.2 he with h1 | h1
    · have := hγinj hx' h0I (hGinj hvb (hOGb (hγU 0 h0I))
        (by rw [← he, h1, apexPath_zero, hGX]))
      linarith [hx.1]
    · have := hγinj hx' h1I (hGinj hvb (hOGb (hγU 1 h1I))
        (by rw [← he, h1, apexPath_one, hGY]))
      linarith [hx.2]
  -- the planar ends of the slab
  obtain ⟨xX, hxX, hxXl⟩ := exists_small [s₀, 1 / 2, σX / (2 * ‖cs - vX‖ + 1),
    σY / (2 * ‖cs - vY‖ + 1)]
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro x (rfl | rfl | rfl | rfl) <;> positivity)
  have hxs : xX < s₀ := hxXl _ (by simp)
  have hx2 : xX < 1 / 2 := hxXl _ (by simp)
  have hxσX : xX * (2 * ‖cs - vX‖ + 1) < σX := (lt_div_iff₀ (by positivity)).1 (hxXl _ (by simp))
  have hxσY : xX * (2 * ‖cs - vY‖ + 1) < σY := (lt_div_iff₀ (by positivity)).1 (hxXl _ (by simp))
  have hβX : ∀ x ∈ Icc 0 xX, G (apexPath vX cs vY x) =
      X + x • (LinearMap.toMatrix' AGX.linear *ᵥ ((2 : ℝ) • (cs - vX))) ∧ Nf x = P₀ := by
    intro x hx
    refine ⟨?_, hN0 x (hx.2.trans hxs.le)⟩
    have hlo := apexPath_lo vX cs vY (show x ≤ 1 / 2 by linarith [hx.2])
    have hin : apexPath vX cs vY x ∈ ball vX σX := by
      rw [hlo, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by linarith [hx.1])]
      nlinarith [norm_nonneg (cs - vX), hx.1, hx.2]
    rw [hσXG _ hin, hlo, WallBox.aff_add, ← hσXG vX (mem_ball_self hσX), hGX]
    congr 1
    rw [LinearMap.toMatrix'_mulVec, map_smul, map_smul, smul_smul]
    congr 1; ring
  have hβY : ∀ x ∈ Icc (1 - xX) 1, G (apexPath vX cs vY x) =
      Y + (1 - x) • (LinearMap.toMatrix' AGY.linear *ᵥ ((2 : ℝ) • (cs - vY))) ∧ Nf x = P₁ := by
    intro x hx
    refine ⟨?_, hN1 x (by linarith [hx.1])⟩
    have hhi := apexPath_hi vX cs vY (show 1 / 2 < x by linarith [hx.1])
    have hin : apexPath vX cs vY x ∈ ball vY σY := by
      rw [hhi, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by linarith [hx.2])]
      nlinarith [norm_nonneg (cs - vY), hx.1, hx.2]
    rw [hσYG _ hin, hhi, WallBox.aff_add, ← hσYG vY (mem_ball_self hσY), hGY]
    congr 1
    rw [LinearMap.toMatrix'_mulVec, map_smul, map_smul, smul_smul]
    congr 1; ring
  -- the local sheets of `F(b_F)` at `X` and `Y`
  have hdet₀' : (blk hpq (LinearMap.toMatrix' AFX.linear *
      (consCols ((2 : ℝ) • (cF - uX)) Q * reflM _ 0)) (LinearMap.toMatrix' AGX.linear)).det ≠
        0 := by
    rw [← Matrix.mul_assoc]; exact hdP₀.ne'
  obtain ⟨ηX, hηX, hshX⟩ := InjMove.exists_sheet hpq hbF (hFc.mono hbFc) (hFinj.mono hbFc) huXb
    hρX (A := AFX) hρXF hdet₀'
  obtain ⟨ηY, hηY, hshY⟩ := InjMove.exists_sheet hpq hbF (hFc.mono hbFc) (hFinj.mono hbFc) huYb
    hρY (A := AFY) hρYF (C := bendMat (uY - (2 : ℝ) • cF + uX) ℓ *
      consCols ((2 : ℝ) • (cF - uX)) Q) hdP₁.ne'
  have hFXs : ∀ w ∈ F '' bF, dist w X < min ηX ηY → ∃ z, w = X + P₀ *ᵥ z := by
    intro w hw hd
    rw [← hFX] at hd
    obtain ⟨z, hz⟩ := hshX w hw (hd.trans_le (min_le_left _ _))
    exact ⟨z, by rw [hz, hFX, hP₀]; congr 2; exact (Matrix.mul_assoc _ _ _).symm⟩
  have hFYs : ∀ w ∈ F '' bF, dist w Y < min ηX ηY → ∃ z, w = Y + P₁ *ᵥ z := by
    intro w hw hd
    rw [← hFY] at hd
    obtain ⟨z, hz⟩ := hshY w hw (hd.trans_le (min_le_right _ _))
    exact ⟨z, by rw [hz, hFY]⟩
  -- Lipschitz constants and bounds
  obtain ⟨KF, hKF⟩ := hF.exists_lipschitzOnWith (convex_unitCube _)
  obtain ⟨KG, hKG⟩ := hG.exists_lipschitzOnWith (convex_unitCube _)
  obtain ⟨BF, hBF⟩ := (isCompact_unitCube (p' + 1)).exists_bound_of_continuousOn hFc
  obtain ⟨BG, hBG⟩ := (isCompact_unitCube q).exists_bound_of_continuousOn hGc
  have hBF0 : 0 ≤ BF := (norm_nonneg _).trans (hBF uX huXc)
  have hBG0 : 0 ≤ BG := (norm_nonneg _).trans (hBG vX hvXc)
  have hKF0 : (0 : ℝ) ≤ KF := KF.2
  have hKG0 : (0 : ℝ) ≤ KG := KG.2
  have hDb0 : ∀ t ∈ Icc (-T) (1 + T), ∀ w, ‖D t w‖ ≤ 2 * BF / ε₁ * ‖w‖ := by
    intro t ht
    refine norm_linearMap_le_of_ball (D t) hε₁ fun w hw => ?_
    have hw' : w ∈ closedBall (0 : Fin p' → ℝ) ε₁ := by rwa [mem_closedBall, dist_zero_right]
    have e := (hbox t ht w hw').2
    have h1 := hBF _ (hUc (hbox t ht w hw').1)
    have h2 := hBF _ (hUc (hbox t ht 0 (mem_closedBall_self hε₁.le)).1)
    rw [show D t w = F (fchart uX cF uY ℓ Q ρ t w) - F (fchart uX cF uY ℓ Q ρ t 0) by
      rw [e]; abel]
    exact (norm_sub_le _ _).trans (by linarith)
  have hDc0 : 0 ≤ 2 * BF / ε₁ := by positivity
  set L : ℝ := Lα + 2 * BF / ε₁ + KF + BF + KG + BG + LN + CN with hLdef
  have hL0 : 0 ≤ L := by positivity
  have hLαL : Lα ≤ L := by linarith
  have hDL : 2 * BF / ε₁ ≤ L := by linarith
  have hKFL : (KF : ℝ) ≤ L := by linarith
  have hBFL : BF ≤ L := by linarith
  have hKGL : (KG : ℝ) ≤ L := by linarith
  have hBGL : BG ≤ L := by linarith
  have hLNL : LN ≤ L := by linarith
  have hCNL : CN ≤ L := by linarith
  -- the arc of `F` and the curve of the slab near the Whitney circle
  have hαΛ : ∀ t ∈ Icc (-T) (1 + T), ∃ l ∈ Λ,
      dist (F (fchart uX cF uY ℓ Q ρ t 0)) l < δh / 8 := by
    intro t ht
    have hU := (hbox t ht 0 (mem_closedBall_self hε₁.le)).1
    obtain ⟨u', hu', hd⟩ := mem_thickening_iff.1 hU.2
    exact ⟨F u', .inl ⟨u', hu', rfl⟩, hωFu _ (hUc hU) _ (hsegF hu') hd⟩
  have hβΛ : ∀ x ∈ Icc (0 : ℝ) 1, ∃ l ∈ Λ, dist (G (apexPath vX cs vY x)) l < δh / 8 := by
    intro s hs
    refine ⟨G (AffineMap.lineMap vX vY s), .inr ⟨_, lineMap_mem_segment' vX vY hs, rfl⟩, ?_⟩
    refine hωGu _ (hOGb (hγU s hs)).1 _ (hsegG (lineMap_mem_segment' vX vY hs)) ?_
    exact lt_of_le_of_lt (dist_apexPath_le vX cs vY hs)
      (lt_of_lt_of_le (mem_ball_iff_norm.1 hcs) (min_le_right _ _))
  obtain ⟨r, hr, htr'⟩ := htr (hFinj.mono hUc)
  have hT₀' : 0 < min T₀ (1 / 4) := lt_min hT₀ (by norm_num)
  have hT₀l : min T₀ (1 / 4) ≤ T₀ := min_le_left _ _
  -- the data of the injective move
  let S : InjSetup d p' q :=
    { hpq := hpq
      hp' := hp'
      hq := hq3
      F := F
      A := bF
      G := G
      K := bG
      h := h
      X := X
      Y := Y
      χ := fun x => fchart uX cF uY ℓ Q ρ x.1 x.2
      D := fun t => LinearMap.toContinuousLinearMap (D t)
      T := T
      T₀ := min T₀ (1 / 4)
      ε₁ := ε₁
      P₀ := P₀
      P₁ := P₁
      AG₀ := LinearMap.toMatrix' AGX.linear
      AG₁ := LinearMap.toMatrix' AGY.linear
      u₀ := (2 : ℝ) • (cs - vX)
      u₁ := (2 : ℝ) • (cs - vY)
      β := fun s => G (apexPath vX cs vY s)
      Nf := Nf
      L := L
      xX := xX
      η := min ηX ηY
      r := r
      r₀ := r₀
      ρS := ρS
      CS := CS
      c := c
      Λ := Λ
      δh := δh
      hA := hbF
      hFc := hFc.mono hbFc
      hFi := hFinj.mono hbFc
      hAh := fun u hu => hu.2
      hK := hbG
      hGc := hGc.mono hbGc
      hh := hhc
      hL := hL0
      hFL := fun u hu u' hu' => by
        rw [← dist_eq_norm]
        exact (hKF.dist_le_mul u hu.1 u' hu'.1).trans
          (mul_le_mul_of_nonneg_right hKFL dist_nonneg)
      hFb := fun u hu => (hBF u hu.1).trans hBFL
      hGL := fun v hv v' hv' => by
        rw [← dist_eq_norm]
        exact (hKG.dist_le_mul v hv.1 v' hv'.1).trans
          (mul_le_mul_of_nonneg_right hKGL dist_nonneg)
      hGb := fun v hv => (hBG v hv.1).trans hBGL
      hFG := fun u hu v hv he => hmeet u hu.1 hu.2 v hv.1 hv.2 he
      hT₀ := hT₀'
      hT₀T := hT₀l.trans hT₀T
      hT₀4 := min_le_right _ _
      hε₁ := hε₁
      hχc := hχc.continuousOn
      hχi := hχi
      hχA := fun t ht w hw => by
        have hU := (hbox t ht w hw).1
        exact ⟨⟨hUc hU, hU.1.2.le⟩, hU.1.2⟩
      hFD := fun t ht w hw => (hbox t ht w hw).2
      hEX := fun t ht w hw => by
        rw [← hFX]
        exact hEX t ⟨by linarith [ht.1], by linarith [ht.2]⟩ w hw
      hEY := fun t ht w hw => by
        rw [← hFY]
        exact hEY t ⟨by linarith [ht.1], by linarith [ht.2]⟩ w hw
      hr := hr
      htr := htr'
      hαL := fun t ht t' ht' =>
        ⟨(hαL t ht t' ht').1.trans (mul_le_mul_of_nonneg_right hLαL (abs_nonneg _)),
          fun w => ((hαL t ht t' ht').2 w).trans (by gcongr)⟩
      hDb := fun t ht w => (hDb0 t ht w).trans (mul_le_mul_of_nonneg_right hDL (norm_nonneg _))
      hαPL := affOff_of_pl (by linarith) hαPL
      hη := lt_min hηX hηY
      hFX := hFXs
      hFY := hFYs
      hdet₀ := hdP₀.ne'
      hdet₁ := hdP₁.ne'
      hu₀ := smul_ne_zero two_ne_zero (sub_ne_zero.2 (apex_ne_left hvXY hcsm))
      hu₁ := smul_ne_zero two_ne_zero (sub_ne_zero.2 (apex_ne_right hvXY hcsm))
      hβc := hβpl.continuousOn
      hβi := hβi
      hβK := fun x hx => ⟨_, hOGb (hγU x hx), rfl⟩
      hβF := hβF
      hβPL := affOff_of_pl zero_le_one hβpl
      hxX := hxX
      hβX := hβX
      hβY := hβY
      hNL := fun s s' z => (hNL s s' z).trans (by gcongr)
      hNb := fun s z => (hNb s z).trans (by gcongr)
      hr₀ := hr₀
      hslab := fun x hx z hz hzr ⟨v, hv, he⟩ => hslab x hx z hz hzr v hv he
      hρS := hρS
      hCS := hCS
      hsec := hsec
      hNPL := hNPL
      hδh := hδh
      hZ := fun w z hz hd => hZh w z hz hd
      hXΛ := hXΛ
      hYΛ := hYΛ
      hαΛ := hαΛ
      hβΛ := hβΛ }
  obtain ⟨F', h1, h2, h3, h4, h5⟩ := S.exists_move
  exact ⟨F', h1, h2, fun u hu h0 => h3 u ⟨hu, h0.le⟩ h0, fun u hu h0 => h4 u ⟨hu, h0⟩,
    fun u hu h0 v hv h0' => h5 u ⟨hu, h0⟩ v ⟨hv, h0'⟩⟩

/-- **The Whitney move for two embedded cells** (`WhitneyMoveCells`). -/
theorem whitneyMoveCells (d : ℕ) : WhitneyMoveCells d :=
  whitneyMoveCells_of_whitneyConeInj (whitneyConeInj d)

end TopComb
