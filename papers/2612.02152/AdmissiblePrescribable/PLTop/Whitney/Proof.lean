module

public import AdmissiblePrescribable.PLTop.Whitney.Statement
public import AdmissiblePrescribable.PLTop.Whitney.Pushoff
public import AdmissiblePrescribable.PLTop.Whitney.ProofAux
public import AdmissiblePrescribable.PLTop.Whitney.Choices
public import AdmissiblePrescribable.PLTop.DiskCone
public import AdmissiblePrescribable.PLTop.GPTransfer

@[expose] public section

/-!
# The proof of C2♭: `whitneyCone : WhitneyCone d`

The choices, in order:
1. the box frame `M` (first column `e = u_Y - u_X`, positive block determinants at both ends:
   `exists_box_frame`, where the opposite 2-intersection signs enter);
2. affine radii at `u_X, u_Y, v_X, v_Y`; local sheets of `G(b_G)` at `X` and `Y` (injectivity of
   `G` on `b_G`); the margin `δh` of the cone `Z = coneOver c Λ` in `{h < 0}`;
3. the tube around `[v_X, v_Y]` and the push-off (`exists_pushoff`: path, step frame, `r₀`);
4. `T` (and `μ = ε = T/2`) small;
5. the polygons of `α` and `β̂` on `[μ, 1 - μ]`; a generic apex `c'` near `c`; the distance `δ`
   from the cone over the polygons to `G(b_G)`;
6. `ε₁` small.
Then `Box.Data.exists_sheet` assembles `F'`.
-/

noncomputable section

open Set Filter Topology Metric Matrix Module

namespace AdmissiblePrescribable

open Box

theorem isCompact_segment' {n : ℕ} (a b : Fin n → ℝ) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image_lineMap]
  exact isCompact_Icc.image (AffineMap.lineMap_continuous)

theorem lineMap_mem_segment' {n : ℕ} (a b : Fin n → ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    AffineMap.lineMap a b t ∈ segment ℝ a b := by
  rw [segment_eq_image_lineMap]; exact ⟨t, ht, rfl⟩

theorem exists_small (l : List ℝ) (hl : ∀ x ∈ l, 0 < x) : ∃ T > 0, ∀ x ∈ l, T < x := by
  induction l with
  | nil => exact ⟨1, one_pos, by simp⟩
  | cons a l ih =>
    obtain ⟨T, hT, hTl⟩ := ih fun x hx => hl x (List.mem_cons_of_mem a hx)
    have ha := hl a List.mem_cons_self
    refine ⟨min T a / 2, by positivity, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact lt_of_lt_of_le (half_lt_self (lt_min hT ha)) (min_le_right _ _)
    · exact lt_of_lt_of_le (half_lt_self (lt_min hT ha)) ((min_le_left _ _).trans (hTl x hx).le)

theorem dimLE_univ_real : DimLE (univ : Set ℝ) 1 :=
  dimLE_of_subset (P := ⊤) (subset_univ _) (by
    rw [AffineSubspace.direction_top, finrank_top, finrank_self]; norm_num)

set_option maxHeartbeats 400000 in
/-- **C2♭: the Whitney move at its use site** (`WhitneyCone`). -/
theorem whitneyCone (d : ℕ) : WhitneyCone d := by
  intro p q hpd hpq hqd h hh F G hF hFinj hG hGinj X Y hXY uX uY vX vY huX huY hvX hvY
    hFX hFY hGX hGY hmeet AFX AFY AGX AGY hAFX hAFY hAGX hAGY htX htY hsign c hcone
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  have hp' : 1 ≤ p' := by omega
  have hhc : Continuous h := continuousOn_univ.1 hh.continuousOn
  have hFc : ContinuousOn F (unitCube (p' + 1)) := hF.continuousOn
  have hGc : ContinuousOn G (unitCube q) := hG.continuousOn
  have huXc : uX ∈ unitCube (p' + 1) := interior_subset huX
  have huYc : uY ∈ unitCube (p' + 1) := interior_subset huY
  have hvXc : vX ∈ unitCube q := interior_subset hvX
  have hvYc : vY ∈ unitCube q := interior_subset hvY
  -- the cone `Z` and its margin in `{h < 0}`
  set Λ : Set (Fin d → ℝ) := F '' segment ℝ uX uY ∪ G '' segment ℝ vX vY with hΛdef
  have hsegF : segment ℝ uX uY ⊆ unitCube (p' + 1) := (convex_unitCube _).segment_subset huXc huYc
  have hsegG : segment ℝ vX vY ⊆ unitCube q := (convex_unitCube _).segment_subset hvXc hvYc
  have hΛ : IsCompact Λ :=
    ((isCompact_segment' uX uY).image_of_continuousOn (hFc.mono hsegF)).union
      ((isCompact_segment' vX vY).image_of_continuousOn (hGc.mono hsegG))
  set Z := coneOver c Λ with hZdef
  have hZ : IsCompact Z := isCompact_coneOver c hΛ
  have hΛZ : Λ ⊆ Z := subset_coneOver c Λ
  obtain ⟨δh, hδh, hZh⟩ := exists_thick hZ (isOpen_lt hhc continuous_const) hcone
  have hXZ : X ∈ Z := hΛZ (.inl ⟨uX, left_mem_segment ℝ uX uY, hFX⟩)
  have hYZ : Y ∈ Z := hΛZ (.inl ⟨uY, right_mem_segment ℝ uX uY, hFY⟩)
  have hhΛ : ∀ w ∈ Λ, h w < 0 := fun w hw => hcone (hΛZ hw)
  -- `b_G`
  set bG : Set (Fin q → ℝ) := {v | v ∈ unitCube q ∧ h (G v) ≤ 0} with hbGdef
  have hbGc : bG ⊆ unitCube q := fun v hv => hv.1
  have hbG : IsCompact bG := by
    refine (isCompact_unitCube q).of_isClosed_subset ?_ hbGc
    exact (hhc.comp_continuousOn hGc).preimage_isClosed_of_isClosed
      (isCompact_unitCube q).isClosed isClosed_Iic
  have hvXb : vX ∈ bG := ⟨hvXc, by rw [hGX]; exact (hhΛ X (.inl ⟨uX, left_mem_segment ℝ uX uY,
    hFX⟩)).le⟩
  have hvYb : vY ∈ bG := ⟨hvYc, by rw [hGY]; exact (hhΛ Y (.inl ⟨uY, right_mem_segment ℝ uX uY,
    hFY⟩)).le⟩
  -- the box frame
  set e : Fin (p' + 1) → ℝ := uY - uX with he_def
  have he : e ≠ 0 := fun he0 => hXY (by
    rw [← hFX, ← hFY, show uY = uX from (sub_eq_zero.1 he0)])
  obtain ⟨M, hM, hMe, hP₀, hP₁⟩ := exists_box_frame hpq hp' htX htY hsign he
  set N₀ := LinearMap.toMatrix' AFX.linear * M * reflM _ 0 with hN₀def
  set N₁ := LinearMap.toMatrix' AFY.linear * M with hN₁def
  -- affine radii
  obtain ⟨ρX, hρX, hρXF⟩ := Metric.eventually_nhds_iff_ball.1 hAFX
  obtain ⟨ρY, hρY, hρYF⟩ := Metric.eventually_nhds_iff_ball.1 hAFY
  obtain ⟨σX, hσX, hσXG⟩ := Metric.eventually_nhds_iff_ball.1 hAGX
  obtain ⟨σY, hσY, hσYG⟩ := Metric.eventually_nhds_iff_ball.1 hAGY
  set CAX : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ) := ⟨AGX, AGX.continuous_of_finiteDimensional⟩
  set CAY : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ) := ⟨AGY, AGY.continuous_of_finiteDimensional⟩
  -- local sheets of `G(b_G)` at `X` and `Y`
  obtain ⟨ηX, hηX, hshX⟩ := exists_local_sheet hbG (hGc.mono hbGc) hGinj hvXb hσX
  obtain ⟨ηY, hηY, hshY⟩ := exists_local_sheet hbG (hGc.mono hbGc) hGinj hvYb hσY
  obtain ⟨CN₀, hCN₀, hN₀b⟩ := exists_mulVec_bound N₀
  obtain ⟨CN₁, hCN₁, hN₁b⟩ := exists_mulVec_bound N₁
  obtain ⟨CM, hCM, hMb⟩ := exists_mulVec_bound M
  have linX : ∀ z, CN₀ * ‖z‖ < ηX → ∀ v ∈ bG, G v ≠ X + N₀ *ᵥ z ∨ z = 0 := by
    intro z hz v hv
    by_cases hGv : G v = X + N₀ *ᵥ z
    · right
      have hd : dist (G v) (G vX) < ηX := by
        rw [hGv, hGX, dist_eq_norm, add_sub_cancel_left]; exact (hN₀b z).trans_lt hz
      have hvb := hshX v hv hd
      have h1 : G v = X + LinearMap.toMatrix' AGX.linear *ᵥ (v - vX) := by
        rw [hσXG v hvb, LinearMap.toMatrix'_mulVec, ← hGX, hσXG vX (mem_ball_self hσX)]
        rw [show v - vX = v -ᵥ vX from rfl, AffineMap.linear_apply_vsub]
        simp
      have h2 : N₀ *ᵥ z + LinearMap.toMatrix' AGX.linear *ᵥ (-(v - vX)) = 0 := by
        rw [mulVec_neg, ← sub_eq_add_neg, sub_eq_zero]
        exact add_left_cancel (hGv.symm.trans h1)
      exact (eq_zero_of_det_blk_ne_zero hpq hP₀.ne' h2).1
    · exact .inl hGv
  have linY : ∀ z, CN₁ * ‖z‖ < ηY → ∀ v ∈ bG, G v ≠ Y + N₁ *ᵥ z ∨ z = 0 := by
    intro z hz v hv
    by_cases hGv : G v = Y + N₁ *ᵥ z
    · right
      have hd : dist (G v) (G vY) < ηY := by
        rw [hGv, hGY, dist_eq_norm, add_sub_cancel_left]; exact (hN₁b z).trans_lt hz
      have hvb := hshY v hv hd
      have h1 : G v = Y + LinearMap.toMatrix' AGY.linear *ᵥ (v - vY) := by
        rw [hσYG v hvb, LinearMap.toMatrix'_mulVec, ← hGY, hσYG vY (mem_ball_self hσY)]
        rw [show v - vY = v -ᵥ vY from rfl, AffineMap.linear_apply_vsub]
        simp
      have h2 : N₁ *ᵥ z + LinearMap.toMatrix' AGY.linear *ᵥ (-(v - vY)) = 0 := by
        rw [mulVec_neg, ← sub_eq_add_neg, sub_eq_zero]
        exact add_left_cancel (hGv.symm.trans h1)
      exact (eq_zero_of_det_blk_ne_zero hpq hP₁.ne' h2).1
    · exact .inl hGv

  -- the tube around `[v_X, v_Y]` and the push-off
  set OG : Set (Fin q → ℝ) := interior (unitCube q) ∩ (fun v => h (G v)) ⁻¹' Iio 0 with hOGdef
  have hOG : IsOpen OG := ((hhc.comp_continuousOn hGc).mono interior_subset).isOpen_inter_preimage
    isOpen_interior isOpen_Iio
  have hsegOG : segment ℝ vX vY ⊆ OG := fun v hv =>
    ⟨(convex_unitCube q).interior.segment_subset hvX hvY hv, hhΛ _ (.inr ⟨v, hv, rfl⟩)⟩
  obtain ⟨θG, hθG, hθGO⟩ := exists_thick (isCompact_segment' vX vY) hOG hsegOG
  obtain ⟨ωG, hωG, hωGu⟩ := exists_unif (isCompact_unitCube q) hGc
    (show 0 < δh / 4 by positivity)
  have hεU : 0 < min θG ωG := lt_min hθG hωG
  have hUε : ∀ t ∈ Icc (0 : ℝ) 1, ball (AffineMap.lineMap vX vY t) (min θG ωG) ⊆ OG :=
    fun t ht w hw => hθGO w _ (lineMap_mem_segment' vX vY ht)
      (lt_of_lt_of_le (mem_ball.1 hw) (min_le_left _ _))
  have hOGI : OG ⊆ interior (unitCube q) := inter_subset_left
  have hOGb : OG ⊆ bG := fun v hv => ⟨interior_subset hv.1, le_of_lt hv.2⟩
  obtain ⟨cs, hcs, hγU, S, hS0, hS1, hab, r₀, hr₀, hpush⟩ :=
    exists_pushoff (p := p' + 1) hpq (Nat.succ_pos _) hG hbG hbGc hGinj hOG hOGI hOGb hεU hUε
      (Aa := CAX) (Ab := CAY) hσX hσY (fun x hx => hσXG x hx) (fun x hx => hσYG x hx)
      (P₀ := N₀) (P₁ := N₁) hP₀ hP₁
  set β : ℝ → Fin d → ℝ := fun s => G (apexPath vX cs vY s) with hβdef
  have hβPL : TauCeti.IsPiecewiseAffineOn β (Icc 0 1) :=
    hG.comp ((isPL_apexPath vX cs vY).mono (subset_univ _)) fun s hs => (hOGb (hγU s hs)).1
  obtain ⟨CS, hCS, hSb⟩ := S.exists_disp_bound fun k => (hab k).2.1
  have hβΛ : ∀ s ∈ Icc (0 : ℝ) 1, ∃ w ∈ Λ, dist (β s) w < δh / 4 := by
    intro s hs
    refine ⟨G (AffineMap.lineMap vX vY s), .inr ⟨_, lineMap_mem_segment' vX vY hs, rfl⟩, ?_⟩
    refine hωGu _ (hOGb (hγU s hs)).1 _ (hsegG (lineMap_mem_segment' vX vY hs)) ?_
    exact lt_of_le_of_lt (dist_apexPath_le vX cs vY hs)
      (lt_of_lt_of_le (mem_ball_iff_norm.1 hcs) (min_le_right _ _))
  -- the `F`-side open set
  set OF : Set (Fin (p' + 1) → ℝ) := interior (unitCube (p' + 1)) ∩ (fun u => h (F u)) ⁻¹' Iio 0
    with hOFdef
  have hOF : IsOpen OF := ((hhc.comp_continuousOn hFc).mono interior_subset).isOpen_inter_preimage
    isOpen_interior isOpen_Iio
  have hsegOF : segment ℝ uX uY ⊆ OF := fun u hu =>
    ⟨(convex_unitCube _).interior.segment_subset huX huY hu, hhΛ _ (.inl ⟨u, hu, rfl⟩)⟩
  obtain ⟨θF, hθF, hθFO⟩ := exists_thick (isCompact_segment' uX uY) hOF hsegOF
  -- `T`
  obtain ⟨T, hT, hTl⟩ := exists_small [1 / 2, r₀, ηX / (CN₀ + 1), ηY / (CN₁ + 1),
    ρX / (CM + 1), ρY / (CM + 1), θF / (‖e‖ + CM + 1), δh / (4 * (CN₀ + CN₁ + CS + 1))]
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> positivity)
  have hT1 : T < 1 / 2 := hTl _ (by simp)
  have hTr : T < r₀ := hTl _ (by simp)
  have hTX : T * (CN₀ + 1) < ηX := (lt_div_iff₀ (by positivity)).1 (hTl _ (by simp))
  have hTY : T * (CN₁ + 1) < ηY := (lt_div_iff₀ (by positivity)).1 (hTl _ (by simp))
  have hTρX : T * (CM + 1) < ρX := (lt_div_iff₀ (by positivity)).1 (hTl _ (by simp))
  have hTρY : T * (CM + 1) < ρY := (lt_div_iff₀ (by positivity)).1 (hTl _ (by simp))
  have hTθ : T * (‖e‖ + CM + 1) < θF := (lt_div_iff₀ (by positivity)).1 (hTl _ (by simp))
  have hTδ : T * (4 * (CN₀ + CN₁ + CS + 1)) < δh :=
    (lt_div_iff₀ (by positivity)).1 (hTl _ (by simp))
  -- the frame splits off the first column
  have hMcons : ∀ (t : ℝ) (w : Fin p' → ℝ), M *ᵥ Fin.cons t w = t • e + M *ᵥ Fin.cons 0 w := by
    intro t w
    rw [← hMe t, ← mulVec_add, cons_add_cons, add_zero, zero_add]
  have hboxOF : ∀ t ∈ Icc (-T) (1 + T), ∀ w : Fin p' → ℝ, ‖w‖ ≤ T →
      uX + M *ᵥ Fin.cons t w ∈ OF := by
    intro t ht w hw
    obtain ⟨c₀, hc₀def⟩ : ∃ c₀ : ℝ, c₀ = max 0 (min t 1) := ⟨_, rfl⟩
    have hc₀ : c₀ ∈ Icc (0 : ℝ) 1 := by
      rw [hc₀def]; exact ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
    have htc : |t - c₀| ≤ T := by
      rw [abs_le]; constructor
      · rcases le_total t 0 with h0 | h0
        · rw [hc₀def, max_eq_left ((min_le_left _ _).trans h0)]; linarith [ht.1]
        · have : c₀ ≤ t := by rw [hc₀def]; exact max_le h0 (min_le_left _ _)
          linarith
      · rcases le_total t 1 with h1 | h1
        · have : t ≤ c₀ := by rw [hc₀def]; exact le_max_of_le_right (le_min le_rfl h1)
          linarith
        · rw [hc₀def, min_eq_right h1, max_eq_right zero_le_one]; linarith [ht.2]
    refine hθFO _ _ (lineMap_mem_segment' uX uY hc₀) ?_
    rw [dist_eq_norm, hMcons, AffineMap.lineMap_apply_module', he_def]
    calc ‖uX + (t • (uY - uX) + M *ᵥ Fin.cons 0 w) - (c₀ • (uY - uX) + uX)‖
        = ‖(t - c₀) • (uY - uX) + M *ᵥ Fin.cons 0 w‖ := by congr 1; module
      _ ≤ |t - c₀| * ‖uY - uX‖ + CM * T := by
          refine (norm_add_le _ _).trans (add_le_add (by rw [norm_smul, Real.norm_eq_abs])
            ((hMb _).trans (mul_le_mul_of_nonneg_left (norm_cons_le (by simp; linarith) hw)
              hCM)))
      _ ≤ T * ‖uY - uX‖ + CM * T := by gcongr
      _ < θF := by nlinarith [norm_nonneg (uY - uX)]
  -- the data before the polygons and the apex
  have hT2 : T ≤ 1 / 2 := hT1.le
  set μ : ℝ := T / 2 with hμdef
  have hμ : 0 < μ := by positivity
  have h12μ : 0 < 1 - 2 * μ := by rw [hμdef]; linarith
  let D₀ : Data p' d := Data.mk F uX M 0 T μ μ S β 0 (fun _ => 0) (fun _ => 0) 0 (fun _ => 0)
    (fun _ => 0) 0
  have hid : TauCeti.IsPiecewiseAffineOn (fun t : ℝ => t) univ :=
    TauCeti.isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap univ
  have hαD₀ : ∀ t, D₀.α t = F (uX + M *ᵥ Fin.cons t 0) := fun t => by
    simp [Data.α, Data.ψ, D₀]
  have hαseg : ∀ τ, D₀.α τ = F (AffineMap.lineMap uX uY τ) := fun τ => by
    rw [hαD₀, hMe, AffineMap.lineMap_apply_module', he_def, add_comm]
  have hαPL : TauCeti.IsPiecewiseAffineOn D₀.α (Icc (-T) (1 + T)) := by
    have hl : TauCeti.IsPiecewiseAffineOn (fun t : ℝ => uX + M *ᵥ Fin.cons t 0) univ :=
      (TauCeti.isPiecewiseAffineOn_vconst uX _).vadd ((pl_cons hid
        (TauCeti.isPiecewiseAffineOn_vconst 0 _)).clm_comp
        (LinearMap.toContinuousLinearMap (mulVecLin M)))
    exact (hF.comp (hl.mono (subset_univ _)) fun t ht =>
      interior_subset (hboxOF t ht 0 (by rw [norm_zero]; exact hT.le)).1).congr
        fun t _ => hαD₀ t
  have huP : TauCeti.IsPiecewiseAffineOn (fun t : ℝ => D₀.uP t) univ :=
    ((pl_const_mul hid (1 - 2 * μ)⁻¹).add
      (TauCeti.isPiecewiseAffineOn_const (-(μ * (1 - 2 * μ)⁻¹)) _)).congr fun t _ => by
        simp only [Data.uP, D₀]; rw [div_eq_mul_inv]; ring
  have hsP : TauCeti.IsPiecewiseAffineOn (fun t : ℝ => D₀.sP t) univ := pl_c01 huP
  have hβhPL : TauCeti.IsPiecewiseAffineOn D₀.βh univ :=
    ((hβPL.comp hsP fun t _ => ⟨c01_nonneg _, c01_le_one _⟩).vadd
      (S.isPL.comp (hsP.prodMk (pl_cons ((hid.min ((TauCeti.isPiecewiseAffineOn_const μ _).min
        ((TauCeti.isPiecewiseAffineOn_const 1 _).sub hid))).neg)
        (TauCeti.isPiecewiseAffineOn_vconst 0 _))) (mapsTo_univ _ _))).congr fun t _ => rfl
  have hrep : ∀ r ∈ Icc (0 : ℝ) 1, μ + r * (1 - 2 * μ) ∈ Icc μ (1 - μ) := fun r hr =>
    ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
  have hrepPL : TauCeti.IsPiecewiseAffineOn (fun r : ℝ => μ + r * (1 - 2 * μ)) univ :=
    ((pl_const_mul hid (1 - 2 * μ)).add (TauCeti.isPiecewiseAffineOn_const μ _)).congr
      fun r _ => by ring
  obtain ⟨Na, ba, hNa, hba, hba0, hbaN, hpolyA⟩ :=
    exists_polygon (ℓ := fun r => D₀.α (μ + r * (1 - 2 * μ)))
      (hαPL.comp (hrepPL.mono (subset_univ _)) fun r hr =>
        ⟨by linarith [(hrep r hr).1], by linarith [(hrep r hr).2]⟩)
  obtain ⟨Nb, bb, hNb, hbb, hbb0, hbbN, hpolyB⟩ :=
    exists_polygon (ℓ := fun r => D₀.βh (μ + r * (1 - 2 * μ)))
      ((hβhPL.comp hrepPL (mapsTo_univ _ _)).mono (subset_univ _))
  set Pa : ℕ → Fin d → ℝ := fun i => D₀.α (μ + ba i * (1 - 2 * μ)) with hPa
  set Pb : ℕ → Fin d → ℝ := fun i => D₀.βh (μ + bb i * (1 - 2 * μ)) with hPb
  set C'' : Set (Fin d → ℝ) := polygon Na ba Pa '' Icc 0 1 ∪ polygon Nb bb Pb '' Icc 0 1
    with hC''def
  have hCA : ∀ w ∈ polygon Na ba Pa '' Icc 0 1, ∃ τ ∈ Icc μ (1 - μ), w = D₀.α τ := by
    rintro _ ⟨r, hr, rfl⟩; exact ⟨_, hrep r hr, hpolyA r hr⟩
  have hCB : ∀ w ∈ polygon Nb bb Pb '' Icc 0 1, ∃ τ ∈ Icc μ (1 - μ), w = D₀.βh τ := by
    rintro _ ⟨r, hr, rfl⟩; exact ⟨_, hrep r hr, hpolyB r hr⟩
  have hdepμ : ∀ τ ∈ Icc μ (1 - μ), D₀.dep τ = μ := fun τ hτ => by
    simp only [Data.dep, D₀]
    rw [min_eq_left (show μ ≤ 1 - τ by linarith only [hτ.2]), min_eq_right hτ.1]
  have hzμ : ‖(Fin.cons (-μ) 0 : Fin (p' + 1) → ℝ)‖ ≤ μ :=
    norm_cons_le (by rw [abs_neg, abs_of_pos hμ]) (by rw [norm_zero]; exact hμ.le)
  have hzμ1 : ∀ i, |(Fin.cons (-μ) 0 : Fin (p' + 1) → ℝ) i| ≤ 1 :=
    abs_cons_le (by rw [abs_neg, abs_of_pos hμ]; linarith) (by simp)
  have hCS' : CS * T < δh / 4 := by
    have : CS * T ≤ (CN₀ + CN₁ + CS + 1) * T := mul_le_mul_of_nonneg_right (by linarith) hT.le
    linarith only [this, hTδ]
  -- the cone base misses `G(b_G)` and is close to `Λ`
  have hC''G : ∀ w ∈ C'', ∀ v ∈ bG, w ≠ G v := by
    rintro w (hw | hw) v hv heq
    · obtain ⟨τ, hτ, rfl⟩ := hCA w hw
      rw [hαseg] at heq
      have hτ01 : τ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have hu := lineMap_mem_segment' uX uY hτ01
      rcases hmeet _ (hsegF hu) (hhΛ _ (.inl ⟨_, hu, rfl⟩)).le v hv.1 hv.2 heq with h1 | h1
      · have h2 := hFinj (hsegF hu) huXc (h1.trans hFX.symm)
        rw [AffineMap.lineMap_apply_module', add_eq_right, smul_eq_zero] at h2
        rcases h2 with h2 | h2
        · linarith [hτ.1]
        · exact he h2
      · have h2 := hFinj (hsegF hu) huYc (h1.trans hFY.symm)
        rw [AffineMap.lineMap_apply_module'] at h2
        have h3 : (τ - 1) • e = 0 := by
          rw [sub_smul, one_smul, sub_eq_zero, he_def, eq_sub_iff_add_eq]; exact h2
        rcases smul_eq_zero.1 h3 with h4 | h4
        · linarith [hτ.2]
        · exact he h4
    · obtain ⟨τ, hτ, rfl⟩ := hCB w hw
      refine hpush (D₀.sP τ) ⟨c01_nonneg _, c01_le_one _⟩ (Fin.cons (-μ) 0) (fun h0 => ?_)
        (hzμ.trans (by linarith)) hzμ1 v hv ?_
      · have := congrFun h0 0
        simp only [Fin.cons_zero, Pi.zero_apply, neg_eq_zero] at this
        exact hμ.ne' this
      · rw [← heq]
        simp only [Data.βh, Data.disp, hdepμ τ hτ, D₀, β]
  have hC''Λ : ∀ w ∈ C'', ∃ l ∈ Λ, dist w l < δh / 2 := by
    rintro w (hw | hw)
    · obtain ⟨τ, hτ, rfl⟩ := hCA w hw
      have hτ01 : τ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      exact ⟨_, .inl ⟨_, lineMap_mem_segment' uX uY hτ01, (hαseg τ).symm⟩,
        by rw [dist_self]; positivity⟩
    · obtain ⟨τ, hτ, rfl⟩ := hCB w hw
      obtain ⟨l, hl, hd⟩ := hβΛ (D₀.sP τ) ⟨c01_nonneg _, c01_le_one _⟩
      refine ⟨l, hl, ?_⟩
      have hb : ‖S.disp (D₀.sP τ) (Fin.cons (-μ) 0)‖ ≤ CS * μ :=
        (hSb _ _ hzμ1).trans (mul_le_mul_of_nonneg_left hzμ hCS)
      have he' : D₀.βh τ = β (D₀.sP τ) + S.disp (D₀.sP τ) (Fin.cons (-μ) 0) := by
        simp only [Data.βh, Data.disp, hdepμ τ hτ, D₀]
      rw [he']
      have hμT : CS * μ ≤ CS * T := mul_le_mul_of_nonneg_left (by linarith only [hT, hμdef]) hCS
      calc dist (β (D₀.sP τ) + S.disp (D₀.sP τ) (Fin.cons (-μ) 0)) l
          = ‖(β (D₀.sP τ) - l) + S.disp (D₀.sP τ) (Fin.cons (-μ) 0)‖ := by
            rw [dist_eq_norm]; congr 1; abel
        _ ≤ ‖β (D₀.sP τ) - l‖ + ‖S.disp (D₀.sP τ) (Fin.cons (-μ) 0)‖ := norm_add_le _ _
        _ < δh / 4 + δh / 4 := by
            rw [← dist_eq_norm]; linarith only [hd, hb, hμT, hCS']
        _ = δh / 2 := by ring
  -- the generic apex
  have hIcc : DimLE (Icc (0 : ℝ) 1) 1 := dimLE_univ_real.mono (subset_univ _) le_rfl
  have hdimC : DimLE C'' 1 :=
    (DimLE.image_of_isPiecewiseAffineOn (isPL_polygon Na ba Pa) (subset_univ _) hIcc).union
      (DimLE.image_of_isPiecewiseAffineOn (isPL_polygon Nb bb Pb) (subset_univ _) hIcc)
  have hdimcube : DimLE (unitCube q) q :=
    dimLE_of_subset (P := ⊤) (subset_univ _) (by
      rw [AffineSubspace.direction_top, finrank_top, Module.finrank_fin_fun])
  have hdimG : DimLE (G '' unitCube q) ((finrank ℝ (Fin d → ℝ) : ℤ) - 3) :=
    (DimLE.image_of_isPiecewiseAffineOn hG subset_rfl hdimcube).mono subset_rfl (by
      rw [Module.finrank_fin_fun]; omega)
  obtain ⟨c', hc'b, hc'gen⟩ := genericFilter.exists_mem isOpen_ball
    ⟨c, mem_ball_self (show 0 < δh / 4 by positivity)⟩
    (eventually_generic_coneOver_inter_subset hdimC hdimG)
  have hC''c : IsCompact C'' :=
    (isCompact_Icc.image (continuousOn_univ.1 (isPL_polygon Na ba Pa).continuousOn)).union
      (isCompact_Icc.image (continuousOn_univ.1 (isPL_polygon Nb bb Pb).continuousOn))
  have hconeG : coneOver c' C'' ⊆ (G '' bG)ᶜ := by
    rintro w hw ⟨v, hv, rfl⟩
    exact hC''G _ (hc'gen ⟨hw, ⟨v, hv.1, rfl⟩⟩) v hv rfl
  obtain ⟨δ, hδ, hδG⟩ := exists_thick (isCompact_coneOver c' hC''c)
    (hbG.image_of_continuousOn (hGc.mono hbGc)).isClosed.isOpen_compl hconeG
  -- `ε₁`
  set m := min δ (δh / 4) with hmdef
  have hm : 0 < m := lt_min hδ (by positivity)
  obtain ⟨ωF, hωF, hωFu⟩ := exists_unif (isCompact_unitCube (p' + 1)) hFc
    (show 0 < m / 2 by positivity)
  obtain ⟨ε₁, hε₁, hε₁l⟩ := exists_small [T, ωF / (CM + 1), m / (2 * (CS + 1))]
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro x (rfl | rfl | rfl) <;> positivity)
  have hε₁T : ε₁ < T := hε₁l _ (by simp)
  have hε₁ω : ε₁ * (CM + 1) < ωF := (lt_div_iff₀ (by positivity)).1 (hε₁l _ (by simp))
  have hε₁m : ε₁ * (2 * (CS + 1)) < m := (lt_div_iff₀ (by positivity)).1 (hε₁l _ (by simp))
  let D : Data p' d := Data.mk F uX M ε₁ T μ μ S β Na ba Pa Nb bb Pb c'
  have hαD : ∀ t, D.α t = D₀.α t := fun t => by simp [Data.α, Data.ψ, D, D₀]
  have hψD : ∀ t y, D.ψ t y = uX + M *ᵥ Fin.cons t (ε₁ • y) := fun t y => rfl
  have hεy : ∀ y : Fin p' → ℝ, ‖y‖ ≤ 1 → ‖ε₁ • y‖ ≤ ε₁ := fun y hy => by
    rw [norm_smul, Real.norm_of_nonneg hε₁.le]
    exact mul_le_of_le_one_right hε₁.le hy
  have hreparam : ∀ t, μ + D₀.uP t * (1 - 2 * μ) = t := fun t => by
    simp only [Data.uP, D₀]; rw [div_mul_cancel₀ _ h12μ.ne']; ring
  have hD : D.Good X Y :=
    { hT := hT
      hT2 := hT2
      hμ := hμ
      hμT := le_rfl
      hε := hμ.le
      hεT := by simp only [D]; linarith only [hT, hμdef]
      hε₁ := hε₁.le
      hε₁1 := by simp only [D]; linarith only [hε₁T, hT1]
      hab := hab
      hβ0 := by simp only [D, β, apexPath_zero, hGX]
      hβ1 := by simp only [D, β, apexPath_one, hGY]
      hLX := by
        intro t ht y hy
        have hw : ‖(Fin.cons t (ε₁ • y) : Fin (p' + 1) → ℝ)‖ ≤ T :=
          norm_cons_le (by rw [abs_le]; constructor <;> linarith only [ht.1, ht.2, hμdef, hT])
            ((hεy y hy).trans hε₁T.le)
        have hin : D.ψ t y ∈ ball uX ρX := by
          rw [hψD, mem_ball, dist_eq_norm, add_sub_cancel_left]
          refine ((hMb _).trans (mul_le_mul_of_nonneg_left hw hCM)).trans_lt ?_
          nlinarith only [hTρX, hCM, hT]
        show F (D.ψ t y) = X + S.N₀ *ᵥ Fin.cons (-t) (ε₁ • y)
        have h1 : N₀ *ᵥ Fin.cons (-t) (ε₁ • y) = AFX.linear (M *ᵥ Fin.cons t (ε₁ • y)) := by
          have hv : reflM _ 0 *ᵥ (Fin.cons (-t) (ε₁ • y) : Fin (p' + 1) → ℝ) =
              Fin.cons t (ε₁ • y) := by
            rw [reflM_mulVec]
            ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
          have e1 : N₀ *ᵥ Fin.cons (-t) (ε₁ • y) = LinearMap.toMatrix' AFX.linear *ᵥ
              (M *ᵥ (reflM _ 0 *ᵥ Fin.cons (-t) (ε₁ • y))) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; rfl
          rw [e1, hv, LinearMap.toMatrix'_mulVec]
        have h2 : AFX (D.ψ t y) = X + AFX.linear (M *ᵥ Fin.cons t (ε₁ • y)) := by
          have := AFX.map_vadd uX (M *ᵥ Fin.cons t (ε₁ • y))
          rw [vadd_eq_add, vadd_eq_add] at this
          rw [hψD, add_comm uX, this, ← hFX, hρXF uX (mem_ball_self hρX), add_comm]
        rw [hρXF _ hin, hS0, h1, h2]
      hLY := by
        intro t ht y hy
        have hw : ‖(Fin.cons (t - 1) (ε₁ • y) : Fin (p' + 1) → ℝ)‖ ≤ T :=
          norm_cons_le (by rw [abs_le]; constructor <;> linarith only [ht.1, ht.2, hμdef, hT])
            ((hεy y hy).trans hε₁T.le)
        have hψY : D.ψ t y = uY + M *ᵥ Fin.cons (t - 1) (ε₁ • y) := by
          rw [hψD, hMcons, hMcons (t - 1), he_def]; module
        have hin : D.ψ t y ∈ ball uY ρY := by
          rw [hψY, mem_ball, dist_eq_norm, add_sub_cancel_left]
          refine ((hMb _).trans (mul_le_mul_of_nonneg_left hw hCM)).trans_lt ?_
          nlinarith only [hTρY, hCM, hT]
        show F (D.ψ t y) = Y + S.Nend *ᵥ Fin.cons (t - 1) (ε₁ • y)
        have h1 : N₁ *ᵥ Fin.cons (t - 1) (ε₁ • y) =
            AFY.linear (M *ᵥ Fin.cons (t - 1) (ε₁ • y)) := by
          have e1 : N₁ *ᵥ Fin.cons (t - 1) (ε₁ • y) = LinearMap.toMatrix' AFY.linear *ᵥ
              (M *ᵥ Fin.cons (t - 1) (ε₁ • y)) := by
            rw [Matrix.mulVec_mulVec]
          rw [e1, LinearMap.toMatrix'_mulVec]
        have h2 : AFY (D.ψ t y) = Y + AFY.linear (M *ᵥ Fin.cons (t - 1) (ε₁ • y)) := by
          have := AFY.map_vadd uY (M *ᵥ Fin.cons (t - 1) (ε₁ • y))
          rw [vadd_eq_add, vadd_eq_add] at this
          rw [hψY, add_comm uY, this, ← hFY, hρYF uY (mem_ball_self hρY), add_comm]
        rw [hρYF _ hin, hS1, h1, h2]
      hNa := hNa
      hba := hba
      hba0 := hba0
      hbaN := hbaN
      hNb := hNb
      hbb := hbb
      hbb0 := hbb0
      hbbN := hbbN
      hαt := by
        intro t ht
        have hu : D₀.uP t ∈ Icc (0 : ℝ) 1 := by
          constructor
          · exact div_nonneg (by simp only [D₀]; linarith only [ht.1]) h12μ.le
          · rw [show D₀.uP t = (t - μ) / (1 - 2 * μ) from rfl, div_le_one h12μ]
            linarith only [ht.2]
        show polygon Na ba Pa (D₀.uP t) = D.α t
        rw [hpolyA _ hu, hαD, hreparam]
      hβt := by
        intro t ht
        have hu : D₀.uP t ∈ Icc (0 : ℝ) 1 := by
          constructor
          · exact div_nonneg (by simp only [D₀]; linarith only [ht.1]) h12μ.le
          · rw [show D₀.uP t = (t - μ) / (1 - 2 * μ) from rfl, div_le_one h12μ]
            linarith only [ht.2]
        show polygon Nb bb Pb (D₀.uP t) = D₀.βh t
        rw [hpolyB _ hu, hreparam] }
  -- the transverse part is small
  have hψin : ∀ t ∈ Icc (-T) (1 + T), ∀ y : Fin p' → ℝ, ‖y‖ ≤ 1 → D.ψ t y ∈ OF :=
    fun t ht y hy => hboxOF t ht _ ((hεy y hy).trans hε₁T.le)
  have hyv : ∀ x ∈ D.box, ‖D.yv x.1 x.2‖ < m := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    have hg := Data.norm_gy_le hy
    have h1 : dist (F (D.ψ t (Data.gy y))) (F (D.ψ t 0)) < m / 2 := by
      refine hωFu _ (interior_subset (hψin t ht _ (hg.trans hy)).1) _
        (interior_subset (hψin t ht 0 (by simp)).1) ?_
      rw [dist_eq_norm, hψD, hψD, add_sub_add_left_eq_sub, ← mulVec_sub, smul_zero,
        show (Fin.cons t (ε₁ • Data.gy y) : Fin (p' + 1) → ℝ) - Fin.cons t 0 =
          Fin.cons 0 (ε₁ • Data.gy y) by
          ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp]
      have hn : ‖(Fin.cons 0 (ε₁ • Data.gy y) : Fin (p' + 1) → ℝ)‖ ≤ ε₁ :=
        norm_cons_le (by simp [hε₁.le]) (hεy _ (hg.trans hy))
      refine ((hMb _).trans (mul_le_mul_of_nonneg_left hn hCM)).trans_lt ?_
      nlinarith only [hε₁ω, hCM, hε₁]
    have hz : ∀ i, |(Fin.cons 0 (ε₁ • (y - Data.gy y)) : Fin (p' + 1) → ℝ) i| ≤ 1 :=
      abs_cons_le (by simp) ((hεy _ ((Data.norm_sub_gy_le hy).trans hy)).trans
        (by linarith only [hε₁T, hT1]))
    have h2 : ‖D.disp t (Fin.cons 0 (ε₁ • (y - Data.gy y)))‖ ≤ CS * ε₁ :=
      (hSb _ _ hz).trans (mul_le_mul_of_nonneg_left (norm_cons_le (by simp [hε₁.le])
        (hεy _ ((Data.norm_sub_gy_le hy).trans hy))) hCS)
    have h3 : CS * ε₁ < m / 2 := by nlinarith only [hε₁m, hCS, hε₁]
    show ‖F (D.ψ t (Data.gy y)) - F (D.ψ t 0) + D.disp t (Fin.cons 0 (ε₁ • (y - Data.gy y)))‖ < m
    calc _ ≤ ‖F (D.ψ t (Data.gy y)) - F (D.ψ t 0)‖ +
          ‖D.disp t (Fin.cons 0 (ε₁ • (y - Data.gy y)))‖ := norm_add_le _ _
      _ < m / 2 + m / 2 := by rw [← dist_eq_norm]; linarith only [h1, h2, h3]
      _ = m := by ring
  have hbox : ∀ x ∈ D.box, D.ψ x.1 x.2 ∈ unitCube (p' + 1) ∧ h (D.F (D.ψ x.1 x.2)) < 0 :=
    fun x hx => ⟨interior_subset (hψin x.1 hx.1 x.2 hx.2).1, (hψin x.1 hx.1 x.2 hx.2).2⟩
  have hψ0 : D.ψ 0 0 = uX := by
    rw [hψD, smul_zero, hMe, zero_smul, add_zero]
  have hψ1 : D.ψ 1 0 = uY := by
    rw [hψD, smul_zero, hMe, one_smul, he_def, add_sub_cancel]
  have hmeet' : ∀ u ∈ unitCube (p' + 1), h (D.F u) ≤ 0 → ∀ v ∈ unitCube q, h (G v) ≤ 0 →
      D.F u = G v → u = D.ψ 0 0 ∨ u = D.ψ 1 0 := by
    intro u hu hFu v hv hGv heq
    rw [hψ0, hψ1]
    rcases hmeet u hu hFu v hv hGv heq with h1 | h1
    · exact .inl (hFinj hu huXc (h1.trans hFX.symm))
    · exact .inr (hFinj hu huYc (h1.trans hFY.symm))
  -- the collar vector
  have hcollar : ∀ t ∈ Icc (-T) (1 + T), ∀ y : Fin p' → ℝ, ‖y‖ ≤ 1 →
      ‖(Fin.cons (D.z0 t ‖y‖) (ε₁ • y) : Fin (p' + 1) → ℝ)‖ ≤ T ∧
      (∀ i, |(Fin.cons (D.z0 t ‖y‖) (ε₁ • y) : Fin (p' + 1) → ℝ) i| ≤ 1) ∧
      (Fin.cons (D.z0 t ‖y‖) (ε₁ • y) : Fin (p' + 1) → ℝ) ≠ 0 := by
    intro t ht y hy
    have hz0 := Data.abs_z0_le hD ht (norm_nonneg y)
    have hy' := (hεy y hy).trans hε₁T.le
    refine ⟨norm_cons_le hz0 hy', abs_cons_le (hz0.trans (by linarith only [hT1]))
      (hy'.trans (by linarith only [hT1])), fun h0 => ?_⟩
    have h1 : ε₁ • y = 0 := by
      have := congrArg Fin.tail h0; rw [Fin.tail_cons] at this; exact this
    have h2 : y = 0 := (smul_eq_zero.1 h1).resolve_left hε₁.ne'
    have h3 : D.z0 t ‖y‖ = 0 := by simpa using congrFun h0 0
    rw [h2, norm_zero] at h3
    exact (Data.z0_pos_of_zero (D := D) (t := t) hμ).ne' h3
  -- `Q` misses `G(b_G)`
  have hQG : ∀ x ∈ D.box, ∀ v ∈ unitCube q, h (G v) ≤ 0 → D.Q x.1 x.2 ≠ G v := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩ v hvc hvh heq
    have hv : v ∈ bG := ⟨hvc, hvh⟩
    rcases le_or_gt ‖y‖ (1 / 4) with hq | hq
    · rw [Data.Q_of_le_quarter hD ht hq] at heq
      obtain ⟨hzT, hz1, hz0⟩ := hcollar t ht y hy
      exact hpush (D.sP t) ⟨c01_nonneg _, c01_le_one _⟩ _ hz0 (hzT.trans hTr.le) hz1 v hv
        heq.symm
    have hy0 : y ≠ 0 := fun h0 => by rw [h0, norm_zero] at hq; linarith only [hq]
    rcases Data.band_cases hD ht hq.le hy with ⟨w, hw, hQw⟩ | ⟨τ, hτ, hQτ⟩ | ⟨τ, hτ, hQτ⟩
    · refine hδG (D.Q t y) w hw ?_ ⟨v, hv, heq.symm⟩
      rw [hQw, dist_eq_norm, add_sub_cancel_left]
      exact (hyv _ ⟨ht, hy⟩).trans_le (min_le_left _ _)
    · have hzT : ‖(Fin.cons (-τ) (ε₁ • y) : Fin (p' + 1) → ℝ)‖ ≤ T :=
        norm_cons_le (by rw [abs_le]; constructor <;> linarith only [hτ.1, hτ.2, hμdef, hT])
          ((hεy y hy).trans hε₁T.le)
      have hlt : CN₀ * ‖(Fin.cons (-τ) (ε₁ • y) : Fin (p' + 1) → ℝ)‖ < ηX :=
        (mul_le_mul_of_nonneg_left hzT hCN₀).trans_lt (by nlinarith only [hTX, hT, hCN₀])
      rcases linX _ hlt v hv with h1 | h1
      · exact h1 (by rw [← heq, hQτ, hS0])
      · have h2 : ε₁ • y = 0 := by
          have := congrArg Fin.tail h1; rw [Fin.tail_cons] at this; exact this
        exact hy0 ((smul_eq_zero.1 h2).resolve_left hε₁.ne')
    · have hzT : ‖(Fin.cons (τ - 1) (ε₁ • y) : Fin (p' + 1) → ℝ)‖ ≤ T :=
        norm_cons_le (by rw [abs_le]; constructor <;> linarith only [hτ.1, hτ.2, hμdef, hT])
          ((hεy y hy).trans hε₁T.le)
      have hlt : CN₁ * ‖(Fin.cons (τ - 1) (ε₁ • y) : Fin (p' + 1) → ℝ)‖ < ηY :=
        (mul_le_mul_of_nonneg_left hzT hCN₁).trans_lt (by nlinarith only [hTY, hT, hCN₁])
      rcases linY _ hlt v hv with h1 | h1
      · exact h1 (by rw [← heq, hQτ, hS1])
      · have h2 : ε₁ • y = 0 := by
          have := congrArg Fin.tail h1; rw [Fin.tail_cons] at this; exact this
        exact hy0 ((smul_eq_zero.1 h2).resolve_left hε₁.ne')
  -- `Q` stays in `{h < 0}`
  have hQh : ∀ x ∈ D.box, h (D.Q x.1 x.2) ≤ 0 := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    suffices hex : ∃ z ∈ Z, dist (D.Q t y) z < δh by
      obtain ⟨z, hz, hd⟩ := hex
      exact (hZh _ z hz hd).le
    rcases le_or_gt ‖y‖ (1 / 4) with hq | hq
    · rw [Data.Q_of_le_quarter hD ht hq]
      obtain ⟨hzT, hz1, -⟩ := hcollar t ht y hy
      obtain ⟨l, hl, hd⟩ := hβΛ (D.sP t) ⟨c01_nonneg _, c01_le_one _⟩
      refine ⟨l, hΛZ hl, ?_⟩
      have hb := (hSb (D.sP t) _ hz1).trans (mul_le_mul_of_nonneg_left hzT hCS)
      show dist (β (D.sP t) + S.disp (D.sP t) _) l < δh
      calc _ = ‖(β (D.sP t) - l) + S.disp (D.sP t) (Fin.cons (D.z0 t ‖y‖) (ε₁ • y))‖ := by
            rw [dist_eq_norm]; congr 1; abel
        _ ≤ ‖β (D.sP t) - l‖ + ‖S.disp (D.sP t) (Fin.cons (D.z0 t ‖y‖) (ε₁ • y))‖ :=
            norm_add_le _ _
        _ < δh := by rw [← dist_eq_norm]; linarith only [hd, hb, hCS', hδh]
    rcases Data.band_cases hD ht hq.le hy with ⟨w, hw, hQw⟩ | ⟨τ, hτ, hQτ⟩ | ⟨τ, hτ, hQτ⟩
    · obtain ⟨w₀, hw₀, r, hr, rfl⟩ := hw
      obtain ⟨l, hl, hd⟩ := hC''Λ w₀ hw₀
      refine ⟨AffineMap.lineMap c l r, ⟨l, hl, r, hr, rfl⟩, ?_⟩
      have h1 := dist_lineMap_le (c := c') (c' := c) (w := w₀) (w' := l) hr
      have h2 : dist c' c < δh / 4 := hc'b
      have h3 := (hyv _ ⟨ht, hy⟩).trans_le (min_le_right _ _)
      rw [hQw]
      calc dist (AffineMap.lineMap c' w₀ r + D.yv t y) (AffineMap.lineMap c l r)
          ≤ dist (AffineMap.lineMap c' w₀ r) (AffineMap.lineMap c l r) + ‖D.yv t y‖ := by
            rw [dist_eq_norm, dist_eq_norm]
            calc _ = ‖(AffineMap.lineMap c' w₀ r - AffineMap.lineMap c l r) + D.yv t y‖ := by
                  congr 1; abel
              _ ≤ _ := norm_add_le _ _
        _ < δh := by linarith only [h1, h2, h3, hd]
    · refine ⟨X, hXZ, ?_⟩
      have hzT : ‖(Fin.cons (-τ) (ε₁ • y) : Fin (p' + 1) → ℝ)‖ ≤ T :=
        norm_cons_le (by rw [abs_le]; constructor <;> linarith only [hτ.1, hτ.2, hμdef, hT])
          ((hεy y hy).trans hε₁T.le)
      rw [hQτ, hS0, dist_eq_norm, add_sub_cancel_left]
      refine ((hN₀b _).trans (mul_le_mul_of_nonneg_left hzT hCN₀)).trans_lt ?_
      have : CN₀ * T ≤ (CN₀ + CN₁ + CS + 1) * T :=
        mul_le_mul_of_nonneg_right (by linarith only [hCN₁, hCS]) hT.le
      linarith only [this, hTδ, hδh]
    · refine ⟨Y, hYZ, ?_⟩
      have hzT : ‖(Fin.cons (τ - 1) (ε₁ • y) : Fin (p' + 1) → ℝ)‖ ≤ T :=
        norm_cons_le (by rw [abs_le]; constructor <;> linarith only [hτ.1, hτ.2, hμdef, hT])
          ((hεy y hy).trans hε₁T.le)
      rw [hQτ, hS1, dist_eq_norm, add_sub_cancel_left]
      refine ((hN₁b _).trans (mul_le_mul_of_nonneg_left hzT hCN₁)).trans_lt ?_
      have : CN₁ * T ≤ (CN₀ + CN₁ + CS + 1) * T :=
        mul_le_mul_of_nonneg_right (by linarith only [hCN₀, hCS]) hT.le
      linarith only [this, hTδ, hδh]
  exact Data.exists_sheet hD hM hε₁ hF hβPL hbox hQh hQG hmeet'

end AdmissiblePrescribable
