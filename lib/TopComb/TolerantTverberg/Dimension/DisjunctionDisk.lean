module

public import TopComb.TolerantTverberg.Dimension.DisjunctionPaths
public import TopComb.PLTop.DisjTubes

@[expose] public section

/-!
# Disjunction in a convex open set: the disk and the tubes

`Region.exists_disk` is `TopComb.DisjData.Paths.exists_disk` with the disk in the open convex set
`W`: the disk is the cone over a closed curve in `W` from a generic apex, and a generic apex exists
in every nonempty open set (this is `disksInStmt` with the properties needed in a step).
`exists_tubes_sub` is `TopComb.DisjData.Paths.Disk.exists_tubes` with the tube around `θ₊` in a
given open set. The private lemmas are copies of private lemmas of `TopComb.PLTop.DisjTubes`.
-/

noncomputable section

open Set Filter Topology Module Finset TopComb TopComb.DisjData

namespace TopComb.TolerantTverberg.Dimension

variable {r d : ℕ} {D : DisjData r d} {i : ℕ} {hi : i + 1 < r}
  {g : (Fin (D.N + 1) → ℝ) → Fin d → ℝ} {δ : (Fin (D.qq i) → ℝ) → Fin d → ℝ}
  {wX wY : Fin (D.qq i) → ℝ} {AX AY : (Fin (D.qq i) → ℝ) →ᵃ[ℝ] Fin d → ℝ}

/-- **The disk of a step in `W`**: if the closed curve `λ` lies in `W`, the apex can be taken in the
open set `W`, and then the cone lies in the convex set `W`. -/
theorem Region.exists_disk (R : Region D) (hg : D.StepInv i g)
    (hδ : D.BallInv i g δ wX wY AX AY) (P : D.Paths i hi g δ wX wY AX AY) (hΛW : P.Λ ⊆ R.W) :
    ∃ Q : P.Disk, Q.disk ⊆ R.W := by
  classical
  have hd : 4 ≤ d := by
    have := D.two_mul_le
    have := D.two_le
    omega
  have hpl := P.loop_pl hg hδ
  have hcl : P.loop 0 = P.loop 1 := by rw [P.loop_zero hg, P.loop_one hδ]
  have himg := P.loop_image hg hδ
  have hΛ1 : DimLE P.Λ 1 := himg ▸ dimLE_image_Icc hpl
  obtain ⟨B, h0, -, -, -, h1, -, hBaff⟩ := ConeDisk.exists_breakpoints hpl
  -- the planes `X + (L ⊔ ℝ v)` through `X`, `Y` have positive codimension
  have hdir : ∀ L : Submodule ℝ (Fin d → ℝ), finrank ℝ L ≤ D.qq (i + 1) → ∀ Z v : Fin d → ℝ,
      (AffineSubspace.mk' Z (L ⊔ Submodule.span ℝ {v})).direction ≠ ⊤ := by
    intro L hL Z v htop
    rw [AffineSubspace.direction_mk'] at htop
    have h1 := Submodule.finrank_add_le_finrank_add_finrank L (Submodule.span ℝ {v})
    have h2 : finrank ℝ (Submodule.span ℝ {v}) ≤ 1 :=
      (finrank_span_le_card ({v} : Set (Fin d → ℝ))).trans (by simp)
    rw [htop, finrank_top, Module.finrank_fin_fun] at h1
    have h3 := D.qq_add_two_le (i + 1) hi
    omega
  have hL : ∀ (J : Block d) (A : (Fin (D.qq i) → ℝ) →ᵃ[ℝ] Fin d → ℝ), J.1 = D.dd ⟨i + 1, hi⟩ →
      LinearMap.range A.linear ⊔ LinearMap.range J.2 = ⊤ →
      finrank ℝ ↥(LinearMap.range J.2 ⊓ LinearMap.range A.linear) ≤ D.qq (i + 1) := by
    intro J A hJ htop
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range J.2)
      (LinearMap.range A.linear)
    rw [sup_comm, htop, finrank_top, Module.finrank_fin_fun] at h1
    have h2 := LinearMap.finrank_range_le J.2
    have h3 := LinearMap.finrank_range_le A.linear
    rw [Module.finrank_fin_fun] at h2 h3
    have h4 := D.qq_succ i hi
    omega
  have hcard : (D.JX ⟨i + 1, hi⟩).1 = D.dd ⟨i + 1, hi⟩ := by
    change #(D.σ _) - 1 = _
    rw [D.card_σ]
    rfl
  have hcard' : (D.JY ⟨i + 1, hi⟩).1 = D.dd ⟨i + 1, hi⟩ := by
    change #(D.σ _) - 1 = _
    rw [D.card_σ]
    rfl
  have hLX := hL _ AX hcard (hδ.sup_X hi)
  have hLY := hL _ AY hcard' (hδ.sup_Y hi)
  -- a generic apex
  have hgen := (eventually_generic_isPLBallIn_coneOver hd hpl (P.loop_injOn hg hδ) hcl).and
    ((eventually_generic_coneOver_inter_space hg.gp.1 hg.sgp D.card_faces hΛ1).and
      ((ConeDisk.eventually_forall_ne_lineMap hd B P.loop
        (ConeDisk.exists_mem_line h0 h1 hBaff)).and
        ((eventually_genericFilter_not_mem _ (hdir _ hLX D.X P.vXp)).and
          ((eventually_genericFilter_not_mem _ (hdir _ hLX D.X P.vXm)).and
            ((eventually_genericFilter_not_mem _ (hdir _ hLY D.Y P.vYp)).and
              ((eventually_genericFilter_not_mem _ (hdir _ hLY D.Y P.vYm)).and
                (eventually_genericFilter_not_mem_pieces
                  (show D.qq i < d by have := D.qq_add_two_le i (by omega); omega) hδ.pl)))))))
  obtain ⟨a, haW, hball, ⟨hSfin, hS⟩, hline, hXp, hXm, hYp, hYm, hpiece⟩ :=
    genericFilter.exists_mem R.isOpen_W ⟨_, hΛW (P.X_mem_Λ hg)⟩ hgen
  rw [himg] at hball
  -- the radius of a point of the cone is determined by the point
  have hrad : ∀ Z ∈ P.Λ, ∀ w ∈ P.Λ, ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap a w t = Z → t = 1 := by
    intro Z hZ w hw t _ h
    rw [← himg] at hZ hw
    obtain ⟨s₀, hs₀, rfl⟩ := hZ
    obtain ⟨s, hs, rfl⟩ := hw
    exact ConeDisk.curve_radius hline hs hs₀ (h.trans (AffineMap.lineMap_apply_one _ _).symm)
  -- the points of `g(|K|)` on the cone off `λ`
  set S := (coneOver a P.Λ ∩ g '' D.K.space) \ P.Λ
  have hS' : ∀ w : S, ∃ p ∈ D.K.space, g p = w ∧
      (∃ ρ ∈ D.K.faces, #ρ + 1 = d ∧ p ∈ openFace ρ) ∧ (∀ q ∈ D.K.space, g q = w → q = p) ∧
      ∃ ε > 0, ∀ p' ∈ D.K.space, dist p' p < ε → ∀ q ∈ D.K.space, g q = g p' → q = p' :=
    fun w => hS w w.2
  choose pt _ hgpt hρ huniq hloc using hS'
  choose ρ hρK hρd hptρ using hρ
  refine ⟨{ apex := a
            disk_ball := hball
            disk_cone := ⟨a, P.loop, hpl, hline, by rw [himg]⟩
            apex_line := by rw [← himg]; exact hline
            apex_piece := hpiece
            ι := S
            ι_finite := hSfin.to_subtype
            pt := pt
            ρ := ρ
            ρ_mem := fun l => ⟨hρK l, hρd l⟩
            pt_mem := hptρ
            pt_disk := fun l => by rw [hgpt l]; exact l.2.1.1
            pt_notMem := fun l => by rw [hgpt l]; exact l.2.2
            pt_uniq := fun l q hq h => huniq l q hq (h.trans (hgpt l))
            pt_loc := hloc
            pt_cover := fun p hp h₁ h₂ => ⟨⟨g p, ⟨h₁, p, hp, rfl⟩, h₂⟩, huniq _ p hp rfl⟩
            plane_X := ?_
            plane_Y := ?_ }, ?_⟩
  · obtain ⟨η, hη, hnear⟩ := P.near_X hg hδ
    exact eq_of_mem_coneOver_of_sub_mem (P.isCompact_Λ hg hδ) (hrad _ (P.X_mem_Λ hg)) hη hnear
      (fun h => P.dir_pX (Submodule.mem_inf.1 h).2) (fun h => P.dir_mX (Submodule.mem_inf.1 h).1)
      hXp hXm
  · obtain ⟨η, hη, hnear⟩ := P.near_Y hg hδ
    exact eq_of_mem_coneOver_of_sub_mem (P.isCompact_Λ hg hδ) (hrad _ (P.Y_mem_Λ hg)) hη hnear
      (fun h => P.dir_pY (Submodule.mem_inf.1 h).2) (fun h => P.dir_mY (Submodule.mem_inf.1 h).1)
      hYp hYm
  · rintro _ ⟨z, hz, t, ht, rfl⟩
    exact R.convex_W.lineMap_mem haW (hΛW hz) ht

/-- Two points of a closed face differ by a direction of the face. -/
private theorem sub_mem_faceDir_of_mem_face {N : ℕ} {σ : Finset (Fin (N + 1))}
    {z w : Fin (N + 1) → ℝ} (hz : z ∈ face σ) (hw : w ∈ face σ) : z - w ∈ faceDir σ := by
  refine mem_faceDir.2 ⟨?_, fun u hu => ?_⟩
  · simp only [Pi.sub_apply, Finset.sum_sub_distrib, hz.1.2, hw.1.2, sub_self]
  · simp only [Pi.sub_apply, zero_of_mem_face hz hu, zero_of_mem_face hw hu, sub_self]

/-- A point in the affine hull of a face with positive coordinates on it is in its open face. -/
private theorem mem_openFace_of_sub_mem_faceDir {N : ℕ} {σ : Finset (Fin (N + 1))}
    {z x : Fin (N + 1) → ℝ} (hx : x ∈ face σ) (hzx : z - x ∈ faceDir σ)
    (hpos : ∀ v ∈ σ, 0 < z v) : z ∈ openFace σ := by
  obtain ⟨hsum, hoff⟩ := mem_faceDir.1 hzx
  refine mem_openFace_of_pos hpos (fun u hu => ?_) ?_
  · have h := hoff u hu
    rwa [Pi.sub_apply, zero_of_mem_face hx hu, sub_zero] at h
  · simp only [Pi.sub_apply, Finset.sum_sub_distrib, hx.1.2, sub_eq_zero] at hsum
    exact hsum

/-- **The tubes of a step**, with the tube `Tp` in a given open set `O'` around `θ₊`. -/
theorem exists_tubes_sub (hg : D.StepInv i g) (hδ : D.BallInv i g δ wX wY AX AY)
    {P : D.Paths i hi g δ wX wY AX AY} (Q : P.Disk) {O' : Set (Fin (D.N + 1) → ℝ)}
    (hO' : IsOpen O') (hθO' : P.θ ⊆ O') :
    ∃ T : Q.Tubes, T.Tp '' unitCube _ ⊆ O' := by
  have hfin := Q.ι_finite
  have hσne : (D.σ ⟨i + 1, hi⟩).Nonempty := D.K.nonempty_of_mem _ (D.exact.1 _)
  have hrange : LinearMap.range (edgeMap (D.σ ⟨i + 1, hi⟩)) = faceDir (D.σ ⟨i + 1, hi⟩) :=
    range_edgeMap hσne
  have hseg1 : segment ℝ (D.x ⟨i + 1, hi⟩) P.cp ⊆ P.θ := subset_union_left
  have hseg2 : segment ℝ P.cp (D.y ⟨i + 1, hi⟩) ⊆ P.θ := subset_union_right
  have hθface : ∀ z ∈ P.θ, z ∈ face (D.σ ⟨i + 1, hi⟩) := fun z hz =>
    openFace_subset_face _ (P.θ_sub hz)
  have hxθ : D.x ⟨i + 1, hi⟩ ∈ P.θ := hseg1 (left_mem_segment ℝ _ _)
  have hcθ : P.cp ∈ P.θ := hseg1 (right_mem_segment ℝ _ _)
  have hyθ : D.y ⟨i + 1, hi⟩ ∈ P.θ := hseg2 (right_mem_segment ℝ _ _)
  -- the margin `μ`
  obtain ⟨μ, hμθ, hμ⟩ : ∃ μ, (∀ z ∈ P.θ, ∀ v ∈ D.σ ⟨i + 1, hi⟩, 2 * μ < z v) ∧ 0 < μ := by
    have hev : ∀ᶠ μ in 𝓝 (0 : ℝ), ∀ v ∈ D.σ ⟨i + 1, hi⟩, ∀ z ∈ P.θ, 2 * μ < z v := by
      rw [Filter.eventually_all_finset]
      intro v hv
      obtain ⟨z₀, hz₀, hmin⟩ := P.isCompact_θ.exists_isMinOn ⟨_, hxθ⟩
        (continuous_apply v).continuousOn
      have hpos : 0 < z₀ v := pos_of_mem_openFace (P.θ_sub hz₀) hv
      filter_upwards [Iio_mem_nhds (half_pos hpos)] with μ hμ z hz
      have h1 := isMinOn_iff.1 hmin z hz
      have h2 : μ < z₀ v / 2 := hμ
      linarith
    obtain ⟨μ, hμ1, hμ2⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    exact ⟨μ, fun z hz v hv => hμ1 v hv z hz, hμ2⟩
  -- the open set around `θ₊`
  obtain ⟨O₁, hO₁, hθO₁, hinj, hO₁'⟩ : ∃ O₁ : Set (Fin (D.N + 1) → ℝ), IsOpen O₁ ∧ P.θ ⊆ O₁ ∧
      InjOn g (O₁ ∩ face (D.σ ⟨i + 1, hi⟩)) ∧ O₁ ⊆ O' := by
    obtain ⟨O₀, hO₀, hθO₀, hinj₀⟩ := P.injOn
    exact ⟨O₀ ∩ O', hO₀.inter hO', subset_inter hθO₀ hθO',
      hinj₀.mono (inter_subset_inter_left _ inter_subset_left), inter_subset_right⟩
  obtain ⟨O, hOopen, hθO, hOsub⟩ : ∃ O : Set (Fin (D.N + 1) → ℝ), IsOpen O ∧ P.θ ⊆ O ∧
      ∀ z ∈ O, z ∈ O₁ ∧ (∀ v ∈ D.σ ⟨i + 1, hi⟩, 2 * μ < z v) ∧ ∀ l, z ≠ Q.pt l := by
    refine ⟨O₁ ∩ (⋂ v ∈ D.σ ⟨i + 1, hi⟩, {z | 2 * μ < z v}) ∩ (range Q.pt)ᶜ,
      (hO₁.inter (isOpen_biInter_finset fun v _ =>
        isOpen_lt continuous_const (continuous_apply v))).inter
        (Set.finite_range Q.pt).isClosed.isOpen_compl,
      fun z hz => ⟨⟨hθO₁ hz, mem_iInter₂.2 fun v hv => hμθ z hz v hv⟩, ?_⟩,
      fun z hz => ⟨hz.1.1, fun v hv => mem_iInter₂.1 hz.1.2 v hv, fun l hl => hz.2 ⟨l, hl.symm⟩⟩⟩
    rintro ⟨l, rfl⟩
    exact Q.pt_notMem_θ l hz
  have hcx : P.cp - D.x ⟨i + 1, hi⟩ ∈ LinearMap.range (edgeMap (D.σ ⟨i + 1, hi⟩)) := by
    rw [hrange]
    exact sub_mem_faceDir_of_mem_face (hθface _ hcθ) (hθface _ hxθ)
  have hyc : D.y ⟨i + 1, hi⟩ - P.cp ∈ LinearMap.range (edgeMap (D.σ ⟨i + 1, hi⟩)) := by
    rw [hrange]
    exact sub_mem_faceDir_of_mem_face (hθface _ hyθ) (hθface _ hcθ)
  obtain ⟨Tp, Tpinv, uXp, uYp, RXp, RYp, hTp_pl, hTpinv_pl, hTp_sub_aff, hTpinv_Tp, hTp_Tpinv,
    hTpO, hθTp, huXp, huYp, hTp_uXp, hTp_uYp, hTp_affX, hTp_affY, hRXp, hRYp, hsegTp⟩ :=
    exists_tube (edgeMap (D.σ ⟨i + 1, hi⟩)) (edgeMap_injective _) (a := D.x ⟨i + 1, hi⟩)
      (b := D.y ⟨i + 1, hi⟩) (c := P.cp) hcx hyc P.cp_indep hOopen (hseg1.trans hθO)
      (hseg2.trans hθO)
  have hTp_open : Tp '' unitCube _ ⊆ openFace (D.σ ⟨i + 1, hi⟩) := by
    rintro _ ⟨u, hu, rfl⟩
    refine mem_openFace_of_sub_mem_faceDir (hθface _ hxθ) (hrange ▸ hTp_sub_aff u) fun v hv => ?_
    have h := (hOsub _ (hTpO ⟨u, hu, rfl⟩)).2.1 v hv
    linarith
  have hθslice : ∀ z ∈ P.θ, Tp (Tpinv z) = z := fun z hz =>
    hTp_Tpinv z (hrange ▸ sub_mem_faceDir_of_mem_face (hθface _ hz) (hθface _ hxθ))
  have hpt : ∀ l, Q.pt l ∉ Tp '' unitCube _ := fun l hl => (hOsub _ (hTpO hl)).2.2 l rfl
  have harc_p : (fun u => g (Tp u)) ⁻¹' Q.disk ∩ unitCube _ = Tpinv '' P.θ := by
    ext u
    constructor
    · rintro ⟨hdisk, hu⟩
      rcases Q.face_cases hg hδ (openFace_subset_face _ (hTp_open ⟨u, hu, rfl⟩)) hdisk with
        h | ⟨l, hl⟩
      · exact ⟨Tp u, h, hTpinv_Tp u⟩
      · exact absurd ⟨u, hu, hl⟩ (hpt l)
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨u', hu', rfl⟩ := hθTp hz
      rw [hTpinv_Tp]
      exact ⟨Q.Λ_subset_disk (Or.inl ⟨_, hz, rfl⟩), interior_subset hu'⟩
  -- the open set around `γ`
  obtain ⟨Om, hOmopen, hγOm, hOmsub⟩ : ∃ Om : Set (Fin (D.qq i) → ℝ), IsOpen Om ∧ P.γ ⊆ Om ∧
      ∀ v ∈ Om, v ∈ interior (unitCube (D.qq i)) ∧ ∀ l, δ v ≠ g (Q.pt l) :=
    ⟨interior (unitCube (D.qq i)) ∩ δ ⁻¹' (range fun l => g (Q.pt l))ᶜ,
      (hδ.pl.continuousOn.mono interior_subset).isOpen_inter_preimage isOpen_interior
        (Set.finite_range _).isClosed.isOpen_compl,
      fun w hw => ⟨P.γ_sub hw, fun ⟨l, hl⟩ => Q.δ_ne_pt hw l hl.symm⟩,
      fun v hv => ⟨hv.1, fun l hl => hv.2 ⟨l, hl.symm⟩⟩⟩
  have hsegm1 : segment ℝ wX P.cm ⊆ P.γ := subset_union_left
  have hsegm2 : segment ℝ P.cm wY ⊆ P.γ := subset_union_right
  obtain ⟨Tm, Tminv, uXm, uYm, RXm, RYm, hTm_pl, hTminv_pl, -, hTminv_Tm, hTm_Tminv,
    hTmO, hγTm, huXm, huYm, hTm_uXm, hTm_uYm, hTm_affX, hTm_affY, hRXm, hRYm, hsegTm, hTm2⟩ :=
    exists_tube_two LinearMap.id (fun _ _ h => h) (a := wX) (b := wY) (c := P.cm) (by simp)
      (by simp) P.cm_indep hOmopen (hsegm1.trans hγOm) (hsegm2.trans hγOm)
  have harc_m : (fun v => δ (Tm v)) ⁻¹' Q.disk ∩ unitCube (D.qq i) = Tminv '' P.γ := by
    ext v
    constructor
    · rintro ⟨hdisk, hv⟩
      have hO := hOmsub _ (hTmO ⟨v, hv, rfl⟩)
      rcases Q.cases_δ hg hδ (interior_subset hO.1) hdisk with h | ⟨l, hl⟩
      · exact ⟨Tm v, h, hTminv_Tm v⟩
      · exact absurd hl (hO.2 l)
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨u', hu', rfl⟩ := hγTm hw
      rw [hTminv_Tm]
      exact ⟨Q.Λ_subset_disk (Or.inr ⟨_, hw, rfl⟩), interior_subset hu'⟩
  exact ⟨{
    Tp := Tp
    Tpinv := Tpinv
    uXp := uXp
    uYp := uYp
    RXp := RXp
    RYp := RYp
    Tp_pl := hTp_pl
    Tpinv_pl := hTpinv_pl
    Tp_sub_aff := hTp_sub_aff
    Tpinv_Tp := hTpinv_Tp
    Tp_Tpinv := hTp_Tpinv
    Tp_sub := hTp_open
    uXp_mem := huXp
    uYp_mem := huYp
    Tp_uXp := hTp_uXp
    Tp_uYp := hTp_uYp
    Tp_affX := hTp_affX
    Tp_affY := hTp_affY
    det_RXp := hRXp
    det_RYp := hRYp
    g_injOn := hinj.mono fun z hz => show z ∈ O₁ ∩ face _ from
      ⟨(hOsub _ (hTpO hz)).1, openFace_subset_face _ (hTp_open hz)⟩
    arc_p := by
      rw [harc_p]
      exact isPLBallIn_one_image_twoSeg P.cp_indep (hTpinv_pl.mono (subset_univ _))
        fun z₁ h₁ z₂ h₂ h => by rw [← hθslice z₁ h₁, ← hθslice z₂ h₂, h]
    arc_p_sub := by
      rw [harc_p]
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨u', hu', rfl⟩ := hθTp hz
      rwa [hTpinv_Tp]
    μ := μ
    μ_pos := hμ
    Tp_margin := fun u hu v hv => by
      have h := (hOsub _ (hTpO ⟨u, hu, rfl⟩)).2.1 v hv
      linarith
    θ_sub := hθTp
    seg_p := hsegTp.trans (union_subset hseg1 hseg2)
    pt_notMem := hpt
    Tm := Tm
    Tminv := Tminv
    uXm := uXm
    uYm := uYm
    RXm := RXm
    RYm := RYm
    Tm_pl := hTm_pl
    Tminv_pl := hTminv_pl
    Tminv_Tm := hTminv_Tm
    Tm_Tminv := fun w => hTm_Tminv w (by simp)
    Tm_sub := fun _ hv => (hOmsub _ (hTmO hv)).1
    uXm_mem := huXm
    uYm_mem := huYm
    Tm_uXm := hTm_uXm
    Tm_uYm := hTm_uYm
    Tm_affX := hTm_affX
    Tm_affY := hTm_affY
    det_RXm := hRXm
    det_RYm := hRYm
    arc_m := by
      rw [harc_m]
      exact isPLBallIn_one_image_twoSeg P.cm_indep (hTminv_pl.mono (subset_univ _))
        fun w₁ _ w₂ _ h => by rw [← hTm_Tminv w₁ (by simp), ← hTm_Tminv w₂ (by simp), h]
    arc_m_sub := by
      rw [harc_m]
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨u', hu', rfl⟩ := hγTm hw
      rwa [hTminv_Tm]
    γ_sub := hγTm
    seg_m := hsegTm.subset.trans (union_subset hsegm1 hsegm2)
    γ_seg := hsegTm.symm.subset
    pt_far := fun l v hv => (hOmsub _ (hTmO ⟨v, hv, rfl⟩)).2 l
    Tm_two := hTm2 }, fun z hz => hO₁' (hOsub z (hTpO hz)).1⟩

end TopComb.TolerantTverberg.Dimension
