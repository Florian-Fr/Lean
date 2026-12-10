module

public import AdmissiblePrescribable.PLTop.DisjDisk

@[expose] public section

/-!
# The tubes of a step (Thm 6.1)

For the disk `Q` of the paths `P`, two tubes (`exists_tube`, `Tube.lean`):
* `Tp` around `θ₊` in `relint σ'` with frame `edgeMap σ'`, inside the open set where `g` is
  injective on `σ'` (`Paths.injOn`), inside `{z | ∀ v ∈ σ', μ < z v}` for a margin `μ > 0` (half
  the least barycentric coordinate on `σ'` along `θ₊`), and off the points `pt l`;
* `Tm` around `γ` in `int I^q` with frame `id`, off the finitely many points of `δ⁻¹(g (pt l))`.
Then `(g ∘ Tp)⁻¹(disk) ∩ I = Tp⁻¹(θ₊)` (`Disk.face_cases`) and `(δ ∘ Tm)⁻¹(disk) ∩ I = Tm⁻¹(γ)`
(`Disk.cases_δ`) are PL arcs in `int I` (`isPLBallIn_one_image_twoSeg`).
-/

noncomputable section

open Set Filter Topology Module Finset

namespace AdmissiblePrescribable

namespace DisjData

variable {r d : ℕ} {D : DisjData r d}

namespace Paths

variable {i : ℕ} {hi : i + 1 < r} {g : (Fin (D.N + 1) → ℝ) → Fin d → ℝ}
  {δ : (Fin (D.qq i) → ℝ) → Fin d → ℝ} {wX wY : Fin (D.qq i) → ℝ}
  {AX AY : (Fin (D.qq i) → ℝ) →ᵃ[ℝ] Fin d → ℝ} {P : D.Paths i hi g δ wX wY AX AY}

namespace Disk

/-- **The tubes of a step** (see the module docstring). -/
structure Tubes (Q : P.Disk) where
  /-- The tube in `relint σ'`. -/
  Tp : (Fin (#(D.σ ⟨i + 1, hi⟩) - 1) → ℝ) → Fin (D.N + 1) → ℝ
  Tpinv : (Fin (D.N + 1) → ℝ) → Fin (#(D.σ ⟨i + 1, hi⟩) - 1) → ℝ
  uXp : Fin (#(D.σ ⟨i + 1, hi⟩) - 1) → ℝ
  uYp : Fin (#(D.σ ⟨i + 1, hi⟩) - 1) → ℝ
  RXp : (Fin (#(D.σ ⟨i + 1, hi⟩) - 1) → ℝ) →ₗ[ℝ] (Fin (#(D.σ ⟨i + 1, hi⟩) - 1) → ℝ)
  RYp : (Fin (#(D.σ ⟨i + 1, hi⟩) - 1) → ℝ) →ₗ[ℝ] (Fin (#(D.σ ⟨i + 1, hi⟩) - 1) → ℝ)
  Tp_pl : TauCeti.IsPiecewiseAffineOn Tp univ
  Tpinv_pl : TauCeti.IsPiecewiseAffineOn Tpinv univ
  Tp_sub_aff : ∀ u, Tp u - D.x ⟨i + 1, hi⟩ ∈ LinearMap.range (edgeMap (D.σ ⟨i + 1, hi⟩))
  Tpinv_Tp : ∀ u, Tpinv (Tp u) = u
  Tp_Tpinv : ∀ z, z - D.x ⟨i + 1, hi⟩ ∈ LinearMap.range (edgeMap (D.σ ⟨i + 1, hi⟩)) →
    Tp (Tpinv z) = z
  Tp_sub : Tp '' unitCube _ ⊆ openFace (D.σ ⟨i + 1, hi⟩)
  uXp_mem : uXp ∈ interior (unitCube _)
  uYp_mem : uYp ∈ interior (unitCube _)
  Tp_uXp : Tp uXp = D.x ⟨i + 1, hi⟩
  Tp_uYp : Tp uYp = D.y ⟨i + 1, hi⟩
  Tp_affX : ∀ᶠ u in 𝓝 uXp, Tp u = D.x ⟨i + 1, hi⟩ + edgeMap (D.σ ⟨i + 1, hi⟩) (RXp (u - uXp))
  Tp_affY : ∀ᶠ u in 𝓝 uYp, Tp u = D.y ⟨i + 1, hi⟩ + edgeMap (D.σ ⟨i + 1, hi⟩) (RYp (u - uYp))
  det_RXp : 0 < LinearMap.det RXp
  det_RYp : 0 < LinearMap.det RYp
  g_injOn : InjOn g (Tp '' unitCube _)
  arc_p : IsPLBallIn 1 ((fun u => g (Tp u)) ⁻¹' Q.disk ∩ unitCube _)
  arc_p_sub : (fun u => g (Tp u)) ⁻¹' Q.disk ∩ unitCube _ ⊆ interior (unitCube _)
  /-- The margin of the tube in `σ'`. -/
  μ : ℝ
  μ_pos : 0 < μ
  Tp_margin : ∀ u ∈ unitCube (#(D.σ ⟨i + 1, hi⟩) - 1), ∀ v ∈ D.σ ⟨i + 1, hi⟩, μ < Tp u v
  θ_sub : P.θ ⊆ Tp '' interior (unitCube _)
  /-- The axis segment `[uXp, uYp]` goes onto `θ₊`. -/
  seg_p : Tp '' segment ℝ uXp uYp ⊆ P.θ
  pt_notMem : ∀ l, Q.pt l ∉ Tp '' unitCube _
  /-- The tube in `int I^q`. -/
  Tm : (Fin (D.qq i) → ℝ) → Fin (D.qq i) → ℝ
  Tminv : (Fin (D.qq i) → ℝ) → Fin (D.qq i) → ℝ
  uXm : Fin (D.qq i) → ℝ
  uYm : Fin (D.qq i) → ℝ
  RXm : (Fin (D.qq i) → ℝ) →ₗ[ℝ] (Fin (D.qq i) → ℝ)
  RYm : (Fin (D.qq i) → ℝ) →ₗ[ℝ] (Fin (D.qq i) → ℝ)
  Tm_pl : TauCeti.IsPiecewiseAffineOn Tm univ
  Tminv_pl : TauCeti.IsPiecewiseAffineOn Tminv univ
  Tminv_Tm : ∀ v, Tminv (Tm v) = v
  Tm_Tminv : ∀ w, Tm (Tminv w) = w
  Tm_sub : Tm '' unitCube (D.qq i) ⊆ interior (unitCube (D.qq i))
  uXm_mem : uXm ∈ interior (unitCube (D.qq i))
  uYm_mem : uYm ∈ interior (unitCube (D.qq i))
  Tm_uXm : Tm uXm = wX
  Tm_uYm : Tm uYm = wY
  Tm_affX : ∀ᶠ v in 𝓝 uXm, Tm v = wX + RXm (v - uXm)
  Tm_affY : ∀ᶠ v in 𝓝 uYm, Tm v = wY + RYm (v - uYm)
  det_RXm : 0 < LinearMap.det RXm
  det_RYm : 0 < LinearMap.det RYm
  arc_m : IsPLBallIn 1 ((fun v => δ (Tm v)) ⁻¹' Q.disk ∩ unitCube (D.qq i))
  arc_m_sub : (fun v => δ (Tm v)) ⁻¹' Q.disk ∩ unitCube (D.qq i) ⊆ interior (unitCube (D.qq i))
  γ_sub : P.γ ⊆ Tm '' interior (unitCube (D.qq i))
  /-- The axis segment `[uXm, uYm]` goes onto `γ`. -/
  seg_m : Tm '' segment ℝ uXm uYm ⊆ P.γ
  /-- The path `γ` is the image of the axis segment. -/
  γ_seg : P.γ ⊆ Tm '' segment ℝ uXm uYm
  pt_far : ∀ l, ∀ v ∈ unitCube (D.qq i), δ (Tm v) ≠ g (Q.pt l)
  /-- `Tm` is two-piece across a hyperplane transverse to its axis, mapping the axis onto the
  legs of `γ` (the two-piece hypothesis of C1♭). -/
  Tm_two : ∃ (φ : (Fin (D.qq i) → ℝ) →ᵃ[ℝ] ℝ) (T₁ T₂ : (Fin (D.qq i) → ℝ) →ᵃ[ℝ] (Fin (D.qq i) → ℝ)),
    φ.linear (uYm - uXm) ≠ 0 ∧ (∀ x, φ x ≤ 0 → Tm x = T₁ x) ∧ (∀ x, 0 ≤ φ x → Tm x = T₂ x) ∧
    (∀ t : ℝ, φ (AffineMap.lineMap uXm uYm t) = 2 * t - 1) ∧
    (∀ t : ℝ, t ≤ 1 / 2 → Tm (AffineMap.lineMap uXm uYm t) = AffineMap.lineMap wX P.cm (2 * t)) ∧
    (∀ t : ℝ, 1 / 2 ≤ t →
      Tm (AffineMap.lineMap uXm uYm t) = AffineMap.lineMap P.cm wY (2 * t - 1))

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

/-- **The tubes of a step exist.** -/
theorem exists_tubes (hg : D.StepInv i g) (hδ : D.BallInv i g δ wX wY AX AY) (Q : P.Disk) :
    Nonempty Q.Tubes := by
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
  obtain ⟨O₁, hO₁, hθO₁, hinj⟩ := P.injOn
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
    Tm_two := hTm2 }⟩

end Disk

end Paths

end DisjData

end AdmissiblePrescribable
