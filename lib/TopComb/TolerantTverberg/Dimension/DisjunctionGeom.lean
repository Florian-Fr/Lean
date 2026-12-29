module

public import TopComb.TolerantTverberg.Dimension.DisjunctionDisk
public import TopComb.PLTop.DisjGeom

@[expose] public section

/-!
# Disjunction in a convex open set: the geometric set-up of a step

`Region.exists_stepPre` is `TopComb.DisjData.exists_stepPre` with the disk in `W` and the tube
around the path `θ₊` in `O_{i+1}`, for a map `g` that sends `relint σ_{i+1} ∩ O_{i+1}` into `W` and
a ball `δ` in `W`. The private lemmas are copies of private lemmas of `TopComb.PLTop.DisjGeom`.
-/

noncomputable section

open Set Filter Topology Module Finset TopComb TopComb.DisjData

namespace TopComb.TolerantTverberg.Dimension

/-- A nonzero multiple of a vector off a subspace is off it. -/
private theorem smul_notMem_of_ne {F : Type*} [AddCommGroup F] [Module ℝ F]
    {V : Submodule ℝ F} {x : F} (hx : x ∉ V) {s : ℝ} (hs : s ≠ 0) : s • x ∉ V := fun h =>
  hx (by simpa [smul_smul, inv_mul_cancel₀ hs] using V.smul_mem s⁻¹ h)

/-- Swapping the ends of a two-segment path keeps its directions independent. -/
private theorem indep_swap {F : Type*} [AddCommGroup F] [Module ℝ F] {a b c : F}
    (h : LinearIndependent ℝ ![c - a, b - c]) : LinearIndependent ℝ ![c - b, a - c] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro s t hst
  have := h (-t) (-s) (by rw [← hst]; module)
  constructor <;> linarith [this.1, this.2]

/-- The ends of a two-segment path with independent directions differ. -/
private theorem ne_of_indep {F : Type*} [AddCommGroup F] [Module ℝ F] {a b c : F}
    (h : LinearIndependent ℝ ![c - a, b - c]) : a ≠ b := by
  rintro rfl
  have := LinearIndependent.pair_iff.1 h 1 1 (by module)
  norm_num at this

/-- A linear endomorphism with positive determinant is injective. -/
private theorem injective_of_det_pos' {n : ℕ} {R : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)}
    (hR : 0 < LinearMap.det R) : Function.Injective R :=
  ((Module.End.isUnit_iff R).1 ((LinearMap.isUnit_iff_isUnit_det R).2
    (isUnit_iff_ne_zero.2 hR.ne'))).1

/-- **The axis direction of a tube**, as a nonzero multiple of the first direction of the
path. -/
private theorem exists_dir_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {T : (Fin n → ℝ) → E} {a b c : E} (hind : LinearIndependent ℝ ![c - a, b - c])
    {uA uB : Fin n → ℝ} {L : (Fin n → ℝ) →ₗ[ℝ] E} (hL : Function.Injective L)
    (hT : ∀ᶠ u in 𝓝 uA, T u = a + L (u - uA)) (hTA : T uA = a) (hTB : T uB = b)
    (hseg : T '' segment ℝ uA uB ⊆ segment ℝ a c ∪ segment ℝ c b) :
    ∃ s : ℝ, s ≠ 0 ∧ L (uB - uA) = s • (c - a) := by
  obtain ⟨s, -, hs⟩ := exists_dir_eq_smul_of_tube hind hT hseg
  refine ⟨s, fun h0 => ne_of_indep hind ?_, hs⟩
  rw [h0, zero_smul, ← map_zero L] at hs
  rw [← hTA, ← hTB, sub_eq_zero.1 (hL hs)]

/-- `exists_dir_ne_zero` at the far end of the tube. -/
private theorem exists_dir_ne_zero' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {T : (Fin n → ℝ) → E} {a b c : E} (hind : LinearIndependent ℝ ![c - a, b - c])
    {uA uB : Fin n → ℝ} {L : (Fin n → ℝ) →ₗ[ℝ] E} (hL : Function.Injective L)
    (hT : ∀ᶠ u in 𝓝 uB, T u = b + L (u - uB)) (hTA : T uA = a) (hTB : T uB = b)
    (hseg : T '' segment ℝ uA uB ⊆ segment ℝ a c ∪ segment ℝ c b) :
    ∃ s : ℝ, s ≠ 0 ∧ L (uB - uA) = s • (c - b) := by
  obtain ⟨s, hs0, hs⟩ := exists_dir_ne_zero (indep_swap hind) hL hT hTB hTA (by
    rw [segment_symm ℝ uB uA, union_comm, segment_symm ℝ c a, segment_symm ℝ b c]
    exact hseg)
  refine ⟨-s, neg_ne_zero.2 hs0, ?_⟩
  rw [← neg_sub uA uB, map_neg, hs, neg_smul]

variable {r d : ℕ} {D : DisjData r d} {i : ℕ} {hi : i + 1 < r}
  {g : (Fin (D.N + 1) → ℝ) → Fin d → ℝ} {δ : (Fin (D.qq i) → ℝ) → Fin d → ℝ}
  {wX wY : Fin (D.qq i) → ℝ} {AX AY : (Fin (D.qq i) → ℝ) →ᵃ[ℝ] Fin d → ℝ}

/-- **The geometric set-up of a step** from the tubes `T` of the disk `Q`: the second half of the
proof of `TopComb.DisjData.exists_stepPre`. -/
theorem exists_stepPre_of_tubes (hg : D.StepInv i g) (hδ : D.BallInv i g δ wX wY AX AY)
    {P : D.Paths i hi g δ wX wY AX AY} {Q : P.Disk} (T : Q.Tubes) :
    ∃ S : D.StepPre i hi g δ wX wY AX AY, S.disk = Q.disk ∧ S.Tp = T.Tp := by
  obtain ⟨B⟩ := Paths.Disk.Tubes.exists_balls hg hδ T
  obtain ⟨κ, hκ, hfar⟩ := B.ball_far
  -- the axis directions at the ends of the tubes
  have hLp : ∀ R : (Fin (#(D.σ ⟨i + 1, hi⟩) - 1) → ℝ) →ₗ[ℝ] (Fin (#(D.σ ⟨i + 1, hi⟩) - 1) → ℝ),
      0 < LinearMap.det R → Function.Injective (edgeMap (D.σ ⟨i + 1, hi⟩) ∘ₗ R) :=
    fun R hR => (edgeMap_injective _).comp (injective_of_det_pos' hR)
  obtain ⟨sXp, hsXp, hdXp⟩ := exists_dir_ne_zero P.cp_indep (hLp _ T.det_RXp) T.Tp_affX
    T.Tp_uXp T.Tp_uYp T.seg_p
  obtain ⟨sYp, hsYp, hdYp⟩ := exists_dir_ne_zero' P.cp_indep (hLp _ T.det_RYp) T.Tp_affY
    T.Tp_uXp T.Tp_uYp T.seg_p
  obtain ⟨sXm, hsXm, hdXm⟩ := exists_dir_ne_zero (T := T.Tm) P.cm_indep
    (injective_of_det_pos' T.det_RXm) T.Tm_affX T.Tm_uXm T.Tm_uYm T.seg_m
  obtain ⟨sYm, hsYm, hdYm⟩ := exists_dir_ne_zero' (T := T.Tm) P.cm_indep
    (injective_of_det_pos' T.det_RYm) T.Tm_affY T.Tm_uXm T.Tm_uYm T.seg_m
  have hcirc : coneOver Q.apex ((fun u => g (T.Tp u)) '' segment ℝ T.uXp T.uYp ∪
      (fun v => δ (T.Tm v)) '' segment ℝ T.uXm T.uYm) ⊆ Q.disk :=
    coneOver_mono _ (union_subset
      (fun _ ⟨u, hu, he⟩ => .inl ⟨T.Tp u, T.seg_p ⟨u, hu, rfl⟩, he⟩)
      (fun _ ⟨v, hv, he⟩ => .inr ⟨T.Tm v, T.seg_m ⟨v, hv, rfl⟩, he⟩))
  have hmeet : ∀ x ∈ (fun u => g (T.Tp u)) '' segment ℝ T.uXp T.uYp ∪
      (fun v => δ (T.Tm v)) '' segment ℝ T.uXm T.uYm, ∀ r ∈ Ioc (0 : ℝ) 1,
      x + r • (Q.apex - x) ∉ (fun v => δ (T.Tm v)) '' unitCube (D.qq i) := by
    rintro x hx r ⟨hr0, hr1⟩ ⟨v, hv, hvx⟩
    have hxΛ : x ∈ P.Λ := by
      rcases hx with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · exact .inl ⟨T.Tp u, T.seg_p ⟨u, hu, rfl⟩, rfl⟩
      · exact .inr ⟨T.Tm u, T.seg_m ⟨u, hu, rfl⟩, rfl⟩
    -- the point of the ray lies on the cone, hence in the disk
    have hz : x + r • (Q.apex - x) ∈ coneOver Q.apex ((fun u => g (T.Tp u)) ''
        segment ℝ T.uXp T.uYp ∪ (fun v => δ (T.Tm v)) '' segment ℝ T.uXm T.uYm) :=
      ⟨x, hx, 1 - r, ⟨by linarith, by linarith⟩, by
        rw [AffineMap.lineMap_apply_module']; module⟩
    have hdisk : δ (T.Tm v) ∈ Q.disk := by
      have := hcirc hz
      rwa [← hvx] at this
    -- so it is on the axis `δ(γ) ⊆ λ`
    have hwΛ : x + r • (Q.apex - x) ∈ P.Λ := by
      rcases Q.cases_δ hg hδ (interior_subset (T.Tm_sub ⟨v, hv, rfl⟩)) hdisk with h | ⟨l, hl⟩
      · rw [← hvx]
        exact .inr ⟨T.Tm v, h, rfl⟩
      · exact absurd hl (T.pt_far l v hv)
    -- and the apex is on the line through `x` and that point
    refine Q.apex_line _ hwΛ x hxΛ r⁻¹ ?_
    rw [AffineMap.lineMap_apply_module', add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ hr0.ne', one_smul, sub_add_cancel]
  have haxis : ∀ v ∈ segment ℝ T.uXm T.uYm, TwoPieceAt (fun v => δ (T.Tm v)) v (T.uYm - T.uXm) := by
    obtain ⟨φ, T₁, T₂, hφe, hT₁, hT₂, hφt, hTt₁, hTt₂⟩ := T.Tm_two
    exact twoPieceAt_axis (continuousOn_univ.1 T.Tm_pl.continuousOn) φ T₁ T₂ hφe hT₁ hT₂ hφt
      hTt₁ hTt₂ ⟨AX, hδ.aff_wX⟩ ⟨AY, hδ.aff_wY⟩ P.cm_aff P.leg1_two P.leg2_two
  exact ⟨{
    disk := Q.disk
    disk_ball := Q.disk_ball
    disk_cone := Q.disk_cone
    X_mem := Q.X_mem hg
    Y_mem := Q.Y_mem hg
    Tp := T.Tp
    Tpinv := T.Tpinv
    uXp := T.uXp
    uYp := T.uYp
    RXp := T.RXp
    RYp := T.RYp
    Tp_pl := T.Tp_pl
    Tpinv_pl := T.Tpinv_pl
    Tp_sub_aff := T.Tp_sub_aff
    Tpinv_Tp := T.Tpinv_Tp
    Tp_Tpinv := T.Tp_Tpinv
    Tp_sub := T.Tp_sub
    uXp_mem := T.uXp_mem
    uYp_mem := T.uYp_mem
    Tp_uXp := T.Tp_uXp
    Tp_uYp := T.Tp_uYp
    Tp_affX := T.Tp_affX
    Tp_affY := T.Tp_affY
    det_RXp := T.det_RXp
    det_RYp := T.det_RYp
    g_injOn := T.g_injOn
    arc_p := T.arc_p
    arc_p_sub := T.arc_p_sub
    Tm := T.Tm
    Tminv := T.Tminv
    uXm := T.uXm
    uYm := T.uYm
    RXm := T.RXm
    RYm := T.RYm
    Tm_pl := T.Tm_pl
    Tminv_pl := T.Tminv_pl
    Tminv_Tm := T.Tminv_Tm
    Tm_Tminv := T.Tm_Tminv
    Tm_sub := T.Tm_sub
    uXm_mem := T.uXm_mem
    uYm_mem := T.uYm_mem
    Tm_uXm := T.Tm_uXm
    Tm_uYm := T.Tm_uYm
    Tm_affX := T.Tm_affX
    Tm_affY := T.Tm_affY
    det_RXm := T.det_RXm
    det_RYm := T.det_RYm
    arc_m := T.arc_m
    arc_m_sub := T.arc_m_sub
    circle_cone := ⟨Q.apex, coneOver_mono _ (union_subset
      (fun _ ⟨u, hu, he⟩ => .inl ⟨T.Tp u, T.seg_p ⟨u, hu, rfl⟩, he⟩)
      (fun _ ⟨v, hv, he⟩ => .inr ⟨T.Tm v, T.seg_m ⟨v, hv, rfl⟩, he⟩))⟩
    circle_meet := ⟨Q.apex, hcirc, hmeet⟩
    circle_apex := ⟨Q.apex, hcirc, hmeet, fun A U hU hne hUI hA =>
      not_mem_range_of_comp T.Tm_pl (Function.LeftInverse.injective T.Tminv_Tm)
        (T.Tm_sub.trans interior_subset) Q.apex_piece A U hU hne hUI hA⟩
    axis_two := haxis
    dir_pX := by
      change (D.AX ⟨i + 1, hi⟩).linear ((edgeMap (D.σ ⟨i + 1, hi⟩) ∘ₗ T.RXp) (T.uYp - T.uXp)) ∉ _
      rw [hdXp, map_smul]
      exact smul_notMem_of_ne P.dir_pX hsXp
    dir_pY := by
      change (D.AY ⟨i + 1, hi⟩).linear ((edgeMap (D.σ ⟨i + 1, hi⟩) ∘ₗ T.RYp) (T.uYp - T.uXp)) ∉ _
      rw [hdYp, map_smul]
      exact smul_notMem_of_ne P.dir_pY hsYp
    dir_mX := by
      rw [hdXm, map_smul]
      exact smul_notMem_of_ne P.dir_mX hsXm
    dir_mY := by
      rw [hdYm, map_smul]
      exact smul_notMem_of_ne P.dir_mY hsYm
    dirV_mX := fun h2 => by
      rw [hdXm, map_smul]
      exact smul_notMem_of_ne (P.dirV_mX h2) hsXm
    dirV_mY := fun h2 => by
      rw [hdYm, map_smul]
      exact smul_notMem_of_ne (P.dirV_mY h2) hsYm
    ι := Q.ι
    ι_finite := Q.ι_finite
    ρ := Q.ρ
    ball := B.ball
    ρ_mem := Q.ρ_mem
    ball_sub := fun l p hp => B.ball_sub l p hp.1 hp.2
    ball_inj := fun l p hp => B.ball_inj l p hp.1 hp.2
    ball_far := ⟨κ, hκ, fun l p hp => hfar l p hp.1 hp.2⟩
    cut := B.cut
    cut_pl := B.cut_pl
    cut_upCone := B.cut_upCone
    cut_face_le := B.cut_face_le
    cut_face_lt := B.cut_face_lt
    ball_cut := fun l p hp => B.ball_cut l p hp.1 hp.2
    thin_space := B.thin_space hg hδ
    thin_face := B.thin_face hg hδ
    thin_coin := Paths.Disk.thin_coin hg hδ Q
    thin_meet := Paths.Disk.Tubes.thin_meet hg hδ T
    thin_last := fun hi2 => Paths.Disk.Tubes.thin_last hg hδ T hi2
    plane_X := Q.plane_X
    plane_Y := Q.plane_Y }, rfl, rfl⟩

/-- **The geometric set-up of a step** with the disk in `W` and the tube `Tp` in `O_{i+1}`. -/
theorem Region.exists_stepPre (R : Region D) (hg : D.StepInv i g)
    (hδ : D.BallInv i g δ wX wY AX AY)
    (hgW : MapsTo g (openFace (D.σ ⟨i + 1, hi⟩) ∩ R.O ⟨i + 1, hi⟩) R.W)
    (hδW : MapsTo δ (unitCube (D.qq i)) R.W) :
    ∃ S : D.StepPre i hi g δ wX wY AX AY, S.disk ⊆ R.W ∧
      S.Tp '' unitCube _ ⊆ R.O ⟨i + 1, hi⟩ := by
  obtain ⟨P, hP⟩ := R.exists_paths hi hg hδ
  have hΛ : P.Λ ⊆ R.W := by
    rintro _ (⟨p, hp, rfl⟩ | ⟨w, hw, rfl⟩)
    · exact hgW ⟨P.θ_subset_openFace hp, hP hp⟩
    · exact hδW (P.γ_subset hw)
  obtain ⟨Q, hQ⟩ := R.exists_disk hg hδ P hΛ
  obtain ⟨T, hT⟩ := exists_tubes_sub hg hδ Q (R.isOpen_O _) hP
  obtain ⟨S, hS, hS'⟩ := exists_stepPre_of_tubes hg hδ T
  exact ⟨S, hS ▸ hQ, hS' ▸ hT⟩

end TopComb.TolerantTverberg.Dimension
