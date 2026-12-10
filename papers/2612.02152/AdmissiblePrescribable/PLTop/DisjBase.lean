module

public import AdmissiblePrescribable.PLTop.DisjInv
public import AdmissiblePrescribable.PLTop.DisjPaths
public import AdmissiblePrescribable.PLTop.Tube
public import AdmissiblePrescribable.PLTop.GPTransfer
public import AdmissiblePrescribable.PLTop.PolyBasic

@[expose] public section

/-!
# Step 0 of the proof of Thm 6.1

`f` itself satisfies the invariants at level `0`. The ball: a two-segment path `x₀ → c → y₀` in
`relint σ₀` avoids, except at its ends, a closed `DimLE (d₀ - 2)` cover of the points of `σ₀`
with a second preimage in `|K|` (strong general position, faces of dimension `≤ d - 2`;
`exists_path_openFace_indep`). `f` is injective on a neighbourhood of the path in `σ₀` (near
`x₀`, `y₀` by the injective affine sheets, elsewhere off the cover; `X ≠ Y`). Both come from
`exists_cp` (`DisjPaths.lean`, with no planes to avoid). `δ = f ∘ T` for a
tube `T` (`exists_tube`, frame `edgeMap σ₀`, reindexed to `Fin q₀`) in that neighbourhood.
Invariant 6: `f(σ₀ \ T(int I))` is compact and misses a clean point of `δ(int I)`. Invariant 7:
`sheetSign_comp` with `det R > 0` and `exists_sheetSign`.
-/

noncomputable section

open Set Filter Topology Module Finset

namespace AdmissiblePrescribable

/-! ### Auxiliary facts -/

/-- The difference of two points of a face is a direction of the face. -/
private theorem sub_mem_faceDir_of_mem_face {N : ℕ} {σ : Finset (Fin (N + 1))}
    {z w : Fin (N + 1) → ℝ} (hz : z ∈ face σ) (hw : w ∈ face σ) : z - w ∈ faceDir σ := by
  refine mem_faceDir.2 ⟨?_, fun u hu => ?_⟩
  · simp only [Pi.sub_apply, Finset.sum_sub_distrib, hz.1.2, hw.1.2, sub_self]
  · simp only [Pi.sub_apply, zero_of_mem_face hz hu, zero_of_mem_face hw hu, sub_self]

/-- A point of the plane of a face with positive coordinates on the face is in the open face. -/
private theorem mem_openFace_of_sub_mem_faceDir {N : ℕ} {σ : Finset (Fin (N + 1))}
    {z x : Fin (N + 1) → ℝ} (hx : x ∈ face σ) (hzx : z - x ∈ faceDir σ)
    (hpos : ∀ v ∈ σ, 0 < z v) : z ∈ openFace σ := by
  obtain ⟨hsum, hoff⟩ := mem_faceDir.1 hzx
  refine mem_openFace_of_pos hpos (fun u hu => ?_) ?_
  · have h := hoff u hu
    rwa [Pi.sub_apply, zero_of_mem_face hx hu, sub_zero] at h
  · simp only [Pi.sub_apply, Finset.sum_sub_distrib, hx.1.2, sub_eq_zero] at hsum
    exact hsum

/-- The sign of a positive determinant is `1`. -/
private theorem sdet_eq_one {n : ℕ} {T : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ}
    (hT : 0 < LinearMap.det T) : sdet T = 1 := by
  rw [sdet, sign_pos hT]
  rfl

/-- The reindexing `ℝ^m ≃ ℝ^n` along `m = n`. -/
private def reindex {m n : ℕ} (h : m = n) : (Fin m → ℝ) ≃ₗ[ℝ] Fin n → ℝ :=
  LinearEquiv.funCongrLeft ℝ ℝ (finCongr h.symm)

/-- Reindexing the first block does not change the sign. -/
private theorem sheetSign_reindex {d m n : ℕ} (h : m = n) (L : (Fin n → ℝ) →ₗ[ℝ] Fin d → ℝ)
    (l : List (Block d)) :
    sheetSign ((⟨m, L ∘ₗ (reindex h).toLinearMap⟩ : Block d) :: l) =
      sheetSign ((⟨n, L⟩ : Block d) :: l) := by
  subst h
  rfl

/-- The affine map `u ↦ a + L (u - w)`. -/
private def affAt {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (a : W) (L : V →ₗ[ℝ] W) (w : V) : V →ᵃ[ℝ] W where
  toFun u := a + L (u - w)
  linear := L
  map_vadd' p v := by
    simp only [vadd_eq_add, add_sub_assoc, map_add]
    abel

namespace DisjData

variable {r d : ℕ} (D : DisjData r d)

/-- The list of the sheets starts with sheet `0`. -/
private theorem ofFn_eq_cons {α : Type*} (F : Fin r → α) :
    List.ofFn F = F D.i0 :: (List.ofFn F).drop (0 + 1) := by
  have h := List.drop_eq_getElem_cons (l := List.ofFn F) (i := 0)
    (by simp only [List.length_ofFn]; have := D.two_le; omega)
  rw [List.drop_zero, List.getElem_ofFn] at h
  exact h

/-- **Step 0**: `f` satisfies the invariants at level `0`. -/
theorem base : D.StepInv 0 D.f := by
  refine ⟨D.gp, D.sgp, fun _ _ _ => rfl, fun _ _ => ⟨rfl, fun _ _ => rfl⟩,
    fun _ _ _ _ _ => rfl, fun _ => ⟨1, one_pos, fun _ _ _ => rfl⟩, fun _ => ⟨1, one_pos, fun _ _ _ => rfl⟩, ?_⟩
  have hσK := D.exact.1 D.i0
  have hσne : (D.σ D.i0).Nonempty := D.K.nonempty_of_mem _ hσK
  have hq : D.qq 0 = #(D.σ D.i0) - 1 := by
    rw [D.qq_zero, D.card_σ, Nat.add_sub_cancel]
  have h2 := D.two_le_qq 0 (by have := D.two_le; omega)
  have h3 : 3 ≤ #(D.σ D.i0) := by omega
  have hx₀ := D.x_mem_openFace D.i0
  have hy₀ := D.y_mem_openFace D.i0
  -- the path `x₀ → c → y₀` and the neighbourhood `O` of it on which `f` is injective on `σ₀`
  obtain ⟨cp, hind, hθ, -, ⟨O, hO, hθO, hinj⟩, -, -⟩ := exists_cp (D := D) D.sgp D.gp.2.1 D.i0
    (D.AX_spec D.i0) (D.AY_spec D.i0) h3 (VX := ⊥) (VY := ⊥)
    (by rw [inf_bot_eq, finrank_bot]; omega) (by rw [inf_bot_eq, finrank_bot]; omega)
  -- the tube
  set e : (Fin (D.qq 0) → ℝ) →ₗ[ℝ] Fin (D.N + 1) → ℝ :=
    edgeMap (D.σ D.i0) ∘ₗ (reindex hq).toLinearMap with he_def
  have he : Function.Injective e := (edgeMap_injective _).comp (reindex hq).injective
  have herange : LinearMap.range e = faceDir (D.σ D.i0) := by
    rw [he_def, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _), range_edgeMap hσne]
  have hseg1 : segment ℝ (D.x D.i0) cp ⊆ twoSeg (D.x D.i0) cp (D.y D.i0) := subset_union_left
  have hseg2 : segment ℝ cp (D.y D.i0) ⊆ twoSeg (D.x D.i0) cp (D.y D.i0) := subset_union_right
  have hcp : cp ∈ openFace (D.σ D.i0) := hθ (hseg1 (right_mem_segment ℝ _ _))
  have hcx : cp - D.x D.i0 ∈ LinearMap.range e := by
    rw [herange]
    exact sub_mem_faceDir_of_mem_face (openFace_subset_face _ hcp) (openFace_subset_face _ hx₀)
  have hyc : D.y D.i0 - cp ∈ LinearMap.range e := by
    rw [herange]
    exact sub_mem_faceDir_of_mem_face (openFace_subset_face _ hy₀) (openFace_subset_face _ hcp)
  have hO' : IsOpen (O ∩ ⋂ v ∈ D.σ D.i0, {z : Fin (D.N + 1) → ℝ | 0 < z v}) :=
    hO.inter (isOpen_biInter_finset fun v _ => isOpen_lt continuous_const (continuous_apply v))
  have hθO' : twoSeg (D.x D.i0) cp (D.y D.i0) ⊆
      O ∩ ⋂ v ∈ D.σ D.i0, {z : Fin (D.N + 1) → ℝ | 0 < z v} := fun z hz =>
    ⟨hθO hz, mem_iInter₂.2 fun v hv => pos_of_mem_openFace (hθ hz) hv⟩
  obtain ⟨T, Tinv, uA, uB, RA, RB, hT_pl, hTinv_pl, hT_aff, hTinv_T, hT_Tinv, hTO, -, huA, huB,
    hT_uA, hT_uB, hT_affA, hT_affB, hRA, hRB, -⟩ :=
    exists_tube e he hcx hyc hind hO' (hseg1.trans hθO') (hseg2.trans hθO')
  have hTface : ∀ u ∈ unitCube (D.qq 0), T u ∈ openFace (D.σ D.i0) := fun u hu =>
    mem_openFace_of_sub_mem_faceDir (openFace_subset_face _ hx₀) (herange ▸ hT_aff u)
      fun v hv => mem_iInter₂.1 (hTO ⟨u, hu, rfl⟩).2 v hv
  have hTcont : Continuous T := continuousOn_univ.1 hT_pl.continuousOn
  have hTinvcont : Continuous Tinv := continuousOn_univ.1 hTinv_pl.continuousOn
  -- the signs
  have hsig : ∀ (A : (Fin (D.N + 1) → ℝ) →ᵃ[ℝ] Fin d → ℝ)
      (R : (Fin (D.qq 0) → ℝ) →ₗ[ℝ] Fin (D.qq 0) → ℝ), 0 < LinearMap.det R →
      ∀ l : List (Block d), sheetSign ((⟨D.qq 0, A.linear ∘ₗ (e ∘ₗ R)⟩ : Block d) :: l) =
        sheetSign ((⟨#(D.σ D.i0) - 1, A.linear ∘ₗ edgeMap (D.σ D.i0)⟩ : Block d) :: l) := by
    intro A R hR l
    have h := sheetSign_comp [] l ((A.linear ∘ₗ edgeMap (D.σ D.i0)) ∘ₗ (reindex hq).toLinearMap) R
    rw [sdet_eq_one hR, one_mul] at h
    exact h.trans (sheetSign_reindex hq _ l)
  have hX : D.sigX 0 ((D.AX D.i0).comp (affAt (D.x D.i0) (e ∘ₗ RA) uA)) =
      sheetSign (List.ofFn D.JX) := by
    rw [D.ofFn_eq_cons D.JX]
    exact hsig (D.AX D.i0) RA hRA _
  have hY : D.sigY 0 ((D.AY D.i0).comp (affAt (D.y D.i0) (e ∘ₗ RB) uB)) =
      sheetSign (List.ofFn D.JY) := by
    rw [D.ofFn_eq_cons D.JY]
    exact hsig (D.AY D.i0) RB hRB _
  obtain ⟨c, hc, hcX, hcY⟩ := D.exists_sheetSign
  refine ⟨fun u => D.f (T u), uA, uB, (D.AX D.i0).comp (affAt (D.x D.i0) (e ∘ₗ RA) uA),
    (D.AY D.i0).comp (affAt (D.y D.i0) (e ∘ₗ RB) uB), ?_, ?_, ?_, huA, huB,
    (congrArg D.f hT_uA).trans (D.f_x _), (congrArg D.f hT_uB).trans (D.f_y _), ?_, ?_, ?_,
    by rw [hX, hY, hcX, hcY, neg_neg], by rw [hX, hcX]; rcases hc with rfl | rfl <;> norm_num⟩
  · -- `δ` is PL
    exact D.gp.1.isPiecewiseAffineOn.comp (hT_pl.mono (subset_univ _)) fun u hu =>
      face_subset_space hσK (openFace_subset_face _ (hTface u hu))
  · -- `δ` is injective
    intro u hu u' hu' h
    have h' : T u = T u' := hinj ⟨(hTO ⟨u, hu, rfl⟩).1, openFace_subset_face _ (hTface u hu)⟩
      ⟨(hTO ⟨u', hu', rfl⟩).1, openFace_subset_face _ (hTface u' hu')⟩ h
    rw [← hTinv_T u, h', hTinv_T]
  · -- `δ(I) ⊆ f(relint σ₀)`
    intro j hj
    obtain rfl : j = D.i0 := Fin.ext (show (j : ℕ) = 0 by omega)
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨T u, hTface u hu, rfl⟩
  · -- `δ` is affine near `w_X`
    obtain ⟨ε, hε, hεA⟩ := D.AX_spec D.i0
    have hTε : T ⁻¹' Metric.ball (D.x D.i0) ε ∈ 𝓝 uA :=
      hTcont.continuousAt.preimage_mem_nhds (by rw [hT_uA]; exact Metric.ball_mem_nhds _ hε)
    filter_upwards [hT_affA, isOpen_interior.mem_nhds huA, hTε] with w hw hwI hwε
    show D.f (T w) = D.AX D.i0 (D.x D.i0 + e (RA (w - uA)))
    rw [hεA _ (openFace_subset_face _ (hTface w (interior_subset hwI))) hwε, hw]
  · -- `δ` is affine near `w_Y`
    obtain ⟨ε, hε, hεA⟩ := D.AY_spec D.i0
    have hTε : T ⁻¹' Metric.ball (D.y D.i0) ε ∈ 𝓝 uB :=
      hTcont.continuousAt.preimage_mem_nhds (by rw [hT_uB]; exact Metric.ball_mem_nhds _ hε)
    filter_upwards [hT_affB, isOpen_interior.mem_nhds huB, hTε] with w hw hwI hwε
    show D.f (T w) = D.AY D.i0 (D.y D.i0 + e (RB (w - uB)))
    rw [hεA _ (openFace_subset_face _ (hTface w (interior_subset hwI))) hwε, hw]
  · -- invariant 6: `f(σ₀ \ T(int I))` is compact and misses `z`
    rintro z ⟨u₀, hu₀, rfl⟩ hz
    obtain ⟨p, -, -, huniq⟩ := hz D.i0 le_rfl
    have hp₀ : T u₀ ∈ face (D.σ D.i0) :=
      openFace_subset_face _ (hTface u₀ (interior_subset hu₀))
    have hpu : T u₀ = p := huniq _ hp₀ rfl
    have hW : IsOpen (Tinv ⁻¹' interior (unitCube (D.qq 0))) :=
      isOpen_interior.preimage hTinvcont
    have hCc : IsCompact (D.f '' (face (D.σ D.i0) \ Tinv ⁻¹' interior (unitCube (D.qq 0)))) :=
      ((isCompact_closedFace _).diff hW).image_of_continuousOn
        (D.gp.2.1.mono (sdiff_subset.trans (face_subset_space hσK)))
    have hzC : D.f (T u₀) ∉ D.f '' (face (D.σ D.i0) \ Tinv ⁻¹' interior (unitCube (D.qq 0))) := by
      rintro ⟨p', ⟨hp'f, hp'W⟩, hp'z⟩
      apply hp'W
      rw [Set.mem_preimage, (huniq p' hp'f hp'z).trans hpu.symm, hTinv_T]
      exact hu₀
    filter_upwards [hCc.isClosed.isOpen_compl.mem_nhds hzC] with z' hz'C hall
    obtain ⟨p', hp', rfl⟩ := hall D.i0 le_rfl
    have hp'f := openFace_subset_face _ hp'
    have hp'W : Tinv p' ∈ interior (unitCube (D.qq 0)) := by
      by_contra hcon
      exact hz'C ⟨p', ⟨hp'f, hcon⟩, rfl⟩
    refine ⟨Tinv p', interior_subset hp'W, ?_⟩
    show D.f (T (Tinv p')) = D.f p'
    rw [hT_Tinv p' (herange ▸ sub_mem_faceDir_of_mem_face hp'f (openFace_subset_face _ hx₀))]

end DisjData

end AdmissiblePrescribable
