module

public import TopComb.TransformationGroups.SemifreeDisks.FixedDisk

/-!
# A linear chart at the centre of the fixed disk

At the centre of the fixed disk of a smooth circle action (`FixedDisk`) there is an orthogonal chart
in which the disk is a linear isometry of its parameter space onto the fixed subspace
(`FixedDisk.exists_ball_chart`).
-/

@[expose] public section

noncomputable section

open Set Filter Function Manifold Topology Module Metric
open scoped ContDiff Manifold InnerProductSpace

namespace TopComb.SemifreeDisks

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless]
  {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N] [T2Space N]
  [MulAction Circle N] [ContMDiffSMul (𝓡 1) J ∞ Circle N]
  {q : N → ℝ} {Ω : Set U} {j : U → N}

/-- **The chart at the centre of the fixed disk.** There are an orthogonal representation `V` of the
circle, a linear isometry `L` of the parameter space `U` of the disk onto the fixed subspace of `V`
and an orthogonal chart `χ` at the centre, whose image is an open ball, with `χ ∘ j = L`. -/
theorem FixedDisk.exists_ball_chart (h : FixedDisk J q Ω j) :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
      (_ : FiniteDimensional ℝ V) (_ : DistribMulAction Circle V) (_ : SMulCommClass Circle ℝ V)
      (_ : ContinuousSMul Circle V), finrank ℝ V = finrank ℝ E ∧
      (∀ (g : Circle) (v : V), ‖g • v‖ = ‖v‖) ∧
      ∃ (L : U →ₗᵢ[ℝ] V) (χ : OpenPartialHomeomorph N V) (ρ : ℝ), range L = fixedSubspace V ∧
        0 < ρ ∧ ρ ≤ 1 ∧ IsOrthogonalChart J χ (j 0) ∧ χ.target = ball 0 ρ ∧
        ∀ y, ‖y‖ < ρ → j y ∈ χ.source ∧ χ (j y) = L y := by
  have h0 : (0 : U) ∈ closedBall (0 : U) 1 := mem_closedBall_self zero_le_one
  obtain ⟨V, _, _, _, _, _, _, hdim, hiso, χ, hχ⟩ := exists_orthogonal_chart J (h.fixed h0)
  obtain ⟨ℓ, S, hS, h0S, hℓS, hℓj, hℓ'⟩ := h.exists_left_inverse h0 hχ
  have hℓ := hℓS.contDiffAt (hS.mem_nhds h0S)
  obtain ⟨hf, hfi⟩ := h.chart_smooth h0 hχ
  let f : U → V := fun z ↦ χ (j z)
  let V₀ : Submodule ℝ V := fixedSubspace V
  have hf0 : f 0 = 0 := hχ.map_eq
  have hfd : HasFDerivAt f (fderiv ℝ f 0) 0 := (hf.differentiableAt (by simp)).hasFDerivAt
  let Ω' : Set U := (ball 0 1) ∩ j ⁻¹' χ.source
  have hΩ' : IsOpen Ω' := by
    have h1 : ContinuousOn j (ball 0 1) :=
      h.smooth_map.continuousOn.mono (ball_subset_closedBall.trans h.subset)
    exact h1.isOpen_inter_preimage isOpen_ball χ.open_source
  have h0Ω' : (0 : U) ∈ Ω' := ⟨mem_ball_self one_pos, hχ.mem_source⟩
  have hfΩ' : ContDiffOn ℝ ∞ f Ω' := by
    refine contMDiffOn_iff_contDiffOn.1 (hχ.smooth.comp (h.smooth_map.mono fun z hz ↦ ?_)
      fun z hz ↦ hz.2)
    exact h.subset (ball_subset_closedBall hz.1)
  have hfV₀ {z : U} (hz : z ∈ Ω') : f z ∈ V₀ :=
    (hχ.fixed_iff hz.2).2 (h.fixed (ball_subset_closedBall hz.1))
  -- The derivative of the disk at the centre is an isomorphism onto the fixed subspace.
  have hDf (u : U) : fderiv ℝ f 0 u ∈ V₀ := fun g ↦ by
    let S : V →L[ℝ] V := ⟨DistribSMul.toLinearMap ℝ V g, continuous_const_smul g⟩
    have h1 : HasFDerivAt f (S.comp (fderiv ℝ f 0)) 0 := by
      refine (S.hasFDerivAt.comp 0 hfd).congr_of_eventuallyEq ?_
      filter_upwards [hΩ'.mem_nhds h0Ω'] with z hz
      exact (hfV₀ hz g).symm
    exact DFunLike.congr_fun (h1.unique hfd) u
  have hDfs (v : V₀) : fderiv ℝ f 0 (fderiv ℝ ℓ 0 v) = v := by
    have hq0 : ∀ᶠ w in 𝓝 (0 : V), q (χ.symm w) < 1 := by
      have h1 : ContinuousAt (fun w ↦ q (χ.symm w)) 0 :=
        h.smooth.continuous.continuousAt.comp (χ.continuousAt_symm hχ.zero_mem)
      have h2 : q (χ.symm 0) < 1 := by
        rw [hχ.symm_zero, h.lt_one_iff h0, norm_zero]
        exact one_pos
      exact h1.eventually (gt_mem_nhds h2)
    have h1 : ∀ᶠ w : V₀ in 𝓝 0, f (ℓ w) = w := by
      have hc : Tendsto (fun w : V₀ ↦ (w : V)) (𝓝 0) (𝓝 0) :=
        continuous_subtype_val.tendsto' _ _ rfl
      filter_upwards [hc.eventually hq0, hc.eventually hℓ',
        hc.eventually (χ.open_target.mem_nhds hχ.zero_mem)] with w h1 h2 h3
      obtain ⟨z, hz, hzw⟩ := (h.mem_iff (χ.symm (w : V))).1 ⟨fun g ↦ by
        rw [(hχ.smul_symm g h3).2, w.2 g], h1.le⟩
      change χ (j (ℓ w)) = w
      rw [h2 z hz hzw, hzw, χ.right_inv h3]
    have h2 : HasFDerivAt ℓ (fderiv ℝ ℓ 0) (V₀.subtypeL 0) := by
      rw [map_zero]
      exact (hℓ.differentiableAt (by simp)).hasFDerivAt
    have hℓ0 : ℓ 0 = 0 := by
      have := hℓj.self_of_nhds
      rwa [hχ.map_eq] at this
    have h3 : HasFDerivAt f (fderiv ℝ f 0) (ℓ (V₀.subtypeL 0)) := by rwa [map_zero, hℓ0]
    have h4 := (h3.comp (0 : V₀) (h2.comp (0 : V₀) V₀.subtypeL.hasFDerivAt)).unique
      (V₀.subtypeL.hasFDerivAt.congr_of_eventuallyEq (f₁ := f ∘ ℓ ∘ V₀.subtypeL)
        (show ∀ᶠ w : V₀ in 𝓝 0, (f ∘ ℓ ∘ V₀.subtypeL) w = V₀.subtypeL w from h1))
    exact DFunLike.congr_fun h4 v
  have hUV : finrank ℝ U = finrank ℝ V₀ :=
    (LinearEquiv.ofBijective ((fderiv ℝ f 0).toLinearMap.codRestrict V₀ hDf)
      ⟨fun u v huv ↦ hfi (congrArg Subtype.val huv),
        fun v ↦ ⟨fderiv ℝ ℓ 0 v, Subtype.ext (hDfs v)⟩⟩).finrank_eq
  let L₀ : U ≃ₗᵢ[ℝ] V₀ :=
    (stdOrthonormalBasis ℝ U).equiv (stdOrthonormalBasis ℝ V₀) (finCongr hUV)
  let L : U →ₗᵢ[ℝ] V := V₀.subtypeₗᵢ.comp L₀.toLinearIsometry
  have hLV (y : U) : L y ∈ V₀ := (L₀ y).2
  -- The change of coordinates.
  let M : V →L[ℝ] U :=
    (L₀.symm.toContinuousLinearEquiv : V₀ →L[ℝ] U).comp V₀.orthogonalProjectionOnto
  have hLM (v : V) : L (M v) = fixedPart v := by
    change ((L₀ (L₀.symm (V₀.orthogonalProjectionOnto v)) : V₀) : V) = _
    rw [L₀.apply_symm_apply]
    rfl
  have hML (y : U) : M (L y) = y := by
    refine L.injective ?_
    rw [hLM]
    have := fixedPart_add (V₀ᗮ.zero_mem) (hLV y)
    rwa [zero_add] at this
  let P₁ : V →L[ℝ] V := ContinuousLinearMap.id ℝ V - V₀.starProjection
  let B : V → V := fun v ↦ P₁ v + f (M v)
  have hBP (v : V) : B v = normalPart v + f (M v) := rfl
  let O : Set V := M ⁻¹' Ω'
  have hO : IsOpen O := hΩ'.preimage M.continuous
  have h0O : (0 : V) ∈ O := by
    change M 0 ∈ Ω'
    rwa [map_zero]
  have hB : ContDiffOn ℝ ∞ B O :=
    P₁.contDiff.contDiffOn.add (hfΩ'.comp M.contDiff.contDiffOn fun v hv ↦ hv)
  let DB : V →L[ℝ] V := P₁ + (fderiv ℝ f 0).comp M
  have hDB : HasFDerivAt B DB 0 := by
    have h1 : HasFDerivAt f (fderiv ℝ f 0) (M 0) := by rwa [map_zero]
    exact P₁.hasFDerivAt.add (h1.comp 0 M.hasFDerivAt)
  have hDBi : Injective DB := by
    refine (injective_iff_map_eq_zero DB).2 fun v hv ↦ ?_
    have h1 : normalPart v + fderiv ℝ f 0 (M v) = 0 := hv
    have h2 := normalPart_add (normalPart_mem v) (hDf (M v))
    have h3 := fixedPart_add (normalPart_mem v) (hDf (M v))
    have h4 : normalPart (0 : V) = 0 := normalPart_eq_zero_iff.2 V₀.zero_mem
    have h5 : fixedPart (0 : V) = 0 := map_zero V₀.starProjection
    rw [h1] at h2 h3
    have h6 : M v = 0 := hfi (by rw [map_zero, ← h3, h5])
    rw [← normalPart_add_fixedPart v, ← h2, h4, ← hLM, h6, map_zero, zero_add]
  let e : V ≃L[ℝ] V := (LinearEquiv.ofInjectiveEndo DB.toLinearMap hDBi).toContinuousLinearEquiv
  obtain ⟨Θ, hΘB, h0Θ, hΘO, hΘs⟩ := TauCeti.ContDiffOn.exists_openPartialHomeomorph hB hO h0O
    (by simp) (e := e) (by
      rw [hDB.fderiv]
      ext v
      rfl)
  have hΘ (v : V) : Θ v = B v := congrFun hΘB v
  have hΘ0 : Θ 0 = 0 := by
    rw [hΘ, hBP, map_zero, hf0, add_zero]
    exact normalPart_eq_zero_iff.2 V₀.zero_mem
  let χ₁ : OpenPartialHomeomorph N V := χ.trans Θ.symm
  have h0t : (0 : V) ∈ χ₁.target := by
    refine ⟨h0Θ, ?_⟩
    change Θ 0 ∈ χ.target
    rw [hΘ0]
    exact hχ.zero_mem
  obtain ⟨ρ₀, hρ₀, hρ₀t⟩ := Metric.isOpen_iff.1 χ₁.open_target 0 h0t
  let ρ := min ρ₀ 1
  have hρ : 0 < ρ := lt_min hρ₀ one_pos
  have hρt : ball (0 : V) ρ ⊆ χ₁.target := (ball_subset_ball (min_le_left _ _)).trans hρ₀t
  let χ₂ : OpenPartialHomeomorph N V := (χ₁.symm.restrOpen (ball 0 ρ) isOpen_ball).symm
  have hsrc (x : N) : x ∈ χ₂.source ↔ x ∈ χ.source ∧ χ x ∈ Θ.target ∧ ‖Θ.symm (χ x)‖ < ρ := by
    change (x ∈ χ₁.source ∧ χ₁ x ∈ ball (0 : V) ρ) ↔ _
    rw [mem_ball_zero_iff]
    change ((x ∈ χ.source ∧ χ x ∈ Θ.target) ∧ ‖Θ.symm (χ x)‖ < ρ) ↔ _
    rw [and_assoc]
  have htgt : χ₂.target = ball 0 ρ := inter_eq_right.2 hρt
  have hχ₂ (x : N) : χ₂ x = Θ.symm (χ x) := rfl
  have hBΘ {v : V} (hv : ‖v‖ < ρ) : v ∈ Θ.source ∧ B v ∈ χ.target := by
    have := hρt (mem_ball_zero_iff.2 hv)
    exact ⟨this.1, hΘ v ▸ this.2⟩
  have hBG (g : Circle) {v : V} (hv : ‖v‖ < ρ) : g • B v = B (g • v) := by
    have h1 : M (g • v) = M v := L.injective (by rw [hLM, hLM, fixedPart_smul hiso])
    have h2 : M v ∈ Ω' := hΘO (hBΘ hv).1
    rw [hBP, hBP, h1, smul_add, hfV₀ h2 g, normalPart_smul hiso]
  -- Points of the domain are the points `B v`.
  have hpt {x : N} (hx : x ∈ χ₂.source) (g : Circle) :
      g • x ∈ χ₂.source ∧ χ₂ (g • x) = g • χ₂ x := by
    obtain ⟨h1, h2, h3⟩ := (hsrc x).1 hx
    let v := Θ.symm (χ x)
    have hv : B v = χ x := by rw [← hΘ]; exact Θ.right_inv h2
    have hgv : ‖g • v‖ < ρ := by rwa [hiso]
    have h4 : χ (g • x) = Θ (g • v) := by rw [hχ.map_smul g x h1, ← hv, hBG g h3, hΘ]
    have h5 : Θ.symm (χ (g • x)) = g • v := by rw [h4, Θ.left_inv (hBΘ hgv).1]
    refine ⟨(hsrc _).2 ⟨hχ.smul_mem g x h1, ?_, by rwa [h5]⟩, h5⟩
    rw [h4]
    exact Θ.map_source (hBΘ hgv).1
  have hj {y : U} (hy : ‖y‖ < ρ) : j y ∈ χ₂.source ∧ χ₂ (j y) = L y := by
    have h1 : ‖L y‖ < ρ := by rwa [L.norm_map]
    have h2 : y ∈ Ω' := by
      have := hΘO (hBΘ h1).1
      change M (L y) ∈ Ω' at this
      rwa [hML] at this
    have h3 : χ (j y) = Θ (L y) := by
      rw [hΘ, hBP, hML, normalPart_eq_zero_iff.2 (hLV y), zero_add]
    have h4 : Θ.symm (χ (j y)) = L y := by rw [h3, Θ.left_inv (hBΘ h1).1]
    refine ⟨(hsrc _).2 ⟨h2.2, ?_, by rwa [h4]⟩, h4⟩
    rw [h3]
    exact Θ.map_source (hBΘ h1).1
  refine ⟨V, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hdim, hiso, L, χ₂, ρ, ?_, hρ, min_le_right _ _, ⟨?_, ?_, ?_, ?_,
      fun g x hx ↦ (hpt hx g).1, fun g x hx ↦ (hpt hx g).2⟩, htgt, fun y hy ↦ hj hy⟩
  · ext v
    refine ⟨?_, fun hv ↦ ⟨L₀.symm ⟨v, hv⟩, ?_⟩⟩
    · rintro ⟨y, rfl⟩
      exact hLV y
    · change ((L₀ (L₀.symm ⟨v, hv⟩) : V₀) : V) = v
      rw [L₀.apply_symm_apply]
  · exact (hj (by rwa [norm_zero])).1
  · rw [(hj (by rwa [norm_zero])).2, map_zero]
  · refine (hΘs.contMDiffOn.comp (hχ.smooth.mono fun x hx ↦ ((hsrc x).1 hx).1)
      fun x hx ↦ ((hsrc x).1 hx).2.1)
  · rw [htgt]
    refine hχ.smooth_symm.comp (t := χ.target) (f := Θ) ?_ fun v hv ↦ ?_
    · refine ContDiffOn.contMDiffOn ?_
      rw [hΘB]
      exact hB.mono fun v hv ↦ hΘO (hBΘ (mem_ball_zero_iff.1 hv)).1
    · change Θ v ∈ χ.target
      rw [hΘ]
      exact (hBΘ (mem_ball_zero_iff.1 hv)).2

end TopComb.SemifreeDisks
