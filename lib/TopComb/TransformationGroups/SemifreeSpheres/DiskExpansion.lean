module

public import TopComb.TransformationGroups.SemifreeSpheres.StraightChart
public import TopComb.TransformationGroups.SemifreeDisks.InvariantField
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Extension
public import TauCeti.Geometry.Manifold.Immersion.Differential
public import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph

/-!
# Orthogonal charts in which a disk of fixed points is linear

Let `d` be a smoothly embedded disk of fixed points of a smooth circle action on a compact manifold.
The radial field on `d` extends to an invariant field on the manifold, whose flow expands the disk
equivariantly (`FixedCell.exists_expansion`). Hence there is an orthogonal chart at the centre, with
values in balls of any radius, in which the entire disk is linear
(`FixedCell.exists_linear_chart`).
-/

@[expose] public section

noncomputable section

open Set Filter Function Manifold Topology Module Metric Bundle
open scoped ContDiff Manifold InnerProductSpace

namespace TopComb.SemifreeSpheres

open SemifreeDisks

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type} [TopologicalSpace N] [ChartedSpace H N] [MulAction Circle N]
  [FiniteDimensional ℝ U] [FiniteDimensional ℝ E] [J.Boundaryless] [IsManifold J ∞ N]
  [T2Space N] [ContMDiffSMul (𝓡 1) J ∞ Circle N] {Ω : Set U} {d : U → N}

/-- A smoothly embedded disk is an embedding on an open neighbourhood of the closed ball. -/
theorem FixedCell.exists_isEmbedding (h : FixedCell J Ω d) :
    ∃ W : TopologicalSpace.Opens U, closedBall 0 1 ⊆ (W : Set U) ∧ (W : Set U) ⊆ Ω ∧
      IsEmbedding fun y : W ↦ d y := by
  have hloc (y : U) (hy : y ∈ closedBall (0 : U) 1) : ∃ u ∈ 𝓝 y, InjOn d u := by
    obtain ⟨V, _, _, _, _, _, _, -, -, χ, hχ⟩ := exists_orthogonal_chart J (h.fixed y hy)
    obtain ⟨ℓ, -, -, -, -, hℓ⟩ := exists_local_left_inverse (f := fun z ↦ χ (d z))
      (h.smooth_map.continuousOn.isOpen_inter_preimage h.isOpen χ.open_source)
      ⟨h.subset hy, hχ.mem_source⟩ (contMDiffOn_iff_contDiffOn.1 (hχ.smooth.comp
        (h.smooth_map.mono inter_subset_left) inter_subset_right))
      (hχ.comp_immersion (h.contMDiffAt hy) (h.immersive y hy)).2
    exact ⟨_, hℓ, LeftInvOn.injOn (f₁' := fun x ↦ ℓ (χ x)) fun z hz ↦ hz⟩
  obtain ⟨t, ht, hinj⟩ := h.injOn.exists_mem_nhdsSet (isCompact_closedBall 0 1)
    (fun y hy ↦ (h.contMDiffAt hy).continuousAt) hloc
  obtain ⟨O, hO, hBO, hOt⟩ := mem_nhdsSet_iff_exists.1 ht
  obtain ⟨K, hK, hBK, hKO⟩ := exists_compact_between (isCompact_closedBall (0 : U) 1)
    (hO.inter h.isOpen) (subset_inter hBO h.subset)
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have h1 : IsClosedEmbedding fun y : K ↦ d y :=
    (continuousOn_iff_continuous_domRestrict.1 (h.smooth_map.continuousOn.mono
      (hKO.trans inter_subset_right))).isClosedEmbedding fun y z hyz ↦
        Subtype.ext (hinj (hOt (hKO y.2).1) (hOt (hKO z.2).1) hyz)
  exact ⟨⟨interior K, isOpen_interior⟩, hBK, interior_subset.trans (hKO.trans inter_subset_right),
    h1.isEmbedding.comp (IsEmbedding.inclusion interior_subset)⟩

variable [CompactSpace N]

/-- The radial field of a disk of fixed points extends to an invariant field. -/
theorem FixedCell.exists_radial_field (h : FixedCell J Ω d) :
    ∃ Z : (x : N) → TangentSpace J x,
      ContMDiff J J.tangent ∞ (fun x ↦ (⟨x, Z x⟩ : TangentBundle J N)) ∧
      (∀ (g : Circle) x, mfderiv J J (fun y : N ↦ g • y) x (Z x) = Z (g • x)) ∧
      ∀ y ∈ ball (0 : U) 1, Z (d y) = mfderiv 𝓘(ℝ, U) J d y y := by
  obtain ⟨W, hBW, hWΩ, hemb⟩ := h.exists_isEmbedding
  let K : Set W := Subtype.val ⁻¹' closedBall (0 : U) 1
  have hK : (fun y : W ↦ d y) '' K = d '' closedBall 0 1 := by
    change (d ∘ Subtype.val) '' K = _
    rw [image_comp, show Subtype.val '' K = closedBall (0 : U) 1 from
      (Subtype.image_preimage_coe _ _).trans (inter_eq_right.2 hBW)]
  have himm (y : W) (hy : y ∈ K) : IsImmersionAt 𝓘(ℝ, U) J ∞ (fun y : W ↦ d y) y :=
    TauCeti.isImmersionAt_comp_isLocalDiffeomorphAt
      (TauCeti.isLocalDiffeomorph_subtype_val y)
      ((h.smooth_map.isImmersionAt_iff_injective_mfderiv h.isOpen (h.subset hy) (by simp)).2
        (h.immersive y hy))
  have hs : ContMDiff 𝓘(ℝ, U) J.tangent ∞ fun y : W ↦
      (⟨d y, mfderiv 𝓘(ℝ, U) J d y (y : U)⟩ : TangentBundle J N) := by
    have h1 := h.smooth_map.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
      h.isOpen.uniqueMDiffOn
    have h2 : ContMDiff 𝓘(ℝ, U) 𝓘(ℝ, U).tangent ∞ fun y : U ↦
        (⟨y, y⟩ : TangentBundle 𝓘(ℝ, U) U) := contMDiff_vectorSpace_iff_contDiff.2 contDiff_id
    refine (h1.comp_contMDiff (h2.comp contMDiff_subtype_val) fun y ↦ hWΩ y.2).congr fun y ↦ ?_
    change _ = tangentMapWithin 𝓘(ℝ, U) J d Ω ⟨(y : U), (y : U)⟩
    rw [tangentMapWithin_eq_tangentMap (h.isOpen.uniqueMDiffOn _ (hWΩ y.2))
      ((h.smooth_map.contMDiffAt (h.isOpen.mem_nhds (hWΩ y.2))).mdifferentiableAt (by simp))]
    rfl
  obtain ⟨σ, hσ, -⟩ := hemb.exists_contMDiffSection_extension (I := 𝓘(ℝ, U)) (J := J)
    (F := E) (V := fun x : N ↦ TangentSpace J x) himm
    (hK ▸ ((isCompact_closedBall (0 : U) 1).image_of_continuousOn
      (h.smooth_map.continuousOn.mono h.subset)).isClosed) isOpen_univ (subset_univ _)
    (fun y : W ↦ mfderiv 𝓘(ℝ, U) J d y (y : U)) hs
  let S : ∀ x : N, Set (TangentSpace J x) := fun x ↦
    {z | ∀ y ∈ ball (0 : U) 1, d y = x → (z : E) = mfderiv 𝓘(ℝ, U) J d y y}
  have hS (x : N) : (S x : Set E) = ⋂ y ∈ ball (0 : U) 1, ⋂ (_ : d y = x),
      {(mfderiv 𝓘(ℝ, U) J d y y : E)} := by
    ext z
    refine ⟨fun hz ↦ mem_iInter₂.2 fun y hy ↦ mem_iInter.2 fun hyx ↦ hz y hy hyx,
      fun hz y hy hyx ↦ mem_iInter.1 (mem_iInter₂.1 hz y hy) hyx⟩
  obtain ⟨Z, hZ, -, hZS, hZG⟩ := exists_invariant_field_mem_convex (I := 𝓡 1) (G := Circle)
    (J := J) (S := S) (fun x ↦ by
      rw [hS]
      exact convex_iInter₂ fun _ _ ↦ convex_iInter fun _ ↦ convex_singleton _)
    (fun x ↦ by
      rw [hS]
      exact isClosed_biInter fun _ _ ↦ isClosed_iInter fun _ ↦ isClosed_singleton)
    (fun g x z hz y hy hyx ↦ by
      have hyB := ball_subset_closedBall hy
      obtain rfl : d y = x := by
        rw [← inv_smul_smul g x, ← hyx, h.fixed y hyB]
      have hd := (h.contMDiffAt hyB).mdifferentiableAt (by simp)
      have hg : MDifferentiableAt J J (fun y : N ↦ g • y) (d y) :=
        (ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) (n := ∞) g).mdifferentiable (by simp) _
      have h1 := hasMFDerivAt_unique ((hg.hasMFDerivAt.comp y hd.hasMFDerivAt).congr_of_eventuallyEq
        (f₁ := d) (by
          filter_upwards [isOpen_ball.mem_nhds hy] with w hw
          exact (h.fixed w (ball_subset_closedBall hw) g).symm)) hd.hasMFDerivAt
      rw [← h1, show z = _ from hz y hy rfl]
      rfl)
    σ.contMDiff (fun x y hy hyx ↦ by
      subst hyx
      exact hσ ⟨y, hBW (ball_subset_closedBall hy)⟩ (ball_subset_closedBall hy))
    (isClosed_tsupport _).isCompact
  exact ⟨Z, hZ, hZG, fun y hy ↦ hZS _ y hy rfl⟩

/-- **The expansion of a disk of fixed points.** An equivariant diffeomorphism of the manifold
carries `d (ρ y)` to `d y` for all points `y` of the closed unit ball. -/
theorem FixedCell.exists_expansion (h : FixedCell J Ω d) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ Φ : N ≃ₘ^∞⟮J, J⟯ N, (∀ (g : Circle) x, Φ (g • x) = g • Φ x) ∧
      ∀ y ∈ closedBall (0 : U) 1, Φ (d (ρ • y)) = d y := by
  obtain ⟨Z, hZ, hZG, hZd⟩ := h.exists_radial_field
  obtain ⟨Θ, hΘ, h0, hadd, hΘG, hint⟩ := exists_equivariant_flow_of_invariant (I := 𝓡 1) hZ
    (isClosed_tsupport _).isCompact hZG
  have hs (t : ℝ) : ContMDiff J J ∞ (Θ t) := hΘ.comp (contMDiff_const.prodMk contMDiff_id)
  let T : ℝ := - Real.log ρ
  have hT : 0 ≤ T := neg_nonneg.2 (Real.log_nonpos hρ.le hρ1)
  have hTρ : Real.exp T * ρ = 1 := by
    rw [Real.exp_neg, Real.exp_log hρ, inv_mul_cancel₀ hρ.ne']
  let Φ : N ≃ₘ^∞⟮J, J⟯ N :=
    { toFun := Θ T
      invFun := Θ (-T)
      left_inv := fun u ↦ by rw [← hadd, neg_add_cancel, h0]
      right_inv := fun u ↦ by rw [← hadd, add_neg_cancel, h0]
      contMDiff_toFun := hs _
      contMDiff_invFun := hs _ }
  have hball : EqOn (fun y ↦ Θ T (d (ρ • y))) d (ball 0 1) := by
    intro y hy
    rw [mem_ball_zero_iff] at hy
    -- The curve `t ↦ d (exp t • ρ y)` is an integral curve for a time longer than `T`.
    obtain ⟨T', hTT', hT'⟩ : ∃ T' > T, ∀ t < T', ‖Real.exp t • ρ • y‖ < 1 := by
      have h1 : ContinuousAt (fun t : ℝ ↦ ‖Real.exp t • ρ • y‖) T := by fun_prop
      have h2 : ‖Real.exp T • ρ • y‖ < 1 := by rwa [smul_smul, hTρ, one_smul]
      obtain ⟨T', hT', h3⟩ := exists_Ico_subset_of_mem_nhds (h1.eventually (gt_mem_nhds h2))
        ⟨T + 1, lt_add_one T⟩
      refine ⟨T', hT', fun t ht ↦ ?_⟩
      rcases lt_or_ge t T with h4 | h4
      · refine lt_of_le_of_lt ?_ h2
        rw [norm_smul, norm_smul (Real.exp T), Real.norm_of_nonneg (Real.exp_pos _).le,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        gcongr
      · exact h3 ⟨h4, ht⟩
    have hγ : IsMIntegralCurveOn (fun t ↦ d (Real.exp t • ρ • y)) Z (Ioo (-1) T') := by
      intro t ht
      have hz : Real.exp t • ρ • y ∈ ball (0 : U) 1 := mem_ball_zero_iff.2 (hT' t ht.2)
      have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp t • ρ • y) (Real.exp t • ρ • y) t :=
        (Real.hasDerivAt_exp t).smul_const _
      have h2 := ((h.contMDiffAt (ball_subset_closedBall hz)).mdifferentiableAt
        (by simp)).hasMFDerivAt.comp t h1.hasFDerivAt.hasMFDerivAt
      refine (h2.congr_mfderiv ?_).hasMFDerivWithinAt
      ext
      change mfderiv 𝓘(ℝ, U) J d _ ((1 : ℝ) • Real.exp t • ρ • y) = (1 : ℝ) • Z (d _)
      rw [one_smul, one_smul, hZd _ hz]
    have h1 := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀ := 0)
      ⟨by norm_num, hT.trans_lt hTT'⟩ (hZ.of_le (by simp))
      ((hint (d (ρ • y))).isMIntegralCurveOn (Ioo (-1) T')) hγ
      (by simp only [h0, Real.exp_zero, one_smul])
    have h2 := h1 ⟨by linarith, hTT'⟩
    refine h2.trans ?_
    simp only [smul_smul, hTρ, one_smul]
  have hc : ContinuousOn d (closedBall 0 1) := h.smooth_map.continuousOn.mono h.subset
  refine ⟨Φ, hΘG T, hball.of_subset_closure (((hs T).continuous.comp_continuousOn hc).comp
    (continuous_const_smul ρ).continuousOn fun y hy ↦ ?_) hc ball_subset_closedBall
      (closure_ball (0 : U) one_ne_zero).ge⟩
  rw [mem_closedBall_zero_iff] at hy ⊢
  rw [norm_smul, Real.norm_of_nonneg hρ.le]
  exact (mul_le_mul hρ1 hy (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- **The linear chart of a disk of fixed points.** Let the disk `d` contain all fixed points near
its centre. For each `R` there are an orthogonal chart `χ` at the centre whose image contains the
ball of radius `R`, and a linear isometry `L` onto the fixed subspace, with `χ ∘ d = L` on the
closed unit ball. -/
theorem FixedCell.exists_linear_chart (h : FixedCell J Ω d)
    (hnhds : ∀ᶠ x in 𝓝 (d 0), (∀ g : Circle, g • x = x) → x ∈ d '' closedBall 0 1) (R : ℝ) :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
      (_ : FiniteDimensional ℝ V) (_ : DistribMulAction Circle V) (_ : SMulCommClass Circle ℝ V)
      (_ : ContinuousSMul Circle V), finrank ℝ V = finrank ℝ E ∧
      (∀ (g : Circle) (v : V), ‖g • v‖ = ‖v‖) ∧
      ∃ (L : U →ₗᵢ[ℝ] V) (χ : OpenPartialHomeomorph N V), range L = fixedSubspace V ∧
        IsOrthogonalChart J χ (d 0) ∧ ball 0 R ⊆ χ.target ∧
        ∀ y ∈ closedBall (0 : U) 1, d y ∈ χ.source ∧ χ (d y) = L y := by
  have h0 : (0 : U) ∈ closedBall (0 : U) 1 := mem_closedBall_self zero_le_one
  obtain ⟨V, _, _, _, _, _, _, hdim, hiso, L, χ, hL, hχ, hχL⟩ := h.exists_straight_chart hnhds
  obtain ⟨r₁, hr₁, hr₁χ⟩ := Metric.isOpen_iff.1 χ.open_target 0 hχ.zero_mem
  obtain ⟨r₂, hr₂, hr₂χ⟩ := Metric.eventually_nhds_iff_ball.1 (hχL.and
    ((h.contMDiffAt h0).continuousAt.eventually (χ.open_source.mem_nhds hχ.mem_source)))
  obtain ⟨ρ, hρ, hρr⟩ : ∃ ρ > 0, ρ ≤ 1 ∧ ρ < r₂ ∧ ρ * |R| ≤ r₁ := by
    refine ⟨min (min 1 (r₂ / 2)) (r₁ / (|R| + 1)), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), ?_, ?_⟩
    · exact ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hr₂)
    · refine (mul_le_mul (min_le_right _ _) (lt_add_one |R|).le (abs_nonneg _)
        (by positivity)).trans_eq (div_mul_cancel₀ _ (by positivity))
  obtain ⟨hρ1, hρr₂, hρr₁⟩ := hρr
  obtain ⟨Φ, hΦG, hΦ⟩ := h.exists_expansion hρ hρ1
  have hΦs {y : U} (hy : y ∈ closedBall (0 : U) 1) : Φ.symm (d y) = d (ρ • y) := by
    rw [← hΦ y hy, Φ.symm_apply_apply]
  have hΦG' (g : Circle) (x : N) : Φ.symm (g • x) = g • Φ.symm x := by
    refine Φ.injective ?_
    change Φ (Φ.symm (g • x)) = Φ (g • Φ.symm x)
    rw [hΦG, Φ.apply_symm_apply, Φ.apply_symm_apply]
  have hy₂ {y : U} (hy : y ∈ closedBall (0 : U) 1) : ρ • y ∈ ball (0 : U) r₂ := by
    rw [mem_closedBall_zero_iff] at hy
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hρ.le]
    exact (mul_le_of_le_one_right hρ.le hy).trans_lt hρr₂
  let χ' : OpenPartialHomeomorph N V :=
    (Φ.symm.toHomeomorph.transOpenPartialHomeomorph χ).transHomeomorph
      (Homeomorph.smulOfNeZero ρ⁻¹ (inv_ne_zero hρ.ne'))
  have hsrc : χ'.source = Φ.symm ⁻¹' χ.source := rfl
  have hval (x : N) : χ' x = ρ⁻¹ • χ (Φ.symm x) := rfl
  have hsymm (v : V) : χ'.symm v = Φ (χ.symm (ρ • v)) := by
    change Φ (χ.symm ((ρ⁻¹)⁻¹ • v)) = _
    rw [inv_inv]
  have htgt (v : V) : v ∈ χ'.target ↔ ρ • v ∈ χ.target := by
    change (ρ⁻¹)⁻¹ • v ∈ χ.target ↔ _
    rw [inv_inv]
  have hd (y : U) (hy : y ∈ closedBall (0 : U) 1) : d y ∈ χ'.source ∧ χ' (d y) = L y := by
    obtain ⟨h1, h2⟩ := hr₂χ _ (hy₂ hy)
    refine ⟨?_, ?_⟩
    · rw [hsrc, mem_preimage, hΦs hy]
      exact h2
    · rw [hval, hΦs hy, h1, map_smul, inv_smul_smul₀ hρ.ne']
  refine ⟨V, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hdim, hiso, L, χ', hL, ⟨(hd 0 h0).1, ?_, ?_, ?_, fun g x hx ↦ ?_,
      fun g x hx ↦ ?_⟩, fun v hv ↦ ?_, hd⟩
  · rw [(hd 0 h0).2, map_zero]
  · exact (contDiff_const_smul ρ⁻¹).contMDiff.comp_contMDiffOn
      (hχ.smooth.comp Φ.symm.contMDiff.contMDiffOn fun x hx ↦ hx)
  · refine (Φ.contMDiff.comp_contMDiffOn (hχ.smooth_symm.comp
      (contDiff_const_smul ρ).contMDiff.contMDiffOn fun v hv ↦ (htgt v).1 hv)).congr
        fun v _ ↦ hsymm v
  · change Φ.symm (g • x) ∈ χ.source
    rw [hΦG']
    exact hχ.smul_mem g _ hx
  · rw [hval, hval, hΦG', hχ.map_smul g (Φ.symm x) hx, smul_comm g]
  · rw [mem_ball_zero_iff] at hv
    refine (htgt v).2 (hr₁χ ?_)
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hρ.le]
    exact (mul_lt_mul_of_pos_left (hv.trans_le (le_abs_self R)) hρ).trans_le hρr₁

end TopComb.SemifreeSpheres
