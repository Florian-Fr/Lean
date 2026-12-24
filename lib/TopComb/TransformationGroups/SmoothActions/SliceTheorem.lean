module

public import TopComb.TransformationGroups.SmoothActions.Orbits
public import TopComb.TransformationGroups.SmoothActions.SmoothTube
public import TopComb.TransformationGroups.LocallySmoothDifferentiable
public import TauCeti.Geometry.Lie.Tangent.LeftInvariantDerivation

/-!
# The smooth slice theorem

Let a compact Lie group `G` act smoothly on a boundaryless Hausdorff second countable manifold `M`
and let `x ∈ M`. There are an orthogonal representation `V` of the isotropy group `G_x` and a smooth
tube `φ : G ×_{G_x} V → M`, that is, a `G`-diffeomorphism onto an open neighbourhood of the orbit of
`x`, with `φ[e, 0] = x` (T. tom Dieck, *Transformation Groups*, Theorem I.5.6, p. 40).

* `exists_isSmoothTube`: the slice theorem.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function Manifold Module Bundle Filter TauCeti TauCeti.Manifold

open scoped ContDiff Manifold

namespace TopComb

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

open TwistedProduct

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  [SecondCountableTopology M] [MulAction G M] [ContMDiffSMul I IM ∞ G M]

/-- **The smooth slice theorem.** For a smooth action of the compact Lie group `G` on `M` and
`x ∈ M`, there are an orthogonal representation `ρ` of `G_x` on some `ℝᵐ` and a smooth tube
`φ : G ×_{G_x} ℝᵐ → M`, an equivariant diffeomorphism onto an open neighbourhood of the orbit of
`x`, with `φ[e, 0] = x` (T. tom Dieck, *Transformation Groups*, Theorem I.5.6). -/
theorem exists_isSmoothTube (x : M) :
    ∃ (m : ℕ) (ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin m) ℝ) (hρ : Continuous ρ),
      letI := orthogonalDistribMulAction ρ
      ∃ φ : TwistedProduct (stabilizer G x) (EuclideanSpace ℝ (Fin m)) → M,
        IsSmoothTube I IM (isSmoothSubgroupAction_orthogonal I
          (isClosed_stabilizer_of_contMDiffSMul I IM x) ρ hρ) φ ∧ φ (mk 1 0) = x := by
  have hcl := isClosed_stabilizer_of_contMDiffSMul I IM (G := G) x
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := IM) ∞
  have : CompactSpace (stabilizer G x) := compactSpace_stabilizer_of_t1 x
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  obtain ⟨g_met, hinv⟩ := exists_invariant_contMDiffRiemannianMetric I IM G M
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace IM y) := ⟨g_met.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle IM ∞ EM (fun y : M ↦ TangentSpace IM y) :=
    instIsContMDiffRiemannianBundle g_met
  obtain ⟨ε, hε, hnorm, -, -, hiff⟩ := exists_riemannian_slice_ball I IM G hinv x
  set W := (orbitTangentSubspace I IM G x)ᗮ
  set τ := orthogonalSubrepresentation I IM G x hinv
  have hτ : Continuous τ := continuous_orthogonalSubrepresentation I IM G x hinv
  -- The transverse exponential map is a local diffeomorphism at `(0, w)` for small `w`.
  obtain ⟨𝔪, -, h𝔪, -, -, -⟩ :=
    TauCeti.Lie.exists_complement_data_of_isClosed_subgroup (I := I) hcl
  have hΨ := isLocalDiffeomorphAt_transverseExpSliceMap_zero I IM G x h𝔪
  have hcont : Tendsto (fun w : W ↦ ((0 : 𝔪), w)) (𝓝 0) (𝓝 (0, 0)) :=
    (continuous_const.prodMk continuous_id).tendsto 0
  obtain ⟨δ, hδ, hδΨ⟩ := Metric.mem_nhds_iff.mp (hcont.eventually hΨ.eventually)
  set r := min ε δ
  have hr : 0 < r := lt_min hε hδ
  obtain ⟨m, ρ, c, hρ, hc⟩ := exists_orthogonalOp_of_contRepresentation τ hτ
  refine ⟨m, ρ, hρ, ?_⟩
  let _ := orthogonalDistribMulAction ρ
  have hcs (h : stabilizer G x) (v : EuclideanSpace ℝ (Fin m)) :
      c.symm (h • v) = τ h (c.symm v) := by
    rw [c.symm_apply_eq, hc, c.apply_symm_apply]
    rfl
  let β := OpenPartialHomeomorph.univBall (0 : W) r
  have hβ (w : W) : (β w : W) ∈ Metric.ball (0 : W) r := by
    rw [← OpenPartialHomeomorph.univBall_target (0 : W) hr]
    exact β.map_source (by simp [β])
  have hβε (w : W) : (β w : W) ∈ Metric.ball (0 : W) ε :=
    Metric.ball_subset_ball (min_le_left _ _) (hβ w)
  have hβτ (h : stabilizer G x) (w : W) : β (τ h w) = τ h (β w) := by
    have h1 (w : W) : β w = ballHomeomorph hr w := by
      rw [coe_ballHomeomorph]
      simp [β, OpenPartialHomeomorph.univBall, hr, OpenPartialHomeomorph.unitBallBall,
        OpenPartialHomeomorph.univUnitBall_apply, smul_smul]
    rw [h1, h1]
    exact coe_ballHomeomorph_map hr (τ h)
      (norm_orthogonalSubrepresentation_apply I IM G x hinv h) w
  have hβinj : Injective β := fun w w' h ↦
    β.injOn (by simp [β]) (by simp [β]) h
  have hβs : ContDiff ℝ ∞ β := OpenPartialHomeomorph.contDiff_univBall
  let σ : EuclideanSpace ℝ (Fin m) → M :=
    fun v ↦ riemannianExp IM M x ((β (c.symm v) : W) : TangentSpace IM x)
  have hσ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) IM ∞ σ := by
    refine (contMDiffOn_riemannianExp (I := IM) (M := M) x).comp_contMDiff
      (W.subtypeL.contDiff.contMDiff.comp (hβs.comp c.symm.contDiff).contMDiff) fun v ↦ ?_
    exact hnorm.subset_expDomain (by simpa using hβε (c.symm v))
  have hβ0 : β 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
  have hσ0 : σ 0 = x := by
    simp only [σ, map_zero, hβ0, ZeroMemClass.coe_zero]
    exact riemannianExp_zero (I := IM) x
  have hequi (h : stabilizer G x) (v : EuclideanSpace ℝ (Fin m)) :
      (h : G) • σ v = σ (h • v) :=
    (hiff (h : G) ⟨β (c.symm v), hβε _⟩ ⟨β (c.symm (h • v)), hβε _⟩).2
      ⟨h.2, by simp only [hcs, hβτ]⟩
  refine ⟨_, isSmoothTube_lift I IM _ hσ hequi ?_ ?_ ?_, ?_⟩
  · intro g v v' h
    obtain ⟨hg, h'⟩ := (hiff g ⟨β (c.symm v), hβε _⟩ ⟨β (c.symm v'), hβε _⟩).1 h
    refine ⟨⟨g, hg⟩, rfl, c.symm.injective (hβinj ?_)⟩
    rw [hcs, hβτ]
    exact h'
  · intro v u
    -- Near `(0, w)`, `w = β (c⁻¹ v)`, the map `(q, w') ↦ exp q • exp_x w'` factors through
    -- `(g, v') ↦ g • σ v'`.
    set w : W := β (c.symm v)
    have hw : w ∈ Metric.ball (0 : W) r := hβ _
    have hd : IsLocalDiffeomorphAt (𝓘(ℝ, 𝔪).prod 𝓘(ℝ, W)) IM ∞
        (transverseExpSliceMap I IM G x 𝔪) (0, w) :=
      hδΨ (Metric.ball_subset_ball (min_le_right _ _) hw)
    let K : 𝔪 × W → G × EuclideanSpace ℝ (Fin m) := fun p ↦
      (lieExp (I := I) (G := G) (p.1 : LeftInvariantDerivation I G), c (β.symm p.2))
    let F : G × EuclideanSpace ℝ (Fin m) → M := fun p ↦ p.1 • σ p.2
    have hF : ContMDiff (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) IM ∞ F :=
      contMDiff_fst.smul (hσ.comp contMDiff_snd)
    have hFK : F ∘ K =ᶠ[𝓝 (0, w)] transverseExpSliceMap I IM G x 𝔪 := by
      have hopen : IsOpen (univ ×ˢ Metric.ball (0 : W) r : Set (𝔪 × W)) :=
        isOpen_univ.prod Metric.isOpen_ball
      filter_upwards [hopen.mem_nhds ⟨mem_univ _, hw⟩] with p hp
      have h1 : β (β.symm p.2) = p.2 :=
        β.right_inv (by rw [OpenPartialHomeomorph.univBall_target _ hr]; exact hp.2)
      simp only [comp_apply, F, K, σ, c.symm_apply_apply, h1, transverseExpSliceMap_apply]
    have hKw : K (0, w) = (1, v) := by
      have h1 : β.symm w = c.symm v := β.left_inv (by simp [β])
      simp [K, h1]
    have hK : MDifferentiableAt (𝓘(ℝ, 𝔪).prod 𝓘(ℝ, W)) (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m)))
        K (0, w) := by
      have h1 : ContMDiffAt 𝓘(ℝ, W) 𝓘(ℝ, W) ∞ β.symm w :=
        (OpenPartialHomeomorph.contDiffOn_univBall_symm.contDiffAt
          (Metric.isOpen_ball.mem_nhds hw)).contMDiffAt
      have h2 : ContMDiffAt (𝓘(ℝ, 𝔪).prod 𝓘(ℝ, W)) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
          (fun p : 𝔪 × W ↦ c (β.symm p.2)) (0, w) :=
        c.contDiff.contMDiff.contMDiffAt.comp (0, w) (h1.comp (0, w) contMDiffAt_snd)
      have h3 : ContMDiff (𝓘(ℝ, 𝔪).prod 𝓘(ℝ, W)) I ∞
          (fun p : 𝔪 × W ↦ lieExp (I := I) (G := G) (p.1 : LeftInvariantDerivation I G)) :=
        (contMDiff_lieExp (I := I) (G := G)).comp
          (𝔪.subtypeL.contDiff.contMDiff.comp contMDiff_fst)
      exact (h3.contMDiffAt.prodMk h2).mdifferentiableAt (by simp)
    have hs : Surjective (mfderiv (𝓘(ℝ, 𝔪).prod 𝓘(ℝ, W)) IM (F ∘ K) (0, w)) := by
      rw [hFK.mfderiv_eq]
      exact (hd.isInvertible_mfderiv (by simp)).surjective
    obtain ⟨t, ht⟩ := hs u
    exact ⟨mfderiv (𝓘(ℝ, 𝔪).prod 𝓘(ℝ, W)) (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) K (0, w) t,
      (mfderiv_comp_apply_of_eq (0, w) (hF.mdifferentiable (by simp) (1, v)) hK hKw t).symm.trans
        ht⟩
  · have h1 : finrank ℝ 𝔪 + finrank ℝ (EuclideanSpace ℝ (Fin m)) = finrank ℝ EM := by
      rw [← c.toLinearEquiv.finrank_eq, ← finrank_prod]
      exact (hΨ.mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv.finrank_eq
    have h2 := Submodule.finrank_add_eq_of_isCompl h𝔪
    have h3 := finrank_leftInvariantDerivation_eq_modelVectorSpace (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint
    change _ = _ + finrank ℝ (Lie.lieSubalgebraOfSubgroup (I := I) (stabilizer G x)).toSubmodule
    omega
  · rw [lift_mk, one_smul, hσ0]

end TopComb
