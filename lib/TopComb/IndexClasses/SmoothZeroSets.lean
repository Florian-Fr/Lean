module

public import TauCeti.Geometry.Manifold.ConstantRank
public import TauCeti.Geometry.Manifold.LinearSlice
public import TopComb.IndexClasses.Cycles
public import TopComb.TransformationGroups.BrieskornManifolds.LevelSetCharts

@[expose] public section

/-!
# Zero sets of transverse maps as smooth manifolds

The zero set of a map `X → Th(P)` that is transverse to the zero section is a smooth manifold, such
that the inclusion into the space `X` is an immersion
(`TopComb.IndexClasses.exists_isManifold_zeroSet`).
-/

noncomputable section

open Set Function Topology Module Manifold
open TopComb.FramedManifolds TopComb.BaseBordism

open scoped ContDiff Manifold

namespace TopComb.IndexClasses

variable {X K E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : C(K, E →L[ℝ] E)} {r d : ℕ}

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] [FiniteDimensional ℝ E] in
theorem finrank_range_proj (hr : ∀ x, finrank ℝ (P x : E →ₗ[ℝ] E).range = r)
    {c : C(X, ThomSpace P)} {x : X} (hx : x ∈ finiteSet c) :
    finrank ℝ ((c x).proj : E →ₗ[ℝ] E).range = r := by
  rw [← apply_baseMap c ⟨x, hx⟩]
  exact hr _

/-- Near each of its points the zero set is flat in suitable coordinates. -/
theorem exists_flat_chart (hr : ∀ x, finrank ℝ (P x : E →ₗ[ℝ] E).range = r)
    {c : C(X, ThomSpace P)} (hc : IsTransverse c)
    (hX : d + r = finrank ℝ X) {y : X} (hy : y ∈ zeroSet c) :
    ∃ (q : OpenPartialHomeomorph X X) (V : Submodule ℝ X), y ∈ q.source ∧
      (∀ z ∈ q.source, ContMDiffAt 𝓘(ℝ, X) 𝓘(ℝ, X) ∞ q z) ∧
      (∀ z ∈ q.target, ContMDiffAt 𝓘(ℝ, X) 𝓘(ℝ, X) ∞ q.symm z) ∧
      (∀ z ∈ q.source, z ∈ zeroSet c ↔ q z ∈ V) ∧ finrank ℝ V = d := by
  have hyO : y ∈ finiteSet c := zeroSet_subset c hy
  have hQ : ContinuousOn (fun x ↦ (c x).proj) (finiteSet c) := fun x hx ↦
    (hc.contDiffAt_proj x hx).continuousAt.continuousWithinAt
  let U := finiteSet c ∩ (fun x ↦ (c x).proj) ⁻¹' Metric.ball (c y).proj 1
  have hU : IsOpen U := hQ.isOpen_inter_preimage (isOpen_finiteSet c) Metric.isOpen_ball
  let f (x : X) : E := (c y).proj (c x).vec
  have hd (x) (hx : x ∈ finiteSet c) : HasFDerivAt f ((c y).proj.comp
      (fderiv ℝ (fun x ↦ (c x).vec) x)) x :=
    (c y).proj.hasFDerivAt.comp x ((hc.contDiffAt_vec x hx).differentiableAt (by simp)).hasFDerivAt
  have hf : ContMDiffOn 𝓘(ℝ, X) 𝓘(ℝ, E) ∞ f U := fun x hx ↦
    ((c y).proj.contDiff.contDiffAt.comp x (hc.contDiffAt_vec x hx.1)).contMDiffAt.contMDiffWithinAt
  have hle (x) (hx : x ∈ finiteSet c) :
      (fderiv ℝ f x : X →ₗ[ℝ] E).range ≤ ((c y).proj : E →ₗ[ℝ] E).range := by
    rw [(hd x hx).fderiv]
    exact LinearMap.range_comp_le_range _ ((c y).proj : E →ₗ[ℝ] E)
  have heq : finrank ℝ (fderiv ℝ f y : X →ₗ[ℝ] E).range = r := by
    rw [← finrank_range_proj hr hyO]
    refine congrArg (fun V : Submodule ℝ E ↦ finrank ℝ V) (le_antisymm (hle y hyO) ?_)
    rintro _ ⟨z, rfl⟩
    obtain ⟨v, hv⟩ := hc.transverse y hy z
    rw [(hd y hyO).fderiv]
    exact ⟨v, hv⟩
  obtain ⟨q, hyq, hqU, -, hq, hq', hker⟩ := hf.exists_openPartialHomeomorph_apply_eq_iff_mem_ker hU
    ⟨hyO, Metric.mem_ball_self one_pos⟩ (by simp) (fun x hx ↦ by
      rw [TauCeti.mfderivRank_def, TauCeti.mfderivRank_def, mfderiv_eq_fderiv, mfderiv_eq_fderiv]
      refine (Submodule.finrank_mono (hle x hx.1)).trans (le_of_eq ?_)
      rw [finrank_range_proj hr hyO]
      exact heq.symm)
  refine ⟨q, (fderiv ℝ f y : X →ₗ[ℝ] E).ker, hyq,
    fun z hz ↦ (hq z hz).contMDiffAt (q.open_source.mem_nhds hz),
    fun z hz ↦ (hq' z hz).contMDiffAt (q.open_target.mem_nhds hz), fun z hz ↦ ?_, ?_⟩
  · have hzU := hqU hz
    have h₀ : f y = 0 := (congrArg (c y).proj hy.2).trans (map_zero _)
    have h₁ : z ∈ zeroSet c ↔ f z = f y := by
      rw [h₀]
      refine ⟨fun h ↦ (congrArg (c y).proj h.2).trans (map_zero _), fun h ↦ ⟨hzU.1, ?_⟩⟩
      exact eq_zero_of_dist_lt_one (dist_comm (c z).proj (c y).proj ▸ hzU.2) (c z).proj_vec h
    rw [h₁, hker z hz, mfderiv_eq_fderiv]
    rfl
  · have := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ f y : X →ₗ[ℝ] E)
    omega

omit [FiniteDimensional ℝ X] in
theorem injective_mfderiv_comp {F G H H' M M' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ F H} {I' : ModelWithCorners ℝ G H'} [TopologicalSpace M]
    [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M'] {f : M' → M} {g : M → M'}
    (hf : ContMDiff I' I ∞ f) (hg : ContMDiff I I' ∞ g) (h : ∀ x, g (f x) = x) {j : M → X}
    (hj : ContMDiff I 𝓘(ℝ, X) ∞ j) (hi : ∀ a, Injective (mfderiv I 𝓘(ℝ, X) j a)) (a : M') :
    Injective (mfderiv I' 𝓘(ℝ, X) (j ∘ f) a) := by
  rw [mfderiv_comp a (hj.mdifferentiable (by simp) _) (hf.mdifferentiable (by simp) _)]
  refine (hi _).comp fun v w hvw ↦ ?_
  have h₁ : (mfderiv I I' g (f a)).comp (mfderiv I' I f a) = .id ℝ (TangentSpace I' a) := by
    rw [← mfderiv_comp a (hg.mdifferentiable (by simp) _) (hf.mdifferentiable (by simp) _),
      show g ∘ f = id from funext h, mfderiv_id]
  have h₂ (v) : mfderiv I I' g (f a) (mfderiv I' I f a v) = v :=
    congrArg (fun T : TangentSpace I' a →L[ℝ] TangentSpace I' a ↦ T v) h₁
  exact (h₂ v).symm.trans ((congrArg (mfderiv I I' g (f a)) hvw).trans (h₂ w))

/-- **Zero sets of transverse maps are smooth manifolds**, and the inclusion is an immersion. -/
theorem exists_isManifold_zeroSet (hr : ∀ x, finrank ℝ (P x : E →ₗ[ℝ] E).range = r)
    {c : C(X, ThomSpace P)} (hc : IsTransverse c)
    (hX : d + r = finrank ℝ X) : ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin d)) (zeroSet c),
      IsManifold (𝓡 d) ∞ (zeroSet c) ∧
        ContMDiff (𝓡 d) 𝓘(ℝ, X) ∞ (Subtype.val : zeroSet c → X) ∧
          ∀ a, Injective (mfderiv (𝓡 d) 𝓘(ℝ, X) (Subtype.val : zeroSet c → X) a) := by
  obtain ⟨L, hL⟩ : ∃ L : Submodule ℝ X, finrank ℝ L = d := by
    obtain ⟨b, hb⟩ := exists_linearIndependent_of_le_finrank (R := ℝ) (M := X) (n := d) (by omega)
    exact ⟨_, (finrank_span_eq_card hb).trans (Fintype.card_fin d)⟩
  obtain ⟨C, hM, hi⟩ := TauCeti.exists_isSmoothEmbedding_of_finrankSubspaceCharts (𝕜 := ℝ)
    (n := ∞) (t := zeroSet c) (L := L) fun y hy ↦ by
      obtain ⟨q, V, h₁, h₂, h₃, h₄, h₅⟩ := exists_flat_chart hr hc hX hy
      exact ⟨q, V, h₁, h₂, h₃, h₄, h₅.trans hL.symm⟩
  let e : L ≃L[ℝ] EuclideanSpace ℝ (Fin d) := .ofFinrankEq (by rw [hL, finrank_euclideanSpace_fin])
  let _ := Manifold.mapModel e (zeroSet c)
  have h₁ := Manifold.contMDiff_mapModel_left e (zeroSet c)
  have h₂ := Manifold.contMDiff_mapModel_right e (zeroSet c)
  exact ⟨inferInstance, Manifold.isManifold_mapModel _ _, hi.contMDiff.comp h₁,
    injective_mfderiv_comp h₁ h₂ (fun _ ↦ rfl) hi.contMDiff
      (hi.isImmersion.mfderiv_injective (by simp))⟩

end TopComb.IndexClasses
