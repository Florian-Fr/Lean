module

public import TopComb.TransformationGroups.SemifreeDisks.FixedDisk

/-!
# Orthogonal charts in which a disk of fixed points is linear near its centre

Let `d` be a smoothly embedded disk of fixed points of a smooth circle action (`FixedCell`) that
contains all fixed points near its centre. There is an orthogonal chart at the centre in which `d`
is, near the centre, a linear isometry onto the fixed subspace
(`FixedCell.exists_straight_chart`).
-/

@[expose] public section

noncomputable section

open Set Filter Function Manifold Topology Module Metric
open scoped ContDiff Manifold InnerProductSpace

namespace TopComb.SemifreeSpheres

open SemifreeDisks

/-! ### Changes of coordinates in the fixed subspace -/

section Extend

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [DistribMulAction Circle V]
  [SMulCommClass Circle ℝ V] [FiniteDimensional ℝ V]

/-- The orthogonal projection onto the fixed subspace, with values in this subspace. -/
def fixedProj : V →L[ℝ] fixedSubspace V := (fixedSubspace V).orthogonalProjectionOnto

theorem coe_fixedProj (v : V) : (fixedProj v : V) = fixedPart v := rfl

theorem contDiff_fixedProj : ContDiff ℝ ∞ (fixedProj : V → fixedSubspace V) :=
  (fixedSubspace V).orthogonalProjectionOnto.contDiff

theorem fixedProj_add (v : V) (s : fixedSubspace V) : fixedProj (normalPart v + s) = s :=
  Subtype.ext (fixedPart_add (normalPart_mem v) s.2)

theorem fixedProj_coe (s : fixedSubspace V) : fixedProj (s : V) = s := by
  have h := fixedProj_add 0 s
  rwa [normalPart_eq_zero_iff.2 (fixedSubspace V).zero_mem, zero_add] at h

/-- The extension of a partial homeomorphism of the fixed subspace by the identity in the normal
directions. -/
def extendNormal (T : OpenPartialHomeomorph (fixedSubspace V) (fixedSubspace V)) :
    OpenPartialHomeomorph V V where
  toFun v := normalPart v + T (fixedProj v)
  invFun v := normalPart v + T.symm (fixedProj v)
  source := fixedProj ⁻¹' T.source
  target := fixedProj ⁻¹' T.target
  map_source' v hv := by
    rw [mem_preimage, fixedProj_add]
    exact T.map_source hv
  map_target' v hv := by
    rw [mem_preimage, fixedProj_add]
    exact T.map_target hv
  left_inv' v hv := by
    rw [fixedProj_add, normalPart_add (normalPart_mem v) (T _).2, T.left_inv hv]
    exact normalPart_add_fixedPart v
  right_inv' v hv := by
    rw [fixedProj_add, normalPart_add (normalPart_mem v) (T.symm _).2, T.right_inv hv]
    exact normalPart_add_fixedPart v
  open_source := T.open_source.preimage fixedProj.continuous
  open_target := T.open_target.preimage fixedProj.continuous
  continuousOn_toFun := continuous_normalPart.continuousOn.add
    (continuous_subtype_val.comp_continuousOn
      (T.continuousOn.comp fixedProj.continuous.continuousOn fun _ hv ↦ hv))
  continuousOn_invFun := continuous_normalPart.continuousOn.add
    (continuous_subtype_val.comp_continuousOn
      (T.continuousOn_symm.comp fixedProj.continuous.continuousOn fun _ hv ↦ hv))

variable (T : OpenPartialHomeomorph (fixedSubspace V) (fixedSubspace V))

theorem extendNormal_apply (v : V) : extendNormal T v = normalPart v + T (fixedProj v) := rfl

theorem extendNormal_symm : (extendNormal T).symm = extendNormal T.symm := rfl

theorem contDiffOn_extendNormal (hT : ContDiffOn ℝ ∞ T T.source) :
    ContDiffOn ℝ ∞ (extendNormal T) (extendNormal T).source := by
  have h1 : ContDiff ℝ ∞ (normalPart : V → V) :=
    contDiff_id.sub (fixedSubspace V).starProjection.contDiff
  exact h1.contDiffOn.add ((fixedSubspace V).subtypeL.contDiff.comp_contDiffOn
    (hT.comp contDiff_fixedProj.contDiffOn fun _ hv ↦ hv))

theorem extendNormal_smul (hiso : ∀ (g : Circle) (v : V), ‖g • v‖ = ‖v‖) (g : Circle) (v : V) :
    (v ∈ (extendNormal T).source → g • v ∈ (extendNormal T).source) ∧
      extendNormal T (g • v) = g • extendNormal T v := by
  have h : fixedProj (g • v) = fixedProj v := Subtype.ext (fixedPart_smul hiso g v)
  refine ⟨fun hv ↦ ?_, ?_⟩
  · change fixedProj (g • v) ∈ T.source
    rwa [h]
  · rw [extendNormal_apply, extendNormal_apply, h, normalPart_smul hiso, smul_add, (T _).2 g]

end Extend

/-! ### Local inverses -/

/-- A smooth immersion that maps neighbourhoods of a point onto neighbourhoods is a local
diffeomorphism at this point. -/
theorem exists_local_inverse {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {f : U → V} {S : Set U} (hS : IsOpen S) {y : U} (hy : y ∈ S) (hf : ContDiffOn ℝ ∞ f S)
    (hinj : Injective (fderiv ℝ f y)) (hmap : ∀ W ∈ 𝓝 y, f '' W ∈ 𝓝 (f y)) :
    finrank ℝ U = finrank ℝ V ∧ ∃ Θ : OpenPartialHomeomorph U V, (∀ z, Θ z = f z) ∧
      y ∈ Θ.source ∧ Θ.source ⊆ S ∧ ContDiffOn ℝ ∞ Θ.symm Θ.target := by
  have : CompleteSpace U := FiniteDimensional.completeSpace ℝ U
  obtain ⟨ℓ, O, hO, hyO, hℓ, hℓf⟩ := exists_local_left_inverse hS hy hf hinj
  have h1 : ∀ᶠ v in 𝓝 (f y), f (ℓ v) = v := by
    filter_upwards [hmap _ hℓf] with v hv
    obtain ⟨z, hz, rfl⟩ := hv
    exact congrArg f hz
  have hfd := ((hf.contDiffAt (hS.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hℓd := ((hℓ.contDiffAt (hO.mem_nhds hyO)).differentiableAt (by simp)).hasFDerivAt
  have hs : Surjective (fderiv ℝ f y) := fun v ↦ by
    have hfd' : HasFDerivAt f (fderiv ℝ f y) (ℓ (f y)) := by rwa [hℓf.self_of_nhds]
    have h2 := (hfd'.comp (f y) hℓd).unique ((hasFDerivAt_id (f y)).congr_of_eventuallyEq h1)
    exact ⟨_, DFunLike.congr_fun h2 v⟩
  let e : U ≃L[ℝ] V :=
    (LinearEquiv.ofBijective (fderiv ℝ f y).toLinearMap ⟨hinj, hs⟩).toContinuousLinearEquiv
  obtain ⟨Θ, hΘ, hyΘ, hΘS, hΘs⟩ := TauCeti.ContDiffOn.exists_openPartialHomeomorph hf hS hy
    (by simp) (e := e) (by ext v; rfl)
  exact ⟨e.toLinearEquiv.finrank_eq, Θ, fun z ↦ congrFun hΘ z, hyΘ, hΘS, hΘs⟩

/-! ### The chart -/

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type} [TopologicalSpace N] [ChartedSpace H N] [MulAction Circle N]

/-- **A disk of fixed points.** The map `d` is smooth on the open set `Ω` that contains the closed
unit ball, injective and immersive on this ball, and maps it into the fixed point set. -/
structure FixedCell (J : ModelWithCorners ℝ E H) (Ω : Set U) (d : U → N) : Prop where
  isOpen : IsOpen Ω
  subset : closedBall 0 1 ⊆ Ω
  smooth_map : ContMDiffOn 𝓘(ℝ, U) J ∞ d Ω
  injOn : InjOn d (closedBall 0 1)
  immersive : ∀ y ∈ closedBall (0 : U) 1, Injective (mfderiv 𝓘(ℝ, U) J d y)
  fixed : ∀ y ∈ closedBall (0 : U) 1, ∀ g : Circle, g • d y = d y

/-- An immersion in an orthogonal chart. -/
theorem _root_.TopComb.SemifreeDisks.IsOrthogonalChart.comp_immersion {V : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [DistribMulAction Circle V]
    {χ : OpenPartialHomeomorph N V} {d : U → N} {y : U} (hχ : IsOrthogonalChart J χ (d y))
    (hd : ContMDiffAt 𝓘(ℝ, U) J ∞ d y) (himm : Injective (mfderiv 𝓘(ℝ, U) J d y)) :
    ContDiffAt ℝ ∞ (fun z ↦ χ (d z)) y ∧ Injective (fderiv ℝ (fun z ↦ χ (d z)) y) := by
  have h1 : ContMDiffAt 𝓘(ℝ, U) 𝓘(ℝ, V) ∞ (fun z ↦ χ (d z)) y :=
    (hχ.smooth.contMDiffAt (χ.open_source.mem_nhds hχ.mem_source)).comp y hd
  have h2 : ContMDiffAt 𝓘(ℝ, V) J ∞ χ.symm (χ (d y)) :=
    hχ.smooth_symm.contMDiffAt (χ.open_target.mem_nhds (χ.map_source hχ.mem_source))
  have h1' := contMDiffAt_iff_contDiffAt.1 h1
  refine ⟨h1', fun v w hvw ↦ himm ?_⟩
  have h3 := (h2.mdifferentiableAt (by simp)).hasMFDerivAt.comp y
    (h1'.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt
  have h4 := hasMFDerivAt_unique (h3.congr_of_eventuallyEq (f₁ := d) (by
    filter_upwards [hd.continuousAt.eventually (χ.open_source.mem_nhds hχ.mem_source)] with z hz
    exact (χ.left_inv hz).symm)) (hd.mdifferentiableAt (by simp)).hasMFDerivAt
  rw [← h4]
  exact congrArg (mfderiv 𝓘(ℝ, V) J χ.symm (χ (d y))) hvw

theorem FixedCell.contMDiffAt {Ω : Set U} {d : U → N} (h : FixedCell J Ω d) {y : U}
    (hy : y ∈ closedBall (0 : U) 1) : ContMDiffAt 𝓘(ℝ, U) J ∞ d y :=
  h.smooth_map.contMDiffAt (h.isOpen.mem_nhds (h.subset hy))

variable [FiniteDimensional ℝ U] [FiniteDimensional ℝ E] [J.Boundaryless] [IsManifold J ∞ N]
  [T2Space N] [ContMDiffSMul (𝓡 1) J ∞ Circle N] {Ω : Set U} {d : U → N}

omit [FiniteDimensional ℝ E] [J.Boundaryless] [IsManifold J ∞ N]
  [ContMDiffSMul (𝓡 1) J ∞ Circle N] in
/-- Let the disk `d` contain all fixed points near its centre. In an orthogonal chart at the centre
it is a local diffeomorphism from its parameter space to the fixed subspace. -/
theorem FixedCell.exists_fixed_inverse (h : FixedCell J Ω d)
    (hnhds : ∀ᶠ x in 𝓝 (d 0), (∀ g : Circle, g • x = x) → x ∈ d '' closedBall 0 1) {V : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction Circle V] [SMulCommClass Circle ℝ V] {χ : OpenPartialHomeomorph N V}
    (hχ : IsOrthogonalChart J χ (d 0)) {f : U → fixedSubspace V}
    (hfdef : ∀ y, f y = fixedProj (χ (d y))) {S : Set U} (hSdef : S = ball 0 1 ∩ d ⁻¹' χ.source) :
    ContDiffOn ℝ ∞ f S ∧ (∀ y ∈ S, χ (d y) = f y) ∧ finrank ℝ U = finrank ℝ (fixedSubspace V) ∧
      ∃ Θ : OpenPartialHomeomorph U (fixedSubspace V), (∀ z, Θ z = f z) ∧ 0 ∈ Θ.source ∧
        Θ.source ⊆ S ∧ ContDiffOn ℝ ∞ Θ.symm Θ.target := by
  obtain rfl : f = fun y ↦ fixedProj (χ (d y)) := funext hfdef
  subst hSdef
  have h0 : (0 : U) ∈ closedBall (0 : U) 1 := mem_closedBall_self zero_le_one
  let f : U → fixedSubspace V := fun y ↦ fixedProj (χ (d y))
  let S : Set U := ball 0 1 ∩ d ⁻¹' χ.source
  have hBΩ : ball (0 : U) 1 ⊆ Ω := ball_subset_closedBall.trans h.subset
  have hS : IsOpen S :=
    (h.smooth_map.continuousOn.mono hBΩ).isOpen_inter_preimage isOpen_ball χ.open_source
  have h0S : (0 : U) ∈ S := ⟨mem_ball_self one_pos, hχ.mem_source⟩
  have hχS : ContDiffOn ℝ ∞ (fun y ↦ χ (d y)) S :=
    contMDiffOn_iff_contDiffOn.1 (hχ.smooth.comp (h.smooth_map.mono (inter_subset_left.trans hBΩ))
      inter_subset_right)
  have hf : ContDiffOn ℝ ∞ f S := contDiff_fixedProj.comp_contDiffOn hχS
  have hfχ (y : U) (hy : y ∈ S) : χ (d y) = f y := by
    have h1 : χ (d y) ∈ fixedSubspace V :=
      (hχ.fixed_iff hy.2).2 (h.fixed y (ball_subset_closedBall hy.1))
    exact (congrArg Subtype.val (fixedProj_coe ⟨_, h1⟩)).symm
  have hf0 : f 0 = 0 := by
    change fixedProj (χ (d 0)) = 0
    rw [hχ.map_eq, map_zero]
  have hinj : Injective (fderiv ℝ f 0) := by
    have h1 := (hf.contDiffAt (hS.mem_nhds h0S)).differentiableAt (by simp)
    have h2 := ((fixedSubspace V).subtypeL.hasFDerivAt.comp (0 : U) h1.hasFDerivAt)
    have h3 := (h2.congr_of_eventuallyEq (f₁ := fun y ↦ χ (d y))
      (eventually_of_mem (hS.mem_nhds h0S) fun y hy ↦ hfχ y hy)).fderiv
    have h4 := (hχ.comp_immersion (h.contMDiffAt h0) (h.immersive 0 h0)).2
    rw [h3] at h4
    exact Injective.of_comp (f := (fixedSubspace V).subtypeL) h4
  -- The disk maps neighbourhoods of the centre onto neighbourhoods in the fixed subspace.
  have hmap (W : Set U) (hW : W ∈ 𝓝 0) : f '' W ∈ 𝓝 (f 0) := by
    obtain ⟨W', hW', hWo, h0W'⟩ := _root_.mem_nhds_iff.1 (inter_mem hW (hS.mem_nhds h0S))
    have hc : IsCompact (d '' (closedBall 0 1 \ W')) :=
      ((isCompact_closedBall (0 : U) 1).diff hWo).image_of_continuousOn
        (h.smooth_map.continuousOn.mono (sdiff_subset.trans h.subset))
    have hn : ∀ᶠ x in 𝓝 (d 0), x ∉ d '' (closedBall 0 1 \ W') :=
      hc.isClosed.isOpen_compl.mem_nhds fun ⟨z, hz, hz0⟩ ↦
        hz.2 (h.injOn hz.1 h0 hz0 ▸ h0W')
    have hs : Tendsto (fun v : fixedSubspace V ↦ χ.symm v) (𝓝 0) (𝓝 (d 0)) := by
      have h1 := χ.continuousAt_symm hχ.zero_mem
      rw [ContinuousAt, hχ.symm_zero] at h1
      exact h1.comp (continuous_subtype_val.tendsto' _ _ rfl)
    have ht : ∀ᶠ v : fixedSubspace V in 𝓝 0, (v : V) ∈ χ.target :=
      (continuous_subtype_val.tendsto' (0 : fixedSubspace V) (0 : V) rfl).eventually
        (χ.open_target.mem_nhds hχ.zero_mem)
    rw [hf0]
    filter_upwards [hs.eventually hn, hs.eventually hnhds, ht] with v h1 h2 h3
    obtain ⟨z, hz, hzv⟩ := h2 fun g ↦ by rw [(hχ.smul_symm g h3).2, v.2 g]
    have hzW : z ∈ W' := by
      by_contra hzW
      exact h1 ⟨z, ⟨hz, hzW⟩, hzv⟩
    refine ⟨z, (hW' hzW).1, Subtype.ext ?_⟩
    rw [← hfχ z (hW' hzW).2, hzv, χ.right_inv h3]
  exact ⟨hf, hfχ, exists_local_inverse hS h0S hf hinj hmap⟩

/-- **The straight chart at the centre of a disk of fixed points.** Let the disk `d` contain all
fixed points near its centre. There are an orthogonal chart `χ` at the centre and a linear isometry
`L` of the parameter space onto the fixed subspace with `χ ∘ d = L` near `0`. -/
theorem FixedCell.exists_straight_chart (h : FixedCell J Ω d)
    (hnhds : ∀ᶠ x in 𝓝 (d 0), (∀ g : Circle, g • x = x) → x ∈ d '' closedBall 0 1) :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
      (_ : FiniteDimensional ℝ V) (_ : DistribMulAction Circle V) (_ : SMulCommClass Circle ℝ V)
      (_ : ContinuousSMul Circle V), finrank ℝ V = finrank ℝ E ∧
      (∀ (g : Circle) (v : V), ‖g • v‖ = ‖v‖) ∧
      ∃ (L : U →ₗᵢ[ℝ] V) (χ : OpenPartialHomeomorph N V), range L = fixedSubspace V ∧
        IsOrthogonalChart J χ (d 0) ∧ ∀ᶠ y in 𝓝 0, χ (d y) = L y := by
  have h0 : (0 : U) ∈ closedBall (0 : U) 1 := mem_closedBall_self zero_le_one
  obtain ⟨V, _, _, _, _, _, _, hdim, hiso, χ, hχ⟩ := exists_orthogonal_chart J (h.fixed 0 h0)
  let f : U → fixedSubspace V := fun y ↦ fixedProj (χ (d y))
  obtain ⟨hf, hfχ, hrank, Θ, hΘ, h0Θ, hΘS, hΘs⟩ := h.exists_fixed_inverse hnhds hχ (f := f)
    (fun _ ↦ rfl) rfl
  let L₀ : U ≃ₗᵢ[ℝ] fixedSubspace V :=
    (stdOrthonormalBasis ℝ U).equiv (stdOrthonormalBasis ℝ _) (finCongr hrank)
  let T : OpenPartialHomeomorph (fixedSubspace V) (fixedSubspace V) :=
    Θ.symm.trans L₀.toHomeomorph.toOpenPartialHomeomorph
  have hTt : T.target = L₀.symm ⁻¹' Θ.source := by
    ext v
    simp [T]
  have hTs : T.source = Θ.target := by simp [T]
  have hT : ContDiffOn ℝ ∞ T T.source := by
    rw [hTs]
    exact L₀.toContinuousLinearEquiv.contDiff.comp_contDiffOn hΘs
  have hT' : ContDiffOn ℝ ∞ T.symm T.target := by
    rw [hTt]
    refine ContDiffOn.congr (f := fun v ↦ f (L₀.symm v)) ((hf.mono hΘS).comp
      L₀.symm.toContinuousLinearEquiv.contDiff.contDiffOn fun v hv ↦ hv) fun v _ ↦ hΘ _
  let χ' := χ.trans (extendNormal T)
  have hsrc {x : N} : x ∈ χ'.source ↔ x ∈ χ.source ∧ χ x ∈ (extendNormal T).source := Iff.rfl
  have hd0 : d 0 ∈ χ'.source := by
    refine hsrc.2 ⟨hχ.mem_source, ?_⟩
    change fixedProj (χ (d 0)) ∈ T.source
    rw [hTs]
    have h1 := Θ.map_source h0Θ
    rwa [hΘ] at h1
  let L : U →ₗᵢ[ℝ] V := (fixedSubspace V).subtypeₗᵢ.comp L₀.toLinearIsometry
  have hχd {y : U} (hy : y ∈ Θ.source) : χ' (d y) = L y := by
    change normalPart (χ (d y)) + (L₀ (Θ.symm (f y)) : V) = L₀ y
    rw [← hΘ, Θ.left_inv hy, hfχ y (hΘS hy), normalPart_eq_zero_iff.2 (f y).2, zero_add]
  refine ⟨V, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hdim, hiso, L, χ', ?_, ⟨hd0, ?_, ?_, ?_, fun g x hx ↦ ?_, fun g x hx ↦ ?_⟩,
    eventually_of_mem (Θ.open_source.mem_nhds h0Θ) fun y hy ↦ hχd hy⟩
  · ext v
    refine ⟨?_, fun hv ↦ ⟨L₀.symm ⟨v, hv⟩, ?_⟩⟩
    · rintro ⟨y, rfl⟩
      exact (L₀ y).2
    · change ((L₀ (L₀.symm ⟨v, hv⟩) : fixedSubspace V) : V) = v
      rw [L₀.apply_symm_apply]
  · rw [hχd h0Θ, map_zero]
  · exact (contDiffOn_extendNormal T hT).contMDiffOn.comp
      (hχ.smooth.mono fun x hx ↦ (hsrc.1 hx).1) fun x hx ↦ (hsrc.1 hx).2
  · exact hχ.smooth_symm.comp (t := χ.target) (f := (extendNormal T).symm)
      ((contDiffOn_extendNormal T.symm hT').contMDiffOn.mono fun v hv ↦ hv.1) fun v hv ↦ hv.2
  · obtain ⟨h1, h2⟩ := hsrc.1 hx
    refine hsrc.2 ⟨hχ.smul_mem g x h1, ?_⟩
    rw [hχ.map_smul g x h1]
    exact (extendNormal_smul T hiso g _).1 h2
  · change extendNormal T (χ (g • x)) = g • extendNormal T (χ x)
    rw [hχ.map_smul g x (hsrc.1 hx).1, (extendNormal_smul T hiso g _).2]

end TopComb.SemifreeSpheres
