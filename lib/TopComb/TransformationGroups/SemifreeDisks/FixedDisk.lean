module

public import TauCeti.Geometry.Manifold.ContMDiff.InverseFunctionTheorem
public import TopComb.TransformationGroups.SemifreeDisks.FixedPointFlow
public import TopComb.TransformationGroups.SemifreeDisks.OrthogonalChart
public import TopComb.TransformationGroups.SemifreeDisks.RadialFunction

/-!
# A disk as fixed point set

Let the circle act smoothly on a boundaryless manifold `N`, let `q` be a smooth invariant function
that is regular on the level `q = 1`, and let the fixed point set in `q ≤ 1` be the image of the
closed unit ball of a Euclidean space `U` under an embedding `j` that is smooth and immersive near
the ball (`FixedDisk`). Then `j` carries the open ball to `q < 1` and the sphere to `q = 1`, and the
radial derivative of `q ∘ j` is positive on the sphere (`FixedDisk.lt_one_iff`,
`FixedDisk.radial_pos`).
-/

@[expose] public section

noncomputable section

open Set Filter Function Manifold Topology Module Metric
open scoped ContDiff Manifold InnerProductSpace
open DifferentialGeometry.Topology.Morse

namespace TopComb.SemifreeDisks

/-- A smooth map with injective derivative has a smooth local left inverse. -/
theorem exists_local_left_inverse {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {f : U → V} {S : Set U} (hS : IsOpen S) {y : U} (hy : y ∈ S) (hf : ContDiffOn ℝ ∞ f S)
    (hinj : Injective (fderiv ℝ f y)) :
    ∃ (ℓ : V → U) (O : Set V), IsOpen O ∧ f y ∈ O ∧ ContDiffOn ℝ ∞ ℓ O ∧
      ∀ᶠ z in 𝓝 y, ℓ (f z) = z := by
  have : CompleteSpace U := FiniteDimensional.completeSpace ℝ U
  obtain ⟨P, hP⟩ := (fderiv ℝ f y).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hinj)
  let P' : V →L[ℝ] U := P.toContinuousLinearMap
  have hg' : HasFDerivAt (fun z ↦ P' (f z)) ((ContinuousLinearEquiv.refl ℝ U : U →L[ℝ] U)) y := by
    have h1 := P'.hasFDerivAt.comp y
      ((hf.contDiffAt (hS.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
    refine h1.congr_fderiv ?_
    ext v
    exact DFunLike.congr_fun hP v
  obtain ⟨Θ, hΘ, hyΘ, -, hΘs⟩ := TauCeti.ContDiffOn.exists_openPartialHomeomorph
    (P'.contDiff.comp_contDiffOn hf) hS hy (by simp) (e := ContinuousLinearEquiv.refl ℝ U)
    hg'.fderiv.symm
  have hΘ' (z : U) : Θ z = P' (f z) := congrFun hΘ z
  refine ⟨fun v ↦ Θ.symm (P' v), P' ⁻¹' Θ.target, Θ.open_target.preimage P'.continuous, ?_,
    hΘs.comp P'.contDiff.contDiffOn fun v hv ↦ hv, ?_⟩
  · change P' (f y) ∈ Θ.target
    rw [← hΘ']
    exact Θ.map_source hyΘ
  · filter_upwards [Θ.open_source.mem_nhds hyΘ] with z hz
    rw [← hΘ', Θ.left_inv hz]

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type} [TopologicalSpace N] [ChartedSpace H N] [MulAction Circle N]

/-- **A disk as fixed point set.** The function `q` is smooth, invariant and regular on the level
`q = 1`; the map `j` is smooth on the open set `Ω` that contains the closed unit ball, injective and
immersive on this ball, and carries it onto the fixed point set in `q ≤ 1`. -/
structure FixedDisk (J : ModelWithCorners ℝ E H) (q : N → ℝ) (Ω : Set U) (j : U → N) : Prop where
  smooth : ContMDiff J 𝓘(ℝ, ℝ) ∞ q
  invariant : ∀ (g : Circle) x, q (g • x) = q x
  regular : ∀ x, q x = 1 → ¬ IsCriticalPointAt J q x
  isOpen : IsOpen Ω
  subset : closedBall 0 1 ⊆ Ω
  smooth_map : ContMDiffOn 𝓘(ℝ, U) J ∞ j Ω
  injOn : InjOn j (closedBall 0 1)
  immersive : ∀ y ∈ closedBall (0 : U) 1, Injective (mfderiv 𝓘(ℝ, U) J j y)
  mem_iff : ∀ x, ((∀ g : Circle, g • x = x) ∧ q x ≤ 1) ↔ x ∈ j '' closedBall 0 1

namespace FixedDisk

variable {q : N → ℝ} {Ω : Set U} {j : U → N} (h : FixedDisk J q Ω j)

include h

theorem fixed {y : U} (hy : y ∈ closedBall (0 : U) 1) (g : Circle) : g • j y = j y :=
  ((h.mem_iff _).2 (mem_image_of_mem j hy)).1 g

theorem le_one {y : U} (hy : y ∈ closedBall (0 : U) 1) : q (j y) ≤ 1 :=
  ((h.mem_iff _).2 (mem_image_of_mem j hy)).2

theorem contMDiffAt {y : U} (hy : y ∈ closedBall (0 : U) 1) : ContMDiffAt 𝓘(ℝ, U) J ∞ j y :=
  h.smooth_map.contMDiffAt (h.isOpen.mem_nhds (h.subset hy))

theorem contDiffOn : ContDiffOn ℝ ∞ (fun y ↦ q (j y)) Ω :=
  contMDiffOn_iff_contDiffOn.1 (h.smooth.comp_contMDiffOn h.smooth_map)

section Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [DistribMulAction Circle V] {χ : OpenPartialHomeomorph N V} {y : U}
  (hy : y ∈ closedBall (0 : U) 1) (hχ : IsOrthogonalChart J χ (j y))

include hy hχ

/-- The disk in an orthogonal chart is smooth and immersive. -/
theorem chart_smooth : ContDiffAt ℝ ∞ (fun z ↦ χ (j z)) y ∧
    Injective (fderiv ℝ (fun z ↦ χ (j z)) y) := by
  have h1 : ContMDiffAt J 𝓘(ℝ, V) ∞ χ (j y) :=
    hχ.smooth.contMDiffAt (χ.open_source.mem_nhds hχ.mem_source)
  have h2 : ContMDiffAt 𝓘(ℝ, V) J ∞ χ.symm (χ (j y)) :=
    hχ.smooth_symm.contMDiffAt (χ.open_target.mem_nhds (χ.map_source hχ.mem_source))
  have hj := h.contMDiffAt hy
  refine ⟨contMDiffAt_iff_contDiffAt.1 (h1.comp y hj), ?_⟩
  have h3 : HasMFDerivAt J J (χ.symm ∘ χ) (j y) (ContinuousLinearMap.id ℝ E) :=
    (hasMFDerivAt_id (I := J) (j y)).congr_of_eventuallyEq (by
      filter_upwards [χ.open_source.mem_nhds hχ.mem_source] with x hx
      exact χ.left_inv hx)
  have h4 := (h2.mdifferentiableAt (by simp)).hasMFDerivAt.comp (j y)
    (h1.mdifferentiableAt (by simp)).hasMFDerivAt
  have h5 := hasMFDerivAt_unique h4 h3
  have h6 := (h1.mdifferentiableAt (by simp)).hasMFDerivAt.comp y
    (hj.mdifferentiableAt (by simp)).hasMFDerivAt
  let A : E →L[ℝ] V := mfderiv J 𝓘(ℝ, V) χ (j y)
  let B : U →L[ℝ] E := mfderiv 𝓘(ℝ, U) J j y
  have h6' : HasFDerivAt (fun z ↦ χ (j z)) (A.comp B) y := hasMFDerivAt_iff_hasFDerivAt.1 h6
  have h7 : fderiv ℝ (fun z ↦ χ (j z)) y = A.comp B := h6'.fderiv
  rw [h7]
  intro v w hvw
  refine h.immersive y hy ?_
  have h8 (u : E) : mfderiv 𝓘(ℝ, V) J χ.symm (χ (j y)) (mfderiv J 𝓘(ℝ, V) χ (j y) u) = u :=
    DFunLike.congr_fun h5 u
  exact (h8 _).symm.trans ((congrArg _ hvw).trans (h8 _))

variable [FiniteDimensional ℝ U] [T2Space N] [FiniteDimensional ℝ V]

/-- A smooth local left inverse of the disk in an orthogonal chart, which computes the coordinates
of all points of the disk near `j y`. -/
theorem exists_left_inverse : ∃ (ℓ : V → U) (O : Set V), IsOpen O ∧ 0 ∈ O ∧ ContDiffOn ℝ ∞ ℓ O ∧
    (∀ᶠ z in 𝓝 y, ℓ (χ (j z)) = z) ∧
    ∀ᶠ v in 𝓝 (0 : V), ∀ z ∈ closedBall (0 : U) 1, j z = χ.symm v → ℓ v = z := by
  have h1 : ContDiffOn ℝ ∞ (fun z ↦ χ (j z)) (Ω ∩ j ⁻¹' χ.source) :=
    contMDiffOn_iff_contDiffOn.1 (hχ.smooth.comp (h.smooth_map.mono inter_subset_left)
      fun z hz ↦ hz.2)
  obtain ⟨ℓ, O₁, hO₁, h0O₁, hℓ, hℓ'⟩ := exists_local_left_inverse
    (h.smooth_map.continuousOn.isOpen_inter_preimage h.isOpen χ.open_source)
    ⟨h.subset hy, hχ.mem_source⟩ h1 (h.chart_smooth hy hχ).2
  rw [hχ.map_eq] at h0O₁
  refine ⟨ℓ, O₁, hO₁, h0O₁, hℓ, hℓ', ?_⟩
  obtain ⟨O, hO, hOo, hyO⟩ := _root_.eventually_nhds_iff.1 hℓ'
  have hc : IsCompact (j '' (closedBall 0 1 \ O)) :=
    ((isCompact_closedBall (0 : U) 1).diff hOo).image_of_continuousOn
      ((h.smooth_map.continuousOn.mono h.subset).mono sdiff_subset)
  have hn : χ.symm 0 ∈ (j '' (closedBall 0 1 \ O))ᶜ := by
    rw [hχ.symm_zero]
    rintro ⟨z, hz, hzy⟩
    exact hz.2 (h.injOn hz.1 hy hzy ▸ hyO)
  filter_upwards [χ.open_target.mem_nhds hχ.zero_mem,
    (χ.continuousAt_symm hχ.zero_mem).eventually (hc.isClosed.isOpen_compl.mem_nhds hn)]
    with v hv hv' z hz hzv
  have hzO : z ∈ O := by
    by_contra hzO
    exact hv' ⟨z, ⟨hz, hzO⟩, hzv⟩
  have := hO z hzO
  rwa [hzv, χ.right_inv hv] at this

end Chart

variable [FiniteDimensional ℝ U] [FiniteDimensional ℝ E] [J.Boundaryless] [IsManifold J ∞ N]
  [T2Space N] [ContMDiffSMul (𝓡 1) J ∞ Circle N]

/-- At a point of the disk on the level `q = 1` the derivative of `q ∘ j` is not zero. -/
theorem exists_pos_of_eq_one {y : U} (hy : y ∈ closedBall (0 : U) 1) (hq : q (j y) = 1) :
    ∃ w : U, 0 < fderiv ℝ (fun y ↦ q (j y)) y w := by
  obtain ⟨V, _, _, _, _, _, _, -, hiso, χ, hχ⟩ := exists_orthogonal_chart J (h.fixed hy)
  obtain ⟨ℓ, O, hO, h0O, hℓO, hℓj, hℓ'⟩ := h.exists_left_inverse hy hχ
  have hℓ := hℓO.contDiffAt (hO.mem_nhds h0O)
  have hs : ContMDiffAt 𝓘(ℝ, V) J ∞ χ.symm 0 :=
    hχ.smooth_symm.contMDiffAt (χ.open_target.mem_nhds hχ.zero_mem)
  have hQ : ContDiffAt ℝ ∞ (fun v ↦ q (χ.symm v)) 0 :=
    contMDiffAt_iff_contDiffAt.1 (h.smooth.contMDiffAt.comp 0 hs)
  have hQd := (hQ.differentiableAt (by simp)).hasFDerivAt
  have hχd : ContMDiffAt J 𝓘(ℝ, V) ∞ χ (χ.symm 0) := by
    rw [hχ.symm_zero]
    exact hχ.smooth.contMDiffAt (χ.open_source.mem_nhds hχ.mem_source)
  -- The derivative in the chart is invariant and not zero.
  have hA0 : fderiv ℝ (fun v ↦ q (χ.symm v)) 0 ≠ 0 := by
    intro h0
    refine h.regular (j y) hq (isCriticalPointAt_iff.2 ?_)
    rw [h0] at hQd
    have h1 : HasMFDerivAt J 𝓘(ℝ, ℝ) (fun x ↦ q (χ.symm (χ x))) (j y) 0 := by
      have h2 : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, ℝ) (fun v ↦ q (χ.symm v)) (χ (j y)) 0 := by
        rw [hχ.map_eq]
        exact hQd.hasMFDerivAt
      have h3 := h2.comp (j y) ((hχ.symm_zero ▸ hχd).mdifferentiableAt (by simp)).hasMFDerivAt
      refine h3.congr_mfderiv ?_
      ext u
      rfl
    have h2 : HasMFDerivAt J 𝓘(ℝ, ℝ) q (j y) 0 := h1.congr_of_eventuallyEq (by
      filter_upwards [χ.open_source.mem_nhds hχ.mem_source] with x hx
      rw [χ.left_inv hx])
    exact isCriticalPointAt_iff.1 h2.mfderiv
  have hAinv (g : Circle) (v : V) : fderiv ℝ (fun v ↦ q (χ.symm v)) 0 (g • v) =
      fderiv ℝ (fun v ↦ q (χ.symm v)) 0 v := by
    let S : V →L[ℝ] V := ⟨DistribSMul.toLinearMap ℝ V g, continuous_const_smul g⟩
    have h1 : HasFDerivAt (fun v ↦ q (χ.symm v)) (fderiv ℝ (fun v ↦ q (χ.symm v)) 0) (S 0) := by
      rwa [map_zero]
    have h2 : HasFDerivAt (fun v ↦ q (χ.symm v))
        ((fderiv ℝ (fun v ↦ q (χ.symm v)) 0).comp S) 0 := by
      refine (h1.comp 0 S.hasFDerivAt).congr_of_eventuallyEq ?_
      filter_upwards [χ.open_target.mem_nhds hχ.zero_mem] with w hw
      change q (χ.symm w) = q (χ.symm (g • w))
      rw [← (hχ.smul_symm g hw).2, h.invariant]
    exact DFunLike.congr_fun (h2.unique hQd) v
  obtain ⟨a, ha, haA⟩ := exists_fixed_vector hiso _ hAinv hA0
  -- The curve in the direction `a`.
  have hta : HasDerivAt (fun t : ℝ ↦ t • a) a 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const a
  have hta0 : Tendsto (fun t : ℝ ↦ t • a) (𝓝 0) (𝓝 0) := by
    have := hta.continuousAt.tendsto
    rwa [zero_smul] at this
  have hQt : HasDerivAt (fun t : ℝ ↦ q (χ.symm (t • a)))
      (fderiv ℝ (fun v ↦ q (χ.symm v)) 0 a) 0 := by
    have h1 : HasFDerivAt (fun v ↦ q (χ.symm v)) (fderiv ℝ (fun v ↦ q (χ.symm v)) 0)
        ((0 : ℝ) • a) := by rwa [zero_smul]
    exact h1.comp_hasDerivAt (0 : ℝ) hta
  have hneg : ∀ᶠ t in 𝓝[<] (0 : ℝ), q (χ.symm (t • a)) < 1 := by
    have h1 := (hasDerivAt_iff_tendsto_slope_left_right.1 hQt).1
    filter_upwards [h1.eventually (lt_mem_nhds haA), self_mem_nhdsWithin] with t ht ht0
    rw [slope_def_field, zero_smul, hχ.symm_zero, hq] at ht
    have ht0' : t - 0 < 0 := by simpa using ht0
    by_contra hn
    exact absurd ht (not_lt.2 (div_nonpos_of_nonneg_of_nonpos (by linarith) ht0'.le))
  have hyt : HasDerivAt (fun t : ℝ ↦ ℓ (t • a)) (fderiv ℝ ℓ 0 a) 0 := by
    have h1 : HasFDerivAt ℓ (fderiv ℝ ℓ 0) ((0 : ℝ) • a) := by
      rw [zero_smul]
      exact (hℓ.differentiableAt (by simp)).hasFDerivAt
    exact h1.comp_hasDerivAt (0 : ℝ) hta
  have hℓ0 : ℓ 0 = y := by
    have := hℓj.self_of_nhds
    rwa [hχ.map_eq] at this
  refine ⟨fderiv ℝ ℓ 0 a, ?_⟩
  have h1 : HasDerivAt (fun t : ℝ ↦ q (j (ℓ (t • a))))
      (fderiv ℝ (fun y ↦ q (j y)) y (fderiv ℝ ℓ 0 a)) 0 := by
    have h2 : HasFDerivAt (fun y ↦ q (j y)) (fderiv ℝ (fun y ↦ q (j y)) y) (ℓ ((0 : ℝ) • a)) := by
      rw [zero_smul, hℓ0]
      exact ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds (h.subset hy))).differentiableAt
        (by simp)).hasFDerivAt
    exact h2.comp_hasDerivAt (0 : ℝ) hyt
  have h3 : HasDerivWithinAt (fun t : ℝ ↦ q (j (ℓ (t • a))))
      (fderiv ℝ (fun v ↦ q (χ.symm v)) 0 a) (Iio 0) 0 := by
    refine hQt.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by
      simp only [zero_smul, hℓ0, hχ.symm_zero])
    filter_upwards [hneg, nhdsWithin_le_nhds (hta0.eventually hℓ'),
      nhdsWithin_le_nhds (hta0.eventually (χ.open_target.mem_nhds hχ.zero_mem))] with t h1 h2 h3
    obtain ⟨z, hz, hzt⟩ := (h.mem_iff (χ.symm (t • a))).1 ⟨fun g ↦ by
      rw [(hχ.smul_symm g h3).2, smul_comm, ha g], h1.le⟩
    rw [h2 z hz hzt, hzt]
  rw [(uniqueDiffWithinAt_Iio (0 : ℝ)).eq_deriv _ h1.hasDerivWithinAt h3]
  exact haA

/-- **The disk meets the level `q = 1` in the sphere.** -/
theorem lt_one_iff {y : U} (hy : y ∈ closedBall (0 : U) 1) : q (j y) < 1 ↔ ‖y‖ < 1 := by
  constructor
  · intro hq
    refine (mem_closedBall_zero_iff.1 hy).lt_of_ne fun hy1 ↦ ?_
    obtain ⟨V, _, _, _, _, _, _, -, hiso, χ, hχ⟩ := exists_orthogonal_chart J (h.fixed hy)
    obtain ⟨ℓ, O, hO, h0O, hℓO, hℓj, hℓ'⟩ := h.exists_left_inverse hy hχ
    have hℓ := hℓO.contDiffAt (hO.mem_nhds h0O)
    have hs : ContMDiffAt 𝓘(ℝ, V) J ∞ χ.symm 0 :=
      hχ.smooth_symm.contMDiffAt (χ.open_target.mem_nhds hχ.zero_mem)
    have hℓ0 : ℓ 0 = y := by
      have := hℓj.self_of_nhds
      rwa [hχ.map_eq] at this
    have hf := (h.chart_smooth hy hχ).1.differentiableAt (by simp)
    let v : V := fderiv ℝ (fun z ↦ χ (j z)) y y
    have hray := hasDerivAt_ray hf
    -- The image of the radial direction is a fixed vector.
    have hv : v ∈ fixedSubspace V := fun g ↦ by
      let S : V →L[ℝ] V := ⟨DistribSMul.toLinearMap ℝ V g, continuous_const_smul g⟩
      have h1 : HasDerivAt (fun s : ℝ ↦ g • χ (j (s • y))) (g • v) 1 :=
        S.hasFDerivAt.comp_hasDerivAt (1 : ℝ) hray
      have h2 : HasDerivWithinAt (fun s : ℝ ↦ g • χ (j (s • y))) v (Iio 1) 1 := by
        refine hray.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by
          simp only [one_smul, hχ.map_eq, smul_zero])
        have hc : Tendsto (fun s : ℝ ↦ j (s • y)) (𝓝 1) (𝓝 (j y)) := by
          have h3 : ContinuousAt (fun s : ℝ ↦ j (s • y)) 1 := by
            refine ContinuousAt.comp (g := j) ?_ (by fun_prop)
            rw [one_smul]
            exact (h.contMDiffAt hy).continuousAt
          simpa using h3.tendsto
        filter_upwards [nhdsWithin_le_nhds (hc.eventually (χ.open_source.mem_nhds hχ.mem_source)),
          self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds (zero_lt_one' ℝ))] with s h4 h5 h6
        refine (hχ.fixed_iff h4).2 (h.fixed ?_) g
        rw [mem_closedBall_zero_iff, norm_smul, hy1, mul_one, Real.norm_of_nonneg h6.le]
        exact le_of_lt h5
      exact (uniqueDiffWithinAt_Iio (1 : ℝ)).eq_deriv _ h1.hasDerivWithinAt h2
    have hta : HasDerivAt (fun t : ℝ ↦ t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    have hta0 : Tendsto (fun t : ℝ ↦ t • v) (𝓝 0) (𝓝 0) := by
      have := hta.continuousAt.tendsto
      rwa [zero_smul] at this
    have hℓd := (hℓ.differentiableAt (by simp)).hasFDerivAt
    -- The left inverse carries this vector back to the radial direction.
    have hℓv : fderiv ℝ ℓ 0 v = y := by
      have h1 : HasFDerivAt ℓ (fderiv ℝ ℓ 0) (χ (j y)) := by rwa [hχ.map_eq]
      have h2 := (h1.comp y hf.hasFDerivAt).unique
        ((hasFDerivAt_id y).congr_of_eventuallyEq (f₁ := ℓ ∘ fun z ↦ χ (j z)) hℓj)
      exact DFunLike.congr_fun h2 y
    have hyt : HasDerivAt (fun t : ℝ ↦ ℓ (t • v)) y 0 := by
      have h1 : HasFDerivAt ℓ (fderiv ℝ ℓ 0) ((0 : ℝ) • v) := by rwa [zero_smul]
      exact (h1.comp_hasDerivAt (0 : ℝ) hta).congr_deriv hℓv
    have hmax : IsLocalMax (fun t : ℝ ↦ ‖ℓ (t • v)‖ ^ 2) 0 := by
      have hq0 : ∀ᶠ t : ℝ in 𝓝 0, q (χ.symm (t • v)) < 1 := by
        have h1 : ContinuousAt (fun w ↦ q (χ.symm w)) 0 :=
          h.smooth.continuous.continuousAt.comp (χ.continuousAt_symm hχ.zero_mem)
        have h2 : q (χ.symm 0) < 1 := by rwa [hχ.symm_zero]
        exact hta0.eventually (h1.eventually (gt_mem_nhds h2))
      filter_upwards [hq0, hta0.eventually hℓ',
        hta0.eventually (χ.open_target.mem_nhds hχ.zero_mem)] with t h1 h2 h3
      obtain ⟨z, hz, hzt⟩ := (h.mem_iff (χ.symm (t • v))).1 ⟨fun g ↦ by
        rw [(hχ.smul_symm g h3).2, smul_comm, hv g], h1.le⟩
      rw [h2 z hz hzt, zero_smul, hℓ0, hy1]
      exact pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hz) 2
    have h1 := hmax.hasDerivAt_eq_zero hyt.norm_sq
    rw [zero_smul, hℓ0, real_inner_self_eq_norm_sq, hy1] at h1
    norm_num at h1
  · intro hy1
    refine (h.le_one hy).lt_of_ne fun hq ↦ ?_
    obtain ⟨w, hw⟩ := h.exists_pos_of_eq_one hy hq
    have hmax : IsLocalMax (fun y ↦ q (j y)) y := by
      filter_upwards [(continuous_norm.tendsto y).eventually (gt_mem_nhds hy1)] with z hz
      rw [hq]
      exact h.le_one (mem_closedBall_zero_iff.2 (le_of_lt hz))
    rw [hmax.fderiv_eq_zero] at hw
    exact lt_irrefl _ hw

/-- **The radial derivative on the sphere** is positive. -/
theorem radial_pos {y : U} (hy1 : ‖y‖ = 1) : 0 < fderiv ℝ (fun y ↦ q (j y)) y y := by
  have hy : y ∈ closedBall (0 : U) 1 := mem_closedBall_zero_iff.2 hy1.le
  have hq : q (j y) = 1 := (h.le_one hy).eq_of_not_lt fun h1 ↦
    ((h.lt_one_iff hy).1 h1).ne hy1
  exact radial_pos_of_max ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds
    (h.subset hy))).differentiableAt (by simp)) hy1 (fun z hz ↦ hq ▸ h.le_one hz)
    (h.exists_pos_of_eq_one hy hq)

end FixedDisk

end TopComb.SemifreeDisks
