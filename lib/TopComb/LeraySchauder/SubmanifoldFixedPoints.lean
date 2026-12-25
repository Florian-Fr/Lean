module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import TopComb.TransformationGroups.SmoothActions.Submanifold
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Linear isometries that fix an open part of a connected smooth submanifold

Let `S` be a connected smooth submanifold of a finite-dimensional Euclidean space
(`TopComb.IsSmoothSubmanifold`) and let `h` be a linear isometry with
`h(S) ⊆ S`. If `h` fixes the points of a nonempty relatively open subset of `S`, then `h` fixes all
points of `S` (`TopComb.LeraySchauder.eqOn_id_of_isSmoothSubmanifold`).

The set of points of `S` near which `h` is the identity is open. At a point `x` of its closure, `h`
fixes the tangent space of `S` pointwise. For `y` in `S` close to `x` the vector `h y - y` is
orthogonal to this tangent space, and the points `y` and `h y` of `S` have the same projection to
it. Thus they coincide.
-/

@[expose] public section

open Set Filter Function Manifold
open scoped Topology Manifold ContDiff RealInnerProductSpace

namespace TopComb.LeraySchauder

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Let `φ` be a parametrization, continuously differentiable at `u` with injective derivative. If
the linear isometry `h` fixes the values of `φ` near points arbitrarily close to `u`, then two
values of `φ` near `u` that correspond under `h` are equal. -/
theorem exists_nhds_forall_apply_eq {φ : F → E} {u : F} (hφ : ContDiffAt ℝ 1 φ u)
    (hinj : Injective (fderiv ℝ φ u)) (h : E ≃ₗᵢ[ℝ] E)
    (hf : ∃ᶠ v in 𝓝 u, ∀ᶠ w in 𝓝 v, h (φ w) = φ w) :
    ∃ U ∈ 𝓝 u, ∀ v ∈ U, ∀ w ∈ U, h (φ v) = φ w → φ w = φ v := by
  set L := fderiv ℝ φ u with hL
  -- The isometry fixes the tangent space.
  have hc : ContinuousAt (fderiv ℝ φ) u := (hφ.fderiv_right (m := 0) (by simp)).continuousAt
  have hfix (t : F) : h (L t) = L t := by
    have h1 : Tendsto (fun v => h (fderiv ℝ φ v t)) (𝓝 u) (𝓝 (h (L t))) :=
      h.continuous.continuousAt.tendsto.comp (hc.clm_apply continuousAt_const)
    have h2 : Tendsto (fun v => fderiv ℝ φ v t) (𝓝 u) (𝓝 (L t)) :=
      hc.clm_apply continuousAt_const
    refine tendsto_nhds_unique_of_frequently_eq h1 h2 (hf.mono fun v hv => ?_)
    have h3 : fderiv ℝ (h ∘ φ) v = fderiv ℝ φ v := Filter.EventuallyEq.fderiv_eq hv
    rw [LinearIsometryEquiv.comp_fderiv] at h3
    exact congrArg (fun T : F →L[ℝ] E => T t) h3
  obtain ⟨K, hK, hKL⟩ := L.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hinj)
  have hKp : (0 : ℝ) < K := hK
  have hlow (t : F) : ‖t‖ ≤ K * ‖L t‖ := by
    have := hKL.le_mul_dist t 0
    rwa [dist_zero_right, map_zero, dist_zero_right] at this
  have hs := (hφ.hasStrictFDerivAt hφ.differentiableAt_one.hasFDerivAt
    one_ne_zero).isLittleO.def (c := (2 * K : ℝ)⁻¹) (by positivity)
  obtain ⟨U, hU, hUs⟩ := (Filter.eventually_prod_self_iff (r := fun v w : F =>
    ‖φ v - φ w - L (v - w)‖ ≤ (2 * K : ℝ)⁻¹ * ‖v - w‖)).1 (nhds_prod_eq (x := u) (y := u) ▸ hs)
  refine ⟨U, hU, fun v hv w hw hvw => ?_⟩
  have h1 := hUs w hw v hv
  have horth : ⟪φ w - φ v, L (w - v)⟫ = 0 := by
    rw [← hvw, inner_sub_left, h.inner_map_eq_flip, ← hfix (w - v), h.symm_apply_apply,
      hfix, sub_self]
  have h2 : ‖L (w - v)‖ * ‖L (w - v)‖ ≤ (2 * K : ℝ)⁻¹ * ‖w - v‖ * ‖L (w - v)‖ := by
    calc ‖L (w - v)‖ * ‖L (w - v)‖ = ⟪L (w - v) - (φ w - φ v), L (w - v)⟫ := by
          rw [inner_sub_left, horth, sub_zero, real_inner_self_eq_norm_mul_norm]
      _ ≤ ‖L (w - v) - (φ w - φ v)‖ * ‖L (w - v)‖ := real_inner_le_norm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [norm_sub_rev]; exact h1) (norm_nonneg _)
  have h3 : ‖w - v‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖w - v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    have h4 := hlow (w - v)
    have h5 : 0 < ‖L (w - v)‖ := by
      by_contra h0
      have : ‖L (w - v)‖ = 0 := le_antisymm (not_lt.1 h0) (norm_nonneg _)
      rw [this, mul_zero] at h4
      exact absurd h4 (not_le.2 hpos)
    have h6 := le_of_mul_le_mul_right h2 h5
    have h7 : K * ‖L (w - v)‖ ≤ ‖w - v‖ / 2 := by
      calc K * ‖L (w - v)‖ ≤ K * ((2 * K : ℝ)⁻¹ * ‖w - v‖) :=
            mul_le_mul_of_nonneg_left h6 hKp.le
        _ = ‖w - v‖ / 2 := by field_simp
    linarith
  rw [sub_eq_zero.1 (norm_eq_zero.1 h3)]

/-- **Rigidity of linear isometries on connected submanifolds.** Let `S` be a connected smooth
submanifold of a finite-dimensional Euclidean space, `h` a linear isometry that maps `S` to itself
and `O` an open set that meets `S`. If `h` fixes the points of `S ∩ O`, it fixes the points of
`S`. -/
theorem eqOn_id_of_isSmoothSubmanifold [FiniteDimensional ℝ E] {S : Set E}
    (hS : IsSmoothSubmanifold 𝓘(ℝ, E) S) (hc : IsPreconnected S) (h : E ≃ₗᵢ[ℝ] E)
    (hhS : MapsTo h S S) {O : Set E} (hO : IsOpen O) (hne : (S ∩ O).Nonempty)
    (hfix : ∀ x ∈ S ∩ O, h x = x) : ∀ x ∈ S, h x = x := by
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hc
  -- The interior, relative to `S`, of the set of fixed points.
  let W : Set S := {y | ∀ᶠ z in 𝓝 (y : E), z ∈ S → h z = z}
  have hWo : IsOpen W := isOpen_iff_mem_nhds.2 fun y hy =>
    continuous_subtype_val.continuousAt.eventually (eventually_eventually_nhds.2 hy)
  have hWf (y : S) (hy : y ∈ W) : h (y : E) = y := mem_of_mem_nhds hy y.2
  have hWc : IsClosed W := by
    refine isClosed_of_closure_subset fun y hy => ?_
    have hy0 : h (y : E) = y :=
      closure_minimal (t := {z : S | h (z : E) = z}) hWf
        (isClosed_eq (h.continuous.comp continuous_subtype_val) continuous_subtype_val) hy
    obtain ⟨d, f, L, hfd, -, hSL⟩ := hS y y.2
    obtain ⟨Φ, hyΦ, hfΦ⟩ :
        ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞, (y : E) ∈ Φ.source ∧ EqOn f Φ Φ.source := by
      refine ⟨hfd.localInverse.symm, hfd.localInverse_mem_target, fun z hz => ?_⟩
      have h1 := hfd.localInverse_right_inv (hfd.localInverse.map_target hz)
      have h2 : hfd.localInverse (hfd.localInverse.symm z) = z := hfd.localInverse.right_inv hz
      exact (congrArg f h2).symm.trans h1
    have hsrc : Φ.source ∈ 𝓝 (y : E) := Φ.open_source.mem_nhds hyΦ
    -- In the chart `Φ` the set `S` is the subspace `L`.
    have hSL' : ∀ᶠ z in 𝓝 (y : E), z ∈ Φ.source ∧ (z ∈ S ↔ Φ z ∈ L) := by
      filter_upwards [hSL, hsrc] with z hz hzs
      exact ⟨hzs, by rw [hz, hfΦ hzs]⟩
    have hΦc (z : E) (hz : z ∈ Φ.source) : ContinuousAt Φ z :=
      Φ.contMDiffOn.continuousOn.continuousAt (Φ.open_source.mem_nhds hz)
    have hyL : Φ y ∈ L := (mem_of_mem_nhds hSL').2.1 y.2
    let u : L := ⟨Φ y, hyL⟩
    let φ : L → E := fun l => Φ.symm l
    have hinv (z : E) (hz : z ∈ Φ.source) : Φ.symm (Φ z) = z := Φ.left_inv hz
    have htgt : Φ.target ∈ 𝓝 (Φ y) := Φ.open_target.mem_nhds (Φ.map_source hyΦ)
    have hsm : ContDiffAt ℝ ∞ Φ.symm (Φ y) :=
      contMDiffAt_iff_contDiffAt.1 (Φ.symm.contMDiffOn.contMDiffAt htgt)
    have hsm' : ContDiffAt ℝ ∞ Φ y := contMDiffAt_iff_contDiffAt.1 (Φ.contMDiffOn.contMDiffAt hsrc)
    have hφ : ContDiffAt ℝ ∞ φ u := hsm.comp u L.subtypeL.contDiff.contDiffAt
    have hinj : Injective (fderiv ℝ φ u) := by
      have h1 : fderiv ℝ φ u = (fderiv ℝ Φ.symm (Φ y)).comp L.subtypeL :=
        ((hsm.differentiableAt (by simp)).hasFDerivAt.comp u L.subtypeL.hasFDerivAt).fderiv
      have h2 : (fderiv ℝ Φ (Φ.symm (Φ y))).comp (fderiv ℝ Φ.symm (Φ y)) =
          ContinuousLinearMap.id ℝ E := by
        have h3 : HasFDerivAt Φ (fderiv ℝ Φ (Φ.symm (Φ y))) (Φ.symm (Φ y)) := by
          rw [hinv y hyΦ]
          exact (hsm'.differentiableAt (by simp)).hasFDerivAt
        have h4 := h3.comp (Φ y) (hsm.differentiableAt (by simp)).hasFDerivAt
        have h5 : (Φ ∘ Φ.symm) =ᶠ[𝓝 (Φ y)] id := by
          filter_upwards [htgt] with z hz using Φ.right_inv hz
        exact (h4.congr_of_eventuallyEq h5.symm).unique (hasFDerivAt_id _)
      rw [h1]
      refine Injective.comp (g := fderiv ℝ Φ.symm (Φ y)) (fun a b hab => ?_) Subtype.val_injective
      have h6 := congrArg (fderiv ℝ Φ (Φ.symm (Φ y))) hab
      change ((fderiv ℝ Φ (Φ.symm (Φ y))).comp (fderiv ℝ Φ.symm (Φ y))) a =
        ((fderiv ℝ Φ (Φ.symm (Φ y))).comp (fderiv ℝ Φ.symm (Φ y))) b at h6
      rwa [h2] at h6
    have hf : ∃ᶠ v in 𝓝 u, ∀ᶠ w in 𝓝 v, h (φ w) = φ w := by
      refine frequently_iff.2 fun {U} hU => ?_
      obtain ⟨T, hT, hTU⟩ := (mem_nhds_subtype _ _ _).1 hU
      have h1 : ∀ᶠ z : S in 𝓝 y, (∀ᶠ z' in 𝓝 (z : E), z' ∈ Φ.source ∧ (z' ∈ S ↔ Φ z' ∈ L)) ∧
          Φ z ∈ T :=
        continuous_subtype_val.continuousAt.eventually ((eventually_eventually_nhds.2 hSL').and
          ((hΦc y hyΦ).preimage_mem_nhds hT))
      obtain ⟨z, hzW, hz, hzT⟩ := ((mem_closure_iff_frequently.1 hy).and_eventually h1).exists
      have hz0 := mem_of_mem_nhds hz
      refine ⟨⟨Φ z, hz0.2.1 z.2⟩, hTU hzT, ?_⟩
      have htz : Φ.target ∈ 𝓝 (Φ z) := Φ.open_target.mem_nhds (Φ.map_source hz0.1)
      have h2 : Tendsto φ (𝓝 ⟨Φ z, hz0.2.1 z.2⟩) (𝓝 (z : E)) := by
        have h3 : ContinuousAt Φ.symm (Φ z) := Φ.symm.contMDiffOn.continuousOn.continuousAt htz
        have h4 : ContinuousAt φ ⟨Φ z, hz0.2.1 z.2⟩ :=
          ContinuousAt.comp (f := (Subtype.val : L → E)) h3 continuous_subtype_val.continuousAt
        have h5 := h4.tendsto
        rwa [show φ ⟨Φ z, hz0.2.1 z.2⟩ = z from hinv z hz0.1] at h5
      filter_upwards [h2.eventually hz, h2.eventually hzW,
        continuous_subtype_val.continuousAt.preimage_mem_nhds htz] with w hw hwW hwt
      refine hwW (hw.2.2 ?_)
      rw [show Φ (φ w) = w from Φ.right_inv hwt]
      exact w.2
    obtain ⟨U, hU, hUe⟩ := exists_nhds_forall_apply_eq (hφ.of_le (by simp)) hinj h hf
    obtain ⟨T, hT, hTU⟩ := (mem_nhds_subtype _ _ _).1 hU
    have hnb : ∀ᶠ z in 𝓝 (y : E), (z ∈ Φ.source ∧ (z ∈ S ↔ Φ z ∈ L)) ∧ Φ z ∈ T :=
      hSL'.and ((hΦc y hyΦ).preimage_mem_nhds hT)
    have hnh : ∀ᶠ z in 𝓝 (y : E), (h z ∈ Φ.source ∧ (h z ∈ S ↔ Φ (h z) ∈ L)) ∧ Φ (h z) ∈ T :=
      h.continuous.continuousAt.eventually (by rwa [hy0])
    filter_upwards [hnb, hnh] with z hz hhz hzS
    have h1 := hUe ⟨Φ z, hz.1.2.1 hzS⟩ (hTU hz.2) ⟨Φ (h z), hhz.1.2.1 (hhS hzS)⟩ (hTU hhz.2) (by
      change h (Φ.symm (Φ z)) = Φ.symm (Φ (h z))
      rw [hinv z hz.1.1, hinv _ hhz.1.1])
    change Φ.symm (Φ (h z)) = Φ.symm (Φ z) at h1
    rwa [hinv z hz.1.1, hinv _ hhz.1.1] at h1
  have hWu : W = univ := by
    refine IsClopen.eq_univ ⟨hWc, hWo⟩ ?_
    obtain ⟨x, hx, hxO⟩ := hne
    refine ⟨⟨x, hx⟩, ?_⟩
    filter_upwards [hO.mem_nhds hxO] with z hz hzS using hfix z ⟨hzS, hz⟩
  exact fun x hx => hWf ⟨x, hx⟩ (hWu ▸ mem_univ _)

/-- The unit sphere of a Euclidean space is a smooth submanifold. Near a unit vector `v` the map
`x ↦ x - ⟪v, x⟫ v + (‖x‖ ^ 2 - 1) / 2 v` is a chart that takes the sphere to the subspace orthogonal
to `v`. -/
theorem isSmoothSubmanifold_unitSphere [CompleteSpace E] :
    IsSmoothSubmanifold 𝓘(ℝ, E) (Metric.sphere (0 : E) 1) := fun v hv => by
  have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.1 hv
  let f : E → E := fun x => x - ⟪v, x⟫ • v + (2⁻¹ * (‖x‖ ^ 2 - 1)) • v
  refine ⟨_, f, (ℝ ∙ v)ᗮ, ?_, rfl, Eventually.of_forall fun x => ?_⟩
  · have hf : ContDiff ℝ ∞ f := by
      have h1 : ContDiff ℝ ∞ fun x : E => ‖x‖ ^ 2 := contDiff_norm_sq ℝ
      have h2 : ContDiff ℝ ∞ fun x : E => ⟪v, x⟫ := contDiff_const.inner ℝ contDiff_id
      exact (contDiff_id.sub (h2.smul contDiff_const)).add
        ((contDiff_const.mul (h1.sub contDiff_const)).smul contDiff_const)
    have hd : HasFDerivAt f (ContinuousLinearMap.id ℝ E) v := by
      have h1 : HasFDerivAt (fun x : E => ⟪v, x⟫) (innerSL ℝ v) v := (innerSL ℝ v).hasFDerivAt
      have h2 : HasFDerivAt (fun x : E => ‖x‖ ^ 2) (2 • innerSL ℝ v) v :=
        (hasStrictFDerivAt_norm_sq v).hasFDerivAt
      refine (((hasFDerivAt_id v).sub (h1.smul_const v)).add
        (((h2.sub_const 1).const_mul 2⁻¹).smul_const v)).congr_fderiv ?_
      ext t
      simp [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    refine TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq hf.contMDiff.contMDiffOn isOpen_univ
      (mem_univ v) BoundarylessManifold.isInteriorPoint (by simp)
      (e := ContinuousLinearEquiv.refl ℝ E) ?_
    ext t
    simp only [mfderiv_eq_fderiv, hd.fderiv]
    rfl
  · have h1 : ⟪v, f x⟫ = 2⁻¹ * (‖x‖ ^ 2 - 1) := by
      simp only [f, inner_add_right, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hv1]
      ring
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, h1, mem_sphere_zero_iff_norm]
    constructor
    · intro h
      rw [h]
      norm_num
    · intro h
      have h2 : ‖x‖ ^ 2 = 1 := by linarith
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg x) two_ne_zero).1 h2

end TopComb.LeraySchauder
