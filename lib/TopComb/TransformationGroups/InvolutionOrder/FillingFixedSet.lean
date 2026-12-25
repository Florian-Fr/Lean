module

public import TopComb.TransformationGroups.SphereInvolutions.AcyclicFixedSets
public import TopComb.TransformationGroups.SphereInvolutions.InvolutionActions
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section

/-!
# Functions near the fixed set of a smooth involution of a euclidean space

Let `J` be a smooth involution of a finite-dimensional vector space `E`, `F` its fixed set and
`x ∈ F`. The tangent space of `F` at `x` is the fixed space of the derivative `dJ_x`.

* `TopComb.fderiv_apply_eq_self_of_submersion`: if `F` contains the zeros of a submersion near `x`,
  then the kernel of its derivative at `x` is contained in the fixed space of `dJ_x`;
* `TopComb.fderiv_apply_eq_zero_of_fixed`: if `ν = 0` on `F`, then `dν_x` vanishes on the fixed
  space of `dJ_x`;
* `TopComb.eventually_exists_fderiv_near`: if the kernel of `dν_x` is this fixed space, then `ν(z)`
  is close to a vector of the image of `dν_x`, relative to its length, for `z` near `x`, `z ∉ F`;
* `TopComb.finrank_fixedSpace_eq`: for connected `F` the dimension of the fixed space
  of `dJ_x` is the same for all `x ∈ F`.
-/

noncomputable section

open Set Filter Topology Metric Module

open scoped Manifold ContDiff

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {J : E → E}

/-- If the zeros of a submersion `f` near `x` are fixed points of `J`, then `dJ_x` is the identity
on the kernel of `df_x`. -/
theorem fderiv_apply_eq_self_of_submersion [FiniteDimensional ℝ V] {f : E → V} {f' : E →L[ℝ] V}
    {x : E} (hJ : DifferentiableAt ℝ J x) (hf : HasStrictFDerivAt f f' x)
    (hs : Function.Surjective f') (h : ∀ᶠ z in 𝓝 x, f z = f x → J z = z) {v : E}
    (hv : f' v = 0) : fderiv ℝ J x v = v := by
  have hE := FiniteDimensional.completeSpace ℝ E
  have hr : f'.range = ⊤ := LinearMap.range_eq_top.2 hs
  let ψ := hf.implicitFunction f f' hr (f x)
  have h0 : ψ 0 = x := hf.implicitFunction_apply_image hr
  have hd : HasFDerivAt ψ f'.ker.subtypeL 0 := (hf.to_implicitFunction hr).hasFDerivAt
  have h1 : ∀ᶠ u in 𝓝 (0 : f'.ker), f (ψ u) = f x :=
    (hf.map_implicitFunction_eq hr).curry_nhds.self_of_nhds
  have h2 : ∀ᶠ u in 𝓝 (0 : f'.ker), J (ψ u) = ψ u := by
    have h3 : Tendsto ψ (𝓝 0) (𝓝 x) := by
      have := hd.continuousAt.tendsto
      rwa [h0] at this
    filter_upwards [h1, h3.eventually h] with u hu hu' using hu' hu
  have h4 : HasFDerivAt (J ∘ ψ) ((fderiv ℝ J x).comp f'.ker.subtypeL) 0 := by
    refine HasFDerivAt.comp 0 ?_ hd
    rw [h0]
    exact hJ.hasFDerivAt
  have h5 := h4.unique (hd.congr_of_eventuallyEq h2)
  exact congrArg (fun T : f'.ker →L[ℝ] E => T ⟨v, hv⟩) h5

/-- **Linear coordinates at a fixed point**: the inverse `ψ` of a linearizing chart. -/
theorem exists_linearizing_inverse (hJ : ContDiff ℝ ∞ J) (hi : Function.Involutive J) {x : E}
    (hx : J x = x) : ∃ e : OpenPartialHomeomorph E E, x ∈ e.source ∧ e x = 0 ∧
      ContDiffAt ℝ ∞ e.symm 0 ∧ HasFDerivAt e.symm (.id ℝ E) 0 ∧
      ∀ z ∈ e.source, J z ∈ e.source ∧ e (J z) = fderiv ℝ J x (e z) := by
  have hE := FiniteDimensional.completeSpace ℝ E
  obtain ⟨e, h1, h2, h3, h4, h5, h6⟩ := exists_linearizing_chart (I := 𝓘(ℝ, E)) hi
    hJ.contMDiff hx
  have h0 : (0 : E) ∈ e.target := h2 ▸ e.map_source h1
  have hx0 : e.symm 0 = x := by rw [← h2, e.left_inv h1]
  refine ⟨e, h1, h2, h4.contDiffOn.contDiffAt (e.open_target.mem_nhds h0), ?_, fun z hz => ?_⟩
  · refine (e.hasFDerivAt_symm (f' := .refl ℝ E) h0 ?_)
    rw [hx0]
    exact h6.hasFDerivAt
  · have := h5 z hz
    rwa [mfderiv_eq_fderiv] at this

/-- A function that vanishes on the fixed set has derivative `0` along the fixed set. -/
theorem fderiv_apply_eq_zero_of_fixed (hJ : ContDiff ℝ ∞ J) (hi : Function.Involutive J) {x : E}
    (hx : J x = x) {ν : E → V} (hν : DifferentiableAt ℝ ν x)
    (h0 : ∀ᶠ z in 𝓝 x, J z = z → ν z = 0) {v : E} (hv : fderiv ℝ J x v = v) :
    fderiv ℝ ν x v = 0 := by
  obtain ⟨e, h1, h2, -, h4, h5⟩ := exists_linearizing_inverse hJ hi hx
  have ht : (0 : E) ∈ e.target := h2 ▸ e.map_source h1
  have hx0 : e.symm 0 = x := by rw [← h2, e.left_inv h1]
  have hl : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hz : (0 : ℝ) • v = 0 := zero_smul ℝ v
  have h6 : HasDerivAt (fun t : ℝ => e.symm (t • v)) v 0 := by
    have := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (hz.symm ▸ h4 :
      HasFDerivAt e.symm (.id ℝ E) ((0 : ℝ) • v)) hl
    exact this
  have h7 : HasDerivAt (fun t : ℝ => ν (e.symm (t • v))) (fderiv ℝ ν x v) 0 := by
    refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) ?_ h6
    rw [hz, hx0]
    exact hν.hasFDerivAt
  have h8 : ∀ᶠ t : ℝ in 𝓝 0, ν (e.symm (t • v)) = 0 := by
    have t1 : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
      simpa [ContinuousAt] using hl.continuousAt
    have t2 : Tendsto (fun t : ℝ => e.symm (t • v)) (𝓝 0) (𝓝 x) := by
      simpa [ContinuousAt, hx0] using h6.continuousAt
    have h9 : ∀ᶠ t : ℝ in 𝓝 0, t • v ∈ e.target := t1.eventually (e.open_target.mem_nhds ht)
    have h10 : ∀ᶠ t : ℝ in 𝓝 0, J (e.symm (t • v)) = e.symm (t • v) →
        ν (e.symm (t • v)) = 0 := t2.eventually h0
    filter_upwards [h9, h10] with t ht h10
    refine h10 (e.injOn (h5 _ (e.map_target ht)).1 (e.map_target ht) ?_)
    rw [(h5 _ (e.map_target ht)).2, e.right_inv ht, map_smul, hv]
  exact h7.unique ((hasDerivAt_const (0 : ℝ) (0 : V)).congr_of_eventuallyEq h8)

/-- **Values near the fixed set.** Let `ν` be a `C¹` map that vanishes on the fixed set `F` of `J`
near `x ∈ F`, and let the kernel of `dν_x` be contained in the fixed space of `dJ_x`. For `ε > 0`
and all `z ∉ F` near `x` there is a vector `v` with `dν_x(v) ≠ 0` and
`|ν(z) - dν_x(v)| ≤ ε |dν_x(v)|`. -/
theorem eventually_exists_fderiv_near (hJ : ContDiff ℝ ∞ J) (hi : Function.Involutive J) {x : E}
    (hx : J x = x) {ν : E → V} (hν : ContDiffAt ℝ 1 ν x) (h0 : ∀ᶠ z in 𝓝 x, J z = z → ν z = 0)
    (hker : ∀ v, fderiv ℝ ν x v = 0 → fderiv ℝ J x v = v) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 x, J z ≠ z → ∃ v, fderiv ℝ ν x v ≠ 0 ∧
      ‖ν z - fderiv ℝ ν x v‖ ≤ ε * ‖fderiv ℝ ν x v‖ := by
  obtain ⟨e, h1, h2, h3, h4, h5⟩ := exists_linearizing_inverse hJ hi hx
  have ht : (0 : E) ∈ e.target := h2 ▸ e.map_source h1
  have hx0 : e.symm 0 = x := by rw [← h2, e.left_inv h1]
  let L := fderiv ℝ J x
  let N := fderiv ℝ ν x
  have hLL : ∀ v, L (L v) = v := fun v => by
    have hJd : HasFDerivAt J L x := (hJ.differentiable (by simp) x).hasFDerivAt
    have h6 : HasFDerivAt (J ∘ J) (L.comp L) x := by
      refine HasFDerivAt.comp x ?_ hJd
      rwa [hx]
    have h7 : J ∘ J = id := funext hi
    rw [h7] at h6
    exact congrArg (· v) (h6.unique (hasFDerivAt_id x))
  -- `N` is bounded below on the `(-1)`-eigenspace of `L`
  let U : Submodule ℝ E := LinearMap.ker ((L + .id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E)
  have hU : ∀ v, v ∈ U ↔ L v + v = 0 := fun v => LinearMap.mem_ker
  have hinj : LinearMap.ker ((N : E →ₗ[ℝ] V).comp U.subtype) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun v hv => ?_
    have h6 : L v = v := hker v hv
    have h7 := (hU v).1 v.2
    rw [h6, ← two_smul ℝ] at h7
    exact Subtype.ext ((smul_eq_zero.1 h7).resolve_left two_ne_zero)
  obtain ⟨K, hK, hKN⟩ := ((N : E →ₗ[ℝ] V).comp U.subtype).exists_antilipschitzWith hinj
  have hbd : ∀ v ∈ U, ‖v‖ ≤ K * ‖N v‖ := fun v hv => by
    have := hKN.le_mul_dist ⟨v, hv⟩ 0
    simpa [dist_eq_norm] using this
  -- the strict derivative of `ν` in the chart
  have hst : HasStrictFDerivAt (ν ∘ e.symm) N 0 := by
    have h6 : ContDiffAt ℝ 1 (ν ∘ e.symm) 0 :=
      ContDiffAt.comp 0 (by rwa [hx0]) (h3.of_le (by simp))
    refine h6.hasStrictFDerivAt ?_ (by simp)
    have h7 : HasFDerivAt ν N (e.symm 0) := by
      rw [hx0]
      exact (hν.differentiableAt (by simp)).hasFDerivAt
    exact h7.comp 0 h4
  have hK0 : (0 : ℝ) < K := NNReal.coe_pos.2 hK
  have hbig := hst.isLittleO.def (div_pos hε hK0)
  let q : E → E × E := fun z => (e z, (1 / 2 : ℝ) • (e z + L (e z)))
  have hq0 : q x = 0 := by simp [q, h2]
  have hq : Tendsto q (𝓝 x) (𝓝 0) := by
    have h6 := e.continuousAt h1
    have h7 : ContinuousAt q x :=
      h6.prodMk ((h6.add (L.continuous.continuousAt.comp h6)).const_smul _)
    simpa only [ContinuousAt, hq0] using h7
  have h6 : ∀ᶠ z in 𝓝 x, ‖(ν ∘ e.symm) (q z).1 - (ν ∘ e.symm) (q z).2 - N ((q z).1 - (q z).2)‖ ≤
      ε / K * ‖(q z).1 - (q z).2‖ := hq.eventually hbig
  have h7 : ∀ᶠ z in 𝓝 x, (q z).2 ∈ e.target ∧ (J (e.symm (q z).2) = e.symm (q z).2 →
      ν (e.symm (q z).2) = 0) := by
    have h8 : Tendsto (fun z => (q z).2) (𝓝 x) (𝓝 0) := (continuous_snd.tendsto (0 : E × E)).comp hq
    have h10 : Tendsto (fun z => e.symm (q z).2) (𝓝 x) (𝓝 x) := by
      have h9 := (e.continuousAt_symm ht).tendsto.comp h8
      rwa [hx0] at h9
    exact (h8.eventually (e.open_target.mem_nhds ht)).and (h10.eventually h0)
  filter_upwards [h6, h7, e.open_source.mem_nhds h1] with z hz ⟨hz1, hz2⟩ hzs hJz
  have hLq : L (q z).2 = (q z).2 := by
    change L ((1 / 2 : ℝ) • (e z + L (e z))) = (1 / 2 : ℝ) • (e z + L (e z))
    rw [map_smul, map_add, hLL, add_comm]
  have hfix : J (e.symm (q z).2) = e.symm (q z).2 := by
    refine e.injOn (h5 _ (e.map_target hz1)).1 (e.map_target hz1) ?_
    rw [(h5 _ (e.map_target hz1)).2, e.right_inv hz1]
    exact hLq
  let v : E := (q z).1 - (q z).2
  have hv : v = (1 / 2 : ℝ) • (e z - L (e z)) := by
    change e z - (1 / 2 : ℝ) • (e z + L (e z)) = _
    module
  have hvU : v ∈ U := by
    rw [hU, hv, map_smul, map_sub, hLL]
    module
  have hv0 : v ≠ 0 := fun h => hJz (by
    have h8 : (q z).1 = (q z).2 := sub_eq_zero.1 h
    have h9 : e.symm (q z).2 = z := by rw [← h8]; exact e.left_inv hzs
    rwa [h9] at hfix)
  have hNv : N v ≠ 0 := fun h => hv0 (by
    have := hbd v hvU
    rwa [h, norm_zero, mul_zero, norm_le_zero_iff] at this)
  refine ⟨v, hNv, ?_⟩
  have h8 : ‖ν z - N v‖ ≤ ε / K * ‖v‖ := by
    have h9 : (ν ∘ e.symm) (q z).1 = ν z := congrArg ν (e.left_inv hzs)
    have h10 : (ν ∘ e.symm) (q z).2 = 0 := hz2 hfix
    rwa [h9, h10, sub_zero] at hz
  refine h8.trans ?_
  calc ε / K * ‖v‖ ≤ ε / K * (K * ‖N v‖) :=
        mul_le_mul_of_nonneg_left (hbd v hvU) (div_pos hε hK0).le
    _ = ε * ‖N v‖ := by field_simp

/-- The fixed space of the derivative of `J`. -/
def fixedSpace (J : E → E) (x : E) : Submodule ℝ E :=
  LinearMap.eqLocus (fderiv ℝ J x : E →ₗ[ℝ] E) .id

omit [FiniteDimensional ℝ E] in
theorem mem_fixedSpace {x v : E} : v ∈ fixedSpace J x ↔ fderiv ℝ J x v = v := Iff.rfl

/-- **The dimension of a connected fixed set** is the same at all points. -/
theorem finrank_fixedSpace_eq (hJ : ContDiff ℝ ∞ J) (hi : Function.Involutive J)
    (hF : IsPreconnected {x | J x = x}) {x y : E} (hx : J x = x) (hy : J y = y) :
    finrank ℝ (fixedSpace J y) = finrank ℝ (fixedSpace J x) := by
  have key : ∀ {k : ℕ} {z : E} {b : Fin k → TangentSpace 𝓘(ℝ, E) z}, IsFixedFrame 𝓘(ℝ, E) J z b →
      finrank ℝ (fixedSpace J z) = k := fun {k z b} hb => by
    have h1 : Submodule.span ℝ (range b) = (fixedSpace J z : Submodule ℝ E) := by
      ext v
      refine (hb.2 v).trans ?_
      rw [mfderiv_eq_fderiv]
      rfl
    have h2 := finrank_span_eq_card (R := ℝ) (M := E) hb.1
    rw [Fintype.card_fin] at h2
    exact (congrArg (fun W : Submodule ℝ E => finrank ℝ W) h1).symm.trans h2
  obtain ⟨m, b, hb⟩ := exists_isFixedFrame 𝓘(ℝ, E) J x
  obtain ⟨c, hc⟩ := exists_isFixedFrame_of_isPreconnected (I := 𝓘(ℝ, E)) hi hJ.contMDiff hF hx hb hy
  rw [key hb, key hc]

end TopComb
