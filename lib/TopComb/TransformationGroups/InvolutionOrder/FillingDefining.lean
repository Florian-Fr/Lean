module

public import TopComb.TransformationGroups.InvolutionOrder.FillingFixedSet
public import TopComb.TransformationGroups.InvolutionOrder.FillingQuotient
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

/-!
# A complex function whose zero set is the fixed set of an involution

Let `J` be a smooth involution of `ℝⁿ⁺¹`, `n ≥ 2`, with fixed set `F`, and let `c` be a complex
function on the complement of a ball that is a submersion at its zeros and whose zero set is `F`
there. If `F` is connected outside of a larger ball, then there is a smooth function
`G : ℝⁿ⁺¹ → ℂ` with zero set `F` that is a submersion at its zeros and is equal to `c` outside of a
ball (`TopComb.exists_defining_function`).

In particular `G/|G|` extends the phase `c/|c|` to the complement of `F`.

The function is constructed in three steps:

* `TopComb.exists_vector_defining_function`: a map to a euclidean space with zero set `F` whose
  derivative at the points of `F` has rank two;
* `TopComb.exists_rotation_field`: rotations of the planes `im dν_x`, `x ∈ F`. The two rotations by
  a right angle are a double cover of `F`, which is trivial by the theorem of P. A. Smith;
* the quotient of `ν` by the associated field of complex lines, see `TopComb.exists_quotient`.
-/

noncomputable section

open Set Filter Topology Metric Module

open scoped Manifold ContDiff

namespace TopComb

/-- **A field of rotations.** Let `P_x`, `x ∈ F`, be the planes `im N_x` for a continuous family of
linear maps, where `F` is a closed subset without nontrivial double covers, and let `T` be closed
with `F ∩ T` connected. If `A₀` is a rotation of `P_x` by a right angle for all `x ∈ F ∩ T`, then
there is a continuous family `A` on the space, with `A = A₀` on `T`, such that `A_x` is a rotation
of `P_x` by a right angle for all `x ∈ F`. -/
theorem exists_rotation_field {X : Type} [TopologicalSpace X] [NormalSpace X] {E V : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {F T : Set X} (hF : IsClosed F) (hT : IsClosed T)
    (hd : Cech.TrivialDoubleCoversOn (univ : Set F)) (hFT : IsPreconnected (F ∩ T))
    {N : X → E →L[ℝ] V} (hN : Continuous N)
    (hP : ∀ x ∈ F, finrank ℝ (LinearMap.range (N x : E →ₗ[ℝ] V)) = 2) {A₀ : V →L[ℝ] V}
    (hA₀ : ∀ x ∈ F, x ∈ T → IsPlaneRot (LinearMap.range (N x : E →ₗ[ℝ] V)) A₀) :
    ∃ A : X → V →L[ℝ] V, Continuous A ∧
      (∀ x ∈ F, IsPlaneRot (LinearMap.range (N x : E →ₗ[ℝ] V)) (A x)) ∧ ∀ x ∈ T, A x = A₀ := by
  classical
  let P : X → Submodule ℝ V := fun x => LinearMap.range (N x : E →ₗ[ℝ] V)
  obtain ⟨A, hA, hAP⟩ := exists_continuous_choice hd (M := V →L[ℝ] V)
    (R := fun x : F => {A | IsPlaneRot (P x) A})
    (fun x a ha b hb => IsPlaneRot.eq_or_eq_neg (hP x x.2) ha hb)
    (fun x a ha => ⟨IsPlaneRot.neg ha, IsPlaneRot.ne_neg (hP x x.2) ha⟩) fun x => by
    obtain ⟨_, ⟨v, rfl⟩, _, ⟨w, rfl⟩, h⟩ := exists_gramDet_ne_zero (hP x x.2)
    have hc : ∀ v : E, Continuous fun y : F => N y v := fun v =>
      (hN.comp continuous_subtype_val).clm_apply continuous_const
    have hg : Continuous fun y : F => gramDet (N y v) (N y w) := by
      have h1 := hc v
      have h2 := hc w
      unfold gramDet
      fun_prop
    refine ⟨fun y => planeRot (N y v) (N y w), ?_⟩
    filter_upwards [hg.continuousAt.eventually_ne h] with y hy
    exact ⟨ContinuousAt.planeRot (hc v).continuousAt (hc w).continuousAt hy, _, ⟨v, rfl⟩, _,
      ⟨w, rfl⟩, hy, rfl⟩
  -- the sign on `F ∩ T`
  obtain ⟨A, hA, hAP, hAT⟩ : ∃ A : F → V →L[ℝ] V, Continuous A ∧ (∀ x : F, IsPlaneRot (P x) (A x)) ∧
      ∀ x : F, x.1 ∈ T → A x = A₀ := by
    have hpre : IsPreconnected (Subtype.val ⁻¹' T : Set F) := by
      refine (Topology.IsInducing.subtypeVal.isPreconnected_image).1 ?_
      rwa [Subtype.image_preimage_coe]
    by_cases h : ∃ x₀ : F, x₀.1 ∈ T ∧ A x₀ = A₀
    · obtain ⟨x₀, h0, h1⟩ := h
      refine ⟨A, hA, hAP, fun x hx => ?_⟩
      have hsub : (Subtype.val ⁻¹' T : Set F) ⊆ {x | A x = A₀} ∪ {x | A x = -A₀} := fun y hy =>
        IsPlaneRot.eq_or_eq_neg (hP y y.2) (hAP y) (hA₀ y y.2 hy)
      by_contra hx'
      obtain ⟨y, hy, hy1, hy2⟩ := isPreconnected_closed_iff.1 hpre {x | A x = A₀} {x | A x = -A₀}
        (isClosed_eq hA continuous_const) (isClosed_eq hA continuous_const) hsub ⟨x₀, h0, h1⟩
        ⟨x, hx, (hsub hx).resolve_left hx'⟩
      exact IsPlaneRot.ne_neg (hP y y.2) (hA₀ y y.2 hy) (Eq.trans (Eq.symm hy1) hy2)
    · refine ⟨fun x => -A x, hA.neg, fun x => (hAP x).neg, fun x hx => ?_⟩
      rcases IsPlaneRot.eq_or_eq_neg (hP x x.2) (hAP x) (hA₀ x x.2 hx) with h1 | h1
      · exact absurd ⟨x, hx, h1⟩ h
      · exact (congrArg Neg.neg h1).trans (neg_neg _)
  let f : X → V →L[ℝ] V := fun x => if h : x ∈ F ∧ x ∉ T then A ⟨x, h.1⟩ else A₀
  have hfF : ∀ x : F, f x = A x := fun x => by
    by_cases h : x.1 ∈ T
    · rw [hAT x h]
      exact dite_eq_right fun h' => h'.2 h
    · exact dite_eq_left ⟨x.2, h⟩
  have hfT : ∀ x ∈ T, f x = A₀ := fun x hx => dite_eq_right fun h => h.2 hx
  have hf : ContinuousOn f (F ∪ T) := by
    refine ContinuousOn.union_of_isClosed ?_ (continuousOn_const.congr hfT) hF hT
    rw [continuousOn_iff_continuous_domRestrict]
    exact hA.congr fun x => (hfF x).symm
  have := TietzeExtension.of_tvs.{0, 0} ℝ (E := V →L[ℝ] V)
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq (hF.union hT)
    ⟨_, continuousOn_iff_continuous_domRestrict.1 hf⟩
  have hg' : ∀ x ∈ F ∪ T, g x = f x := fun x hx => DFunLike.congr_fun hg ⟨x, hx⟩
  refine ⟨g, g.continuous, fun x hx => ?_, fun x hx => (hg' x (Or.inr hx)).trans (hfT x hx)⟩
  have h1 := hAP ⟨x, hx⟩
  rwa [← hfF, ← hg' x (Or.inl hx)] at h1

section Involution

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : E → E} {c : E → ℂ} {R : ℝ}

/-- At the zeros of a submersion `c` with zero set `F` near `x`, the kernel of its derivative is the
fixed space of the derivative of `J`, which has codimension two. -/
theorem finrank_fixedSpace_add_two (hJ : ContDiff ℝ ∞ J) (hi : Function.Involutive J) {x : E}
    (hc : ContDiffAt ℝ ∞ c x) (hs : Function.Surjective (fderiv ℝ c x)) (hx : c x = 0)
    (h : ∀ᶠ z in 𝓝 x, (J z = z ↔ c z = 0)) :
    finrank ℝ (fixedSpace J x) + 2 = finrank ℝ E := by
  have h1 : fixedSpace J x = LinearMap.ker (fderiv ℝ c x : E →ₗ[ℝ] ℂ) := by
    ext v
    rw [mem_fixedSpace, LinearMap.mem_ker]
    refine ⟨fun hv => fderiv_apply_eq_zero_of_fixed hJ hi (h.self_of_nhds.2 hx)
      (hc.differentiableAt (by simp)) (h.mono fun z hz => hz.1) hv, fun hv =>
      fderiv_apply_eq_self_of_submersion (hJ.differentiable (by simp) x)
        (hc.hasStrictFDerivAt (hc.differentiableAt (by simp)).hasFDerivAt (by simp)) hs
        (h.mono fun z hz hz' => hz.2 (hz'.trans hx)) hv⟩
  have h2 := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ c x : E →ₗ[ℝ] ℂ)
  rw [LinearMap.range_eq_top.2 hs, finrank_top, Complex.finrank_real_complex] at h2
  rw [h1, ← h2, add_comm]

/-- **A vector valued map with zero set** `F`. Let `c` be a function on the complement of a ball
that is a submersion at its zeros and whose zero set is the fixed set `F` of `J` there. There is a
smooth map `ν` to a euclidean space with zero set `F` such that the kernel of `dν_x`, `x ∈ F`, is
the tangent space of `F`, and `ν = (0, c)` outside of a ball. -/
theorem exists_vector_defining_function (hJ : ContDiff ℝ ∞ J) (hi : Function.Involutive J)
    (hR : 0 < R) (hc : ∀ z, R < ‖z‖ → ContDiffAt ℝ ∞ c z)
    (hz : ∀ z, R < ‖z‖ → (J z = z ↔ c z = 0))
    (hs : ∀ z, R < ‖z‖ → c z = 0 → Function.Surjective (fderiv ℝ c z)) :
    ∃ ν : E → WithLp 2 (E × ℂ), ContDiff ℝ ∞ ν ∧ (∀ z, ν z = 0 ↔ J z = z) ∧
      (∀ x, J x = x → LinearMap.ker (fderiv ℝ ν x : E →ₗ[ℝ] WithLp 2 (E × ℂ)) = fixedSpace J x) ∧
      ∀ z, R + 2 ≤ ‖z‖ → ν z = WithLp.toLp 2 (0, c z) := by
  let χ : E → ℝ := fun z =>
    Real.smoothTransition ((‖z‖ ^ 2 - (R + 1) ^ 2) / ((R + 2) ^ 2 - (R + 1) ^ 2))
  have hd : 0 < (R + 2) ^ 2 - (R + 1) ^ 2 := by nlinarith
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)
  have hχ0 : ∀ z, ‖z‖ ≤ R + 1 → χ z = 0 := fun z h => by
    refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ hd.le)
    have := pow_le_pow_left₀ (norm_nonneg z) h 2
    linarith
  have hχ1 : ∀ z, R + 2 ≤ ‖z‖ → χ z = 1 := fun z h => by
    refine Real.smoothTransition.one_of_one_le ((one_le_div hd).2 ?_)
    have := pow_le_pow_left₀ (by linarith) h 2
    linarith
  have hχR : ∀ z, χ z ≠ 0 → R < ‖z‖ := fun z h => by
    by_contra h'
    exact h (hχ0 z (by linarith))
  let a : E → E := fun z => (1 - χ z) • (z - J z)
  let b : E → ℂ := fun z => χ z • c z
  have ha : ContDiff ℝ ∞ a := (contDiff_const.sub hχ).smul (contDiff_id.sub hJ)
  have hb : ContDiff ℝ ∞ b := contDiff_iff_contDiffAt.2 fun z => by
    by_cases h : R < ‖z‖
    · exact hχ.contDiffAt.smul (hc z h)
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
        (show ‖z‖ < R + 1 by linarith)] with w hw
      simp only [b, hχ0 w (le_of_lt hw), zero_smul]
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ E ℂ
  let ν : E → WithLp 2 (E × ℂ) := fun z => e.symm (a z, b z)
  have hν : ContDiff ℝ ∞ ν := e.symm.contDiff.comp (ha.prodMk hb)
  have hν0 : ∀ z, ν z = 0 ↔ J z = z := fun z => by
    have h1 : ν z = 0 ↔ a z = 0 ∧ b z = 0 := by
      rw [← Prod.mk_eq_zero]
      exact e.symm.map_eq_zero_iff
    rw [h1]
    refine ⟨fun h => ?_, fun h => ⟨by simp [a, h], ?_⟩⟩
    · by_cases h0 : χ z = 1
      · have h2 := h.2
        simp only [b, h0, one_smul] at h2
        exact (hz z (hχR z (by simp [h0]))).2 h2
      · exact (sub_eq_zero.1 ((smul_eq_zero.1 h.1).resolve_left
          (sub_ne_zero.2 (Ne.symm h0)))).symm
    · by_cases h0 : χ z = 0
      · simp [b, h0]
      · simp [b, (hz z (hχR z h0)).1 h]
  have hle1 : ∀ z, ‖a z‖ ≤ ‖ν z‖ := fun z => WithLp.norm_fst_le (x := ν z)
  have hle2 : ∀ z, ‖b z‖ ≤ ‖ν z‖ := fun z => WithLp.norm_snd_le (x := ν z)
  refine ⟨ν, hν, hν0, fun x hx => ?_, fun z h => ?_⟩
  · ext v
    rw [mem_fixedSpace, LinearMap.mem_ker]
    refine ⟨fun hv => ?_, fun hv => fderiv_apply_eq_zero_of_fixed hJ hi hx
      (hν.differentiable (by simp) x) (.of_forall fun z => (hν0 z).2) hv⟩
    by_cases h0 : χ x = 1
    · have hxR : R < ‖x‖ := hχR x (by simp [h0])
      have hx0 := (hz x hxR).1 hx
      have hcx := (hc x hxR).continuousAt
      have h1 : ∀ᶠ z in 𝓝 x, ‖c z‖ ≤ |χ z|⁻¹ * ‖ν z‖ := by
        filter_upwards [hχ.continuous.continuousAt.eventually_ne (show χ x ≠ 0 by simp [h0])]
          with z hz0
        rw [inv_mul_eq_div, le_div_iff₀ (abs_pos.2 hz0)]
        refine le_trans (le_of_eq ?_) (hle2 z)
        rw [norm_smul, Real.norm_eq_abs, mul_comm]
      have h2 := fderiv_apply_eq_zero_of_norm_le (C := fun z => |χ z|⁻¹)
        ((hc x hxR).differentiableAt (by simp)) (hν.differentiable (by simp) x)
        (hχ.continuous.continuousAt.abs.inv₀ (by simp [h0])) h1 ((hν0 x).2 hx) hv
      refine fderiv_apply_eq_self_of_submersion (hJ.differentiable (by simp) x)
        ((hc x hxR).hasStrictFDerivAt ((hc x hxR).differentiableAt (by simp)).hasFDerivAt
          (by simp)) (hs x hxR hx0) ?_ h2
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hxR] with z hz' h3
      exact (hz z hz').2 (h3.trans hx0)
    · have h1 : ∀ᶠ z in 𝓝 x, ‖z - J z‖ ≤ |1 - χ z|⁻¹ * ‖ν z‖ := by
        filter_upwards [hχ.continuous.continuousAt.eventually_ne h0] with z hz0
        rw [inv_mul_eq_div, le_div_iff₀ (abs_pos.2 (sub_ne_zero.2 (Ne.symm hz0)))]
        refine le_trans (le_of_eq ?_) (hle1 z)
        rw [norm_smul, Real.norm_eq_abs, mul_comm]
      have hJx := (hJ.differentiable (by simp) x).hasFDerivAt
      have h2 := fderiv_apply_eq_zero_of_norm_le (ν := fun z => z - J z)
        (C := fun z => |1 - χ z|⁻¹) ((hasFDerivAt_id x).sub hJx).differentiableAt
        (hν.differentiable (by simp) x)
        ((continuousAt_const.sub hχ.continuous.continuousAt).abs.inv₀
          (abs_ne_zero.2 (sub_ne_zero.2 (Ne.symm h0)))) h1 ((hν0 x).2 hx) hv
      have h3 : fderiv ℝ (fun z => z - J z) x v = v - fderiv ℝ J x v :=
        congrArg (· v) ((hasFDerivAt_id x).sub hJx).fderiv
      rw [h3] at h2
      exact (sub_eq_zero.1 h2).symm
  · change e.symm (a z, b z) = _
    simp only [a, b, hχ1 z h, sub_self, zero_smul, one_smul]
    rfl

end Involution

/-- **A complex function with zero set the fixed set of an involution.** Let `J` be a smooth
involution of `ℝⁿ⁺¹`, `n ≥ 2`, with fixed set `F`, and let `c` be a function that is smooth for
`|z| > R` with `c(z) = 0` if and only if `z ∈ F`, and that is a submersion at these points. Let the
set of the points of `F` with `|z| ≥ R + 3` be connected and nonempty. Then there is a smooth
function `G` on `ℝⁿ⁺¹` with zero set `F` that is a submersion at the points of `F`, and `G = c` for
`|z| ≥ R + 5`. -/
theorem exists_defining_function {n : ℕ} (hn : 2 ≤ n) {J : Euc (n + 1) → Euc (n + 1)}
    (hJ : ContDiff ℝ ∞ J) (hi : Function.Involutive J) {c : Euc (n + 1) → ℂ} {R : ℝ} (hR : 0 < R)
    (hc : ∀ z, R < ‖z‖ → ContDiffAt ℝ ∞ c z) (hz : ∀ z, R < ‖z‖ → (J z = z ↔ c z = 0))
    (hs : ∀ z, R < ‖z‖ → c z = 0 → Function.Surjective (fderiv ℝ c z))
    (hK : IsConnected ({z | J z = z} ∩ {z | R + 3 ≤ ‖z‖})) :
    ∃ G : Euc (n + 1) → ℂ, ContDiff ℝ ∞ G ∧ (∀ z, G z = 0 ↔ J z = z) ∧
      (∀ z, G z = 0 → Function.Surjective (fderiv ℝ G z)) ∧ ∀ z, R + 5 ≤ ‖z‖ → G z = c z := by
  obtain ⟨ν, hν, hν0, hνker, hνc⟩ := exists_vector_defining_function hJ hi hR hc hz hs
  let V := WithLp 2 (Euc (n + 1) × ℂ)
  let j : ℂ →L[ℝ] V :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc (n + 1)) ℂ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ _ ℂ)
  have hj : ∀ w, j w = WithLp.toLp 2 (0, w) := fun w => rfl
  let q : V →L[ℝ] ℂ := (ContinuousLinearMap.snd ℝ _ ℂ).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc (n + 1)) ℂ).toContinuousLinearMap
  have hqj : ∀ w, q (j w) = w := fun w => rfl
  have hjj : ∀ w w' : ℂ, inner ℝ (j w) (j w') = inner ℝ w w' := fun w w' => by
    rw [hj, hj, WithLp.prod_inner_apply]
    simp
  let N := fun x => fderiv ℝ ν x
  have hN : Continuous N := hν.continuous_fderiv (by simp)
  have hpre := isPreconnected_fixed_euclidean hi hJ.continuous
  have hF : IsClosed {z | J z = z} := isClosed_eq hJ.continuous continuous_id
  have hT : IsClosed {z : Euc (n + 1) | R + 3 ≤ ‖z‖} := isClosed_le continuous_const continuous_norm
  -- the dimension of the kernel
  have hdim : ∀ x, J x = x → finrank ℝ (fixedSpace J x) + 2 = n + 1 := fun x hx => by
    obtain ⟨x₀, h0, h1⟩ := hK.nonempty
    have h2 : R < ‖x₀‖ := by linarith [show R + 3 ≤ ‖x₀‖ from h1]
    rw [finrank_fixedSpace_eq hJ hi hpre h0 hx, finrank_fixedSpace_add_two hJ hi (hc x₀ h2)
      (hs x₀ h2 ((hz x₀ h2).1 h0)) ((hz x₀ h2).1 h0) ?_, finrank_euclideanSpace_fin]
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h2]
      with z hz' using hz z hz'
  have hP : ∀ x, J x = x → finrank ℝ (LinearMap.range (N x : Euc (n + 1) →ₗ[ℝ] V)) = 2 := by
    intro x hx
    have h1 := LinearMap.finrank_range_add_finrank_ker (N x : Euc (n + 1) →ₗ[ℝ] V)
    rw [hνker x hx, finrank_euclideanSpace_fin] at h1
    have := hdim x hx
    omega
  -- the collar
  have hνj : ∀ z, R + 2 ≤ ‖z‖ → ν z = j (c z) := hνc
  have hNj : ∀ z, R + 3 ≤ ‖z‖ → N z = j.comp (fderiv ℝ c z) := fun z h => by
    have h1 : ν =ᶠ[𝓝 z] j ∘ c := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
        (show R + 2 < ‖z‖ by linarith)] with w hw using hνj w (le_of_lt hw)
    refine h1.fderiv_eq.trans ?_
    exact (j.hasFDerivAt.comp z
      ((hc z (by linarith)).differentiableAt (by simp)).hasFDerivAt).fderiv
  let A₀ : V →L[ℝ] V := planeRot (j 1) (j Complex.I)
  have hg : gramDet (j 1) (j Complex.I) = 1 := by
    simp only [gramDet, ← real_inner_self_eq_norm_sq, hjj]
    simp
  have hA₀ : ∀ w, A₀ (j w) = j (Complex.I * w) := fun w => by
    simp only [A₀]
    rw [planeRot_apply, hg, hjj, hjj, Real.sqrt_one, inv_one, one_smul, ← map_smul, ← map_smul,
      ← map_sub]
    congr 1
    apply Complex.ext <;> simp
  obtain ⟨A, hA, hAP, hAT⟩ := exists_rotation_field hF hT
    (Cech.trivialDoubleCoversOn_of_subsingleton_cohomology_one
      (Smith.subsingleton_of_rankENat_eq_zero
        ((isModCohomologyDisk_fixed (N := n + 1) hi hJ.continuous 1).trans (by simp))))
    hK.isPreconnected hN hP (A₀ := A₀) fun x hx hxT => by
      have h1 : R < ‖x‖ := by linarith [show R + 3 ≤ ‖x‖ from hxT]
      have h2 : ∀ w, j w ∈ LinearMap.range (N x : Euc (n + 1) →ₗ[ℝ] V) := fun w => by
        obtain ⟨v, hv⟩ := hs x h1 ((hz x h1).1 hx) w
        refine ⟨v, ?_⟩
        change N x v = _
        rw [hNj x hxT, ← hv]
        rfl
      exact ⟨_, h2 _, _, h2 _, by rw [hg]; exact one_ne_zero, rfl⟩
  have hspan : ∀ w : ℂ, j w = w.re • j 1 + w.im • A₀ (j 1) := fun w => by
    rw [hA₀, ← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  have hdir : ∀ x, ν x = 0 → ∀ ε > 0, ∀ᶠ z in 𝓝 x,
      ∃ p ∈ LinearMap.range (N x : Euc (n + 1) →ₗ[ℝ] V), p ≠ 0 ∧
        ∃ p' ≠ 0, (ν z = 0 → p' ∈ LinearMap.range (N z : Euc (n + 1) →ₗ[ℝ] V)) ∧
          (ν z ≠ 0 → p' = ν z) ∧ ‖p' - p‖ ≤ ε * ‖p‖ := by
    intro x hx ε hε
    have hxF := (hν0 x).1 hx
    have h1 := eventually_exists_fderiv_near hJ hi hxF (hν.contDiffAt.of_le (by simp))
      (.of_forall fun z => (hν0 z).2) (fun v hv => by
        rw [← mem_fixedSpace, ← hνker x hxF]
        exact hv) hε
    obtain ⟨p, ⟨v, rfl⟩, hv⟩ : ∃ p ∈ LinearMap.range (N x : Euc (n + 1) →ₗ[ℝ] V), p ≠ 0 := by
      refine Submodule.exists_mem_ne_zero_of_ne_bot fun h => ?_
      have := hP x hxF
      rw [h, finrank_bot] at this
      omega
    have hNv : Continuous fun z => N z v := hN.clm_apply continuous_const
    filter_upwards [h1, hNv.continuousAt.eventually_ne hv, (hNv.tendsto x).eventually
      (ball_mem_nhds _ (mul_pos hε (norm_pos_iff.2 hv)))] with z hz1 hz2 hz3
    by_cases h : J z = z
    · exact ⟨_, ⟨v, rfl⟩, hv, N z v, hz2, fun _ => ⟨v, rfl⟩, fun h' => absurd ((hν0 z).2 h) h',
        (mem_ball_iff_norm.1 hz3).le⟩
    · obtain ⟨w, hw, hw'⟩ := hz1 h
      exact ⟨_, ⟨w, rfl⟩, hw, ν z, fun h' => h ((hν0 z).1 h'), fun h' => absurd ((hν0 z).1 h') h,
        fun _ => rfl, hw'⟩
  have hj1 : j 1 ≠ 0 := fun h => by
    have := congrArg q h
    rw [hqj, map_zero] at this
    exact one_ne_zero this
  have hj2 : A₀ (A₀ (j 1)) = -j 1 := by
    rw [hA₀, hA₀, ← map_neg]
    congr 1
    simp
  obtain ⟨B, C, hB, hC, hBC, hBR⟩ := exists_quotient hn hν.continuous
    (P := fun x => LinearMap.range (N x : Euc (n + 1) →ₗ[ℝ] V)) hA
    (fun x hx => hP x ((hν0 x).1 hx)) (fun x hx => hAP x ((hν0 x).1 hx)) hdir
    (show 0 < R + 3 by linarith) hj1 hj2 hAT
    (fun z h _ => ⟨_, _, (hνj z (by linarith)).trans (hspan _)⟩) (by
      rintro z h - _ ⟨v, rfl⟩
      refine ⟨_, _, Eq.trans ?_ (hspan (fderiv ℝ c z v))⟩
      exact congrArg (· v) (hNj z h))
  obtain ⟨G, hG, hG0, hνG, hGc⟩ := exists_contDiff_of_quotient hν hB hC hBC (c := c) (R := R + 4)
    (fun z h => hc z (by linarith)) fun z h => by
      rw [hνj z (by linarith), hspan, hBR z (by linarith)]
      exact Complex.re_add_im _
  refine ⟨G, hG, fun z => (hG0 z).trans (hν0 z), fun x hx => ?_, fun z h => hGc z (by linarith)⟩
  have hxF : J x = x := (hν0 x).1 ((hG0 x).1 hx)
  have h1 : LinearMap.ker (fderiv ℝ G x : Euc (n + 1) →ₗ[ℝ] ℂ) ≤ fixedSpace J x := by
    rw [← hνker x hxF]
    exact fun v hv => fderiv_apply_eq_zero_of_norm_le (hν.differentiable (by simp) x)
      (hG.differentiable (by simp) x) (continuous_const.mul hC.abs).continuousAt
      (.of_forall hνG) hx hv
  have h2 := Submodule.finrank_mono h1
  have h3 := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ G x : Euc (n + 1) →ₗ[ℝ] ℂ)
  rw [finrank_euclideanSpace_fin] at h3
  have h4 := hdim x hxF
  refine LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (le_antisymm
    (Submodule.finrank_le _) ?_))
  rw [Complex.finrank_real_complex]
  omega

end TopComb
