module

public import TopComb.TransformationGroups.InvolutionOrder.OddSums

/-!
# Invariant charts that are adapted to an odd function

Let `A` be a smooth involution of an `n`-manifold `M` with oriented fixed set of dimension `k`,
`1 ≤ k < n`, and `γ : M → ℂ` a smooth function with `γ ∘ A = -γ`. If the derivative of `γ` at a
fixed point is onto, there is an invariant chart at this point that preserves the orientations and
in which `γ` is a positive multiple of a linear function `ℓ` with `ℓ ∘ L = -ℓ`, for the linear
involution `L` (`TopComb.SmoothInvolution.exists_adapted_chart`). In an invariant chart one has
`γ = ℓ ∘ Φ`, where `Φ(v) = v + s(γ(v) - ℓ(v))` for a linear right inverse `s` of `ℓ = dγ₀`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module

open scoped Manifold ContDiff

namespace TopComb

variable {n k : ℕ}

/-- Linear functions with `ℓ ∘ L = -ℓ` do not depend on the first coordinate. -/
theorem apply_reflectFirst_of_odd (hk0 : k ≠ 0) {ℓ : Euc n →L[ℝ] ℂ}
    (hℓ : ∀ v, ℓ (linInvolution n k v) = -ℓ v) (v : Euc n) : ℓ (reflectFirst n v) = ℓ v := by
  have h1 : linInvolution n k (reflectFirst n v - v) = reflectFirst n v - v := by
    ext i
    rw [linInvolution_apply]
    by_cases hi : (i : ℕ) < k
    · rw [ite_eq_left hi]
    · have : (i : ℕ) ≠ 0 := by omega
      simp [reflectFirst_apply, this]
  have h2 := hℓ (reflectFirst n v - v)
  rw [h1] at h2
  have h3 := self_eq_neg.1 h2
  rwa [map_sub, sub_eq_zero] at h3

/-- The zeros of a linear function with `ℓ ∘ L = -ℓ` contain a fixed vector of norm one. -/
theorem exists_norm_eq_one_of_odd (hk0 : k ≠ 0) (hk : k ≤ n) {ℓ : Euc n →L[ℝ] ℂ}
    (hℓ : ∀ v, ℓ (linInvolution n k v) = -ℓ v) :
    ∃ c : Euc n, ‖c‖ = 1 ∧ linInvolution n k c = c ∧ ℓ c = 0 := by
  obtain ⟨c, hc, hc1⟩ := SphereInvolution.exists_norm_eq_linInvolution hk0 hk (R := 1) zero_le_one
  have h := hℓ c
  rw [hc] at h
  exact ⟨c, hc1, hc, self_eq_neg.1 h⟩

namespace SmoothInvolution

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]

/-- **Invariant charts adapted to an odd function.** -/
theorem exists_adapted_chart (hk : k < n) (A : SmoothInvolution n k M) {x : M} (hx : A x = x)
    {γ : M → ℂ} (hγ : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ γ) (hγA : ∀ y, γ (A y) = -γ y)
    (hs : Function.Surjective (mfderiv (𝓡 n) 𝓘(ℝ, ℂ) γ x)) :
    ∃ ℓ : Euc n →L[ℝ] ℂ, Function.Surjective ℓ ∧ (∀ v, ℓ (linInvolution n k v) = -ℓ v) ∧
      ∃ φ : Euc n → M, A.IsPositiveChart φ ∧ IsAdaptedChart γ ℓ φ := by
  obtain ⟨e, he, rfl⟩ := A.exists_isPositiveChart hk hx
  let L := linInvolution n k
  let g : Euc n → ℂ := γ ∘ e
  have hg : ContDiff ℝ ∞ g := (hγ.comp he.contMDiff).contDiff
  have hgL : ∀ v, g (L v) = -g v := fun v => by
    change γ (e (L v)) = -γ (e v)
    rw [he.apply_eq, hγA]
  have hg0 : g 0 = 0 := by
    have h1 := hgL 0
    rw [map_zero] at h1
    exact self_eq_neg.1 h1
  let ℓ := fderiv ℝ g 0
  have hgd : HasFDerivAt g ℓ 0 := (hg.differentiable (by simp) 0).hasFDerivAt
  have hℓL : ∀ v, ℓ (L v) = -ℓ v := fun v => by
    have h1 : HasFDerivAt g ℓ (L 0) := by rwa [map_zero]
    have h2 := h1.comp (0 : Euc n) L.toContinuousLinearEquiv.hasFDerivAt
    exact DFunLike.congr_fun ((h2.congr_of_eventuallyEq (f₁ := fun v => -g v)
      (.of_forall fun v => (hgL v).symm)).unique hgd.neg) v
  have hℓ : Function.Surjective ℓ := by
    have h1 := mfderiv_comp (0 : Euc n) ((hγ _).mdifferentiableAt (by simp))
      ((he.isLocalDiffeomorph 0).mdifferentiableAt (by simp))
    have h2 : ∀ v, ℓ v = mfderiv (𝓡 n) 𝓘(ℝ, ℂ) γ (e 0) (mfderiv (𝓡 n) (𝓡 n) e 0 v) := fun v => by
      rw [mfderiv_eq_fderiv] at h1
      exact DFunLike.congr_fun h1 v
    intro z
    obtain ⟨w, hw⟩ := hs z
    obtain ⟨v, hv⟩ := ((he.isLocalDiffeomorph 0).mfderivToContinuousLinearEquiv
      (by simp)).surjective w
    exact ⟨v, (h2 v).trans ((congrArg _ hv).trans hw)⟩
  -- an odd right inverse
  obtain ⟨s₀, hs₀⟩ := (ℓ : Euc n →ₗ[ℝ] ℂ).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hℓ)
  let s₁ : ℂ →L[ℝ] Euc n := LinearMap.toContinuousLinearMap s₀
  have hs₁ : ∀ z, ℓ (s₁ z) = z := fun z => LinearMap.congr_fun hs₀ z
  let s : ℂ →L[ℝ] Euc n := (1 / 2 : ℝ) • (s₁ -
    (L.toContinuousLinearEquiv : Euc n →L[ℝ] Euc n).comp s₁)
  have hs' : ∀ z, s z = (1 / 2 : ℝ) • (s₁ z - L (s₁ z)) := fun _ => rfl
  have hℓs : ∀ z, ℓ (s z) = z := fun z => by
    rw [hs', map_smul, map_sub, hℓL, hs₁, sub_neg_eq_add, ← two_smul ℝ z, smul_smul]
    norm_num
  have hLs : ∀ z, L (s z) = -s z := fun z => by
    rw [hs', map_smul, map_sub, show L (L (s₁ z)) = s₁ z from linInvolution_linInvolution _,
      ← smul_neg, neg_sub]
  let Ψ : Euc n → Euc n := fun v => v + s (g v - ℓ v)
  have hΨ : ContDiff ℝ ∞ Ψ := contDiff_id.add (s.contDiff.comp (hg.sub ℓ.contDiff))
  have hΨ0 : Ψ 0 = 0 := by
    change (0 : Euc n) + s (g 0 - ℓ 0) = 0
    rw [hg0, map_zero, sub_zero, map_zero, add_zero]
  have hΨd : HasFDerivAt Ψ (ContinuousLinearMap.id ℝ (Euc n)) 0 := by
    have h1 := (hasFDerivAt_id (0 : Euc n)).add
      (s.hasFDerivAt.comp (0 : Euc n) (hgd.sub ℓ.hasFDerivAt))
    rw [sub_self, ContinuousLinearMap.comp_zero, add_zero] at h1
    exact h1
  have hΨL : ∀ v, Ψ (L v) = L (Ψ v) := fun v => by
    change L v + s (g (L v) - ℓ (L v)) = L (v + s (g v - ℓ v))
    rw [hgL, hℓL, map_add, hLs, show -g v - -ℓ v = -(g v - ℓ v) by ring, map_neg]
  have hℓΨ : ∀ v, ℓ (Ψ v) = g v := fun v => by
    change ℓ (v + s (g v - ℓ v)) = g v
    rw [map_add, hℓs, add_sub_cancel]
  have hΨm : mfderiv (𝓡 n) (𝓡 n) Ψ 0 = ContinuousLinearMap.id ℝ (Euc n) := by
    rw [mfderiv_eq_fderiv]
    exact hΨd.fderiv
  have hloc := TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv (hΨ.contMDiff.contMDiffOn
    (s := univ)) isOpen_univ (mem_univ (0 : Euc n)) BoundarylessManifold.isInteriorPoint (by simp)
      (by rw [hΨm]; exact fun _ _ h => h) rfl
  let Θ := hloc.localInverse
  have h0 : (0 : Euc n) ∈ Θ.source := hΨ0 ▸ hloc.localInverse_mem_source
  have hΘ0 : Θ 0 = 0 := by
    have := hloc.localInverse_left_inv hloc.localInverse_mem_target
    rwa [hΨ0] at this
  have hΘc : ContinuousAt Θ 0 :=
    Θ.contMDiffOn_toFun.continuousOn.continuousAt (Θ.open_source.mem_nhds h0)
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, ∀ u ∈ ball (0 : Euc n) r, u ∈ Θ.source ∧ L (Θ u) ∈ Θ.target := by
    have h8 : L (Θ 0) ∈ Θ.target := by
      rw [hΘ0, map_zero]
      exact hloc.localInverse_mem_target
    exact Metric.eventually_nhds_iff_ball.1 ((Θ.open_source.eventually_mem h0).and
      ((L.continuous.continuousAt.comp hΘc).eventually (Θ.open_target.eventually_mem h8)))
  have hbm := fun v => hball _ (ballParam_mem (0 : Euc n) hr v)
  let θ : Euc n → Euc n := fun v => Θ (ballParam 0 r v)
  have hΨθ : ∀ v, Ψ (θ v) = ballParam 0 r v := fun v => hloc.localInverse_right_inv (hbm v).1
  have hθd : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ θ := fun v =>
    (isLocalDiffeomorph_ballParam 0 hr v).comp _ _ (Θ.isLocalDiffeomorphAt _ _ _ (hbm v).1)
  have hθi : Function.Injective θ := fun v w hvw => injective_ballParam 0 r (by
    rw [← hΨθ, ← hΨθ, hvw])
  have hθL : ∀ v, θ (L v) = L (θ v) := fun v => by
    change Θ (ballParam 0 r (L v)) = _
    rw [linInvolution_ballParam (map_zero _) hr, ← hΨθ]
    refine (congrArg Θ (hΨL (θ v)).symm).trans ?_
    exact hloc.localInverse_left_inv (hbm v).2
  have hb0 : ballParam (0 : Euc n) r 0 = 0 := by
    rw [ballParam_apply 0 hr, smul_zero, smul_zero, add_zero]
  have hθ0 : θ 0 = 0 := (congrArg Θ hb0).trans hΘ0
  have hder : ∀ w : Euc n, (mfderiv (𝓡 n) (𝓡 n) θ 0 w : Euc n) = r • w := fun w => by
    have h1 : HasFDerivAt Ψ (ContinuousLinearMap.id ℝ (Euc n)) (θ 0) := by rwa [hθ0]
    have h2 := h1.comp (0 : Euc n)
      (((hθd.contMDiff.contDiff).differentiable (by simp) 0).hasFDerivAt)
    have h3 : Ψ ∘ θ = ballParam 0 r := funext hΨθ
    rw [h3] at h2
    have h4 := mfderiv_ballParam_zero (0 : Euc n) hr w
    rw [mfderiv_eq_fderiv, h2.fderiv] at h4
    rw [mfderiv_eq_fderiv]
    exact h4
  refine ⟨ℓ, hℓ, hℓL, e ∘ θ, he.comp hk.le hθd hθi hθL (map_zero _) ?_ ?_,
    fun v => (hθd v).comp _ _ (he.isLocalDiffeomorph _), he.injective.comp hθi,
    fun v => r * (√(1 + ‖v‖ ^ 2))⁻¹, ?_, fun v => ?_, fun v => ?_⟩
  · simp only [hder]
    exact sameSide_smul hr _
  · simp only [hder]
    exact sameSide_smul hr _
  · have h1 : ∀ v : Euc n, 1 + ‖v‖ ^ 2 ≠ 0 := fun v => by positivity
    exact contDiff_const.mul (((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt h1).inv
      fun v => (Real.sqrt_pos.2 (by positivity)).ne')
  · have h1 : 0 < √(1 + ‖v‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
    positivity
  · change g (θ v) = _
    rw [← hℓΨ, hΨθ, ballParam_apply 0 hr, zero_add, map_smul, map_smul, Complex.real_smul,
      Complex.real_smul]
    push_cast
    ring

end SmoothInvolution

end TopComb
