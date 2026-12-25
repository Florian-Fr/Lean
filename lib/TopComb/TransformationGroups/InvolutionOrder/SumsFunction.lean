module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import TopComb.TransformationGroups.InvolutionOrder.SumsGluing
public import TopComb.TransformationGroups.SmoothKnots.TubeCharts

@[expose] public section

/-!
# The defining function of a connected sum

Let `S` be a connected sum of `S₁` and `S₂` along charts that are adapted to smooth functions `γ₁`
and `γ₂`. After multiplication by positive smooth functions both have the form
`v ↦ ℓ(v)/(1 + |v|²)` near the unit sphere of the charts. This function is invariant under the
inversion, so the two functions define a smooth function on `S`
(`TopComb.IsSumGluing.exists_function`).
-/

noncomputable section

open Set Filter Topology Metric Module

open scoped Manifold ContDiff

namespace TopComb

open SphereInvolution (inversion)

section Local

variable {n : ℕ} {M N : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M] [TopologicalSpace N]
  [ChartedSpace (Euc n) N] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Regularity can be tested after composition with a local diffeomorphism. -/
theorem surjective_mfderiv_of_comp {j : M → N} {x : M}
    (hj : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ j x) {f : N → E} {g : M → E}
    (hg : ContMDiffAt (𝓡 n) 𝓘(ℝ, E) ∞ g x) (hfg : f ∘ j =ᶠ[𝓝 x] g)
    (hs : Function.Surjective (mfderiv (𝓡 n) 𝓘(ℝ, E) g x)) :
    Function.Surjective (mfderiv (𝓡 n) 𝓘(ℝ, E) f (j x)) := fun e => by
  have hf := contMDiffAt_of_comp_isLocalDiffeomorphAt hj (hg.congr_of_eventuallyEq hfg)
  obtain ⟨v, hv⟩ := hs e
  refine ⟨mfderiv (𝓡 n) (𝓡 n) j x v, ?_⟩
  have h1 : (mfderiv (𝓡 n) 𝓘(ℝ, E) (f ∘ j) x v : E) = mfderiv (𝓡 n) 𝓘(ℝ, E) g x v := by
    rw [hfg.mfderiv_eq]
    rfl
  exact (mfderiv_comp_apply x (hf.mdifferentiableAt (by simp))
    (hj.mdifferentiableAt (by simp)) v).symm.trans (h1.trans hv)

/-- The product of a function that is regular at a zero with a function without zeros. -/
theorem surjective_mfderiv_mul {a γ : M → ℂ} {x : M}
    (ha : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℂ) ∞ a x) (hγ : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℂ) ∞ γ x) (h0 : γ x = 0)
    (hax : a x ≠ 0) (hs : Function.Surjective (mfderiv (𝓡 n) 𝓘(ℝ, ℂ) γ x)) :
    Function.Surjective (mfderiv (𝓡 n) 𝓘(ℝ, ℂ) (fun y => a y * γ y) x) := fun e => by
  have h := (ha.mdifferentiableAt (by simp)).hasMFDerivAt.mul
    (hγ.mdifferentiableAt (by simp)).hasMFDerivAt
  obtain ⟨v, hv⟩ := hs ((a x)⁻¹ * (show ℂ from e) : ℂ)
  refine ⟨v, ?_⟩
  have h1 : mfderiv (𝓡 n) 𝓘(ℝ, ℂ) (fun y => a y * γ y) x = _ := h.mfderiv
  rw [h1]
  change a x * (show ℂ from mfderiv (𝓡 n) 𝓘(ℝ, ℂ) γ x v) +
    γ x * (show ℂ from mfderiv (𝓡 n) 𝓘(ℝ, ℂ) a x v) = (show ℂ from e)
  rw [hv, h0, zero_mul, add_zero]
  exact mul_inv_cancel_left₀ hax _

end Local

section Scale

variable {n : ℕ} {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (Euc n) S] {γ : S → ℂ}
  {ℓ : Euc n →L[ℝ] ℂ} {φ : Euc n → S}

/-- **Normal form near the unit sphere of a chart**: there is a positive smooth function `a` with
`a γ = ℓ(v)/(1 + |v|²)` on the ball of radius `2` of an adapted chart. -/
theorem IsAdaptedChart.exists_scale (h : IsAdaptedChart γ ℓ φ) :
    ∃ a : S → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ a ∧ (∀ x, 0 < a x) ∧
      ∀ v, ‖v‖ ≤ 2 → (a (φ v) : ℂ) * γ (φ v) = ((1 + ‖v‖ ^ 2)⁻¹ : ℝ) * ℓ v := by
  obtain ⟨r, hr, hr0, hφ⟩ := h.exists_factor
  let f : ContDiffBump (0 : Euc n) := ⟨2, 3, by norm_num, by norm_num⟩
  let b : Euc n → ℝ := fun v => f v * ((1 + ‖v‖ ^ 2)⁻¹ * (r v)⁻¹) + (1 - f v)
  have h1 : ∀ v : Euc n, 0 < 1 + ‖v‖ ^ 2 := fun v => by positivity
  have hb : ContDiff ℝ ∞ b := by
    have h2 : ContDiff ℝ ∞ fun v : Euc n => (1 + ‖v‖ ^ 2)⁻¹ :=
      (contDiff_const.add (contDiff_norm_sq ℝ)).inv fun v => (h1 v).ne'
    exact (f.contDiff.mul (h2.mul (hr.inv fun v => (hr0 v).ne'))).add
      (contDiff_const.sub f.contDiff)
  have hb0 : ∀ v, 0 < b v := fun v => by
    have h2 : 0 < (1 + ‖v‖ ^ 2)⁻¹ * (r v)⁻¹ := mul_pos (inv_pos.2 (h1 v)) (inv_pos.2 (hr0 v))
    have h3 := f.nonneg (x := v)
    have h4 := f.le_one (x := v)
    rcases h3.eq_or_lt with h5 | h5
    · simp [b, ← h5]
    · exact add_pos_of_pos_of_nonneg (mul_pos h5 h2) (by linarith)
  let a : S → ℝ := Function.extend φ b fun _ => 1
  have ha : ∀ v, a (φ v) = b v := fun v => h.injective.extend_apply _ _ _
  have hK : IsClosed (φ '' closedBall 0 3) :=
    ((isCompact_closedBall _ _).image h.isLocalDiffeomorph.contMDiff.continuous).isClosed
  have ha1 : ∀ x ∉ φ '' closedBall 0 3, a x = 1 := fun x hx => by
    by_cases hx' : ∃ v, φ v = x
    · obtain ⟨v, rfl⟩ := hx'
      have h2 : f v = 0 := f.zero_of_le_dist (by
        rw [dist_zero_right]
        by_contra h3
        exact hx ⟨v, mem_closedBall_zero_iff.2 (not_le.1 h3).le, rfl⟩)
      rw [ha]
      simp [b, h2]
    · exact Function.extend_apply' _ _ _ hx'
  refine ⟨a, fun x => ?_, fun x => ?_, fun v hv => ?_⟩
  · by_cases hx : x ∈ φ '' closedBall 0 3
    · obtain ⟨v, -, rfl⟩ := hx
      refine contMDiffAt_of_comp_isLocalDiffeomorphAt (h.isLocalDiffeomorph v) ?_
      rw [show a ∘ φ = b from funext ha]
      exact hb.contMDiff.contMDiffAt
    · refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy using ha1 y hy
  · by_cases hx : x ∈ φ '' closedBall 0 3
    · obtain ⟨v, -, rfl⟩ := hx
      exact ha v ▸ hb0 v
    · rw [ha1 x hx]
      exact one_pos
  · have h2 : f v = 1 := f.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hv)
    have h3 : ((r v : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hr0 v).ne'
    rw [ha, hφ]
    simp only [b, h2, one_mul, sub_self, add_zero]
    push_cast
    field_simp

end Scale

section Sum

variable {n : ℕ} {S₁ S₂ S : Type} [TopologicalSpace S₁] [ChartedSpace (Euc n) S₁]
  [TopologicalSpace S₂] [ChartedSpace (Euc n) S₂] [TopologicalSpace S] [ChartedSpace (Euc n) S]
  {φ₁ : Euc n → S₁} {φ₂ : Euc n → S₂} {j₁ : S₁ → S} {j₂ : S₂ → S}

/-- The function `v ↦ ℓ(v)/(1 + |v|²)` is invariant under the inversion. -/
theorem normalForm_inversion {ℓ : Euc n →L[ℝ] ℂ} (hℓ' : ∀ v, ℓ (reflectFirst n v) = ℓ v)
    {v : Euc n} (hv : v ≠ 0) :
    ((1 + ‖inversion n v‖ ^ 2)⁻¹ : ℝ) * ℓ (inversion n v) = ((1 + ‖v‖ ^ 2)⁻¹ : ℝ) * ℓ v := by
  have h0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have h1 : 1 + ‖v‖ ^ 2 ≠ 0 := by positivity
  rw [norm_inversion, inversion_eq, map_smul, hℓ', Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_mul]
  congr 2
  field_simp
  ring

variable [CompactSpace S₁] [CompactSpace S₂] [T2Space S₁] [T2Space S₂] [T2Space S]

omit [CompactSpace S₁] [CompactSpace S₂] [T2Space S₂] [T2Space S] in
/-- One of the two halves of the smoothness of the function on a connected sum. -/
theorem IsSumGluing.contMDiffAt_of_eqOn (h : IsSumGluing φ₁ φ₂ j₁ j₂) {ℓ : Euc n →L[ℝ] ℂ}
    (hℓ' : ∀ v, ℓ (reflectFirst n v) = ℓ v) {g₁ : S₁ → ℂ} {g₂ : S₂ → ℂ} {γ : S → ℂ}
    (hγ₁ : ∀ x ∈ ballCompl φ₁, γ (j₁ x) = g₁ x) (hγ₂ : ∀ y ∈ ballCompl φ₂, γ (j₂ y) = g₂ y)
    (hg₁ : ∀ v, ‖v‖ ≤ 2 → g₁ (φ₁ v) = ((1 + ‖v‖ ^ 2)⁻¹ : ℝ) * ℓ v)
    (hg₂ : ∀ v, ‖v‖ ≤ 2 → g₂ (φ₂ v) = ((1 + ‖v‖ ^ 2)⁻¹ : ℝ) * ℓ v)
    (hs : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ g₁)
    (hr : ∀ x, g₁ x = 0 → Function.Surjective (mfderiv (𝓡 n) 𝓘(ℝ, ℂ) g₁ x)) {x : S₁}
    (hx : x ∈ ballCompl φ₁) : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℂ) ∞ γ (j₁ x) ∧
      (γ (j₁ x) = 0 → Function.Surjective (mfderiv (𝓡 n) 𝓘(ℝ, ℂ) γ (j₁ x))) := by
  have hj := h.isLocalDiffeomorphAt₁ x (ne_of_mem_ballCompl hx)
  have hK : IsClosed (φ₁ '' closedBall 0 (1 / 2)) :=
    ((isCompact_closedBall _ _).image h.isOpenEmbedding₁.continuous).isClosed
  have he : γ ∘ j₁ =ᶠ[𝓝 x] g₁ := by
    filter_upwards [hK.isOpen_compl.mem_nhds fun ⟨v, hv, hvx⟩ =>
      hx ⟨v, closedBall_subset_ball (by norm_num) hv, hvx⟩] with y hy
    by_cases hy' : y ∈ ballCompl φ₁
    · exact hγ₁ y hy'
    · obtain ⟨v, hv, rfl⟩ := not_not.1 hy'
      have hv1 : 1 / 2 < ‖v‖ := by
        by_contra h1
        exact hy ⟨v, mem_closedBall_zero_iff.2 (not_lt.1 h1), rfl⟩
      have hv0 : v ≠ 0 := norm_pos_iff.1 (by linarith)
      have hv2 : ‖v‖ < 1 := mem_ball_zero_iff.1 hv
      have h2 : 1 ≤ ‖inversion n v‖ := by
        rw [norm_inversion]
        exact (one_le_inv₀ (norm_pos_iff.2 hv0)).2 hv2.le
      have h3 : ‖inversion n v‖ ≤ 2 := by
        rw [norm_inversion]
        exact inv_le_of_inv_le₀ two_pos (by linarith)
      change γ (j₁ (φ₁ v)) = _
      rw [h.glue v hv0, hγ₂ _ (mem_ballCompl_of_le h.injective₂ h2), hg₂ _ h3,
        hg₁ v (by linarith), normalForm_inversion hℓ' hv0]
  refine ⟨contMDiffAt_of_comp_isLocalDiffeomorphAt hj (hs.contMDiffAt.congr_of_eventuallyEq he),
    fun h0 => surjective_mfderiv_of_comp hj hs.contMDiffAt he (hr x ?_)⟩
  exact (hγ₁ x hx).symm.trans h0

/-- **The defining function of a connected sum**: a smooth function on `S` that is regular at its
zeros and that is a positive smooth multiple of `γ₁` on the part of `S₁` and of `γ₂` on the part of
`S₂`. -/
theorem IsSumGluing.exists_function (h : IsSumGluing φ₁ φ₂ j₁ j₂) {ℓ : Euc n →L[ℝ] ℂ}
    (hℓ' : ∀ v, ℓ (reflectFirst n v) = ℓ v) {γ₁ : S₁ → ℂ} {γ₂ : S₂ → ℂ} {T₁ : S₁ → S₁}
    {T₂ : S₂ → S₂} (hγ₁ : IsDefiningFunction (n := n) T₁ γ₁)
    (hγ₂ : IsDefiningFunction (n := n) T₂ γ₂)
    (h₁ : IsAdaptedChart γ₁ ℓ φ₁) (h₂ : IsAdaptedChart γ₂ ℓ φ₂) :
    ∃ (γ : C(S, ℂ)) (a₁ : S₁ → ℝ) (a₂ : S₂ → ℝ), ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ γ ∧
      (∀ s, γ s = 0 → Function.Surjective (mfderiv (𝓡 n) 𝓘(ℝ, ℂ) γ s)) ∧
      ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ a₂ ∧ (∀ x, 0 < a₁ x) ∧ (∀ y, 0 < a₂ y) ∧
      (∀ x ∈ ballCompl φ₁, γ (j₁ x) = a₁ x * γ₁ x) ∧
      ∀ y ∈ ballCompl φ₂, γ (j₂ y) = a₂ y * γ₂ y := by
  obtain ⟨a₁, ha₁, ha₁0, hn₁⟩ := h₁.exists_scale
  obtain ⟨a₂, ha₂, ha₂0, hn₂⟩ := h₂.exists_scale
  have hs₁ : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ fun x => (a₁ x : ℂ) :=
    Complex.ofRealCLM.contDiff.contMDiff.comp ha₁
  have hs₂ : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ fun x => (a₂ x : ℂ) :=
    Complex.ofRealCLM.contDiff.contMDiff.comp ha₂
  have hg₁ : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ fun x => (a₁ x : ℂ) * γ₁ x :=
    (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp (hs₁.prodMk_space hγ₁.contMDiff)
  have hg₂ : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ fun x => (a₂ x : ℂ) * γ₂ x :=
    (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp (hs₂.prodMk_space hγ₂.contMDiff)
  have hr₁ : ∀ x, (a₁ x : ℂ) * γ₁ x = 0 →
      Function.Surjective (mfderiv (𝓡 n) 𝓘(ℝ, ℂ) (fun x => (a₁ x : ℂ) * γ₁ x) x) := fun x hx => by
    have h1 := Complex.ofReal_ne_zero.2 (ha₁0 x).ne'
    have h2 := (mul_eq_zero.1 hx).resolve_left h1
    exact surjective_mfderiv_mul (n := n) hs₁.contMDiffAt hγ₁.contMDiff.contMDiffAt h2 h1
      (hγ₁.surjective_mfderiv x h2)
  have hr₂ : ∀ x, (a₂ x : ℂ) * γ₂ x = 0 →
      Function.Surjective (mfderiv (𝓡 n) 𝓘(ℝ, ℂ) (fun x => (a₂ x : ℂ) * γ₂ x) x) := fun x hx => by
    have h1 := Complex.ofReal_ne_zero.2 (ha₂0 x).ne'
    have h2 := (mul_eq_zero.1 hx).resolve_left h1
    exact surjective_mfderiv_mul (n := n) hs₂.contMDiffAt hγ₂.contMDiff.contMDiffAt h2 h1
      (hγ₂.surjective_mfderiv x h2)
  obtain ⟨γ, hγ, hγ'⟩ := h.exists_glue hg₁.continuous.continuousOn hg₂.continuous.continuousOn
    fun v hv => by
      have hv0 : v ≠ 0 := norm_pos_iff.1 (hv ▸ one_pos)
      rw [hn₁ v (by linarith), hn₂ _ (by rw [norm_inversion, hv]; norm_num),
        normalForm_inversion hℓ' hv0]
  have hA := fun x hx => h.contMDiffAt_of_eqOn hℓ' hγ hγ' hn₁ hn₂ hg₁ hr₁ (x := x) hx
  have hB := fun y hy => h.symm.contMDiffAt_of_eqOn hℓ' hγ' hγ hn₂ hn₁ hg₂ hr₂ (x := y) hy
  have hS : ∀ s, ContMDiffAt (𝓡 n) 𝓘(ℝ, ℂ) ∞ γ s ∧
      (γ s = 0 → Function.Surjective (mfderiv (𝓡 n) 𝓘(ℝ, ℂ) γ s)) := fun s => by
    rcases h.image_union_image.ge (mem_univ s) with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    exacts [hA x hx, hB y hy]
  exact ⟨γ, a₁, a₂, fun s => (hS s).1, fun s => (hS s).2, ha₂, ha₁0, ha₂0, hγ, hγ'⟩

end Sum

end TopComb
