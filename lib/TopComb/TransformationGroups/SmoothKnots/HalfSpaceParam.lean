module

public import TopComb.TransformationGroups.SmoothSpecial.OrbitManifold

/-!
# Parametrizations of manifolds with boundary by half-spaces

Supplements to `TopComb.SmoothParam`. Let `χ` be a parametrization of an open subset of a smooth
manifold `X` with boundary by the half-space `ℝ₊ × ℝᵐ`.

* `TopComb.SmoothParam.exists_extension`: a smooth map `f` on `X`, read in the coordinates of `χ`,
  extends near every point to a smooth map on an open subset of `ℝ × ℝᵐ`;
* `TopComb.SmoothParam.exists_fderiv_eq`, `TopComb.SmoothParam.exists_mfderiv_eq`: the differentials
  of `f` and of such an extension have the same image.
-/

@[expose] public section

noncomputable section

open Set Function Manifold Topology Module

open scoped ContDiff Manifold

namespace TopComb

open Whitney

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X]

namespace SmoothParam

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Extensions in coordinates.** -/
theorem exists_extension {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace F]
    (χ : SmoothParam (𝓡∂ (m + 1)) X (halfSpace E)) {f : X → F} {q : ℝ × E}
    (hq : q ∈ halfSpace E) {W : Set X} (hW : W ∈ 𝓝 (χ.toFun q))
    (hf : ContMDiffOn (𝓡∂ (m + 1)) 𝓘(ℝ, F) ∞ f W) :
    ∃ (U : Set (ℝ × E)) (f' : ℝ × E → F), IsOpen U ∧ q ∈ U ∧ ContDiffOn ℝ ∞ f' U ∧
      ∀ p ∈ U, p ∈ halfSpace E → f (χ.toFun p) = f' p := by
  obtain ⟨W', hW'W, hW', hqW'⟩ := mem_nhds_iff.1 hW
  obtain ⟨O, hO, hOW⟩ : ∃ O : Set (ℝ × E), IsOpen O ∧
      χ.toFun ⁻¹' W' ∩ halfSpace E = O ∩ halfSpace E :=
    continuousOn_iff'.1 χ.contMDiffOn_toFun.continuousOn W' hW'
  have hqO : q ∈ O := (hOW ▸ ⟨hqW', hq⟩ : q ∈ O ∩ halfSpace E).1
  have h1 : ContDiffOn ℝ ∞ ((f ∘ χ.toFun) ∘ normSqMap (V := ℝ)) (normSqMap ⁻¹' O) := by
    refine ContMDiffOn.contDiffOn ?_
    refine (hf.mono hW'W).comp (χ.contMDiffOn_toFun.comp contDiff_normSqMap.contMDiff.contMDiffOn
      fun p _ ↦ normSqMap_nonneg p) fun p hp ↦ ?_
    exact ((hOW.symm ▸ ⟨hp, normSqMap_nonneg p⟩ : normSqMap p ∈ χ.toFun ⁻¹' W' ∩ halfSpace E)).1
  obtain ⟨V, hV, g, hg, hfg⟩ := (smoothOnHalf_iff_contDiffOn_comp hO).2 h1 q hqO hq
  exact ⟨interior V, g, isOpen_interior, mem_interior_iff_mem_nhds.2 hV, hg.mono interior_subset,
    fun p hp hp0 ↦ hfg p (interior_subset hp) hp0⟩

/-- The differential of `f` at `χ(q)` factors through the differential at `q` of an extension of
`f ∘ χ`. -/
theorem exists_fderiv_eq {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] {S : Set E₀}
    (χ : SmoothParam (𝓡∂ (m + 1)) X S) {f : X → F} {q : E₀}
    (hq : q ∈ S) {U : Set E₀} (hU : IsOpen U) (hqU : q ∈ U) {f' : E₀ → F}
    (hf' : ContDiffOn ℝ ∞ f' U) (h : ∀ p ∈ U, p ∈ S → f (χ.toFun p) = f' p)
    (u : EuclideanSpace ℝ (Fin (m + 1))) :
    ∃ v, fderiv ℝ f' q v = mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, F) f (χ.toFun q) u := by
  have hx : χ.toFun '' S ∈ 𝓝 (χ.toFun q) := χ.isOpen_image.mem_nhds (mem_image_of_mem _ hq)
  have hinv : MDifferentiableAt (𝓡∂ (m + 1)) 𝓘(ℝ, E₀) χ.invFun (χ.toFun q) :=
    (χ.contMDiffOn_invFun.contMDiffAt hx).mdifferentiableAt (by simp)
  have hf'q : HasMFDerivAt 𝓘(ℝ, E₀) 𝓘(ℝ, F) f' (χ.invFun (χ.toFun q)) (fderiv ℝ f' q) := by
    rw [χ.left_inv q hq]
    exact ((hf'.contDiffAt (hU.mem_nhds hqU)).differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt
  have h1 := (hf'q.comp (χ.toFun q) hinv.hasMFDerivAt).congr_of_eventuallyEq (f₁ := f) (by
    have h2 : χ.invFun ⁻¹' U ∈ 𝓝 (χ.toFun q) :=
      hinv.continuousAt.preimage_mem_nhds (hU.mem_nhds (by rwa [χ.left_inv q hq]))
    filter_upwards [hx, h2] with x hxS hxU
    rw [comp_apply, ← h _ hxU (χ.invFun_mem hxS), χ.right_inv hxS])
  exact ⟨mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, E₀) χ.invFun (χ.toFun q) u, by rw [h1.mfderiv]; rfl⟩

/-- The differential at `q` of an extension of `f ∘ χ` factors through the differential of `f` at
`χ(q)`. -/
theorem exists_mfderiv_eq {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] {S : Set E₀}
    (χ : SmoothParam (𝓡∂ (m + 1)) X S) {f : X → F} {q : E₀}
    (hq : q ∈ S) (hS : UniqueDiffWithinAt ℝ S q) {U : Set E₀} (hU : IsOpen U) (hqU : q ∈ U)
    {f' : E₀ → F} (hf' : ContDiffOn ℝ ∞ f' U) (h : ∀ p ∈ U, p ∈ S → f (χ.toFun p) = f' p)
    (hf : MDifferentiableAt (𝓡∂ (m + 1)) 𝓘(ℝ, F) f (χ.toFun q)) (v : E₀) :
    ∃ u : EuclideanSpace ℝ (Fin (m + 1)),
      mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, F) f (χ.toFun q) u = fderiv ℝ f' q v := by
  have hχ := ((χ.contMDiffOn_toFun q hq).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have h1 := hf.hasMFDerivAt.comp_hasMFDerivWithinAt q hχ
  have h2 : HasFDerivWithinAt f' (fderiv ℝ f' q) S q :=
    ((hf'.contDiffAt (hU.mem_nhds hqU)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have h3 : HasFDerivWithinAt (f ∘ χ.toFun) (fderiv ℝ f' q) S q := by
    refine h2.congr_of_eventuallyEq ?_ (h q hqU hq)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hqU), self_mem_nhdsWithin] with p hp hpS
    exact h p hp hpS
  have h4 := hS.eq h3 h1.hasFDerivWithinAt
  exact ⟨mfderivWithin 𝓘(ℝ, E₀) (𝓡∂ (m + 1)) χ.toFun S q v, by rw [h4]; rfl⟩

end SmoothParam

end TopComb
