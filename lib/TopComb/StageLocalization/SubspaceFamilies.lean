module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Ring.Units
public import TopComb.ChernClasses.Bundles

/-!
# Families of complex subspaces with real frames

Let `U_x`, `x ∈ X`, be complex subspaces of a finite-dimensional complex inner product space `V`.
If they are locally the images of injective real linear maps `ℝᵈ → V` that depend continuously on
`x`, then the orthogonal projections onto the `U_x` depend continuously on `x`, so the `U_x` are the
fibres of a complex vector bundle over `X`.

* `TopComb.StageLocalization.exists_bundle_of_frames`.
-/

@[expose] public section

noncomputable section

open Function Topology Filter Module

open scoped InnerProductSpace

namespace TopComb.StageLocalization

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

attribute [local instance] InnerProductSpace.complexToReal

section Projection

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The adjoint of a real linear map to a complex inner product space. -/
def realAdjoint : (W →L[ℝ] V) ≃ₗᵢ⋆[ℝ] (V →L[ℝ] W) :=
  have := FiniteDimensional.completeSpace ℂ V
  have := FiniteDimensional.completeSpace ℝ W
  ContinuousLinearMap.adjoint (𝕜 := ℝ)

theorem realAdjoint_inner (A : W →L[ℝ] V) (v : V) (w : W) :
    ⟪realAdjoint A v, w⟫_ℝ = ⟪v, A w⟫_ℝ :=
  have := FiniteDimensional.completeSpace ℂ V
  have := FiniteDimensional.completeSpace ℝ W
  ContinuousLinearMap.adjoint_inner_left (𝕜 := ℝ) A w v

/-- For an injective linear map `A` the operator `A^* A` is invertible. -/
theorem isUnit_adjoint_comp (A : W →L[ℝ] V) (hA : Injective A) :
    IsUnit (realAdjoint A ∘L A) := by
  have h : Injective (realAdjoint A ∘L A) := by
    refine (injective_iff_map_eq_zero _).2 fun w hw ↦ hA ?_
    have h₁ : ⟪A w, A w⟫_ℝ = 0 := by
      rw [← realAdjoint_inner]
      exact (congrArg (⟪·, w⟫_ℝ) hw).trans (inner_zero_left _)
    rw [map_zero]
    exact inner_self_eq_zero.1 h₁
  refine ContinuousLinearMap.isUnit_iff_bijective.2 ⟨h, ?_⟩
  exact LinearMap.surjective_of_injective (f := (realAdjoint A ∘L A).toLinearMap) h

/-- **The projection onto the image of a frame.** If the complex subspace `U` is the image of the
injective real linear map `A`, then the projection onto `U` is `A (A^* A)⁻¹ A^*`. -/
theorem starProjection_eq_frame (A : W →L[ℝ] V) (hA : Injective A) (U : Submodule ℂ V)
    (hU : ∀ w, w ∈ U ↔ ∃ v, A v = w) (w : V) :
    U.starProjection w = A (Ring.inverse (realAdjoint A ∘L A)
      (realAdjoint A w)) := by
  obtain ⟨B, hB⟩ := isUnit_adjoint_comp A hA
  set z := Ring.inverse (realAdjoint A ∘L A) (realAdjoint A w)
  have hz : realAdjoint A (A z) = realAdjoint A w := by
    have h := Ring.mul_inverse_cancel _ (isUnit_adjoint_comp A hA)
    exact DFunLike.congr_fun h (realAdjoint A w)
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero ((hU _).2 ⟨z, rfl⟩) fun u hu ↦ ?_)
  -- the difference is orthogonal to the complex subspace, first for the real inner product
  have hre (u : V) (hu : u ∈ U) : (⟪w - A z, u⟫_ℂ).re = 0 := by
    obtain ⟨v, rfl⟩ := (hU u).1 hu
    have h : ⟪w - A z, A v⟫_ℝ = 0 := by
      rw [← realAdjoint_inner, map_sub, hz, sub_self, inner_zero_left]
    exact h
  refine Complex.ext (hre u hu) ?_
  have h := hre (Complex.I • u) (U.smul_mem _ hu)
  rw [inner_smul_right, Complex.mul_re, Complex.I_re, Complex.I_im] at h
  simpa using h

end Projection

/-- **Complex vector bundles from real frames.** Let `U_x`, `x ∈ X`, be complex subspaces of the
finite-dimensional complex inner product space `V`. Suppose that every `x₀ ∈ X` has a neighbourhood
on which `U_x` is the image of an injective real linear map `A_x : ℝᵈ → V`, continuous in `x` at
`x₀`. Then the `U_x` are the fibres of a continuous family of orthogonal projections. -/
theorem exists_bundle_of_frames {X : Type} [TopologicalSpace X] (U : X → Submodule ℂ V)
    (h : ∀ x₀, ∃ (d : ℕ) (A : X → EuclideanSpace ℝ (Fin d) →L[ℝ] V), ContinuousAt A x₀ ∧
      ∀ᶠ x in 𝓝 x₀, Injective (A x) ∧ ∀ w, w ∈ U x ↔ ∃ v, A x v = w) :
    ∃ E : ComplexProjectionBundle X V, ∀ x, E.fiber x = U x := by
  have hc : Continuous fun x ↦ (U x).starProjection := by
    refine continuous_iff_continuousAt.2 fun x₀ ↦ continuousAt_clm_apply.2 fun w ↦ ?_
    obtain ⟨d, A, hA, hev⟩ := h x₀
    have h₁ : ContinuousAt (fun x ↦ realAdjoint (A x)) x₀ :=
      (realAdjoint (V := V)).continuous.continuousAt.comp hA
    have h₂ : ContinuousAt (fun x ↦ Ring.inverse (realAdjoint (A x) ∘L A x)) x₀ := by
      obtain ⟨B, hB⟩ := isUnit_adjoint_comp (A x₀) hev.self_of_nhds.1
      have h₃ := NormedRing.inverse_continuousAt B
      rw [hB] at h₃
      exact ContinuousAt.comp (f := fun x ↦ realAdjoint (A x) ∘L A x) h₃
        (h₁.clm_comp hA)
    refine (hA.clm_apply (h₂.clm_apply (h₁.clm_apply (continuousAt_const (y := w))))).congr ?_
    filter_upwards [hev] with x hx
    exact (starProjection_eq_frame (A x) hx.1 (U x) hx.2 w).symm
  refine ⟨⟨⟨_, hc⟩, fun x v ↦ ?_, fun x v w ↦ ?_⟩, fun x ↦ ?_⟩
  · exact Submodule.starProjection_eq_self_iff.2 ((U x).starProjection_apply_mem v)
  · exact (U x).inner_starProjection_left_eq_right v w
  · exact Submodule.range_starProjection _

end TopComb.StageLocalization
