module

public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Derivatives in charts and local injectivity

Two elementary facts used to pass between a smooth map `h : M → F` on a manifold modelled on
`ℝ^p` and its expressions `h ∘ (extChartAt x₀).symm` in the charts.

* `fderiv_comp_extChartAt_symm`: the derivative of the chart expression is the vector-valued
  derivative `mvfderiv h` composed with the (bijective) derivative of the inverse chart; hence
  `injective_fderiv_comp_extChartAt_symm_iff` and `range_fderiv_comp_extChartAt_symm`.
* `exists_mem_nhds_injOn_of_injective_fderiv`: a map that is `C¹` near `x` with injective
  derivative at `x` is injective near `x` (into a finite-dimensional space).
-/

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff

namespace TopComb.StrongWhitney

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

/-- **Local injectivity.** A map from a finite-dimensional space, `C¹` near `x`, with injective
derivative at `x`, is injective on a neighbourhood of `x`. -/
theorem exists_mem_nhds_injOn_of_injective_fderiv {V F : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {f : V → F} {x : V} (hf : ContDiffAt ℝ 1 f x)
    (hinj : Injective (fderiv ℝ f x)) : ∃ s ∈ 𝓝 x, InjOn f s := by
  obtain ⟨K, hK⟩ := ((fderiv ℝ f x : V →L[ℝ] F) : V →ₗ[ℝ] F).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hinj)
  let Kc : F →L[ℝ] V := LinearMap.toContinuousLinearMap K
  have hKf : Kc.comp (fderiv ℝ f x) = ContinuousLinearMap.id ℝ V := by
    ext v
    simpa [Kc] using LinearMap.congr_fun hK v
  have hstrict : HasStrictFDerivAt (fun y => Kc (f y))
      ((ContinuousLinearEquiv.refl ℝ V : V ≃L[ℝ] V) : V →L[ℝ] V) x := by
    have h := Kc.hasStrictFDerivAt.comp x (hf.hasStrictFDerivAt_fderiv one_ne_zero)
    rw [hKf] at h
    exact h
  refine ⟨(hstrict.toOpenPartialHomeomorph (fun y => Kc (f y))).source,
    (hstrict.toOpenPartialHomeomorph (fun y => Kc (f y))).open_source.mem_nhds
      hstrict.mem_toOpenPartialHomeomorph_source, fun a ha b hb hab => ?_⟩
  have := (hstrict.toOpenPartialHomeomorph (fun y => Kc (f y))).injOn ha hb
  rw [hstrict.toOpenPartialHomeomorph_coe] at this
  exact this (by simp [hab])

variable {p : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E p) M]
  [IsManifold 𝓘(ℝ, E p) ∞ M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Derivatives in a chart.** For `u` in the target of the chart at `x₀`, the derivative of
the chart expression of `h`, read on the tangent space at `u`, is the vector-valued derivative of
`h` composed with the derivative of the inverse chart. -/
theorem fderiv_comp_extChartAt_symm {h : M → F} {x₀ : M} {u : E p}
    (hu : u ∈ (extChartAt 𝓘(ℝ, E p) x₀).target)
    (hh : MDifferentiableAt 𝓘(ℝ, E p) 𝓘(ℝ, F) h ((extChartAt 𝓘(ℝ, E p) x₀).symm u)) :
    (fderiv ℝ (h ∘ (extChartAt 𝓘(ℝ, E p) x₀).symm) u) ∘L
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) u) =
      (mvfderiv 𝓘(ℝ, E p) h ((extChartAt 𝓘(ℝ, E p) x₀).symm u)).comp
        (mfderiv 𝓘(ℝ, E p) 𝓘(ℝ, E p) (extChartAt 𝓘(ℝ, E p) x₀).symm u) := by
  have hsymm : MDifferentiableAt 𝓘(ℝ, E p) 𝓘(ℝ, E p) (extChartAt 𝓘(ℝ, E p) x₀).symm u :=
    (mdifferentiableOn_extChartAt_symm (I := 𝓘(ℝ, E p)) (x := x₀) u hu).mdifferentiableAt
      ((isOpen_extChartAt_target x₀).mem_nhds hu)
  rw [← mvfderiv_eq_fderiv]
  exact mvfderiv_comp u hh hsymm

/-- The derivative of the inverse chart is bijective. -/
theorem bijective_mfderiv_extChartAt_symm {x₀ : M} {u : E p}
    (hu : u ∈ (extChartAt 𝓘(ℝ, E p) x₀).target) :
    Bijective (mfderiv 𝓘(ℝ, E p) 𝓘(ℝ, E p) (extChartAt 𝓘(ℝ, E p) x₀).symm u) := by
  obtain ⟨L, hL⟩ := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, E p)) (x := x₀) hu
  have hwithin : mfderivWithin 𝓘(ℝ, E p) 𝓘(ℝ, E p) (extChartAt 𝓘(ℝ, E p) x₀).symm
      (range 𝓘(ℝ, E p)) u = mfderiv 𝓘(ℝ, E p) 𝓘(ℝ, E p) (extChartAt 𝓘(ℝ, E p) x₀).symm u := by
    rw [show range 𝓘(ℝ, E p) = univ by simp, mfderivWithin_univ]
  rw [← hwithin, ← hL]
  exact L.bijective

theorem coe_fderiv_comp_extChartAt_symm {h : M → F} {x₀ : M} {u : E p}
    (hu : u ∈ (extChartAt 𝓘(ℝ, E p) x₀).target)
    (hh : MDifferentiableAt 𝓘(ℝ, E p) 𝓘(ℝ, F) h ((extChartAt 𝓘(ℝ, E p) x₀).symm u)) :
    ⇑(fderiv ℝ (h ∘ (extChartAt 𝓘(ℝ, E p) x₀).symm) u) ∘
        ⇑(NormedSpace.fromTangentSpace (𝕜 := ℝ) u) =
      ⇑(mvfderiv 𝓘(ℝ, E p) h ((extChartAt 𝓘(ℝ, E p) x₀).symm u)) ∘
        ⇑(mfderiv 𝓘(ℝ, E p) 𝓘(ℝ, E p) (extChartAt 𝓘(ℝ, E p) x₀).symm u) := by
  have := congrArg DFunLike.coe (fderiv_comp_extChartAt_symm hu hh)
  simpa only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe] using this

omit [IsManifold 𝓘(ℝ, E p) ∞ M] in
/-- `mvfderiv` and `mfderiv` of a map into a normed space are injective together. -/
theorem injective_mvfderiv_iff {h : M → F} {x : M} :
    Injective (mvfderiv 𝓘(ℝ, E p) h x) ↔ Injective (mfderiv 𝓘(ℝ, E p) 𝓘(ℝ, F) h x) := by
  unfold mvfderiv
  rw [ContinuousLinearMap.coe_comp]
  exact Injective.of_comp_iff (NormedSpace.fromTangentSpace (𝕜 := ℝ) (h x)).injective _

/-- Injectivity of the derivative is read off in any chart. -/
theorem injective_fderiv_comp_extChartAt_symm_iff {h : M → F} {x₀ : M} {u : E p}
    (hu : u ∈ (extChartAt 𝓘(ℝ, E p) x₀).target)
    (hh : MDifferentiableAt 𝓘(ℝ, E p) 𝓘(ℝ, F) h ((extChartAt 𝓘(ℝ, E p) x₀).symm u)) :
    Injective (fderiv ℝ (h ∘ (extChartAt 𝓘(ℝ, E p) x₀).symm) u) ↔
      Injective (mfderiv 𝓘(ℝ, E p) 𝓘(ℝ, F) h ((extChartAt 𝓘(ℝ, E p) x₀).symm u)) := by
  rw [← injective_mvfderiv_iff,
    ← Injective.of_comp_iff' _ (NormedSpace.fromTangentSpace (𝕜 := ℝ) u).bijective,
    coe_fderiv_comp_extChartAt_symm hu hh,
    Injective.of_comp_iff' _ (bijective_mfderiv_extChartAt_symm hu)]

/-- The image of the derivative is read off in any chart. -/
theorem range_fderiv_comp_extChartAt_symm {h : M → F} {x₀ : M} {u : E p}
    (hu : u ∈ (extChartAt 𝓘(ℝ, E p) x₀).target)
    (hh : MDifferentiableAt 𝓘(ℝ, E p) 𝓘(ℝ, F) h ((extChartAt 𝓘(ℝ, E p) x₀).symm u)) :
    range (fderiv ℝ (h ∘ (extChartAt 𝓘(ℝ, E p) x₀).symm) u) =
      range (mvfderiv 𝓘(ℝ, E p) h ((extChartAt 𝓘(ℝ, E p) x₀).symm u)) := by
  rw [← (NormedSpace.fromTangentSpace (𝕜 := ℝ) u).surjective.range_comp,
    coe_fderiv_comp_extChartAt_symm hu hh, (bijective_mfderiv_extChartAt_symm hu).2.range_comp]

end TopComb.StrongWhitney
