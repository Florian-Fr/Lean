module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Calculus.Sard.OutermostStratum

@[expose] public section

/-!
# Regular linear combinations of functions without common zeros

Let `g` be a smooth function with values in a Euclidean space, defined near a set `N` of a
finite-dimensional space and without zeros in `N`. For almost all vectors `v` the real function
`t ↦ ⟨v, g(t)⟩` has a nonzero derivative at each of its zeros in `N`
(`TopComb.OrientationCovers.measure_singular_inner_eq_zero`). The proof is Sard's theorem for the
map `(t, w) ↦ w - (⟨w, g(t)⟩ / |g(t)|²) g(t)`.
-/

noncomputable section

open Set Topology MeasureTheory Module

open scoped ContDiff InnerProductSpace

namespace TopComb.OrientationCovers

variable {T G : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G] [MeasurableSpace G]
  [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure]

/-- **Regular linear combinations.** For a smooth function `g` near `N` without zeros in `N`, the
vectors `v` for which `⟨v, g⟩` has a critical zero in `N` form a set of measure zero. -/
theorem measure_singular_inner_eq_zero {N : Set T} {g : T → G}
    (hg : ∀ t ∈ N, ContDiffAt ℝ ∞ g t) (h₀ : ∀ t ∈ N, g t ≠ 0) :
    μ {v | ∃ t ∈ N, ⟪v, g t⟫_ℝ = 0 ∧ fderiv ℝ (fun t => ⟪v, g t⟫_ℝ) t = 0} = 0 := by
  let Ψ : T × G → G := fun p => p.2 - (⟪p.2, g p.1⟫_ℝ / ⟪g p.1, g p.1⟫_ℝ) • g p.1
  let U : Set (T × G) := {p | p.1 ∈ N}
  have hg' (p : T × G) (hp : p ∈ U) : ContDiffAt ℝ ∞ (fun p : T × G => g p.1) p :=
    (hg _ hp).comp p contDiffAt_fst
  have hn (p : T × G) (hp : p ∈ U) : ⟪g p.1, g p.1⟫_ℝ ≠ 0 :=
    fun h => h₀ _ hp (inner_self_eq_zero.1 h)
  have hΨ (p : T × G) (hp : p ∈ U) : ContDiffAt ℝ ∞ Ψ p :=
    contDiffAt_snd.sub (((contDiffAt_snd.inner ℝ (hg' p hp)).div ((hg' p hp).inner ℝ (hg' p hp))
      (hn p hp)).smul (hg' p hp))
  refine measure_mono_null ?_ (TauCeti.addHaar_image_criticalPoints_eq_zero μ (U := U)
    (fun p hp => hΨ p hp) (WithTop.coe_le_coe.2 le_top))
  rintro v ⟨t, ht, hv, hd⟩
  have hp : (t, v) ∈ U := ht
  have hΨv : Ψ (t, v) = v := by
    change v - (⟪v, g t⟫_ℝ / _) • g t = v
    rw [hv, zero_div, zero_smul, sub_zero]
  refine ⟨(t, v), ⟨hp, fun hs => ?_⟩, hΨv⟩
  obtain ⟨ζ, hζ⟩ := hs (g t)
  have hgt : ContinuousAt (fun p : T × G => g p.1) (t, v) := (hg' _ hp).continuousAt
  have h₁ : (fun p : T × G => ⟪Ψ p, g p.1⟫_ℝ) =ᶠ[𝓝 (t, v)] fun _ => 0 := by
    filter_upwards [hgt.eventually_ne (h₀ t ht)] with p hp
    change ⟪p.2 - (⟪p.2, g p.1⟫_ℝ / ⟪g p.1, g p.1⟫_ℝ) • g p.1, g p.1⟫_ℝ = 0
    rw [inner_sub_left, real_inner_smul_left,
      div_mul_cancel₀ _ fun h => hp (inner_self_eq_zero.1 h), sub_self]
  have dΨ := ((hΨ _ hp).differentiableAt (by simp)).hasFDerivAt
  have dg := ((hg t ht).differentiableAt (by simp)).hasFDerivAt
  have dg' : HasFDerivAt (fun p : T × G => g p.1) ((fderiv ℝ g t).comp (.fst ℝ T G)) (t, v) :=
    HasFDerivAt.comp (t, v) dg hasFDerivAt_fst
  have h₂ := (dΨ.inner ℝ dg').unique ((hasFDerivAt_const (0 : ℝ) (t, v)).congr_of_eventuallyEq h₁)
  have h₃ : ⟪Ψ (t, v), fderiv ℝ g t ζ.1⟫_ℝ + ⟪fderiv ℝ Ψ (t, v) ζ, g t⟫_ℝ = 0 := by
    simpa using congrArg (fun φ : T × G →L[ℝ] ℝ => φ ζ) h₂
  have h₄ : ⟪v, fderiv ℝ g t ζ.1⟫_ℝ = 0 := by
    have h := congrArg (fun φ : T →L[ℝ] ℝ => φ ζ.1)
      (((hasFDerivAt_const v t).inner ℝ dg).fderiv.symm.trans hd)
    simpa using h
  rw [hΨv, h₄, hζ, zero_add] at h₃
  exact h₀ t ht (inner_self_eq_zero.1 h₃)

end TopComb.OrientationCovers
