module

public import TauCeti.Geometry.Manifold.MFDeriv.Constancy
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Fixed points of smooth actions of the reals

For a smooth action `θ : ℝ × M → M` of the additive group of the reals on a manifold `M`, a point
`p` is fixed by the action exactly when the tangent vector at `t = 0` of its orbit curve
`τ_p(t) = θ_t(p)` vanishes (G. E. Bredon, *Introduction to Compact Transformation Groups*,
Academic Press, 1972, Lemma VI.1.1, p. 300).

* `TopComb.mfderiv_vadd_const_eq_zero_iff`: `D τ_p(0) = 0` if and only if `t +ᵥ p = p` for all
  `t`;
* `TopComb.setOf_forall_vadd_eq_eq_setOf_mfderiv_eq_zero`: the fixed point set `M^ℝ` is the set of
  points whose orbit curve has zero velocity at `0`.

The proof is the book's: since `τ_p(s + t) = θ_s(τ_p(t))`, the velocity of `τ_p` at `s` is the
image under `dθ_s` of its velocity at `0`; a curve with zero velocity everywhere is constant.
-/

@[expose] public section

open Set
open scoped Manifold ContDiff

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [AddAction ℝ M] [ContMDiffVAdd 𝓘(ℝ, ℝ) I 1 ℝ M]

/-- **The orbit curve of a fixed point.** For a `C^1` action of the reals on a manifold, the orbit
curve `t ↦ t +ᵥ p` has zero velocity at `t = 0` if and only if `p` is a fixed point. -/
theorem mfderiv_vadd_const_eq_zero_iff (p : M) :
    mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ ↦ t +ᵥ p) 0 = 0 ↔ ∀ t : ℝ, t +ᵥ p = p := by
  set τ : ℝ → M := fun t ↦ t +ᵥ p with hτ
  have hτd : MDifferentiable 𝓘(ℝ, ℝ) I τ := fun t ↦
    (((contMDiff_vadd (I := 𝓘(ℝ, ℝ)) (I' := I) (n := 1)).comp
      (contMDiff_id.prodMk contMDiff_const)) t).mdifferentiableAt one_ne_zero
  constructor
  · intro h0
    -- The velocity at every time `s` vanishes: `τ = θ_s ∘ τ ∘ (· - s)`.
    have hs : ∀ s : ℝ, mfderiv 𝓘(ℝ, ℝ) I τ s = 0 := by
      intro s
      have hθ : MDifferentiableAt I I (fun y : M ↦ s +ᵥ y) (τ (s - s)) :=
        ((contMDiff_vadd (I := 𝓘(ℝ, ℝ)) (I' := I) (n := 1)).comp
          (contMDiff_const.prodMk contMDiff_id) _).mdifferentiableAt one_ne_zero
      have hsub : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ ↦ t - s) s
          (ContinuousLinearMap.id ℝ ℝ) :=
        ((hasFDerivAt_id s).sub_const s).hasMFDerivAt
      have hτ0 : HasMFDerivAt 𝓘(ℝ, ℝ) I τ (s - s) 0 := by
        rw [sub_self, ← h0]
        exact (hτd 0).hasMFDerivAt
      have hcomp := hθ.hasMFDerivAt.comp s (hτ0.comp (f := fun t : ℝ ↦ t - s) s hsub)
      have heq : (fun y : M ↦ s +ᵥ y) ∘ τ ∘ (fun t : ℝ ↦ t - s) = τ := by
        funext t
        simp only [Function.comp_apply, hτ, vadd_vadd, add_sub_cancel]
      rw [heq] at hcomp
      rw [hcomp.mfderiv]
      ext
      exact map_zero (mfderiv I I (fun y : M ↦ s +ᵥ y) (τ (s - s)))
    intro t
    have h := hτd.apply_eq_of_mfderiv_eq_zero hs t 0
    simpa [hτ] using h
  · intro hfix
    have hconst : τ = fun _ ↦ p := funext hfix
    rw [hconst]
    exact mfderiv_const

/-- **Lemma VI.1.1** (Bredon, *Introduction to Compact Transformation Groups*, p. 300). For a
`C^1` action of the additive group of the reals on a manifold `M`, the fixed point set `M^ℝ`
coincides with the set of points `p` for which the tangent vector at `0` of the curve
`τ_p(t) = t +ᵥ p` is zero. -/
theorem setOf_forall_vadd_eq_eq_setOf_mfderiv_eq_zero :
    {p : M | ∀ t : ℝ, t +ᵥ p = p} = {p : M | mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ ↦ t +ᵥ p) 0 = 0} :=
  ext fun p ↦ (mfderiv_vadd_const_eq_zero_iff p).symm

end TopComb
