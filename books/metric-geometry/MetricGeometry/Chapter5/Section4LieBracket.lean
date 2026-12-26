module

public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Chapter 5, Section 4: the Lie bracket

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 5.4.2, p. 182: the
descriptions of the Lie bracket of two vector fields as a commutator of derivations and as a Lie
derivative.

The fields are maps `V W : E → E` on an open subset `Ω` of a normed space, and the Lie bracket is
Mathlib's `VectorField.lieBracket`, that is `[V, W](x) = DW(x)(V x) - DV(x)(W x)`. The derivative
`V f` of a function `f` along `V` is `fun x => fderiv ℝ f x (V x)`.
-/

@[expose] public section

open Set Filter VectorField
open scoped Topology ContDiff

namespace MetricGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set E} {V W X : E → E}

/-- **Definition 5.4.3** (p. 182): the Lie bracket `[V, W]` is the only vector field `X` on `Ω` with
`X f = V (W f) - W (V f)` for each smooth function `f`. -/
theorem definition_5_4_3 [FiniteDimensional ℝ E] (hΩ : IsOpen Ω) (hV : ContDiffOn ℝ ∞ V Ω)
    (hW : ContDiffOn ℝ ∞ W Ω) :
    EqOn X (lieBracket ℝ V W) Ω ↔ ∀ f : E → ℝ, ContDiffOn ℝ ∞ f Ω → ∀ x ∈ Ω,
      fderiv ℝ f x (X x) =
        fderiv ℝ (fun y => fderiv ℝ f y (W y)) x (V x) -
          fderiv ℝ (fun y => fderiv ℝ f y (V y)) x (W x) := by
  have key (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f Ω) (x : E) (hx : x ∈ Ω) :=
    fderiv_apply_lieBracket (𝕜 := ℝ) (n := ∞) (hf.contDiffAt (hΩ.mem_nhds hx)) (by simp)
      ((hV.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp))
      ((hW.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp))
  refine ⟨fun h f hf x hx => by rw [h hx, key f hf x hx], fun h x hx => ?_⟩
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun ℓ => ?_
  have h1 := h ℓ ℓ.contDiff.contDiffOn x hx
  rw [← key ℓ ℓ.contDiff.contDiffOn x hx, ℓ.fderiv] at h1
  exact h1

/-- The remark after **Definition 5.4.3** (p. 182): the bracket is skew-symmetric and linear in each
argument, and `[f V, W] = f [V, W] - (W f) V`. -/
theorem remark_5_4_3 {x : E} {V' W' : E → E} (hV : DifferentiableAt ℝ V x)
    (hV' : DifferentiableAt ℝ V' x) (hW : DifferentiableAt ℝ W x) (hW' : DifferentiableAt ℝ W' x)
    {f : E → ℝ} (hf : DifferentiableAt ℝ f x) (c : ℝ) :
    lieBracket ℝ V W x = -lieBracket ℝ W V x ∧
    lieBracket ℝ (V + V') W x = lieBracket ℝ V W x + lieBracket ℝ V' W x ∧
    lieBracket ℝ (c • V) W x = c • lieBracket ℝ V W x ∧
    lieBracket ℝ V (W + W') x = lieBracket ℝ V W x + lieBracket ℝ V W' x ∧
    lieBracket ℝ V (c • W) x = c • lieBracket ℝ V W x ∧
    lieBracket ℝ (fun y => f y • V y) W x =
      f x • lieBracket ℝ V W x - fderiv ℝ f x (W x) • V x :=
  ⟨lieBracket_swap, lieBracket_add_left hV hV', lieBracket_const_smul_left hV,
    lieBracket_add_right hW hW', lieBracket_const_smul_right hW, by
      rw [lieBracket_smul_left hf hV]
      module⟩

/-- **Definition 5.4.5** (p. 182): the Lie bracket as the Lie derivative. If `φ` is a flow of `V`
near `p`, then `[V, W](p)` is the derivative at `t = 0` of `dφ⁻ᵗ W(φᵗ(p))`. -/
theorem definition_5_4_5 {p : E} {φ : ℝ → E → E}
    (hφ : ContDiffAt ℝ 2 (fun q : ℝ × E => φ q.1 q.2) (0, p)) (h0 : ∀ᶠ x in 𝓝 p, φ 0 x = x)
    (hflow : ∀ᶠ x in 𝓝 p, HasDerivAt (fun t => φ t x) (V x) 0)
    (hW : DifferentiableAt ℝ W p) :
    HasDerivAt (fun t => fderiv ℝ (φ (-t)) (φ t p) (W (φ t p))) (lieBracket ℝ V W p) 0 := by
  set G : ℝ × E → E := fun q => φ q.1 q.2
  have hp0 : φ 0 p = p := h0.self_of_nhds
  have hG1 : ContDiffAt ℝ 1 (fderiv ℝ G) (0, p) := hφ.fderiv_right (by norm_num)
  have hD : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) (0, p)) (0, p) :=
    (hG1.differentiableAt one_ne_zero).hasFDerivAt
  set B := fderiv ℝ (fderiv ℝ G) (0, p)
  have hsymm : IsSymmSndFDerivAt ℝ G (0, p) := hφ.isSymmSndFDerivAt (by simp)
  have hGd : ∀ᶠ q in 𝓝 ((0 : ℝ), p), DifferentiableAt ℝ G q :=
    (hφ.eventually (by simp)).mono fun q hq => hq.differentiableAt two_ne_zero
  have hslice : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ G (0, x) :=
    (Continuous.prodMk_right (0 : ℝ)).continuousAt.eventually hGd
  -- The derivatives of `G` at the points `(0, x)`.
  have hG2 : ∀ᶠ x in 𝓝 p, ∀ w, fderiv ℝ G (0, x) (0, w) = w := by
    filter_upwards [hslice, h0.eventually_nhds] with x hx hx' w
    have h1 : HasFDerivAt (fun y => G (0, y)) ((fderiv ℝ G (0, x)).comp (.inr ℝ ℝ E)) x :=
      hx.hasFDerivAt.comp x (hasFDerivAt_prodMk_right 0 x)
    have h2 : HasFDerivAt (fun y => G (0, y)) (.id ℝ E) x :=
      (hasFDerivAt_id x).congr_of_eventuallyEq hx'
    simpa using DFunLike.congr_fun (h1.unique h2) w
  have hG3 : ∀ᶠ x in 𝓝 p, fderiv ℝ G (0, x) (1, 0) = V x := by
    filter_upwards [hslice, hflow] with x hx hx'
    have h1 : HasDerivAt (fun t => G (t, x)) (fderiv ℝ G (0, x) (1, 0)) 0 :=
      HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, x)) (0 : ℝ) hx.hasFDerivAt
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x))
    exact h1.unique hx'
  have hDs (v : ℝ × E) : HasFDerivAt (fun x => fderiv ℝ G (0, x) v)
      ((B.flip v).comp (.inr ℝ ℝ E)) p :=
    ((ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp _ hD).comp p (hasFDerivAt_prodMk_right 0 p)
  have hB1 (v w : E) : B (0, v) (0, w) = 0 := by
    have h1 := (hDs (0, w)).unique
      ((hasFDerivAt_const w p).congr_of_eventuallyEq (hG2.mono fun x hx => hx w))
    simpa using DFunLike.congr_fun h1 v
  have hB2 (w : E) : B (0, w) (1, 0) = fderiv ℝ V p w := by
    have h1 := ((hDs (1, 0)).congr_of_eventuallyEq
      (hG3.mono fun x hx => hx.symm)).fderiv
    rw [h1]
    simp
  -- The derivative along the curve `t ↦ (-t, φᵗ(p))`.
  have hf0 := hflow.self_of_nhds
  have hc : HasDerivAt (fun t : ℝ => (-t, φ t p)) (-1, V p) 0 := (hasDerivAt_neg (0 : ℝ)).prodMk hf0
  have hc0 : ((-0 : ℝ), φ 0 p) = (0, p) := by rw [neg_zero, hp0]
  have hD' : HasFDerivAt (fderiv ℝ G) B ((-0 : ℝ), φ 0 p) := by rwa [hc0]
  have hW' : HasFDerivAt W (fderiv ℝ W p) (φ 0 p) := by
    rw [hp0]
    exact hW.hasFDerivAt
  have g1 : HasDerivAt (fun t : ℝ => fderiv ℝ G (-t, φ t p)) (B (-1, V p)) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (-t, φ t p)) (0 : ℝ) hD' hc
  have g2 : HasDerivAt (fun t : ℝ => W (φ t p)) (fderiv ℝ W p (V p)) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => φ t p) (0 : ℝ) hW' hf0
  have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ G (-t, φ t p) (0, W (φ t p)))
      (B (-1, V p) (0, W (φ 0 p)) + fderiv ℝ G (-0, φ 0 p) (0, fderiv ℝ W p (V p))) 0 :=
    g1.clm_apply ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk g2)
  have h2 : (fun t => fderiv ℝ (φ (-t)) (φ t p) (W (φ t p))) =ᶠ[𝓝 0]
      fun t => fderiv ℝ G (-t, φ t p) (0, W (φ t p)) := by
    have h3 : Tendsto (fun t : ℝ => (-t, φ t p)) (𝓝 0) (𝓝 (0, p)) := by
      have := hc.continuousAt
      rwa [ContinuousAt, hc0] at this
    filter_upwards [h3.eventually hGd] with t ht
    have h4 : HasFDerivAt (φ (-t)) ((fderiv ℝ G (-t, φ t p)).comp (.inr ℝ ℝ E)) (φ t p) :=
      ht.hasFDerivAt.comp (φ t p) (hasFDerivAt_prodMk_right (-t) (φ t p))
    rw [h4.fderiv]
    simp
  refine (h1.congr_of_eventuallyEq h2).congr_deriv ?_
  have h5 : ((-1 : ℝ), V p) = -(1, 0) + (0, V p) := by simp
  rw [hc0, hp0, hG2.self_of_nhds, h5, map_add, map_neg, add_apply, neg_apply, hB1, hsymm.eq, hB2,
    lieBracket_eq]
  beta_reduce
  abel

end MetricGeometry
