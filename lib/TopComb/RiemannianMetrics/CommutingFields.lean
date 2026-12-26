module

public import TopComb.RiemannianMetrics.CovariantDerivativeAxioms
public import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Dynamics.Flow.LieBracket

/-!
# Commuting vector fields

Two vector fields `V`, `W` commute near a point if they are the images of the coordinate fields of
the plane under a smooth map `φ` (`TopComb.RiemannianMetrics.CommuteAlong`). For fields on an open
set of a finite-dimensional vector space this holds exactly if the Lie bracket
`[V, W] = DW(V) - DV(W)` vanishes, and exactly if `V` and `W` commute as differential operators.

## Main results

* `fderiv_fderiv_apply_sub`: `V W f - W V f = [V, W] f`.
* `CommuteAlong.lieBracket_eq_zero`: the bracket of commuting fields vanishes.
* `exists_commuteAlong`: fields whose bracket vanishes near a point commute there. The map `φ` is
  the composition of the flows of the two fields, cut off outside a neighbourhood of the point.
* `lieBracket_eq_zero_iff_forall_fderiv`: the bracket vanishes at a point if and only if the
  operators `V W` and `W V` agree there on all smooth functions.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS (2001), Section 6.2.1.
-/

public section

open Filter Set TauCeti VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace TopComb.RiemannianMetrics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **`V W f - W V f = [V, W] f`** for a function `f` of class `C²`. -/
theorem fderiv_fderiv_apply_sub {V W : E → E} {f : E → ℝ} {p : E} (hf : ContDiffAt ℝ 2 f p)
    (hV : DifferentiableAt ℝ V p) (hW : DifferentiableAt ℝ W p) :
    fderiv ℝ (fun x ↦ fderiv ℝ f x (W x)) p (V p) - fderiv ℝ (fun x ↦ fderiv ℝ f x (V x)) p (W p) =
      fderiv ℝ f p (lieBracket ℝ V W p) := by
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hs : IsSymmSndFDerivAt ℝ f p := hf.isSymmSndFDerivAt (by simp)
  rw [fderiv_clm_apply hf' hW, fderiv_clm_apply hf' hV, lieBracket_eq]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, map_sub]
  rw [hs.eq (V p) (W p)]
  ring

/-- The bracket of two fields vanishes at a point if and only if the fields commute there as
differential operators. -/
theorem lieBracket_eq_zero_iff_forall_fderiv {V W : E → E} {p : E}
    (hV : DifferentiableAt ℝ V p) (hW : DifferentiableAt ℝ W p) :
    lieBracket ℝ V W p = 0 ↔ ∀ f : E → ℝ, ContDiff ℝ ∞ f →
      fderiv ℝ (fun x ↦ fderiv ℝ f x (W x)) p (V p) =
        fderiv ℝ (fun x ↦ fderiv ℝ f x (V x)) p (W p) := by
  constructor
  · intro h f hf
    have := fderiv_fderiv_apply_sub (hf.contDiffAt.of_le (by simp)) hV hW
    rwa [h, map_zero, sub_eq_zero] at this
  · intro h
    refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun g ↦ ?_
    have := fderiv_fderiv_apply_sub (g.contDiff.contDiffAt (n := 2)) hV hW
    rwa [h g g.contDiff, sub_self, g.fderiv, eq_comm] at this

/-- **The bracket of commuting fields vanishes.** -/
theorem CommuteAlong.lieBracket_eq_zero {V W : E → E} {φ : ℝ × ℝ → E} {q : ℝ × ℝ}
    (h : CommuteAlong 𝓘(ℝ, E) V W φ q) (hV : DifferentiableAt ℝ V (φ q))
    (hW : DifferentiableAt ℝ W (φ q)) : lieBracket ℝ V W (φ q) = 0 := by
  have hφ : ContDiffAt ℝ 2 φ q := (contMDiffAt_iff_contDiffAt.1 h.contMDiffAt).of_le (by simp)
  have hφ1 : DifferentiableAt ℝ φ q := hφ.differentiableAt two_ne_zero
  have hφ' : DifferentiableAt ℝ (fderiv ℝ φ) q :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have e1 : V ∘ φ =ᶠ[𝓝 q] fun z ↦ fderiv ℝ φ z (1, 0) :=
    h.fst_eq.mono fun z hz ↦ hz.trans (by rw [coordVector, mfderiv_eq_fderiv]; rfl)
  have e2 : W ∘ φ =ᶠ[𝓝 q] fun z ↦ fderiv ℝ φ z (0, 1) :=
    h.snd_eq.mono fun z hz ↦ hz.trans (by rw [coordVector, mfderiv_eq_fderiv]; rfl)
  have d1 := e1.fderiv_eq (𝕜 := ℝ)
  have d2 := e2.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp q hV hφ1, fderiv_clm_apply hφ' (differentiableAt_const _)] at d1
  rw [fderiv_comp q hW hφ1, fderiv_clm_apply hφ' (differentiableAt_const _)] at d2
  have a1 := congrArg (fun L : ℝ × ℝ →L[ℝ] E ↦ L (0, 1)) d1
  have a2 := congrArg (fun L : ℝ × ℝ →L[ℝ] E ↦ L (1, 0)) d2
  have v1 : fderiv ℝ φ q (1, 0) = V (φ q) := e1.self_of_nhds.symm
  have v2 : fderiv ℝ φ q (0, 1) = W (φ q) := e2.self_of_nhds.symm
  simp only [fderiv_fun_const, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, Pi.zero_apply, zero_apply, map_zero,
    zero_add, v1, v2] at a1 a2
  have hs : IsSymmSndFDerivAt ℝ φ q := hφ.isSymmSndFDerivAt (by simp)
  rw [lieBracket_eq]
  simp only [a1, a2]
  rw [hs.eq, sub_self]

/-- A vector field which is smooth near a point agrees near the point with a smooth field of
compact support. -/
private theorem exists_cutoff [FiniteDimensional ℝ E] {V : E → E} {p : E}
    (hV : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ V x) :
    ∃ V' : E → E, ContDiff ℝ ∞ V' ∧ (∃ K, LipschitzWith K V') ∧ V' =ᶠ[𝓝 p] V := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 hV
  let b : ContDiffBump p := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hs : ContDiff ℝ ∞ fun x ↦ b x • V x := by
    refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
    by_cases hx : x ∈ Metric.ball p r
    · exact b.contDiff.contDiffAt.smul (h x hx)
    · have : (fun x ↦ b x • V x) =ᶠ[𝓝 x] fun _ ↦ 0 := by
        have hx' : (Metric.closedBall p (r / 2))ᶜ ∈ 𝓝 x :=
          Metric.isClosed_closedBall.isOpen_compl.mem_nhds fun h1 ↦
            hx (Metric.closedBall_subset_ball (by linarith) h1)
        filter_upwards [hx'] with y hy
        rw [b.zero_of_le_dist (le_of_not_ge hy), zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq this
  refine ⟨_, hs, hs.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) b.hasCompactSupport.smul_right
    (by simp), ?_⟩
  filter_upwards [b.eventuallyEq_one] with x hx
  rw [hx, Pi.one_apply, one_smul]

/-- **Fields whose bracket vanishes near a point commute there**: they are the images of the
coordinate fields of the plane under a smooth map `φ` with `φ 0 = p`. -/
theorem exists_commuteAlong [FiniteDimensional ℝ E] {V W : E → E} {p : E}
    (hV : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ V x) (hW : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ W x)
    (h : ∀ᶠ x in 𝓝 p, lieBracket ℝ V W x = 0) :
    ∃ φ : ℝ × ℝ → E, φ (0, 0) = p ∧ CommuteAlong 𝓘(ℝ, E) V W φ (0, 0) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨v, hvs, ⟨K, hv⟩, hvV⟩ := exists_cutoff hV
  obtain ⟨w, hws, ⟨L, hw⟩, hwW⟩ := exists_cutoff hW
  have hvs1 : ContDiff ℝ 1 v := hvs.of_le (by simp)
  have hvw : lieBracket ℝ v w =ᶠ[𝓝 p] 0 :=
    (hvV.lieBracket_vectorField hwW).trans h
  have hcomm := eventually_flowOfLipschitz_comm_of_lieBracket_eventuallyEq_zero hv hvs1 hw
    (Eventually.of_forall fun x ↦ (hws.differentiable (by simp)).differentiableAt) hvw
  set Φ := flowOfLipschitz v hv
  set Ψ := flowOfLipschitz w hw
  set φ : ℝ × ℝ → E := fun z ↦ Φ z.1 (Ψ z.2 p) with hφ
  have hΦ : ContDiff ℝ ∞ (Function.uncurry Φ) := contDiff_infty.2 fun n ↦
    (contDiff_flowOfLipschitz n v hv (hvs.of_le (by exact_mod_cast le_top))).of_le
      (by exact_mod_cast Nat.le_succ n)
  have hΨ : ContDiff ℝ ∞ (Function.uncurry Ψ) := contDiff_infty.2 fun n ↦
    (contDiff_flowOfLipschitz n w hw (hws.of_le (by exact_mod_cast le_top))).of_le
      (by exact_mod_cast Nat.le_succ n)
  have hsm : ContDiff ℝ ∞ φ :=
    hΦ.comp (contDiff_fst.prodMk (hΨ.comp (contDiff_snd.prodMk contDiff_const)))
  have h0 : φ (0, 0) = p := by simp [hφ]
  have hd (z : ℝ × ℝ) : DifferentiableAt ℝ φ z := (hsm.differentiable (by simp)).differentiableAt
  have hc : Tendsto φ (𝓝 (0, 0)) (𝓝 p) := by simpa only [h0] using hsm.continuous.tendsto (0, 0)
  have c1 : ∀ᶠ z : ℝ × ℝ in 𝓝 (0, 0), φ z = Ψ z.2 (Φ z.1 p) := by
    have : Tendsto (fun z : ℝ × ℝ ↦ (z.1, z.2, p)) (𝓝 (0, 0)) (𝓝 (0, 0, p)) :=
      (by fun_prop : Continuous fun z : ℝ × ℝ ↦ (z.1, z.2, p)).tendsto (0, 0)
    exact this.eventually hcomm
  refine ⟨φ, h0, contMDiffAt_iff_contDiffAt.2 hsm.contDiffAt, ?_, ?_⟩
  · filter_upwards [hc.eventually hvV] with z hz
    have h1 : HasDerivAt (fun s ↦ φ (s, z.2)) (v (φ z)) z.1 :=
      hasDerivAt_flowOfLipschitz hv (Ψ z.2 p) z.1
    have h2 : HasDerivAt (fun s ↦ φ (s, z.2)) (fderiv ℝ φ z (1, 0)) z.1 :=
      HasFDerivAt.comp_hasDerivAt (l := φ) (f := fun s ↦ (s, z.2)) z.1 (hd z).hasFDerivAt
        ((hasDerivAt_id z.1).prodMk (hasDerivAt_const _ z.2))
    refine (hz.symm.trans (h1.unique h2)).trans ?_
    rw [coordVector, mfderiv_eq_fderiv]
    rfl
  · filter_upwards [hc.eventually hwW, c1.eventually_nhds] with z hz hz'
    have h1 : HasDerivAt (fun t ↦ φ (z.1, t)) (w (φ z)) z.2 := by
      have h3 : HasDerivAt (fun t ↦ Ψ t (Φ z.1 p)) (w (Ψ z.2 (Φ z.1 p))) z.2 :=
        hasDerivAt_flowOfLipschitz hw _ _
      rw [← hz'.self_of_nhds] at h3
      have h4 : Tendsto (fun t : ℝ ↦ (z.1, t)) (𝓝 z.2) (𝓝 z) :=
        (by fun_prop : Continuous fun t : ℝ ↦ (z.1, t)).tendsto z.2
      exact h3.congr_of_eventuallyEq (h4.eventually hz')
    have h2 : HasDerivAt (fun t ↦ φ (z.1, t)) (fderiv ℝ φ z (0, 1)) z.2 :=
      HasFDerivAt.comp_hasDerivAt (l := φ) (f := fun t ↦ (z.1, t)) z.2 (hd z).hasFDerivAt
        ((hasDerivAt_const _ z.1).prodMk (hasDerivAt_id z.2))
    refine (hz.symm.trans (h1.unique h2)).trans ?_
    rw [coordVector, mfderiv_eq_fderiv]
    rfl

end TopComb.RiemannianMetrics
