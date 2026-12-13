module

public import TopComb.Riemannian.Jung.NormalBall
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Hinge comparison through a normal ball

Let `U` be a normal domain at `c` (`TauCeti.Manifold.IsNormalDomain`), so that `exp_c` maps `U`
diffeomorphically onto an open set with inverse `log_c`, and let `Φ` be a map from `T_c M` to a
normed space whose differential is dominated by that of `exp_c` on a set `D ⊆ U`:

`‖dΦ_v z‖ ≤ ‖d(exp_c)_v z‖` for `v ∈ D`.

Then `Φ ∘ log_c` does not increase the length of curves in `exp_c(D)`. Applied to a geodesic
`t ↦ exp_a(t u)`, `t ∈ [0, 1]`, from `a = exp_c v_a` to `b = exp_c v_b` staying in `exp_c(D)`:

`‖Φ v_b - Φ v_a‖ ≤ ‖u‖`.

With `Φ = id` and `‖d(exp_c)_v z‖ ≥ ‖z‖` (nonpositive curvature, Rauch) this is the Euclidean hinge
comparison `‖v_a - v_b‖ ≤ d(a, b)` used in the proof of Theorem 7.1 of arXiv:2309.16648. With the
embedding of the model sphere it gives the spherical comparison (`TopComb.Jung.Sphere`).

## Main results

* `TopComb.Jung.norm_sub_le_of_hinge`: the hinge comparison.
-/

@[expose] public section

open Bundle Set Metric Filter
open scoped ContDiff Manifold Topology

noncomputable section

namespace TopComb.Jung

open TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [I.Boundaryless] [IsRiemannianManifold I M] in
/-- If `‖Φ' z‖ ≤ ‖d(exp_c)_v z‖` for all `z`, then `‖Φ' (d(log_c)_q y)‖ ≤ ‖y‖` at
`q = exp_c v`. -/
theorem norm_comp_mfderiv_riemannianLog_le {c : M} {U : Set (TangentSpace I c)}
    (hU : IsNormalDomain I M c U) (Φ' : TangentSpace I c →L[ℝ] F) {v : TangentSpace I c}
    (hv : v ∈ U) (hΦ : ∀ z, ‖Φ' z‖ ≤
      ‖mfderiv 𝓘(ℝ, TangentSpace I c) I (riemannianExp I M c) v z‖)
    {q : M} (hq : riemannianExp I M c v = q) (y : TangentSpace I q) :
    ‖Φ' (mfderiv I 𝓘(ℝ, TangentSpace I c) (riemannianLog I M c U) q y)‖ ≤ ‖y‖ := by
  subst hq
  refine (hΦ _).trans_eq ?_
  have h := DFunLike.congr_fun (hU.mfderiv_riemannianExp_comp_mfderiv_riemannianLog hv) y
  simp only [ContinuousLinearMap.id_apply] at h
  exact congrArg (‖·‖) h

omit [IsRiemannianManifold I M] in
/-- **Hinge comparison.** Let `U` be a normal domain at `c` and `Φ : T_c M → F` differentiable on
`D ⊆ U`, with derivative `Φ' v` satisfying `‖Φ' v z‖ ≤ ‖d(exp_c)_v z‖` there. If the geodesic
`t ↦ exp_a(t u)`, `t ∈ [0, 1]`, stays in `exp_c(D)`, and `a = exp_c v_a`, `exp_a u = exp_c v_b`
with `v_a, v_b ∈ U`, then `‖Φ v_b - Φ v_a‖ ≤ ‖u‖`. -/
theorem norm_sub_le_of_hinge {c : M} {U : Set (TangentSpace I c)} (hU : IsNormalDomain I M c U)
    (Φ : TangentSpace I c → F) (Φ' : TangentSpace I c → (TangentSpace I c →L[ℝ] F))
    {D : Set (TangentSpace I c)} (hDU : D ⊆ U)
    (hΦd : ∀ v ∈ D, HasFDerivAt Φ (Φ' v) v)
    (hΦ : ∀ v ∈ D, ∀ z, ‖Φ' v z‖ ≤
      ‖mfderiv 𝓘(ℝ, TangentSpace I c) I (riemannianExp I M c) v z‖)
    {a : M} (ha : expDomain I M a = univ) (u : TangentSpace I a)
    (hσ : ∀ t ∈ Icc (0 : ℝ) 1, ∃ v ∈ D, riemannianExp I M c v = riemannianExp I M a (t • u))
    {va vb : TangentSpace I c} (hva : va ∈ U) (hva' : riemannianExp I M c va = a)
    (hvb : vb ∈ U) (hvb' : riemannianExp I M c vb = riemannianExp I M a u) :
    ‖Φ vb - Φ va‖ ≤ ‖u‖ := by
  set L := riemannianLog I M c U
  set σ : ℝ → M := fun t ↦ riemannianExp I M a (t • u)
  have hsmooth : ContMDiff 𝓘(ℝ, TangentSpace I a) I ∞ (riemannianExp I M a) := by
    rw [← contMDiffOn_univ, ← ha]; exact contMDiffOn_riemannianExp a
  have hσs : ContMDiff 𝓘(ℝ, ℝ) I ∞ σ :=
    hsmooth.comp (contMDiff_iff_contDiff.2 (contDiff_id.smul contDiff_const))
  have hσmax : σ = maximalGeodesic I M a u := funext fun t ↦ riemannianExp_smul a u t
  set g : ℝ → F := Φ ∘ L ∘ σ
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, ∃ G : ℝ →L[ℝ] F, HasFDerivAt g G t ∧ ‖G 1‖ ≤ ‖u‖ := by
    intro t ht
    obtain ⟨v, hvD, hv⟩ := hσ t ht
    have hLv : L (σ t) = v := by
      simp only [L, σ]; rw [← hv, hU.riemannianLog_riemannianExp (hDU hvD)]
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) I σ t (mfderiv 𝓘(ℝ, ℝ) I σ t) :=
      ((hσs t).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 : HasMFDerivAt I 𝓘(ℝ, TangentSpace I c) L (σ t)
        (mfderiv I 𝓘(ℝ, TangentSpace I c) L (σ t)) :=
      (hU.mdifferentiableAt_riemannianLog ⟨v, hDU hvD, hv⟩).hasMFDerivAt
    have h3 : HasFDerivAt Φ (Φ' (L (σ t))) (L (σ t)) := by
      rw [hLv]; exact hΦd v hvD
    have h5 := (h2.comp t h1).hasFDerivAt
    have h6 := h3.comp t h5
    refine ⟨_, h6, ?_⟩
    change ‖Φ' (L (σ t)) (mfderiv I 𝓘(ℝ, TangentSpace I c) L (σ t)
      (mfderiv 𝓘(ℝ, ℝ) I σ t 1))‖ ≤ ‖u‖
    rw [hLv]
    refine (norm_comp_mfderiv_riemannianLog_le hU (Φ' v) (hDU hvD) (hΦ v hvD) hv _).trans_eq ?_
    have hvel := norm_curveVelocity_maximalGeodesic (I := I) (M := M) (p := a) (v := u) (t := t)
      (by rw [geodesicInterval_eq_preimage_expDomain, ha]; trivial)
    rw [← hσmax, curveVelocity_apply] at hvel
    exact hvel
  choose! G hG hGle using hderiv
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le (f := g)
    (f' := G) (C := ‖u‖) (fun t ht ↦ (hG t ht).hasFDerivWithinAt)
    (fun t ht ↦ ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
      rw [show x = x • (1 : ℝ) by simp, map_smul, norm_smul, mul_comm, smul_eq_mul, mul_one]
      exact mul_le_mul_of_nonneg_right (hGle t ht) (norm_nonneg _))
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  have hg0 : g 0 = Φ va := by
    simp only [g, σ, Function.comp_apply, zero_smul, riemannianExp_zero, L]
    rw [← hva', hU.riemannianLog_riemannianExp hva]
  have hg1 : g 1 = Φ vb := by
    simp only [g, σ, Function.comp_apply, one_smul, L]
    rw [← hvb', hU.riemannianLog_riemannianExp hvb]
  rw [hg0, hg1, sub_zero, norm_one, mul_one] at hmvt
  exact hmvt

omit [IsRiemannianManifold I M] in
/-- **Hinge comparison, Euclidean form.** If `‖z‖ ≤ ‖d(exp_c)_v z‖` on a normal domain `U` (for
instance under nonpositive sectional curvature), and the geodesic `t ↦ exp_a(t u)`, `t ∈ [0, 1]`,
from `a = exp_c v_a` to `exp_a u = exp_c v_b` stays in `exp_c(U)`, then `‖v_b - v_a‖ ≤ ‖u‖`. -/
theorem norm_sub_le_of_hinge_id {c : M} {U : Set (TangentSpace I c)}
    (hU : IsNormalDomain I M c U)
    (hexp : ∀ v ∈ U, ∀ z, ‖z‖ ≤ ‖mfderiv 𝓘(ℝ, TangentSpace I c) I (riemannianExp I M c) v z‖)
    {a : M} (ha : expDomain I M a = univ) (u : TangentSpace I a)
    (hσ : ∀ t ∈ Icc (0 : ℝ) 1, riemannianExp I M a (t • u) ∈ riemannianExp I M c '' U)
    {va vb : TangentSpace I c} (hva : va ∈ U) (hva' : riemannianExp I M c va = a)
    (hvb : vb ∈ U) (hvb' : riemannianExp I M c vb = riemannianExp I M a u) :
    ‖vb - va‖ ≤ ‖u‖ :=
  norm_sub_le_of_hinge hU id (fun _ ↦ ContinuousLinearMap.id ℝ _) subset_rfl
    (fun _ _ ↦ hasFDerivAt_id _) hexp ha u (fun t ht ↦ by
      obtain ⟨v, hv, hv'⟩ := hσ t ht; exact ⟨v, hv, hv'⟩) hva hva' hvb hvb'

end TopComb.Jung
