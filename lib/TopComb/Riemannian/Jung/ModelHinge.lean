module

public import TopComb.Riemannian.Jung.Hinge
public import TopComb.Riemannian.Jung.Rauch
public import TopComb.Riemannian.Jung.ModelSpace

/-!
# Hinge comparison against the model spaces of constant curvature

Let `M` be a Riemannian manifold with sectional curvatures at most `κ`, `U` a normal domain at `c`
(`TauCeti.Manifold.IsNormalDomain`) with `‖v‖ < π/√κ` on `U` when `κ > 0`, and
`t ↦ exp_a(t u)`, `t ∈ [0, 1]`, a geodesic from `a = exp_c v_a` to `b = exp_c v_b` that stays in
`exp_c(U \ {0})`. Its lift `w(t) = log_c(exp_a(t u))` to `T_c M` is a curve from `v_a` to `v_b`
in `U \ {0}` whose length for the model metric of curvature `κ` is at most `‖u‖`: by Rauch's
comparison theorem (`TopComb.Jung.model_le_norm_sq_mfderiv_riemannianExp`) the metric pulled
back by `exp_c` dominates the model metric. Hence the model distance of `exp_o v_a` and
`exp_o v_b` in the model space is at most `‖u‖` (`TopComb.Jung.arccos_modelCos_le`,
`TopComb.Jung.arcosh_modelCos_le`): for `κ > 0`,

`arccos(cos(√κ ‖v_a‖) cos(√κ ‖v_b‖) + sin(√κ ‖v_a‖) sin(√κ ‖v_b‖) cos ∠(v_a, v_b)) ≤ √κ ‖u‖`,

and for `κ < 0` the same with `arcosh`, `cosh`, `sinh`, `√(-κ)` and a minus sign. This is the
hinge comparison in the proof of Dekster's extension of Jung's theorem (Theorem 7.1 of
arXiv:2309.16648).

## Main results

* `TopComb.Jung.exists_modelCurve_of_hinge`: the lift of the geodesic has model speed `≤ ‖u‖`.
* `TopComb.Jung.arccos_modelCos_le_of_hinge`: the spherical hinge comparison (`κ > 0`).
* `TopComb.Jung.arcosh_modelCos_le_of_hinge`: the hyperbolic hinge comparison (`κ < 0`).
-/

@[expose] public section

open Bundle Set Metric Filter Real
open scoped ContDiff Manifold Topology

noncomputable section

namespace TopComb.Jung

open TauCeti TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The lift `s ↦ log_c(exp_a(s u))` of a geodesic through a normal domain `U` at `c` is
differentiable, and `d(exp_c)` maps its velocity at `t` to a vector of norm at most `‖u‖`. -/
theorem exists_hasDerivAt_riemannianLog_comp {c : M} {U : Set (TangentSpace I c)}
    (hU : IsNormalDomain I M c U) {a : M} (ha : expDomain I M a = univ) (u : TangentSpace I a)
    {t : ℝ} {v : TangentSpace I c} (hv : v ∈ U)
    (hvt : riemannianExp I M c v = riemannianExp I M a (t • u)) :
    ∃ W : ℝ →L[ℝ] TangentSpace I c,
      HasFDerivAt (fun s : ℝ ↦ riemannianLog I M c U (riemannianExp I M a (s • u))) W t ∧
      riemannianLog I M c U (riemannianExp I M a (t • u)) = v ∧
      ‖mfderiv 𝓘(ℝ, TangentSpace I c) I (riemannianExp I M c) v (W 1)‖ ≤ ‖u‖ := by
  set L := riemannianLog I M c U
  set σ : ℝ → M := fun s ↦ riemannianExp I M a (s • u)
  have hsmooth : ContMDiff 𝓘(ℝ, TangentSpace I a) I ∞ (riemannianExp I M a) := by
    rw [← contMDiffOn_univ, ← ha]; exact contMDiffOn_riemannianExp a
  have hσs : ContMDiff 𝓘(ℝ, ℝ) I ∞ σ :=
    hsmooth.comp (contMDiff_iff_contDiff.2 (contDiff_id.smul contDiff_const))
  have hσmax : σ = maximalGeodesic I M a u := funext fun s ↦ riemannianExp_smul a u s
  have hLv : L (σ t) = v := by
    simp only [L, σ]; rw [← hvt, hU.riemannianLog_riemannianExp hv]
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) I σ t (mfderiv 𝓘(ℝ, ℝ) I σ t) :=
    ((hσs t).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : HasMFDerivAt I 𝓘(ℝ, TangentSpace I c) L (σ t)
      (mfderiv I 𝓘(ℝ, TangentSpace I c) L (σ t)) :=
    (hU.mdifferentiableAt_riemannianLog ⟨v, hv, hvt⟩).hasMFDerivAt
  have h5 := (h2.comp t h1).hasFDerivAt
  refine ⟨_, h5, hLv, ?_⟩
  change ‖mfderiv 𝓘(ℝ, TangentSpace I c) I (riemannianExp I M c) v
    (mfderiv I 𝓘(ℝ, TangentSpace I c) L (σ t) (mfderiv 𝓘(ℝ, ℝ) I σ t 1))‖ ≤ ‖u‖
  refine (norm_comp_mfderiv_riemannianLog_le hU
    (mfderiv 𝓘(ℝ, TangentSpace I c) I (riemannianExp I M c) v) hv (fun _ ↦ le_rfl) hvt
    _).trans_eq ?_
  have hvel := norm_curveVelocity_maximalGeodesic (I := I) (M := M) (p := a) (v := u) (t := t)
    (by rw [geodesicInterval_eq_preimage_expDomain, ha]; trivial)
  rw [← hσmax, curveVelocity_apply] at hvel
  exact hvel

/-- **The lift of a geodesic has model speed at most its speed.** Under sectional curvature
`≤ κ`, let `U` be a normal domain at `c` on which `‖v‖ < π/√κ` when `κ > 0`, and let the
geodesic `t ↦ exp_a(t u)`, `t ∈ [0, 1]`, from `a = exp_c v_a` to `exp_a u = exp_c v_b` stay in
`exp_c(U \ {0})`. Then a curve `w` from `v_a` to `v_b` in `U \ {0}`, differentiable on `[0, 1]`,
has model speed at most `‖u‖`. -/
theorem exists_modelCurve_of_hinge {κ : ℝ} (hK : SectionalCurvatureLE I M κ) {c : M}
    {U : Set (TangentSpace I c)} (hU : IsNormalDomain I M c U) (hexp : expDomain I M c = univ)
    (hbound : ∀ v ∈ U, 0 < κ * ‖v‖ ^ 2 → 1 < π / √(κ * ‖v‖ ^ 2))
    {a : M} (ha : expDomain I M a = univ) (u : TangentSpace I a)
    (hσ : ∀ t ∈ Icc (0 : ℝ) 1, ∃ v ∈ U, v ≠ 0 ∧
      riemannianExp I M c v = riemannianExp I M a (t • u))
    {va vb : TangentSpace I c} (hva : va ∈ U) (hva' : riemannianExp I M c va = a)
    (hvb : vb ∈ U) (hvb' : riemannianExp I M c vb = riemannianExp I M a u) :
    ∃ (w : ℝ → TangentSpace I c) (w' : ℝ → ℝ →L[ℝ] TangentSpace I c), w 0 = va ∧ w 1 = vb ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        HasFDerivAt w (w' t) t ∧ w t ≠ 0 ∧ modelNormSq κ (w t) (w' t 1) ≤ ‖u‖ ^ 2 := by
  have hW : ∀ t ∈ Icc (0 : ℝ) 1, ∃ W : ℝ →L[ℝ] TangentSpace I c,
      HasFDerivAt (fun s : ℝ ↦ riemannianLog I M c U (riemannianExp I M a (s • u))) W t ∧
      riemannianLog I M c U (riemannianExp I M a (t • u)) ≠ 0 ∧
      modelNormSq κ (riemannianLog I M c U (riemannianExp I M a (t • u))) (W 1) ≤ ‖u‖ ^ 2 := by
    intro t ht
    obtain ⟨v, hv, hv0, hvt⟩ := hσ t ht
    obtain ⟨W, hWd, hLv, hWle⟩ := exists_hasDerivAt_riemannianLog_comp hU ha u hv hvt
    refine ⟨W, hWd, hLv ▸ hv0, ?_⟩
    rw [hLv]
    have hmodel := model_le_norm_sq_mfderiv_riemannianExp hK (by rw [hexp]; trivial)
      (hbound v hv) hv0 (W 1)
    rw [curvatureSine_mul_sq_one_eq κ (norm_ne_zero_iff.2 hv0)] at hmodel
    exact hmodel.trans (pow_le_pow_left₀ (norm_nonneg _) hWle 2)
  choose! W hWd hW0 hWle using hW
  refine ⟨fun s ↦ riemannianLog I M c U (riemannianExp I M a (s • u)), W, ?_, ?_, fun t ht ↦
    ⟨hWd t ht, hW0 t ht, hWle t ht⟩⟩
  · simp only [zero_smul, riemannianExp_zero]
    rw [← hva', hU.riemannianLog_riemannianExp hva]
  · simp only [one_smul]
    rw [← hvb', hU.riemannianLog_riemannianExp hvb]

/-- **Hinge comparison against the sphere.** Under sectional curvature `≤ κ` with `κ > 0`, in the
setting of `exists_modelCurve_of_hinge`, `arccos(modelCos κ v_a v_b) ≤ √κ ‖u‖`: the distance
`‖u‖` from `a` to `b` is at least the distance in the sphere of curvature `κ` of the points
with polar coordinates `v_a` and `v_b`. -/
theorem arccos_modelCos_le_of_hinge {κ : ℝ} (hκ : 0 < κ) (hK : SectionalCurvatureLE I M κ)
    {c : M} {U : Set (TangentSpace I c)} (hU : IsNormalDomain I M c U)
    (hexp : expDomain I M c = univ) (hUκ : ∀ v ∈ U, ‖v‖ < π / √κ)
    {a : M} (ha : expDomain I M a = univ) (u : TangentSpace I a)
    (hσ : ∀ t ∈ Icc (0 : ℝ) 1, ∃ v ∈ U, v ≠ 0 ∧
      riemannianExp I M c v = riemannianExp I M a (t • u))
    {va vb : TangentSpace I c} (hva : va ∈ U) (hva' : riemannianExp I M c va = a)
    (hvb : vb ∈ U) (hvb' : riemannianExp I M c vb = riemannianExp I M a u) :
    arccos (modelCos κ va vb) ≤ √κ * ‖u‖ := by
  have hbound : ∀ v ∈ U, 0 < κ * ‖v‖ ^ 2 → 1 < π / √(κ * ‖v‖ ^ 2) := by
    intro v hv hpos
    have hv0 : 0 < ‖v‖ := by
      rcases (norm_nonneg v).eq_or_lt with h | h
      · rw [← h] at hpos; simp at hpos
      · exact h
    have hsq : 0 < √κ := sqrt_pos.2 hκ
    rw [sqrt_mul hκ.le, sqrt_sq (norm_nonneg v), one_lt_div (by positivity)]
    calc √κ * ‖v‖ < √κ * (π / √κ) := mul_lt_mul_of_pos_left (hUκ v hv) hsq
      _ = π := by field_simp
  obtain ⟨w, w', hw0, hw1, hw⟩ :=
    exists_modelCurve_of_hinge hK hU hexp hbound ha u hσ hva hva' hvb hvb'
  rw [← hw0, ← hw1]
  exact arccos_modelCos_le hκ (norm_nonneg u) (fun t ht ↦ (hw t ht).1) (fun t ht ↦ (hw t ht).2.1)
    (fun t ht ↦ (hw t ht).2.2)

/-- **Hinge comparison against hyperbolic space.** Under sectional curvature `≤ κ` with `κ < 0`,
in the setting of `exists_modelCurve_of_hinge`, `arcosh(modelCos κ v_a v_b) ≤ √(-κ) ‖u‖`: the
distance `‖u‖` from `a` to `b` is at least the distance in the hyperbolic space of curvature `κ`
of the points with polar coordinates `v_a` and `v_b`. -/
theorem arcosh_modelCos_le_of_hinge {κ : ℝ} (hκ : κ < 0) (hK : SectionalCurvatureLE I M κ)
    {c : M} {U : Set (TangentSpace I c)} (hU : IsNormalDomain I M c U)
    (hexp : expDomain I M c = univ)
    {a : M} (ha : expDomain I M a = univ) (u : TangentSpace I a)
    (hσ : ∀ t ∈ Icc (0 : ℝ) 1, ∃ v ∈ U, v ≠ 0 ∧
      riemannianExp I M c v = riemannianExp I M a (t • u))
    {va vb : TangentSpace I c} (hva : va ∈ U) (hva' : riemannianExp I M c va = a)
    (hvb : vb ∈ U) (hvb' : riemannianExp I M c vb = riemannianExp I M a u) :
    arcosh (modelCos κ va vb) ≤ √(-κ) * ‖u‖ := by
  have hbound : ∀ v ∈ U, 0 < κ * ‖v‖ ^ 2 → 1 < π / √(κ * ‖v‖ ^ 2) := fun v _ hpos ↦
    absurd hpos (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg hκ.le (sq_nonneg _)))
  obtain ⟨w, w', hw0, hw1, hw⟩ :=
    exists_modelCurve_of_hinge hK hU hexp hbound ha u hσ hva hva' hvb hvb'
  rw [← hw0, ← hw1]
  exact arcosh_modelCos_le hκ (norm_nonneg u) (fun t ht ↦ (hw t ht).1) (fun t ht ↦ (hw t ht).2.1)
    (fun t ht ↦ (hw t ht).2.2)

end TopComb.Jung
