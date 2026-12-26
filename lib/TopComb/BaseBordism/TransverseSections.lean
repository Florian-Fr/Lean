module

public import TopComb.BaseBordism.SmoothIdempotents
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Geometry.Manifold.SmoothApprox
public import TauCeti.Analysis.Calculus.Sard.OutermostStratum

@[expose] public section

/-!
# Transverse sections of families of projections, relative to an end

Let `O` be an open subset of a space `W` of finite dimension, `q` a continuous bounded family of
projections of the space `E`, parametrized by `O`, and `s` a section of it: `q(p) s(p) = s(p)`. Let
`τ` be a smooth real function on `W` and suppose that `q` and `s` are smooth on the part `τ < 0`,
and that `s` is transverse to zero there: at a zero `p` of `s` the derivative of `s`, followed by
`q(p)`, maps onto the range of `q(p)`. Then there are a smooth family `Q` of projections on `O` near
`q` and a smooth section `S` of `Q` that is transverse to zero, such that `Q = q` and `S = s` for
`τ ≤ -2`, and such that `s` is bounded on the set of the zeros of `S`
(`TopComb.BaseBordism.exists_transverse_section`).

The section is `S = Q (s' + χ v)`, where `s'` is a smooth approximation of `s`, `χ ≥ 0` a function
that vanishes exactly for `τ ≤ -2` and `v` a regular value of
`(p, w) ↦ χ(p)⁻¹ ((1 - Q(p)) w - s'(p))`. The vector `v` need not be small.
-/

noncomputable section

open Function Set Topology TopologicalSpace Module Filter MeasureTheory
open scoped ContDiff Manifold

namespace TopComb.BaseBordism

variable {W V E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Smooth approximation relative to an end**: a continuous function on an open set `O` that is
smooth on the part `τ < 0` has smooth approximations that agree with it for `τ ≤ -1`. -/
theorem exists_smooth_approx {O : Set W} (hO : IsOpen O) {τ : W → ℝ} (hτ : Continuous τ)
    {f : W → V} (hf : ContinuousOn f O) (hf' : ∀ p ∈ O, τ p < 0 → ContDiffAt ℝ ∞ f p) {ε : ℝ}
    (hε : 0 < ε) : ∃ g : W → V, ∀ p ∈ O, ContDiffAt ℝ ∞ g p ∧ dist (g p) (f p) < ε ∧
      (τ p ≤ -1 → g p = f p) := by
  let B : Opens W := ⟨O, hO⟩
  let f₀ : B → V := fun p => f p
  have hf₀ : Continuous f₀ := hf.domRestrict
  have : SigmaCompactSpace B := by
    have : LocallyCompactSpace B := hO.locallyCompactSpace
    infer_instance
  have hτ' : Continuous fun p : B => τ p := hτ.comp continuous_subtype_val
  have hS : IsClosed {p : B | τ p ≤ -1} := isClosed_le hτ' continuous_const
  have hU : IsOpen {p : B | τ p < 0} := isOpen_lt hτ' continuous_const
  have hSU : {p : B | τ p < 0} ∈ 𝓝ˢ {p : B | τ p ≤ -1} :=
    hU.mem_nhdsSet.2 fun p (hp : τ p ≤ -1) => by
      change τ p < 0
      linarith
  have hsm : ContMDiffOn 𝓘(ℝ, W) 𝓘(ℝ, V) ∞ f₀ {p : B | τ p < 0} := fun p hp =>
    (contMDiffAt_subtype_iff.2 (hf' p p.2 hp).contMDiffAt).contMDiffWithinAt
  obtain ⟨G, hG, hGS, -⟩ := hf₀.exists_contMDiff_approx_and_eqOn 𝓘(ℝ, W) ⊤
    (ε := fun _ => ε) continuous_const (fun _ => hε) hS hSU hsm
  classical
  let g : W → V := fun p => if hp : p ∈ O then G ⟨p, hp⟩ else 0
  have hg (r : B) : g r = G r := dite_eq_left r.2
  refine ⟨g, fun p hp => ⟨?_, (hg ⟨p, hp⟩).symm ▸ hG ⟨p, hp⟩, fun ht => (hg ⟨p, hp⟩).trans
    (hGS (show (⟨p, hp⟩ : B) ∈ {p : B | τ p ≤ -1} from ht))⟩⟩
  have h₁ : ContMDiffAt 𝓘(ℝ, W) 𝓘(ℝ, V) ∞ (fun r : B => g r) ⟨p, hp⟩ := by
    rw [show (fun r : B => g r) = G from funext hg]
    exact G.contMDiff _
  exact (contMDiffAt_subtype_iff.1 h₁).contDiffAt

section Regular

variable [FiniteDimensional ℝ E]

/-- **Transversality by one regular value.** Let `Q` be a smooth family of projections of `E`, `s'`
a smooth function to `E` and `χ` a smooth real function, all on an open set `O`. There is a vector
`v` such that the function `S = Q (s' + χ v)` is transverse to zero at its zeros with `χ ≠ 0`. -/
theorem exists_regular_vector {O : Set W} {Q : W → E →L[ℝ] E} {s' : W → E}
    {χ : W → ℝ} (hQ : ∀ p ∈ O, ContDiffAt ℝ ∞ Q p) (hQi : ∀ p ∈ O, IsIdempotentElem (Q p))
    (hs' : ∀ p ∈ O, ContDiffAt ℝ ∞ s' p) (hχ : ∀ p ∈ O, ContDiffAt ℝ ∞ χ p) :
    ∃ v : E, ∀ p ∈ O, χ p ≠ 0 → Q p (s' p + χ p • v) = 0 →
      ∀ z, ∃ ξ, Q p (fderiv ℝ (fun p => Q p (s' p + χ p • v)) p ξ) = Q p z := by
  let Ψ : W × E → E := fun p => (χ p.1)⁻¹ • (p.2 - Q p.1 p.2 - s' p.1)
  let U : Set (W × E) := {p | p.1 ∈ O ∧ χ p.1 ≠ 0}
  have hΨ (p : W × E) (hp : p ∈ U) : ContDiffAt ℝ ∞ Ψ p := by
    have h₁ : ContDiffAt ℝ ∞ (fun p : W × E => χ p.1) p := (hχ _ hp.1).comp p contDiffAt_fst
    have h₂ : ContDiffAt ℝ ∞ (fun p : W × E => Q p.1) p := (hQ _ hp.1).comp p contDiffAt_fst
    have h₃ : ContDiffAt ℝ ∞ (fun p : W × E => s' p.1) p := (hs' _ hp.1).comp p contDiffAt_fst
    exact (h₁.inv hp.2).smul ((contDiffAt_snd.sub (h₂.clm_apply contDiffAt_snd)).sub h₃)
  obtain ⟨v, hv⟩ : ∃ v, ∀ p ∈ U, Ψ p = v → Surjective (fderiv ℝ Ψ p) := by
    borelize E
    have h₀ := TauCeti.addHaar_image_criticalPoints_eq_zero (Measure.addHaar (G := E))
      (U := U) (fun p hp => hΨ p hp) (WithTop.coe_le_coe.2 le_top)
    have h₁ : (Measure.addHaar (G := E)) univ ≠ 0 :=
      isOpen_univ.measure_ne_zero _ univ_nonempty
    obtain ⟨v, -, hv⟩ := Set.not_subset.1 fun h => h₁ (measure_mono_null h h₀)
    refine ⟨v, fun p hp hpv => ?_⟩
    by_contra h
    exact hv ⟨p, ⟨hp, h⟩, hpv⟩
  refine ⟨v, fun p hp hχp h₀ z => ?_⟩
  let w : E := s' p + χ p • v
  have hpw : (p, w) ∈ U := ⟨hp, hχp⟩
  have hw : Ψ (p, w) = v := by
    change (χ p)⁻¹ • (w - Q p w - s' p) = v
    rw [show Q p w = 0 from h₀, sub_zero, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hχp,
      one_smul]
  have dχ := ((hχ p hp).differentiableAt (by simp)).hasFDerivAt
  have dQ := ((hQ p hp).differentiableAt (by simp)).hasFDerivAt
  have ds := ((hs' p hp).differentiableAt (by simp)).hasFDerivAt
  have dΨ := ((hΨ _ hpw).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨⟨ξ, η⟩, hξ⟩ := hv _ hpw hw (-((χ p)⁻¹ • z))
  refine ⟨ξ, ?_⟩
  -- the derivative of `χ Ψ = w - Q w - s'`
  have f₁ : HasFDerivAt (Prod.fst : W × E → W) (.fst ℝ W E) (p, w) := hasFDerivAt_fst
  have f₂ : HasFDerivAt (Prod.snd : W × E → E) (.snd ℝ W E) (p, w) := hasFDerivAt_snd
  have dl := (dχ.comp (p, w) f₁).smul dΨ
  have dr := (f₂.sub ((dQ.comp (p, w) f₁).clm_apply f₂)).sub (ds.comp (p, w) f₁)
  have hlr : (fun r : W × E => (χ ∘ Prod.fst) r • Ψ r) =ᶠ[𝓝 (p, w)]
      fun r => r.2 - (Q ∘ Prod.fst) r r.2 - (s' ∘ Prod.fst) r := by
    have h₁ : ∀ᶠ r : W × E in 𝓝 (p, w), χ r.1 ≠ 0 :=
      ((hχ p hp).continuousAt.comp (x := (p, w)) continuousAt_fst).eventually_ne hχp
    filter_upwards [h₁] with r hr
    change χ r.1 • (χ r.1)⁻¹ • _ = _
    rw [smul_smul, mul_inv_cancel₀ hr, one_smul]
    rfl
  have h₂ : χ p • fderiv ℝ Ψ (p, w) (ξ, η) + fderiv ℝ χ p ξ • Ψ (p, w) =
      η - (Q p η + fderiv ℝ Q p ξ w) - fderiv ℝ s' p ξ :=
    congrArg (fun φ : W × E →L[ℝ] E => φ (ξ, η))
      ((dl.congr_of_eventuallyEq hlr.symm).unique dr)
  have dS := dQ.clm_apply (ds.add (dχ.smul_const v))
  have h₃ : fderiv ℝ (fun p => Q p (s' p + χ p • v)) p ξ =
      Q p (fderiv ℝ s' p ξ + fderiv ℝ χ p ξ • v) + fderiv ℝ Q p ξ w :=
    congrArg (fun φ : W →L[ℝ] E => φ ξ) dS.fderiv
  have hQQ (x : E) : Q p (Q p x) = Q p x := congrArg (fun φ : E →L[ℝ] E => φ x) (hQi p hp)
  have h₄ : fderiv ℝ s' p ξ + fderiv ℝ χ p ξ • v + fderiv ℝ Q p ξ w = z + (η - Q p η) := by
    rw [hξ, hw, smul_neg, smul_smul, mul_inv_cancel₀ hχp, one_smul] at h₂
    linear_combination (norm := module) h₂
  rw [h₃, map_add, hQQ, ← map_add, h₄, map_add, map_sub, hQQ, sub_self, add_zero]

/-- **Transverse sections relative to an end.** Let `q` be a continuous bounded family of
projections of `E` on an open subset `O` of `W` and `s` a section of `q`, both smooth for `τ < 0`,
with `s` transverse to zero there. There are a smooth family `Q` of projections with
`‖Q - q‖ < 1 / 2` and a smooth section `S` of `Q` on `O` that is transverse to zero, with `Q = q`
and `S = s` for `τ ≤ -2`, such that `s` is bounded on the set of the zeros of `S`. -/
theorem exists_transverse_section {O : Set W} (hO : IsOpen O) {τ : W → ℝ} (hτ : ContDiff ℝ ∞ τ)
    {q : W → E →L[ℝ] E} {s : W → E} (hq : ContinuousOn q O) (hs : ContinuousOn s O)
    (hqi : ∀ p ∈ O, IsIdempotentElem (q p)) (hqs : ∀ p ∈ O, q p (s p) = s p) {C : ℝ}
    (hC : ∀ p ∈ O, ‖q p‖ ≤ C) (hq' : ∀ p ∈ O, τ p < 0 → ContDiffAt ℝ ∞ q p)
    (hs' : ∀ p ∈ O, τ p < 0 → ContDiffAt ℝ ∞ s p)
    (ht : ∀ p ∈ O, τ p < 0 → s p = 0 → ∀ z, ∃ ξ, q p (fderiv ℝ s p ξ) = q p z) :
    ∃ (Q : W → E →L[ℝ] E) (S : W → E) (R : ℝ),
      (∀ p ∈ O, IsIdempotentElem (Q p) ∧ ContDiffAt ℝ ∞ Q p ∧ ContDiffAt ℝ ∞ S p) ∧
      (∀ p ∈ O, Q p (S p) = S p) ∧ (∀ p ∈ O, dist (Q p) (q p) < 1 / 2) ∧
      (∀ p ∈ O, S p = 0 → ∀ z, ∃ ξ, Q p (fderiv ℝ S p ξ) = Q p z) ∧
      (∀ p ∈ O, S p = 0 → ‖s p‖ ≤ R) ∧ ∀ p ∈ O, τ p ≤ -2 → Q p = q p ∧ S p = s p := by
  -- the smooth family of projections
  have hproper : ProperSpace (E →L[ℝ] E) := FiniteDimensional.proper ℝ _
  let K : Set (E →L[ℝ] E) := {a | a * a = a} ∩ Metric.closedBall 0 C
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_left
    (isClosed_eq (continuous_id.mul continuous_id) continuous_id)
  have hqK (p) (hp : p ∈ O) : q p ∈ K := ⟨hqi p hp, mem_closedBall_zero_iff.2 (hC p hp)⟩
  obtain ⟨ρ, ε, hε, hρ, hρK⟩ := exists_uniform_retraction hK (fun a ha => ha.1) one_half_pos
  obtain ⟨A, hA⟩ := exists_smooth_approx hO hτ.continuous hq hq' hε
  obtain ⟨s', h'⟩ := exists_smooth_approx hO hτ.continuous hs hs' one_pos
  let Q : W → E →L[ℝ] E := fun p => ρ (A p)
  have hQi (p) (hp : p ∈ O) : IsIdempotentElem (Q p) := (hρK _ (hqK p hp) _ (hA p hp).2.1).1
  have hQs (p) (hp : p ∈ O) : ContDiffAt ℝ ∞ Q p :=
    (hρK _ (hqK p hp) _ (hA p hp).2.1).2.1.comp p (hA p hp).1
  have hQq (p) (hp : p ∈ O) : dist (Q p) (q p) < 1 / 2 := (hρK _ (hqK p hp) _ (hA p hp).2.1).2.2
  have hQe (p) (hp : p ∈ O) (ht : τ p ≤ -1) : Q p = q p :=
    (congrArg ρ ((hA p hp).2.2 ht)).trans (hρ _ (hqi p hp))
  -- the section
  let χ : W → ℝ := fun p => Real.smoothTransition (τ p + 2)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (hτ.add contDiff_const)
  have hχ₀ (p) : χ p = 0 ↔ τ p ≤ -2 := by
    rw [show χ p = _ from rfl, Real.smoothTransition.zero_iff_nonpos]
    constructor <;> intro h <;> linarith
  obtain ⟨v, hv⟩ := exists_regular_vector hQs hQi (fun p hp => (h' p hp).1)
    (fun p _ => hχ.contDiffAt)
  let S : W → E := fun p => Q p (s' p + χ p • v)
  have hQQ (p) (hp : p ∈ O) (x : E) : Q p (Q p x) = Q p x :=
    congrArg (fun φ : E →L[ℝ] E => φ x) (hQi p hp)
  have hSe (p) (hp : p ∈ O) (ht : τ p ≤ -2) : S p = s p := by
    change Q p (s' p + χ p • v) = s p
    rw [(hχ₀ p).2 ht, zero_smul, add_zero, hQe p hp (by linarith), (h' p hp).2.2 (by linarith),
      hqs p hp]
  refine ⟨Q, S, 2 * ((C + 1) * (1 + ‖v‖)), fun p hp => ⟨hQi p hp, hQs p hp, (hQs p hp).clm_apply
    ((h' p hp).1.add (hχ.contDiffAt.smul contDiffAt_const))⟩, fun p hp => hQQ p hp _, hQq,
    fun p hp hSp z => ?_, fun p hp hSp => ?_, fun p hp ht =>
      ⟨hQe p hp (by linarith), hSe p hp ht⟩⟩
  · by_cases hχp : χ p = 0
    · -- at the end the derivative is that of `s`
      have hτp : τ p ≤ -2 := (hχ₀ p).1 hχp
      have h₀ : ∀ᶠ r in 𝓝 p, r ∈ O := hO.mem_nhds hp
      have h₁ : ∀ᶠ r in 𝓝 p, r ∈ O ∧ τ r < -1 := h₀.and
        ((hτ.continuous.tendsto p).eventually (gt_mem_nhds (by linarith)))
      have h₂ : S =ᶠ[𝓝 p] fun r => s r + χ r • Q r v := by
        filter_upwards [h₁] with r ⟨hr, hr'⟩
        change Q r (s' r + χ r • v) = _
        rw [map_add, map_smul, hQe r hr hr'.le, (h' r hr).2.2 hr'.le, hqs r hr]
      have h₃ : fderiv ℝ χ p = 0 := IsLocalMin.fderiv_eq_zero (.of_forall fun r => by
        rw [hχp]
        exact Real.smoothTransition.nonneg _)
      have dχ := (hχ.differentiable (by simp) p).hasFDerivAt
      have dQ := (((hQs p hp).clm_apply (contDiffAt_const (c := v))).differentiableAt
        (by simp)).hasFDerivAt
      have ds := ((hs' p hp (by linarith)).differentiableAt (by simp)).hasFDerivAt
      have h₄ : fderiv ℝ S p = fderiv ℝ s p := by
        have h₅ := ((ds.add (dχ.smul dQ)).congr_of_eventuallyEq h₂).fderiv
        rw [h₅, h₃, hχp]
        ext x
        simp
      obtain ⟨ξ, hξ⟩ := ht p hp (by linarith) ((hSe p hp hτp).symm.trans hSp) z
      exact ⟨ξ, by rw [h₄, hQe p hp (by linarith), hξ]⟩
    · exact hv p hp hχp hSp z
  · have h₁ : dist (s p) (s' p) < 1 := dist_comm (s' p) (s p) ▸ (h' p hp).2.1
    have h₂ : Q p (s p) = Q p (s p - s' p - χ p • v) := by
      have h₃ : Q p (s' p) + Q p (χ p • v) = 0 := (map_add _ _ _).symm.trans hSp
      rw [sub_sub, map_sub, map_add, h₃, sub_zero]
    have hQn : ‖Q p‖ ≤ C + 1 := by
      have h₃ := norm_le_norm_add_norm_sub' (Q p) (q p)
      have h₄ := hQq p hp
      rw [dist_eq_norm] at h₄
      linarith [hC p hp]
    have hC₀ : 0 ≤ C + 1 := (norm_nonneg _).trans hQn
    have h₃ : ‖s p - s' p - χ p • v‖ ≤ 1 + ‖v‖ := by
      refine (norm_sub_le _ _).trans (add_le_add (dist_eq_norm (s p) (s' p) ▸ h₁.le) ?_)
      rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
    have h₄ : ‖Q p (s p)‖ ≤ (C + 1) * (1 + ‖v‖) := h₂ ▸ (Q p).le_of_opNorm_le_of_le hQn h₃
    have h₅ : ‖Q p (s p) - s p‖ ≤ 1 / 2 * ‖s p‖ := by
      have h₆ : Q p (s p) - s p = (Q p - q p) (s p) := by
        change _ = Q p (s p) - q p (s p)
        rw [hqs p hp]
      rw [h₆]
      exact (Q p - q p).le_of_opNorm_le (dist_eq_norm (Q p) (q p) ▸ (hQq p hp).le) _
    have h₇ := norm_le_norm_add_norm_sub (Q p (s p)) (s p)
    linarith

end Regular

end TopComb.BaseBordism
