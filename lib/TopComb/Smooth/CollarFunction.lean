module

public import TopComb.Smooth.WhitneyEven
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Collars from boundary defining functions

Let `w(y, s)`, `s ≥ 0`, be a smooth function that vanishes for `s = 0` and has a positive derivative
in `s` there. The equation `w(y, S(y, τ)) = exp(-2/τ)` has a solution `S` that is smooth also at
`τ = 0`, and which can be continued by `S(y, τ) = τ` away from the boundary. The map
`(y, τ) ↦ (y, S(y, τ))` carries a smooth structure in which each map that preserves `w` preserves
the coordinate `τ` near the boundary and is a product for `τ ≤ 0`. So an invariant function `w`
gives an invariant collar. The function `w` is given by `V(r, y) = w(y, r²)`, which is smooth for
all real `r` if `w` is smooth on the half-space.

* `TopComb.exists_collarFunction`: existence of `S`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology TopComb.Whitney

open scoped ContDiff

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Implicit functions of one real variable**: smoothness of a function `R` that satisfies
`G(R(ρ, y), y) = ρ` near a point, if it is the only solution near its value. -/
theorem contDiffAt_of_forall_eq {G : ℝ × E → ℝ} {R : ℝ × E → ℝ} {p : ℝ × E}
    (hG : ContDiffAt ℝ ∞ G (R p, p.2)) (hG' : 0 < fderiv ℝ G (R p, p.2) (1, 0))
    (hp : G (R p, p.2) = p.1) {N : Set ℝ} (hN : N ∈ 𝓝 (R p))
    (hu : ∀ᶠ q in 𝓝 p, ∀ r ∈ N, G (r, q.2) = q.1 → r = R q) : ContDiffAt ℝ ∞ R p := by
  set z : ℝ × E := (R p, p.2) with hz
  set a := fderiv ℝ G z (1, 0) with ha
  have hs : ∀ v : ℝ × E, fderiv ℝ G z v = v.1 * a + fderiv ℝ G z (0, v.2) := fun v => by
    rw [ha, ← smul_eq_mul, ← map_smul, ← map_add]
    simp
  let Φ : ℝ × E → ℝ × E := fun q => (G q, q.2)
  have hΦ : ContDiffAt ℝ ∞ Φ z := hG.prodMk contDiffAt_snd
  let L : (ℝ × E) ≃L[ℝ] ℝ × E := ContinuousLinearEquiv.equivOfInverse
    ((fderiv ℝ G z).prod (ContinuousLinearMap.snd ℝ ℝ E))
    ((a⁻¹ • (ContinuousLinearMap.fst ℝ ℝ E - (fderiv ℝ G z).comp
      ((ContinuousLinearMap.inr ℝ ℝ E).comp (ContinuousLinearMap.snd ℝ ℝ E)))).prod
      (ContinuousLinearMap.snd ℝ ℝ E))
    (fun v => by
      refine Prod.ext ?_ rfl
      change a⁻¹ * (fderiv ℝ G z v - fderiv ℝ G z (0, v.2)) = v.1
      rw [hs v]
      field_simp
      ring)
    (fun v => by
      refine Prod.ext ?_ rfl
      change fderiv ℝ G z (a⁻¹ * (v.1 - fderiv ℝ G z (0, v.2)), v.2) = v.1
      rw [hs]
      field_simp
      ring)
  have hL : HasFDerivAt Φ (L : ℝ × E →L[ℝ] ℝ × E) z :=
    (hG.differentiableAt (by simp)).hasFDerivAt.prodMk hasFDerivAt_snd
  let e := hΦ.toOpenPartialHomeomorph Φ hL (by simp)
  have hze : z ∈ e.source := hΦ.mem_toOpenPartialHomeomorph_source hL (by simp)
  have hΦz : Φ z = p := Prod.ext hp rfl
  have hpt : p ∈ e.target := by
    have h1 := hΦ.image_mem_toOpenPartialHomeomorph_target hL (by simp)
    rwa [hΦz] at h1
  have hzp : e.symm p = z := by
    have h1 := e.left_inv hze
    rwa [show e z = p from hΦz] at h1
  have h1 : ContDiffAt ℝ ∞ e.symm p := e.contDiffAt_symm hpt (f₀' := L)
    (by rw [hzp]; exact hL) (by rw [hzp]; exact hΦ)
  refine (contDiffAt_fst.comp p h1).congr_of_eventuallyEq ?_
  have hc : Tendsto (fun q => (e.symm q).1) (𝓝 p) (𝓝 (R p)) := by
    have h2 := (continuous_fst.tendsto _).comp h1.continuousAt.tendsto
    rwa [hzp] at h2
  filter_upwards [hu, hc hN, e.open_target.mem_nhds hpt] with q hq hq' hqt
  have h3 : Φ (e.symm q) = q := e.right_inv hqt
  have h4 : (Φ (e.symm q)).2 = q.2 := congrArg (fun q : ℝ × E => q.2) h3
  refine (hq _ hq' ?_).symm
  rw [← h4]
  exact congrArg (fun q : ℝ × E => q.1) h3

theorem expNegInvGlue_sq_lt {t : ℝ} (ht : 0 < t) :
    expNegInvGlue t ^ 2 < t * expNegInvGlue t := by
  have h0 := expNegInvGlue.pos_of_pos ht
  have h1 : expNegInvGlue t < t := by
    rw [expNegInvGlue, ite_eq_right ht.not_ge, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) ht]
    linarith [Real.add_one_le_exp t⁻¹]
  nlinarith

theorem exists_hasDerivAt_expNegInvGlue {t : ℝ} (ht : 0 < t) :
    ∃ d, 0 < d ∧ HasDerivAt expNegInvGlue d t := by
  have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t⁻¹)) (Real.exp (-t⁻¹) * -(-(t ^ 2)⁻¹)) t :=
    (hasDerivAt_inv ht.ne').neg.exp
  refine ⟨_, by rw [neg_neg]; positivity, h1.congr_of_eventuallyEq ?_⟩
  filter_upwards [lt_mem_nhds ht] with s hs
  rw [expNegInvGlue, ite_eq_right hs.not_ge]

/-- **Collars from boundary defining functions.** Let `K` be compact and let `V(r, y)` be smooth,
even in `r` and zero for `r = 0`, with `V(r, y) = r² W(r, y)` and `W(0, y) > 0` for `y ∈ K`. Then
there are a function `S(y, τ)`, smooth at the points with `y ∈ K`, and `ε, δ > 0`, such that for
`y ∈ K`

* `S(y, τ) = 0` for `τ ≤ 0`, `S(y, τ) = τ` for `τ ≥ ε₀`, and `S(y, ·)` has a positive derivative
  for `τ > 0`;
* `S(y, τ) < δ` and `V(√S(y, τ), y) = exp(-1/τ)²` for `0 < τ < ε`;
* `V(√s, y)` is injective in `s` for `0 < s < δ`. -/
theorem exists_collarFunction {K : Set E} (hK : IsCompact K) {V : ℝ × E → ℝ}
    (hV : ContDiff ℝ ∞ V) (he : IsEvenX V) (h0 : ∀ y, V (0, y) = 0)
    (hq : ∀ y ∈ K, 0 < evenQuot V (0, y)) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ (S : E × ℝ → ℝ) (ε δ : ℝ), 0 < ε ∧ ε < ε₀ ∧ 0 < δ ∧ ∀ y ∈ K,
      (∀ t, ContDiffAt ℝ ∞ S (y, t)) ∧ (∀ t ≤ 0, S (y, t) = 0) ∧ (∀ t, ε₀ ≤ t → S (y, t) = t) ∧
      (∀ t, 0 < t → ∃ d, 0 < d ∧ HasDerivAt (fun t => S (y, t)) d t) ∧
      (∀ t, 0 < t → t < ε → S (y, t) < δ ∧ V (√(S (y, t)), y) = expNegInvGlue t ^ 2) ∧
      ∀ s s', 0 < s → s < δ → 0 < s' → s' < δ → V (√s, y) = V (√s', y) → s = s' := by
  have hQ := contDiff_evenQuot hV
  have hVQ : ∀ p : ℝ × E, V p = p.1 ^ 2 * evenQuot V p := fun p => by
    rw [evenQuot_spec hV he p, h0, zero_add, smul_eq_mul]
  obtain ⟨q₀, hq₀, hqK⟩ := hK.exists_forall_le' (f := fun y => evenQuot V (0, y))
    (hQ.continuous.comp (by fun_prop)).continuousOn hq
  -- The square root of `V`.
  set G : ℝ × E → ℝ := fun p => p.1 * √(evenQuot V p) with hGdef
  have hG : ∀ p, 0 < evenQuot V p → ContDiffAt ℝ ∞ G p := fun p hp =>
    contDiffAt_fst.mul (hQ.contDiffAt.sqrt hp.ne')
  have hGV : ∀ p, 0 < evenQuot V p → G p ^ 2 = V p := fun p hp => by
    rw [hVQ, hGdef, mul_pow, Real.sq_sqrt hp.le]
  let O : Set (ℝ × E) := {p | q₀ / 2 < evenQuot V p}
  have hO : IsOpen O := isOpen_lt continuous_const hQ.continuous
  have hOp : ∀ p ∈ O, 0 < evenQuot V p := fun p hp => (half_pos hq₀).trans hp
  have hcd : ContinuousOn (fun p => fderiv ℝ G p (1, 0)) O := fun p hp =>
    ((((hG p (hOp p hp)).fderiv_right (m := 0) (by simp)).continuousAt).clm_apply
      continuousAt_const).continuousWithinAt
  let W : Set (ℝ × E) := O ∩ (fun p => fderiv ℝ G p (1, 0)) ⁻¹' Ioi 0
  have hW : IsOpen W := hcd.isOpen_inter_preimage hO isOpen_Ioi
  have hline : ∀ (r : ℝ) (y : E), 0 < evenQuot V (r, y) →
      HasDerivAt (fun r => G (r, y)) (fderiv ℝ G (r, y) (1, 0)) r := fun r y hp =>
    ((hG _ hp).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r (f := fun r => (r, y))
      ((hasDerivAt_id r).prodMk (hasDerivAt_const r y))
  have hKW : ({0} : Set ℝ) ×ˢ K ⊆ W := by
    rintro ⟨r, y⟩ ⟨rfl, hy⟩
    have hyO : ((0 : ℝ), y) ∈ O := (half_lt_self hq₀).trans_le (hqK y hy)
    refine ⟨hyO, ?_⟩
    have h1 := hline 0 y (hOp _ hyO)
    have h2 : HasDerivAt (fun r : ℝ => G (r, y)) (√(evenQuot V (0, y))) 0 := by
      have h3 : HasDerivAt (fun r : ℝ => √(evenQuot V (r, y))) _ 0 :=
        ((((hQ.contDiffAt (x := ((0 : ℝ), y))).sqrt (hOp _ hyO).ne').differentiableAt
          (by simp)).comp (0 : ℝ) (f := fun r : ℝ => (r, y)) (by fun_prop)).hasDerivAt
      have h4 := (hasDerivAt_id (0 : ℝ)).mul h3
      rw [id, zero_mul, add_zero, one_mul] at h4
      exact h4
    change 0 < fderiv ℝ G (0, y) (1, 0)
    rw [h1.unique h2]
    exact Real.sqrt_pos.2 (hOp _ hyO)
  obtain ⟨A, U, hA, hU, hA0, hKU, hAU⟩ := generalized_tube_lemma isCompact_singleton hK hW hKW
  obtain ⟨δ', hδ', hδA⟩ := Metric.isOpen_iff.1 hA 0 (hA0 rfl)
  set δ := δ' / 2 with hδdef
  have hδ : 0 < δ := half_pos hδ'
  have hmem : ∀ r ∈ Icc (-δ) δ, ∀ y ∈ U, (r, y) ∈ W := fun r hr y hy => hAU ⟨hδA (by
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    exact (abs_le.2 hr).trans_lt (half_lt_self hδ')), hy⟩
  have hmono : ∀ y ∈ U, StrictMonoOn (fun r => G (r, y)) (Icc (-δ) δ) := fun y hy =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun r hr => (hline r y (hOp _ (hmem r hr y hy).1)).continuousAt.continuousWithinAt)
      fun r hr => by
        have hr' := hmem r (interior_subset hr) y hy
        rw [(hline r y (hOp _ hr'.1)).deriv]
        exact hr'.2
  set c := √(q₀ / 2) with hc
  have hc0 : 0 < c := Real.sqrt_pos.2 (half_pos hq₀)
  have hcQ : ∀ p ∈ O, c ≤ √(evenQuot V p) := fun p hp => Real.sqrt_le_sqrt (le_of_lt hp)
  -- The inverse function of `G`.
  have hex : ∀ ρ ∈ Ioo (-(δ * c)) (δ * c), ∀ y ∈ U, ∃ r ∈ Ioo (-δ) δ, G (r, y) = ρ :=
    fun ρ hρ y hy => by
      have h1 : δ * c ≤ G (δ, y) :=
        mul_le_mul_of_nonneg_left (hcQ _ (hmem δ (right_mem_Icc.2 (by linarith)) y hy).1) hδ.le
      have h2 : G (-δ, y) ≤ -(δ * c) := by
        have := mul_le_mul_of_nonneg_left
          (hcQ _ (hmem (-δ) (left_mem_Icc.2 (by linarith)) y hy).1) hδ.le
        change -δ * _ ≤ _
        linarith
      exact intermediate_value_Ioo (by linarith)
        (fun r hr => (hline r y (hOp _ (hmem r hr y hy).1)).continuousAt.continuousWithinAt)
        ⟨h2.trans_lt hρ.1, hρ.2.trans_le h1⟩
  classical
  let R : ℝ × E → ℝ := fun p =>
    if h : ∃ r ∈ Ioo (-δ) δ, G (r, p.2) = p.1 then h.choose else 0
  have hR : ∀ ρ ∈ Ioo (-(δ * c)) (δ * c), ∀ y ∈ U,
      R (ρ, y) ∈ Ioo (-δ) δ ∧ G (R (ρ, y), y) = ρ := fun ρ hρ y hy => by
    have h := hex ρ hρ y hy
    rw [show R (ρ, y) = h.choose from dite_eq_left h]
    exact h.choose_spec
  have hRu : ∀ ρ ∈ Ioo (-(δ * c)) (δ * c), ∀ y ∈ U, ∀ r ∈ Ioo (-δ) δ, G (r, y) = ρ →
      r = R (ρ, y) := fun ρ hρ y hy r hr h =>
    (hmono y hy).injOn (Ioo_subset_Icc_self hr) (Ioo_subset_Icc_self (hR ρ hρ y hy).1)
      (h.trans (hR ρ hρ y hy).2.symm)
  have hRs : ∀ ρ ∈ Ioo (-(δ * c)) (δ * c), ∀ y ∈ U, ContDiffAt ℝ ∞ R (ρ, y) := fun ρ hρ y hy => by
    have h1 := hmem _ (Ioo_subset_Icc_self (hR ρ hρ y hy).1) y hy
    refine contDiffAt_of_forall_eq (p := (ρ, y)) (hG _ (hOp _ h1.1)) h1.2 (hR ρ hρ y hy).2
      (isOpen_Ioo.mem_nhds (hR ρ hρ y hy).1) ?_
    filter_upwards [(isOpen_Ioo.prod hU).mem_nhds (show (ρ, y) ∈ _ from ⟨hρ, hy⟩)] with q hq r hr h
    exact hRu q.1 hq.1 q.2 hq.2 r hr h
  have hcδ : 0 < δ * c := mul_pos hδ hc0
  have hR0 : ∀ y ∈ U, R (0, y) = 0 := fun y hy =>
    (hRu 0 ⟨by linarith, hcδ⟩ y hy 0 ⟨by linarith, hδ⟩ (zero_mul _)).symm
  have hRpos : ∀ ρ ∈ Ioo 0 (δ * c), ∀ y ∈ U, 0 < R (ρ, y) := fun ρ hρ y hy => by
    have h1 := (hR ρ ⟨by linarith [hρ.1], hρ.2⟩ y hy).2
    by_contra h
    exact hρ.1.not_ge (h1 ▸ mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (Real.sqrt_nonneg _))
  -- The positive number `ε₁` bounds the part in which the equation is solved.
  have hη : Tendsto expNegInvGlue (𝓝 0) (𝓝 0) := by
    simpa [expNegInvGlue.zero] using (expNegInvGlue.contDiff (n := 0)).continuous.tendsto 0
  obtain ⟨ε₁, hε₁, hε₁'⟩ := Metric.eventually_nhds_iff.1
    (hη.eventually (gt_mem_nhds (lt_min hcδ (half_pos hq₀))))
  set ε := min ε₁ ε₀ / 2 with hεdef
  have hm : 0 < min ε₁ ε₀ := lt_min hε₁ hε₀
  have hε : 0 < ε := half_pos hm
  have hη' : ∀ t < ε₁, expNegInvGlue t < min (δ * c) (q₀ / 2) := fun t ht => by
    rcases le_or_gt t 0 with h | h
    · rw [expNegInvGlue.zero_of_nonpos h]
      exact lt_min hcδ (half_pos hq₀)
    · exact hε₁' (by rwa [Real.dist_eq, sub_zero, abs_of_pos h])
  have hηI : ∀ t < ε₁, expNegInvGlue t ∈ Ioo (-(δ * c)) (δ * c) := fun t ht =>
    ⟨by linarith [expNegInvGlue.nonneg t], (hη' t ht).trans_le (min_le_left _ _)⟩
  let l : ℝ → ℝ := fun t => Real.smoothTransition ((t - ε) / (ε / 2))
  have hl : ContDiff ℝ ∞ l := Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)
  have hl0 : ∀ t ≤ ε, l t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hl1 : ∀ t, 3 / 2 * ε ≤ t → l t = 1 := fun t ht => Real.smoothTransition.one_of_one_le
    ((one_le_div (by linarith)).2 (by linarith))
  have hlm : Monotone l := fun t t' h => Real.smoothTransition.monotone (by gcongr)
  have h2ε : 2 * ε ≤ ε₁ := by rw [hεdef]; linarith [min_le_left ε₁ ε₀]
  have h2ε' : 2 * ε ≤ ε₀ := by rw [hεdef]; linarith [min_le_right ε₁ ε₀]
  let S₀ : E × ℝ → ℝ := fun p => R (expNegInvGlue p.2, p.1) ^ 2
  let S : E × ℝ → ℝ := fun p => (1 - l p.2) * S₀ p + l p.2 * p.2
  have hS₀ : ∀ y ∈ U, ∀ t < ε₁, ContDiffAt ℝ ∞ S₀ (y, t) := fun y hy t ht =>
    ((hRs _ (hηI t ht) y hy).comp (y, t) (f := fun p : E × ℝ => (expNegInvGlue p.2, p.1))
      ((expNegInvGlue.contDiff.comp contDiff_snd).prodMk contDiff_fst).contDiffAt).pow 2
  have hS1 : ∀ (y : E) (t : ℝ), 3 / 2 * ε ≤ t → S (y, t) = t := fun y t ht => by
    simp [S, hl1 t ht]
  have hSl : ∀ (y : E) (t : ℝ), t ≤ ε → S (y, t) = S₀ (y, t) := fun y t ht => by
    simp [S, hl0 t ht]
  refine ⟨S, ε, δ ^ 2, hε, by linarith, by positivity, fun y hy => ?_⟩
  have hyU := hKU hy
  refine ⟨fun t => ?_, fun t ht => ?_, fun t ht => hS1 y t (by linarith), fun t ht => ?_,
    fun t ht ht' => ?_, fun s s' hs hs' ht ht' h => ?_⟩
  · rcases lt_or_ge t ε₁ with h | h
    · have hl' : ContDiffAt ℝ ∞ (fun p : E × ℝ => l p.2) (y, t) :=
        (hl.comp contDiff_snd).contDiffAt
      exact ((contDiffAt_const.sub hl').mul (hS₀ y hyU t h)).add (hl'.mul contDiffAt_snd)
    · refine (contDiffAt_snd (𝕜 := ℝ) (E := E) (F := ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
        (show 3 / 2 * ε < ((y, t) : E × ℝ).2 by change _ < t; linarith)] with p hp
      exact hS1 p.1 p.2 (le_of_lt hp)
  · rw [hSl y t (by linarith)]
    simp only [S₀, expNegInvGlue.zero_of_nonpos ht, hR0 y hyU]
    norm_num
  · rcases lt_or_ge t ε₁ with h | h
    · -- The derivative of the solution is positive.
      set ρ := expNegInvGlue t with hρ
      have hρ0 : 0 < ρ := expNegInvGlue.pos_of_pos ht
      have hρI := hηI t h
      have hr0 := hRpos ρ ⟨hρ0, hρI.2⟩ y hyU
      have hrW := hmem _ (Ioo_subset_Icc_self (hR ρ hρI y hyU).1) y hyU
      have hRd : HasDerivAt (fun ρ => R (ρ, y)) (deriv (fun ρ => R (ρ, y)) ρ) ρ :=
        (((hRs ρ hρI y hyU).differentiableAt (by simp)).comp ρ (f := fun ρ : ℝ => (ρ, y))
          (by fun_prop)).hasDerivAt
      have hRd' : 0 < deriv (fun ρ => R (ρ, y)) ρ := by
        have h1 := HasDerivAt.comp (h₂ := fun r => G (r, y)) ρ (hline _ y (hOp _ hrW.1)) hRd
        have h2 : HasDerivAt ((fun r => G (r, y)) ∘ fun ρ => R (ρ, y)) 1 ρ := by
          refine (hasDerivAt_id ρ).congr_of_eventuallyEq ?_
          filter_upwards [isOpen_Ioo.mem_nhds hρI] with ρ' hρ' using (hR ρ' hρ' y hyU).2
        have h3 := h1.unique h2
        exact pos_of_mul_pos_right (one_pos.trans_eq h3.symm) (le_of_lt hrW.2)
      obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_expNegInvGlue ht
      have h1 : HasDerivAt (fun t => S₀ (y, t)) _ t :=
        (HasDerivAt.comp (h₂ := fun ρ => R (ρ, y)) t hRd hd').pow 2
      have h2 : S₀ (y, t) ≤ t := by
        have h3 := (hcQ _ hrW.1)
        have h4 : R (ρ, y) * c ≤ ρ :=
          (mul_le_mul_of_nonneg_left h3 hr0.le).trans_eq (hR ρ hρI y hyU).2
        have h5 : (R (ρ, y) * c) ^ 2 ≤ ρ ^ 2 := by gcongr
        rw [mul_pow, hc, Real.sq_sqrt (half_pos hq₀).le] at h5
        have h6 : ρ ^ 2 ≤ t * (q₀ / 2) := (expNegInvGlue_sq_lt ht).le.trans
          (mul_le_mul_of_nonneg_left ((hη' t h).trans_le (min_le_right _ _)).le ht.le)
        exact le_of_mul_le_mul_right (h5.trans h6) (half_pos hq₀)
      have hld := (hl.differentiable (by simp) t).hasDerivAt
      refine ⟨_, ?_, (((hasDerivAt_const t (1 : ℝ)).sub hld).mul h1).add
        (hld.mul (hasDerivAt_id t))⟩
      have h3 : 0 ≤ deriv l t := hlm.deriv_nonneg
      have h4 : 0 ≤ l t := Real.smoothTransition.nonneg _
      have h5 : l t ≤ 1 := Real.smoothTransition.le_one _
      set D := (2 : ℕ) * R (ρ, y) ^ (2 - 1) * (deriv (fun ρ => R (ρ, y)) ρ * d) with hD
      have h6 : 0 < D := by positivity
      have h7 : 0 ≤ deriv l t * (t - S₀ (y, t)) := mul_nonneg h3 (by linarith)
      have h8 : 0 < (1 - l t) * D + l t := by
        rcases h4.eq_or_lt with h | h
        · rw [← h]; linarith
        · nlinarith [mul_nonneg (sub_nonneg.2 h5) h6.le]
      change 0 < (0 - deriv l t) * S₀ (y, t) + (1 - l t) * D + (deriv l t * t + l t * 1)
      linarith
    · refine ⟨1, one_pos, (hasDerivAt_id t).congr_of_eventuallyEq ?_⟩
      filter_upwards [lt_mem_nhds (show 3 / 2 * ε < t by linarith)] with t' ht'
      exact hS1 y t' ht'.le
  · have hρI := hηI t (by linarith)
    have h1 := hR _ hρI y hyU
    have h2 := hRpos _ ⟨expNegInvGlue.pos_of_pos ht, hρI.2⟩ y hyU
    have h3 := hmem _ (Ioo_subset_Icc_self h1.1) y hyU
    rw [hSl y t ht'.le]
    refine ⟨pow_lt_pow_left₀ h1.1.2 h2.le two_ne_zero, ?_⟩
    rw [show √(S₀ (y, t)) = _ from Real.sqrt_sq h2.le, ← hGV _ (hOp _ h3.1), h1.2]
  · have hI : ∀ s, 0 < s → s < δ ^ 2 → √s ∈ Ioo 0 δ := fun s hs hs' =>
      ⟨Real.sqrt_pos.2 hs, (Real.sqrt_lt' hδ).2 hs'⟩
    have h1 := hI s hs hs'
    have h2 := hI s' ht ht'
    have hO1 := hmem _ ⟨by linarith [h1.1], h1.2.le⟩ y hyU
    have hO2 := hmem _ ⟨by linarith [h2.1], h2.2.le⟩ y hyU
    rw [← hGV _ (hOp _ hO1.1), ← hGV _ (hOp _ hO2.1)] at h
    have h3 := (pow_left_inj₀ (mul_nonneg h1.1.le (Real.sqrt_nonneg _))
      (mul_nonneg h2.1.le (Real.sqrt_nonneg _)) two_ne_zero).1 h
    have h4 := (hmono y hyU).injOn ⟨by linarith [h1.1], h1.2.le⟩ ⟨by linarith [h2.1], h2.2.le⟩ h3
    exact (Real.sqrt_inj hs.le ht.le).1 h4

end TopComb
