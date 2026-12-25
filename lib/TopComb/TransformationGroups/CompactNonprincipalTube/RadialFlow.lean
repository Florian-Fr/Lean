module

public import TopComb.TransformationGroups.CompactNonprincipalTube.RadialField
public import TopComb.TransformationGroups.NonprincipalTube.EndPoint

/-!
# Flow lines of the normalized gradient field of a radial function

Let `f` be a radial function on `N` below the level `c₁` (`IsRadialFunction`). The normalized
gradient field agrees on the part of `N` with `ε ≤ f ≤ c₁` with a smooth field with compact support
(`exists_cutoffField`), whose flow preserves `N` and along which `f` grows exponentially
(`CutoffField.flow_spec`). The flows for different `ε` agree where they follow the normalized
gradient field. They define the flow lines `Φ z s` of this field for `z ∈ N`, `0 < f(z) ≤ c₁` and
all `s` with `f(z) eˢ ≤ c₁` (`exists_isFlowLines`), with `f(Φ z s) = f(z) eˢ`. By uniqueness they
are equivariant.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Metric TopComb.NonprincipalTube
open scoped ContDiff RealInnerProductSpace NNReal

namespace TopComb.CompactNonprincipalTube

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {ρ : G →* (V ≃L[ℝ] V)} (f : V → ℝ) {a : V → ℝ} (R : V → V)

/-- A smooth field with compact support that is a multiple with a factor in `[0,1]` of the
normalized gradient field, and equal to it on `N` where `ε ≤ f ≤ c₁`. -/
structure CutoffField (N W : Set V) (c₁ ε : ℝ) where
  /-- The field. -/
  toFun : V → V
  /-- The factor of the normalized gradient field. -/
  factor : V → ℝ
  /-- A Lipschitz constant of the field. -/
  lip : ℝ≥0
  lipschitz : LipschitzWith lip toFun
  contDiff : ContDiff ℝ ∞ toFun
  eq_smul : ∀ z, toFun z = factor z • radialField f R z
  factor_mem : ∀ z, factor z ∈ Icc (0 : ℝ) 1
  mem_of_factor_ne_zero : ∀ z, factor z ≠ 0 → z ∈ regularSet f R W
  factor_eq_one : ∀ y ∈ N, ε ≤ f y → f y ≤ c₁ → factor y = 1

variable {f R} {N W : Set V}

/-- **Existence of the cut-off fields.** -/
theorem exists_cutoffField {c₁ : ℝ} (hf : IsRadialFunction ρ f a R N c₁)
    (h : InvariantRetraction ρ N W R) {ε : ℝ} (hε : 0 < ε) :
    Nonempty (CutoffField f R N W c₁ ε) := by
  have hΩ : IsOpen (regularSet f R W) := hf.isOpen_regularSet h
  let S : Set V := N ∩ f ⁻¹' Icc ε c₁
  have hScl : IsClosed S := h.isCompact.isClosed.inter (isClosed_Icc.preimage hf.continuous)
  have hS : IsCompact S := h.isCompact.of_isClosed_subset hScl inter_subset_left
  have hSΩ : S ⊆ regularSet f R W := fun y hy =>
    hf.mem_regularSet h ⟨hy.1, hε.trans_le hy.2.1, hy.2.2⟩
  obtain ⟨U, hU, hSU, hUΩ, hUc⟩ := exists_open_between_and_isCompact_closure hS hΩ hSΩ
  obtain ⟨χ, hχ, hχr, hχs, hχ1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hU hScl hSU
  let v : V → V := fun z => χ z • radialField f R z
  have hχK : ∀ z ∉ closure U, χ z = 0 := fun z hz => by
    by_contra h0
    exact hz (subset_closure (hχs ▸ h0))
  have hvK : ∀ z ∉ closure U, v z = 0 := fun z hz => by
    simp only [v, hχK z hz, zero_smul]
  have hv : ContDiff ℝ ∞ v := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ closure U
    · exact hχ.contDiffAt.smul
        ((hf.contDiffOn_radialField h).contDiffAt (hΩ.mem_nhds (hUΩ hz)))
    · refine contDiffAt_const (c := (0 : V)) |>.congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hz] with w hw using hvK w hw
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (HasCompactSupport.intro hUc hvK)
    hv (by simp)
  refine ⟨⟨v, χ, L, hL, hv, fun _ => rfl, fun z => hχr (mem_range_self _), fun z hz => hUΩ ?_,
    fun y hy h1 h2 => (hχ1 y).mp ⟨hy, h1, h2⟩⟩⟩
  by_contra h0
  exact hz (hχK z h0)

namespace CutoffField

variable {c₁ ε : ℝ} (v : CutoffField f R N W c₁ ε)

/-- The flow of a cut-off field. -/
def flow (z : V) (s : ℝ) : V := ODE.globalSolution v.toFun v.lipschitz z s

theorem flow_zero (z : V) : v.flow z 0 = z := ODE.globalSolution_zero _ _ _

theorem hasDerivAt_flow (z : V) (s : ℝ) : HasDerivAt (v.flow z) (v.toFun (v.flow z s)) s :=
  ODE.hasDerivAt_globalSolution _ _ _ _

theorem contDiff_flow : ContDiff ℝ ∞ (fun p : V × ℝ => v.flow p.1 p.2) :=
  ODE.contDiff_globalSolution (n := ⊤) v.toFun v.lipschitz (by simpa using v.contDiff)

theorem fderiv_toFun (h : InvariantRetraction ρ N W R) {y : V} (hy : y ∈ N) :
    fderiv ℝ R y (v.toFun y) = v.toFun y := by
  rw [v.eq_smul, _root_.map_smul, fderiv_radialField h hy]

/-- The flow preserves the submanifold `N`, since the field is tangent to it. -/
theorem flow_mem (h : InvariantRetraction ρ N W R) {z : V} (hz : z ∈ N) (s : ℝ) :
    v.flow z s ∈ N := by
  have hcont : Continuous (v.flow z) :=
    continuous_iff_continuousAt.mpr fun t => (v.hasDerivAt_flow z t).continuousAt
  have hcl : IsClosed (v.flow z ⁻¹' N) := h.isCompact.isClosed.preimage hcont
  have hop : IsOpen (v.flow z ⁻¹' N) := by
    rw [isOpen_iff_mem_nhds]
    intro t₀ ht₀
    set p := v.flow z t₀ with hp
    have hpN : p ∈ N := ht₀
    have hpW := h.subset hpN
    -- the normal part of the field is Lipschitz near `p` and vanishes on `N`
    let w : V → V := fun y => v.toFun y - fderiv ℝ R y (v.toFun y)
    have hw : ContDiffAt ℝ 1 w p := by
      have h1 : ContDiffAt ℝ 1 (fderiv ℝ R) p :=
        ((h.smooth.fderiv_of_isOpen (m := ∞) h.isOpen (by simp)).contDiffAt
          (h.isOpen.mem_nhds hpW)).of_le (by simp)
      have h2 : ContDiffAt ℝ 1 v.toFun p := v.contDiff.contDiffAt.of_le (by simp)
      exact h2.sub (h1.clm_apply h2)
    have hw0 : ∀ y ∈ N, w y = 0 := fun y hy => sub_eq_zero.mpr (v.fderiv_toFun h hy).symm
    obtain ⟨K, t, ht, hK⟩ := hw.exists_lipschitzOnWith
    have hR : ContinuousAt R p := (h.differentiableAt hpW).continuousAt
    have hRt : R ⁻¹' t ∈ 𝓝 p := hR.preimage_mem_nhds (by rwa [h.fixed p hpN])
    have h1 : v.flow z ⁻¹' (t ∩ R ⁻¹' t ∩ W) ∈ 𝓝 t₀ :=
      hcont.continuousAt.preimage_mem_nhds
        (inter_mem (inter_mem ht hRt) (h.isOpen.mem_nhds hpW))
    obtain ⟨η, hη, hηt⟩ := Metric.mem_nhds_iff.mp h1
    let e : ℝ → V := fun r => v.flow z r - R (v.flow z r)
    have hsub : Icc (t₀ - η / 2) (t₀ + η / 2) ⊆ ball t₀ η := fun r hr => by
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have h2 : ∀ r ∈ Icc (t₀ - η / 2) (t₀ + η / 2), HasDerivWithinAt e (w (v.flow z r))
        (Icc (t₀ - η / 2) (t₀ + η / 2)) r := by
      intro r hr
      have h3 := hηt (hsub hr)
      have h4 := v.hasDerivAt_flow z r
      exact (h4.sub ((h.differentiableAt h3.2).hasFDerivAt.comp_hasDerivAt r h4)).hasDerivWithinAt
    have h3 : ∀ r ∈ Icc (t₀ - η / 2) (t₀ + η / 2), ‖w (v.flow z r)‖ ≤ K * ‖e r‖ := by
      intro r hr
      have h4 := hηt (hsub hr)
      have h5 := hK.norm_sub_le h4.1.1 h4.1.2
      rwa [hw0 _ (h.mapsTo h4.2), sub_zero] at h5
    have h4 := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc h2 h3
      (c := t₀) ⟨by linarith, by linarith⟩ (by
        change p - R p = 0
        rw [h.fixed p hpN, sub_self])
    filter_upwards [Icc_mem_nhds (show t₀ - η / 2 < t₀ by linarith)
      (show t₀ < t₀ + η / 2 by linarith)] with r hr
    have h5 := h4 r hr
    have h6 := h.mapsTo (hηt (hsub hr)).2
    rwa [← sub_eq_zero.mp h5] at h6
  have huniv := (show IsClopen (v.flow z ⁻¹' N) from ⟨hcl, hop⟩).eq_univ
    ⟨0, by rwa [mem_preimage, v.flow_zero]⟩
  exact huniv.symm.subset (mem_univ s)

/-- A zero of the field is a stationary point of the flow. -/
theorem flow_eq_of_toFun_eq_zero {z : V} {s : ℝ} (h0 : v.toFun (v.flow z s) = 0) (t : ℝ) :
    v.flow z t = v.flow z s := by
  have h1 : ∀ r, HasDerivAt (fun _ : ℝ => v.flow z s) (v.toFun (v.flow z s)) r := fun r => by
    rw [h0]
    exact hasDerivAt_const r _
  have h2 : v.flow (v.flow z s) (t - s) = v.flow z s :=
    (congrFun (ODE.eq_globalSolution v.toFun v.lipschitz h1) (t - s)).symm
  have h3 : v.flow (v.flow z s) (t - s) = v.flow z (s + (t - s)) :=
    (ODE.globalSolution_add _ _ z s (t - s)).symm
  rwa [h2, add_sub_cancel, eq_comm] at h3

variable (hf : IsRadialFunction ρ f a R N c₁) (h : InvariantRetraction ρ N W R)

include hf h

/-- The derivative of `f` along the flow lines. -/
theorem hasDerivAt_comp_flow {z : V} (hz : z ∈ N) (s : ℝ) :
    HasDerivAt (fun s => f (v.flow z s)) (v.factor (v.flow z s) * f (v.flow z s)) s := by
  by_cases h0 : v.factor (v.flow z s) = 0
  · have h1 : (fun s => f (v.flow z s)) = fun _ => f (v.flow z s) := funext fun t =>
      congrArg f (v.flow_eq_of_toFun_eq_zero (by rw [v.eq_smul, h0, zero_smul]) t)
    rw [h0, zero_mul, h1]
    exact hasDerivAt_const s _
  · have h2 := v.mem_of_factor_ne_zero _ h0
    refine ((hf.hasFDerivAt h2.1.2).comp_hasDerivAt s (v.hasDerivAt_flow z s)).congr_deriv ?_
    rw [v.eq_smul, _root_.map_smul, smul_eq_mul,
      fderiv_apply_radialField h (v.flow_mem h hz s) h2.1.2 h2.2]

theorem monotone_comp_flow {z : V} (hz : z ∈ N) : Monotone fun s => f (v.flow z s) :=
  monotone_of_hasDerivAt_nonneg (fun s => v.hasDerivAt_comp_flow hf h hz s) fun _ =>
    mul_nonneg (v.factor_mem _).1 (hf.nonneg _)

theorem antitone_comp_flow_mul_exp {z : V} (hz : z ∈ N) :
    Antitone fun s => f (v.flow z s) * Real.exp (-s) := by
  refine antitone_of_hasDerivAt_nonpos (fun s => (v.hasDerivAt_comp_flow hf h hz s).mul
    (hasDerivAt_neg s).exp) fun s => ?_
  have h1 := mul_nonneg (mul_nonneg (sub_nonneg.mpr (v.factor_mem (v.flow z s)).2)
    (hf.nonneg (v.flow z s))) (Real.exp_pos (-s)).le
  change _ ≤ (0 : ℝ)
  nlinarith

/-- **Flow lines at positive levels.** As long as the values stay in `[ε, c₁]` the curve is a flow
line of the normalized gradient field in `N`, and `f` grows exponentially. -/
theorem flow_spec {z : V} (hz : z ∈ N) {s : ℝ}
    (h1 : ε ≤ f z) (h2 : f z ≤ c₁)
    (h3 : ε ≤ f z * Real.exp s)
    (h4 : f z * Real.exp s ≤ c₁) :
    ∀ r ∈ uIcc 0 s, f (v.flow z r) = f z * Real.exp r ∧
      v.toFun (v.flow z r) = radialField f R (v.flow z r) := by
  have h0 : 0 ≤ f z := hf.nonneg z
  have hm := v.monotone_comp_flow hf h hz
  have ha := v.antitone_comp_flow_mul_exp hf h hz
  have hexp : ∀ r : ℝ, Real.exp (-r) * Real.exp r = 1 := fun r => by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hrange : ∀ r ∈ uIcc 0 s, f (v.flow z r) ∈ Icc ε c₁ := by
    intro r hr
    rcases le_total 0 s with hs | hs
    · rw [uIcc_of_le hs] at hr
      have h5 := hm hr.1
      have h6 := ha hr.1
      simp only [v.flow_zero, neg_zero, Real.exp_zero, mul_one] at h5 h6
      refine ⟨h1.trans h5, ?_⟩
      have h7 := mul_le_mul_of_nonneg_right h6 (Real.exp_pos r).le
      rw [mul_assoc, hexp, mul_one] at h7
      exact h7.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hr.2) h0).trans h4)
    · rw [uIcc_of_ge hs] at hr
      have h5 := hm hr.2
      have h6 := ha hr.2
      simp only [v.flow_zero, neg_zero, Real.exp_zero, mul_one] at h5 h6
      refine ⟨?_, h5.trans h2⟩
      have h7 := mul_le_mul_of_nonneg_right h6 (Real.exp_pos r).le
      rw [mul_assoc, hexp, mul_one] at h7
      exact (h3.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hr.1) h0)).trans h7
  have hone : ∀ r ∈ uIcc 0 s, v.factor (v.flow z r) = 1 := fun r hr =>
    v.factor_eq_one _ (v.flow_mem h hz r) (hrange r hr).1 (hrange r hr).2
  intro r hr
  refine ⟨?_, by rw [v.eq_smul, hone r hr, one_smul]⟩
  have hder : ∀ t ∈ uIcc 0 s, HasDerivWithinAt (fun s => f (v.flow z s) * Real.exp (-s)) 0
      (uIcc 0 s) t := by
    intro t ht
    refine (((v.hasDerivAt_comp_flow hf h hz t).mul
      (hasDerivAt_neg t).exp).congr_deriv ?_).hasDerivWithinAt
    rw [hone t ht]
    ring
  have h5 := (convex_uIcc 0 s).norm_image_sub_le_of_norm_hasDerivWithin_le hder
    (C := 0) (fun _ _ => norm_zero.le) left_mem_uIcc hr
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero, v.flow_zero, neg_zero, Real.exp_zero,
    mul_one] at h5
  rw [← h5, mul_assoc, hexp, mul_one]

end CutoffField

/-- **Uniqueness of flow lines.** A curve in the region where the cut-off field equals the
normalized gradient field, and which solves the equation of this field, is a flow line of the
cut-off field. -/
theorem CutoffField.eq_flow {c₁ ε : ℝ} (v : CutoffField f R N W c₁ ε) {γ : ℝ → V} {s : ℝ}
    (hγ : ∀ r ∈ uIcc 0 s, HasDerivAt γ (radialField f R (γ r)) r)
    (hY : ∀ r ∈ uIcc 0 s, γ r ∈ N)
    (hf : ∀ r ∈ uIcc 0 s, f (γ r) ∈ Icc ε c₁) :
    ∀ r ∈ uIcc 0 s, γ r = v.flow (γ 0) r := by
  intro r hr
  have h1 : ∀ r ∈ uIcc 0 s, HasDerivWithinAt (fun r => γ r - v.flow (γ 0) r)
      (v.toFun (γ r) - v.toFun (v.flow (γ 0) r)) (uIcc 0 s) r := by
    intro r hr
    have h2 : v.toFun (γ r) = radialField f R (γ r) := by
      rw [v.eq_smul, v.factor_eq_one _ (hY r hr) (hf r hr).1 (hf r hr).2, one_smul]
    rw [h2]
    exact ((hγ r hr).sub (v.hasDerivAt_flow _ r)).hasDerivWithinAt
  have h2 := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc h1
    (fun r _ => v.lipschitz.norm_sub_le _ _) (c := 0) left_mem_uIcc
    (by simp only [v.flow_zero, sub_self]) r hr
  exact sub_eq_zero.mp h2

variable (ρ f R N) in
/-- The flow lines of the normalized gradient field in `N` below the level `c₁`. -/
structure IsFlowLines (c₁ : ℝ) (Φ : V → ℝ → V) : Prop where
  zero : ∀ z, Φ z 0 = z
  mem : ∀ z ∈ N, 0 < f z → f z ≤ c₁ →
    ∀ s, f z * Real.exp s ≤ c₁ → Φ z s ∈ N
  prod : ∀ z ∈ N, 0 < f z → f z ≤ c₁ →
    ∀ s, f z * Real.exp s ≤ c₁ →
      f (Φ z s) = f z * Real.exp s
  hasDerivAt : ∀ z ∈ N, 0 < f z →
    f z ≤ c₁ → ∀ s, f z * Real.exp s < c₁ →
      HasDerivAt (Φ z) (radialField f R (Φ z s)) s
  add : ∀ z ∈ N, 0 < f z → f z ≤ c₁ →
    ∀ s t, f z * Real.exp s ≤ c₁ →
      f z * Real.exp (s + t) ≤ c₁ → Φ (Φ z s) t = Φ z (s + t)
  smul : ∀ (n : G), ∀ z ∈ N,
    0 < f z → f z ≤ c₁ →
    ∀ s, f z * Real.exp s ≤ c₁ → Φ (ρ n z) s = ρ n (Φ z s)
  smooth : ∀ z ∈ N, 0 < f z → f z ≤ c₁ →
    ∀ s, f z * Real.exp s ≤ c₁ → ∃ Ψ : V × ℝ → V, ContDiff ℝ ∞ Ψ ∧
      ∀ᶠ p in 𝓝 (z, s), p.1 ∈ N → f p.1 ≤ c₁ →
        f p.1 * Real.exp p.2 ≤ c₁ → Φ p.1 p.2 = Ψ p

/-- **Existence of the flow lines.** -/
theorem exists_isFlowLines {c₁ : ℝ} (hf : IsRadialFunction ρ f a R N c₁)
    (h : InvariantRetraction ρ N W R) : ∃ Φ : V → ℝ → V, IsFlowLines ρ f R N c₁ Φ := by
  classical
  let v : ∀ ε : ℝ, 0 < ε → CutoffField f R N W c₁ ε := fun ε hε => (exists_cutoffField hf h hε).some
  have hmin : ∀ {z : V}, 0 < f z → ∀ s, 0 < min (f z) (f z * Real.exp s) := fun hz s =>
    lt_min hz (mul_pos hz (Real.exp_pos s))
  let Φ : V → ℝ → V := fun z s =>
    if hz : 0 < f z then (v _ (hmin hz s)).flow z s else z
  -- a flow line of one cut-off field satisfies the equation of the normalized gradient field
  have hsol : ∀ {ε : ℝ} (hε : 0 < ε) {z : V}, z ∈ N → ∀ {s : ℝ}, f z ∈ Icc ε c₁ →
      f z * Real.exp s ∈ Icc ε c₁ → ∀ r ∈ uIcc 0 s,
        HasDerivAt ((v ε hε).flow z) (radialField f R ((v ε hε).flow z r)) r ∧
        f ((v ε hε).flow z r) = f z * Real.exp r := by
    intro ε hε z hz s h1 h2 r hr
    obtain ⟨h3, h4⟩ := (v ε hε).flow_spec hf h hz h1.1 h1.2 h2.1 h2.2 r hr
    exact ⟨h4 ▸ (v ε hε).hasDerivAt_flow z r, h3⟩
  have hΦ : ∀ {ε : ℝ} (hε : 0 < ε) {z : V}, z ∈ N → ∀ {s : ℝ}, f z ∈ Icc ε c₁ →
      f z * Real.exp s ∈ Icc ε c₁ → Φ z s = (v ε hε).flow z s := by
    intro ε hε z hz s h1 h2
    have hz0 : 0 < f z := hε.trans_le h1.1
    have h3 : f z ∈ Icc (min (f z) (f z * Real.exp s)) c₁ := ⟨min_le_left _ _, h1.2⟩
    have h4 : f z * Real.exp s ∈ Icc (min (f z) (f z * Real.exp s)) c₁ := ⟨min_le_right _ _, h2.2⟩
    have h5 : Φ z s = (v _ (hmin hz0 s)).flow z s := dite_eq_left hz0
    have h6 := (v _ (hmin hz0 s)).eq_flow (γ := (v ε hε).flow z) (s := s)
      (fun r hr => (hsol hε hz h1 h2 r hr).1) (fun r _ => (v ε hε).flow_mem h hz r)
      (fun r hr => by
        rw [(hsol hε hz h1 h2 r hr).2]
        exact mul_exp_mem_Icc hz0.le h3 h4 hr) s right_mem_uIcc
    rw [h5, h6, (v ε hε).flow_zero]
  have hprod : ∀ z ∈ N, 0 < f z → f z ≤ c₁ → ∀ s, f z * Real.exp s ≤ c₁ →
      Φ z s ∈ N ∧ f (Φ z s) = f z * Real.exp s := by
    intro z hz h0 h1 s h2
    have h3 : f z ∈ Icc (min (f z) (f z * Real.exp s)) c₁ := ⟨min_le_left _ _, h1⟩
    have h4 : f z * Real.exp s ∈ Icc (min (f z) (f z * Real.exp s)) c₁ := ⟨min_le_right _ _, h2⟩
    rw [hΦ (hmin h0 s) hz h3 h4]
    exact ⟨(v _ (hmin h0 s)).flow_mem h hz s,
      (hsol (hmin h0 s) hz h3 h4 s right_mem_uIcc).2⟩
  refine ⟨Φ, fun z => ?_, fun z hz h0 h1 s h2 => (hprod z hz h0 h1 s h2).1,
    fun z hz h0 h1 s h2 => (hprod z hz h0 h1 s h2).2, ?_, ?_, ?_, ?_⟩
  · simp only [Φ]
    split_ifs with hz
    · exact (v _ (hmin hz 0)).flow_zero z
    · rfl
  · intro z hz h0 h1 s h2
    set ε := min (f z) (f z * Real.exp s) / 2 with hε
    have hε0 : 0 < ε := half_pos (hmin h0 s)
    have hεm : ε < min (f z) (f z * Real.exp s) := half_lt_self (hmin h0 s)
    have h3 : f z ∈ Icc ε c₁ := ⟨(hεm.trans_le (min_le_left _ _)).le, h1⟩
    have hcont : Continuous fun r => f z * Real.exp r := continuous_const.mul Real.continuous_exp
    have h4 : ∀ᶠ r in 𝓝 s, f z * Real.exp r ∈ Icc ε c₁ := by
      filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds (hεm.trans_le (min_le_right _ _))),
        hcont.continuousAt.eventually (gt_mem_nhds h2)] with r h5 h6 using ⟨h5.le, h6.le⟩
    have h5 : Φ z =ᶠ[𝓝 s] (v ε hε0).flow z := by
      filter_upwards [h4] with r hr using hΦ hε0 hz h3 hr
    rw [h5.eq_of_nhds]
    exact (hsol hε0 hz h3 h4.self_of_nhds s right_mem_uIcc).1.congr_of_eventuallyEq h5
  · intro z hz h0 h1 s t h2 h3
    set ε := min (f z) (min (f z * Real.exp s) (f z * Real.exp (s + t))) with hε
    have hε0 : 0 < ε := lt_min h0
      (lt_min (mul_pos h0 (Real.exp_pos s)) (mul_pos h0 (Real.exp_pos _)))
    have h4 : f z ∈ Icc ε c₁ := ⟨min_le_left _ _, h1⟩
    have h5 : f z * Real.exp s ∈ Icc ε c₁ := ⟨(min_le_right _ _).trans (min_le_left _ _), h2⟩
    have h6 : f z * Real.exp (s + t) ∈ Icc ε c₁ :=
      ⟨(min_le_right _ _).trans (min_le_right _ _), h3⟩
    obtain ⟨h7, h8⟩ := hprod z hz h0 h1 s h2
    rw [hΦ hε0 hz h4 h6, hΦ hε0 h7 (by rwa [h8]) (by rwa [h8, mul_assoc, ← Real.exp_add]),
      hΦ hε0 hz h4 h5]
    exact (ODE.globalSolution_add _ _ z s t).symm
  · intro n z hz h0 h1 s h2
    have hm := hmin h0 s
    have h3 : f z ∈ Icc (min (f z) (f z * Real.exp s)) c₁ := ⟨min_le_left _ _, h1⟩
    have h4 : f z * Real.exp s ∈ Icc (min (f z) (f z * Real.exp s)) c₁ := ⟨min_le_right _ _, h2⟩
    have h5 : f (ρ n z) = f z := hf.map n z
    rw [hΦ hm hz h3 h4, hΦ hm (h.smul_mem_base n hz) (by rwa [h5]) (by rwa [h5])]
    -- both sides are flow lines of the normalized gradient field
    have h6 := (v _ hm).eq_flow (γ := fun r => ρ n ((v _ hm).flow z r)) (s := s) (fun r hr => by
        obtain ⟨h7, h8⟩ := hsol hm hz h3 h4 r hr
        have h9 : 0 < f ((v _ hm).flow z r) := by
          rw [h8]
          exact mul_pos h0 (Real.exp_pos r)
        rw [hf.radialField_map h n (h.subset ((v _ hm).flow_mem h hz r)) h9]
        exact (ρ n).hasFDerivAt.comp_hasDerivAt r h7)
      (fun r _ => h.smul_mem_base n ((v _ hm).flow_mem h hz r)) (fun r hr => by
        rw [hf.map, (hsol hm hz h3 h4 r hr).2]
        exact mul_exp_mem_Icc h0.le h3 h4 hr) s right_mem_uIcc
    simp only [(v _ hm).flow_zero] at h6
    exact h6.symm
  · intro z hz h0 h1 s h2
    set ε := min (f z) (f z * Real.exp s) / 2 with hε
    have hε0 : 0 < ε := half_pos (hmin h0 s)
    have hεm : ε < min (f z) (f z * Real.exp s) := half_lt_self (hmin h0 s)
    refine ⟨fun p => (v ε hε0).flow p.1 p.2, (v ε hε0).contDiff_flow, ?_⟩
    have h3 : ContinuousAt (fun p : V × ℝ => f p.1) (z, s) :=
      (hf.continuous.comp continuous_fst).continuousAt
    have h4 : ContinuousAt (fun p : V × ℝ => f p.1 * Real.exp p.2) (z, s) :=
      h3.mul (Real.continuous_exp.comp continuous_snd).continuousAt
    filter_upwards [h3.eventually (lt_mem_nhds (hεm.trans_le (min_le_left _ _))),
      h4.eventually (lt_mem_nhds (hεm.trans_le (min_le_right _ _)))] with p h5 h6 h7 h8 h9
    exact hΦ hε0 h7 ⟨h5.le, h8⟩ ⟨h6.le, h9⟩

end TopComb.CompactNonprincipalTube
