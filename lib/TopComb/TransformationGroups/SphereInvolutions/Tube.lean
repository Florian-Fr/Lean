module

public import TopComb.TransformationGroups.SphereInvolutions.TubeCalculus
public import TopComb.TransformationGroups.SphereInvolutions.Charts
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic

/-!
# Invariant tubes through a cylinder

* `TopComb.exists_thickening`: a map `ℝⁿ × ℝ → Sⁿ × ℝ` with product ends that is injective and a
  local diffeomorphism along the axis has these properties near the axis;
* `TopComb.exists_invariant_tube`: an equivariant tube that enters the region above a level can be
  continued to an equivariant tube with product ends.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module

open scoped Manifold ContDiff

namespace TopComb

open SphereInvolution

variable {n k : ℕ}

/-- The translations of a product with the line are local diffeomorphisms. -/
theorem isLocalDiffeomorph_translate {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    (d : ℝ) : IsLocalDiffeomorph (modelQ n) (modelQ n) ∞
      (Prod.map (id : M → M) fun t : ℝ => t + d) :=
  let T : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ :=
    { toEquiv := Equiv.addRight d
      contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
      contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff }
  (Diffeomorph.refl (𝓡 n) M ∞).isLocalDiffeomorph.prodMap T.isLocalDiffeomorph

/-- **Thickening of the axis.** -/
theorem exists_thickening {D : Euc n × ℝ → USph n × ℝ} (hc : Continuous D)
    (hd : ∀ s, IsLocalDiffeomorphAt (modelQ n) (modelQ n) ∞ D (0, s))
    (hinj : Function.Injective fun s => D (0, s)) {e₀ e₁ : Euc n → USph n} {a b c : ℝ} (hab : a ≤ b)
    (ha : ∀ v, ∀ s ≤ a, D (v, s) = (e₀ v, s)) (he₀ : Function.Injective e₀)
    (hda : ∀ v, ∀ s ≤ a, IsLocalDiffeomorphAt (modelQ n) (modelQ n) ∞ D (v, s))
    (hb : ∀ v s, b ≤ s → D (v, s) = (e₁ v, s + c)) :
    ∃ r > 0, InjOn D (ball 0 r ×ˢ univ) ∧
      ∀ p ∈ ball (0 : Euc n) r ×ˢ univ, IsLocalDiffeomorphAt (modelQ n) (modelQ n) ∞ D p := by
  have hD0 : Continuous fun s : ℝ => (D (0, s)).2 :=
    continuous_snd.comp (hc.comp (Continuous.prodMk_right (0 : Euc n)))
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hD0.continuousOn
  have hRa : |a| ≤ R := by simpa [ha 0 a le_rfl] using hR a ⟨le_rfl, hab⟩
  have hRb : |b + c| ≤ R := by simpa [hb 0 b le_rfl] using hR b ⟨hab, le_rfl⟩
  have hRa' := abs_le.1 hRa
  have hRb' := abs_le.1 hRb
  set a' := min a (-R - 1) - 1 with ha'
  set b' := max b (R + 1 - c) + 1 with hb'
  have ha1 : a' < a := by linarith [min_le_left a (-R - 1)]
  have ha2 : a' < -R - 1 := by linarith [min_le_right a (-R - 1)]
  have hb1 : b < b' := by linarith [le_max_left b (R + 1 - c)]
  have hb2 : R + 1 < b' + c := by linarith [le_max_right b (R + 1 - c)]
  -- a neighbourhood of the compact part of the axis
  have hinj' : InjOn D ({0} ×ˢ Icc a' b') := by
    rintro ⟨_, s⟩ ⟨rfl, -⟩ ⟨_, s'⟩ ⟨rfl, -⟩ h
    exact congrArg _ (hinj h)
  obtain ⟨U, hU, hsU, hUi, hUd⟩ := hinj'.exists_isOpen_superset_isLocalDiffeomorphOn
    (isCompact_singleton.prod isCompact_Icc) (by
      rintro ⟨_, s⟩ ⟨rfl, -⟩
      exact hd s)
  have hB : IsOpen {p : Euc n × ℝ | p.2 < a ∨ b < p.2 ∨ (D p).2 ∈ Ioo (-R - 1) (R + 1)} :=
    (isOpen_lt continuous_snd continuous_const).union ((isOpen_lt continuous_const
      continuous_snd).union (isOpen_Ioo.preimage (continuous_snd.comp hc)))
  obtain ⟨V, V', hV, -, h0V, hV', hVV⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_Icc (a := a') (b := b')) (hU.inter hB) (by
      rintro ⟨_, s⟩ ⟨rfl, hs⟩
      refine ⟨hsU ⟨rfl, hs⟩, ?_⟩
      rcases lt_or_ge s a with h1 | h1
      · exact Or.inl h1
      rcases lt_or_ge b s with h2 | h2
      · exact Or.inr (Or.inl h2)
      have h3 := abs_le.1 (hR s ⟨h1, h2⟩)
      exact Or.inr (Or.inr ⟨by linarith [h3.1], by linarith [h3.2]⟩))
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hV 0 (singleton_subset_iff.1 h0V)
  have hin : ∀ v ∈ ball (0 : Euc n) r, ∀ s ∈ Icc a' b', (v, s) ∈ U ∧
      IsLocalDiffeomorphAt (modelQ n) (modelQ n) ∞ D (v, s) ∧
        (s < a ∨ b < s ∨ (D (v, s)).2 ∈ Ioo (-R - 1) (R + 1)) := fun v hv s hs =>
    have h1 := hVV (mk_mem_prod (hrV hv) (hV' hs))
    ⟨h1.1, hUd ⟨_, h1.1⟩, h1.2⟩
  have hlt : ∀ v ∈ ball (0 : Euc n) r, ∀ s ≤ b, (D (v, s)).2 < R + 1 := fun v hv s hs => by
    rcases le_or_gt s a with h1 | h1
    · rw [ha v s h1]
      change s < R + 1
      linarith
    · rcases (hin v hv s ⟨ha1.le.trans h1.le, hs.trans hb1.le⟩).2.2 with h2 | h2 | h2
      · exact absurd h1 h2.not_gt
      · exact absurd hs h2.not_ge
      · exact h2.2
  have hgt : ∀ v ∈ ball (0 : Euc n) r, ∀ s, a < s → -R - 1 < (D (v, s)).2 := fun v hv s hs => by
    rcases le_or_gt s b with h1 | h1
    · rcases (hin v hv s ⟨ha1.le.trans hs.le, h1.trans hb1.le⟩).2.2 with h2 | h2 | h2
      · exact absurd hs h2.not_gt
      · exact absurd h1 h2.not_ge
      · exact h2.1
    · rw [hb v s h1.le]
      change -R - 1 < s + c
      linarith
  have key : ∀ v ∈ ball (0 : Euc n) r, ∀ v' ∈ ball (0 : Euc n) r, ∀ s s', s ≤ s' →
      D (v, s) = D (v', s') → ((v, s) : Euc n × ℝ) = (v', s') := fun v hv v' hv' s s' hs h => by
    rcases lt_or_ge s a' with h1 | h1
    · have h2 := ha v s (h1.trans ha1).le
      rcases le_or_gt s' a with h3 | h3
      · have h4 := h2.symm.trans (h.trans (ha v' s' h3))
        have h5 : s = s' := congrArg (fun p : USph n × ℝ => p.2) h4
        rw [he₀ (congrArg (fun p : USph n × ℝ => p.1) h4), h5]
      · have h4 := hgt v' hv' s' h3
        rw [← h, h2] at h4
        exact absurd (h1.trans ha2) h4.not_gt
    rcases le_or_gt s' b' with h3 | h3
    · exact hUi (hin v hv s ⟨h1, hs.trans h3⟩).1 (hin v' hv' s' ⟨h1.trans hs, h3⟩).1 h
    · have h4 := hb v' s' (hb1.trans h3).le
      rcases le_or_gt s b with h5 | h5
      · have h6 := hlt v hv s h5
        rw [h, h4] at h6
        exact absurd (hb2.trans (add_lt_add_left h3 c)) h6.not_gt
      · have h6 := (hb v s h5.le).symm.trans (h.trans h4)
        have h7 : D (v, b) = D (v', b) := by
          rw [hb v b le_rfl, hb v' b le_rfl, show e₁ v = e₁ v' from congrArg Prod.fst h6]
        have h8 := hUi (hin v hv b ⟨ha1.le.trans hab, hb1.le⟩).1
          (hin v' hv' b ⟨ha1.le.trans hab, hb1.le⟩).1 h7
        have h9 : v = v' := congrArg (fun p : Euc n × ℝ => p.1) h8
        rw [h9, add_right_cancel (congrArg (fun p : USph n × ℝ => p.2) h6)]
  refine ⟨r, hr, ?_, ?_⟩
  · rintro ⟨v, s⟩ ⟨hv, -⟩ ⟨v', s'⟩ ⟨hv', -⟩ h
    rcases le_total s s' with h1 | h1
    · exact key v hv v' hv' s s' h1 h
    · exact (key v' hv' v hv s' s h1 h.symm).symm
  · rintro ⟨v, s⟩ ⟨hv, -⟩
    rcases le_or_gt s a with h1 | h1
    · exact hda v s h1
    rcases le_or_gt s b' with h2 | h2
    · exact (hin v hv s ⟨ha1.le.trans h1.le, h2⟩).2.1
    have h3 := (hin v hv b' ⟨(ha1.le.trans hab).trans hb1.le, le_rfl⟩).2.1
    have h4 := isLocalDiffeomorph_translate (n := n) (M := Euc n) (b' - s) (v, s)
    have h5 : Prod.map id (fun t => t + (b' - s)) (v, s) = (v, b') := Prod.ext rfl (by simp)
    have h6 := (h4.comp _ _ (h5 ▸ h3)).comp _ _ (isLocalDiffeomorph_translate (n := n) (s - b') _)
    refine isLocalDiffeomorphAt_congr h6 ?_
    filter_upwards [(continuous_snd.tendsto (v, s)).eventually (lt_mem_nhds (hb1.trans h2)),
      (continuous_snd.tendsto (v, s)).eventually (lt_mem_nhds (show s - (b' - b) < s by linarith))]
      with q hq hq'
    have h7 : b ≤ q.2 + (b' - s) := by linarith [show s - (b' - b) < q.2 from hq']
    change D (q.1, q.2) = Prod.map id (fun t => t + (s - b')) (D (q.1, q.2 + (b' - s)))
    rw [hb q.1 q.2 hq.le, hb _ _ h7]
    exact Prod.ext rfl (by simp only [Prod.map_snd]; ring)

/-- **Invariant tubes.** Let `F` be an open embedding of `ℝⁿ × ℝ` in `Sⁿ × ℝ` that commutes with the
involutions below the level `lo` of the source, a product `(v, s) ↦ (e₀(v), s)` for `s ≤ a`, and let
`F(0, s₀)`, `s₀ < lo`, lie in the region above the level `hi`, where the involution `K` is a product
`B × id`. Then there is an equivariant open embedding of `ℝⁿ × ℝ` that is given by a restriction of
`e₀` at the lower end and that is a product at the upper end. -/
theorem exists_invariant_tube {K : USph n × ℝ → USph n × ℝ} {B : USph n → USph n} {hi lo : ℝ}
    (hB : ∀ x t, hi ≤ t → K (x, t) = (B x, t)) {F : Euc n × ℝ → USph n × ℝ}
    (hF : IsLocalDiffeomorph (modelQ n) (modelQ n) ∞ F) (hi' : Function.Injective F)
    (hK : ∀ v, ∀ s < lo, F (linInvolution n k v, s) = K (F (v, s))) {e₀ : Euc n → USph n}
    (he₀ : Function.Injective e₀) {a : ℝ} (ha : ∀ v, ∀ s ≤ a, F (v, s) = (e₀ v, s)) {s₀ : ℝ}
    (hs₀ : s₀ < lo) (h₀ : hi < (F (0, s₀)).2) :
    ∃ (D : Euc n × ℝ → USph n × ℝ) (r : ℝ) (e₁ : Euc n → USph n) (a' b c : ℝ), 0 < r ∧ a' ≤ b ∧
      IsLocalDiffeomorph (modelQ n) (modelQ n) ∞ D ∧ Function.Injective D ∧
      (∀ v s, D (linInvolution n k v, s) = K (D (v, s))) ∧
      (∀ v, ∀ s ≤ a', D (v, s) = (e₀ (ballParam 0 r v), s)) ∧
      ∀ v s, b ≤ s → D (v, s) = (e₁ v, s + c) := by
  have hFs := hF.contMDiff
  have hh := contDiff_height hFs
  set h : Euc n × ℝ → ℝ := fun p => (F p).2 with hhd
  have hgd : ∀ s, HasDerivAt (fun s : ℝ => h (0, s)) (fderiv ℝ h (0, s) (0, 1)) s := fun s =>
    (hh.differentiable (by simp) (0, s)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
  obtain ⟨m, hm, hm1, hm2, hm3⟩ := exists_first_crossing hgd (a := a)
    (fun s hs => congrArg Prod.snd (ha 0 s hs)) h₀
  -- the window
  have hg0 : Continuous fun s : ℝ => h (0, s) := continuous_iff_continuousAt.2 fun s =>
    (hgd s).continuousAt
  have hg1 : Continuous fun s : ℝ => fderiv ℝ h (0, s) (0, 1) :=
    ((contDiff_fderiv_axis hh).clm_apply contDiff_const).continuous
  obtain ⟨ε, hε, hεw⟩ := Metric.eventually_nhds_iff.1 (((hg0.tendsto m).eventually
    (lt_mem_nhds hm1)).and (((hg1.tendsto m).eventually (lt_mem_nhds hm2)).and
      (gt_mem_nhds (hm.trans_lt hs₀))))
  set δ := ε / 6 with hδ'
  have hδ : 0 < δ := div_pos hε (by norm_num)
  have hw : ∀ s ∈ Ioo (m - 5 * δ) (m + 3 * δ), hi < h (0, s) ∧ 0 < fderiv ℝ h (0, s) (0, 1) ∧
      s < lo := fun s hs => hεw (by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2])
  obtain ⟨κ, φ, γ, ρ, c, C, hF₁, hD, hDl, hC0, hC, hκ0, hρ, hρ0, hρ1, h1, h2, h3, h4⟩ :=
    exists_axis_straightening hFs (fun s => by
      obtain ⟨L, hL⟩ := exists_continuousLinearEquiv_mfderiv (hF (0, s))
      exact fun v w hvw => L.injective ((hL v).trans (hvw.trans (hL w).symm))) hδ
      fun s hs => (hw s hs).2.1
  set D := straightTube F κ φ γ ρ with hDd
  -- invariance of the slope
  have hinv : ∀ s v, κ s * fderiv ℝ h (0, s) (linInvolution n k v, 0) =
      κ s * fderiv ℝ h (0, s) (v, 0) := fun s v => by
    by_cases hs : s ∈ Ioo (m - 4 * δ) (m + 2 * δ)
    swap
    · rw [hκ0 s hs, zero_mul, zero_mul]
    have hs' := hw s ⟨by linarith [hs.1], by linarith [hs.2]⟩
    let Λ : Euc n × ℝ →L[ℝ] Euc n × ℝ :=
      (linInvolution n k).toContinuousLinearEquiv.toContinuousLinearMap.prodMap (.id ℝ ℝ)
    have hΛ : Λ (0, s) = (0, s) := Prod.ext (map_zero (linInvolution n k)) rfl
    have h5 : HasFDerivAt (h ∘ Λ) ((fderiv ℝ h (0, s)).comp Λ) (0, s) :=
      HasFDerivAt.comp _ (hΛ.symm ▸ (hh.differentiable (by simp) (0, s)).hasFDerivAt) Λ.hasFDerivAt
    have h6 : h ∘ Λ =ᶠ[𝓝 (0, s)] h := by
      filter_upwards [(hh.continuous.tendsto (0, s)).eventually (lt_mem_nhds hs'.1),
        (continuous_snd.tendsto ((0 : Euc n), s)).eventually (gt_mem_nhds hs'.2.2)] with p hp hp'
      change (F (linInvolution n k p.1, p.2)).2 = _
      rw [hK _ _ hp', hB _ _ (le_of_lt hp)]
    exact congrArg (fun L : Euc n × ℝ →L[ℝ] ℝ => κ s * L (v, 0))
      ((h5.congr_of_eventuallyEq h6.symm).unique (hh.differentiable (by simp) (0, s)).hasFDerivAt)
  -- the neighbourhood of the axis on which the tube is equivariant
  obtain ⟨V, V', hV, -, h0V, hV', hVV⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_Icc (a := m - 2 * δ) (b := m + δ))
    (isOpen_lt (continuous_const (y := hi)) (continuous_snd.comp hF₁)) (by
      rintro ⟨_, s⟩ ⟨rfl, hs⟩
      change hi < (shearTube F κ (0, s)).2
      rw [shearTube_axis]
      exact (hw s ⟨by linarith [hs.1], by linarith [hs.2]⟩).1)
  obtain ⟨r₁, hr₁, hrV⟩ := Metric.isOpen_iff.1 hV 0 (singleton_subset_iff.1 h0V)
  have hE : ∀ v s, s ≤ m - 2 * δ → D (v, s) = shearTube F κ (v, s) := fun v s hs => by
    have h5 := h1 s (by linarith)
    refine Prod.ext ?_ ?_
    · simp only [hDd, straightTube, h5.1]
    · simp only [hDd, straightTube, h5.1, h5.2, hρ0 s hs]
      ring
  have hS : ∀ v s, ‖v‖ < δ / (C + 1) → s ≤ m + δ → shearTube F κ (linInvolution n k v, s) =
      K (shearTube F κ (v, s)) := fun v s hv hs => by
    have h5 := (abs_le.1 ((hC s v).trans ((mul_le_mul_of_nonneg_right (by linarith : C ≤ C + 1)
      (norm_nonneg v)).trans ((lt_div_iff₀' (by linarith)).1 hv).le))).1
    have h6 := (hw (m + 2 * δ) ⟨by linarith, by linarith⟩).2.2
    simp only [shearTube, ← hhd, hinv]
    exact hK _ _ (by linarith)
  have hDe : ∀ v s, ‖v‖ < min r₁ (δ / (C + 1)) → D (linInvolution n k v, s) = K (D (v, s)) :=
      fun v s hv => by
    have hv₁ := hv.trans_le (min_le_left _ _)
    have hv₂ := hv.trans_le (min_le_right _ _)
    rcases le_total s (m - 2 * δ) with hs | hs
    · rw [hE _ _ hs, hE _ _ hs, hS v s hv₂ (by linarith)]
    have h5 : φ s ∈ Icc (m - 2 * δ) (m + δ) := by
      rcases le_total s m with h5 | h5
      · rw [(h1 s h5).1]
        exact ⟨hs, by linarith⟩
      · exact ⟨by linarith [(h2 s h5).1], (h2 s h5).2⟩
    have h6 : hi < (shearTube F κ (v, φ s)).2 :=
      hVV (mk_mem_prod (hrV (mem_ball_zero_iff.2 hv₁)) (hV' h5))
    have h7 : shearTube F κ (linInvolution n k v, φ s) =
        (B (shearTube F κ (v, φ s)).1, (shearTube F κ (v, φ s)).2) :=
      (hS v _ hv₂ h5.2).trans (hB _ _ h6.le)
    have h8 : hi ≤ (D (v, s)).2 := by
      change hi ≤ γ s + (1 - ρ s) * ((shearTube F κ (v, φ s)).2 - h (0, φ s))
      rcases le_total s m with h9 | h9
      · rw [(h1 s h9).1] at h6 ⊢
        rw [(h1 s h9).2]
        have h10 := (hw s ⟨by linarith, by linarith⟩).1
        nlinarith [mul_nonneg (hρ s).1 (sub_nonneg.2 h10.le),
          mul_nonneg (sub_nonneg.2 (hρ s).2) (sub_nonneg.2 h6.le)]
      · rw [hρ1 s h9, sub_self, zero_mul, add_zero]
        exact hm1.le.trans ((h1 m le_rfl).2.symm.le.trans (h4.monotoneOn self_mem_Ici h9 h9))
    refine Eq.trans ?_ (hB _ _ h8).symm
    simp only [hDd, straightTube, h7]
  -- injectivity along the axis
  have hDa : ∀ s, D (0, s) = ((F (0, φ s)).1, γ s) := fun s => by
    simp only [hDd, straightTube, shearTube_axis, sub_self, mul_zero, add_zero]
  have hDm : ∀ s ≤ m, D (0, s) = F (0, s) := fun s hs => by
    rw [hDa, (h1 s hs).1, (h1 s hs).2]
  have hlt : ∀ s s', s < s' → D (0, s) ≠ D (0, s') := fun s s' hs he => by
    rcases le_or_gt s' m with h5 | h5
    · rw [hDm s (hs.le.trans h5), hDm s' h5] at he
      exact hs.ne (congrArg (fun p : Euc n × ℝ => p.2) (hi' he))
    have h6 : γ s = γ s' := by simpa [hDa] using congrArg (fun p : USph n × ℝ => p.2) he
    rcases le_total s m with h7 | h7
    · have h8 := h4 self_mem_Ici h5.le h5
      have h9 : h (0, s) ≤ h (0, m) := h7.eq_or_lt.elim (fun h => by rw [h]) fun h => (hm3 s h).le
      rw [(h1 m le_rfl).2, ← h6, (h1 s h7).2] at h8
      exact h8.not_ge h9
    · exact (h4 h7 h5.le hs).ne h6
  have hDi : Function.Injective fun s => D (0, s) := fun s s' he => by
    rcases lt_trichotomy s s' with h5 | h5 | h5
    · exact absurd he (hlt s s' h5)
    · exact h5
    · exact absurd he.symm (hlt s' s h5)
  have hDF : ∀ v, ∀ s ≤ m - 4 * δ, D (v, s) = F (v, s) := fun v s hs => by
    rw [hE v s (by linarith), shearTube, hκ0 s fun h => h.1.not_ge hs, zero_mul, sub_zero]
  obtain ⟨r₂, hr₂, hri, hrd⟩ := exists_thickening (a := min a (m - 5 * δ)) (b := m + δ)
    (e₁ := fun v => (shearTube F κ (v, m)).1) (c := c) hD.continuous hDl hDi
    ((min_le_right _ _).trans (by linarith)) (fun v s hs => (hDF v s ((hs.trans
      (min_le_right _ _)).trans (by linarith))).trans (ha v s (hs.trans (min_le_left _ _)))) he₀
    (fun v s hs => isLocalDiffeomorphAt_congr (hF (v, s)) (by
      filter_upwards [(continuous_snd.tendsto (v, s)).eventually (gt_mem_nhds
        (show s < m - 4 * δ by linarith [hs.trans (min_le_right _ _)]))] with q hq
      exact hDF q.1 q.2 (le_of_lt hq))) fun v s hs => by
      simp only [hDd, straightTube, (h3 s hs).1, (h3 s hs).2, hρ1 s (by linarith), sub_self,
        zero_mul, add_zero]
  -- restriction to a ball
  set r := min r₂ (min r₁ (δ / (C + 1))) with hr'
  have hr : 0 < r := lt_min hr₂ (lt_min hr₁ (div_pos hδ (by linarith)))
  have hb : ∀ v, ‖ballParam (0 : Euc n) r v‖ < r := fun v =>
    mem_ball_zero_iff.1 (ballParam_mem 0 hr v)
  have hb₂ : ∀ v (s : ℝ), (ballParam (0 : Euc n) r v, s) ∈ ball (0 : Euc n) r₂ ×ˢ (univ : Set ℝ) :=
    fun v s => ⟨mem_ball_zero_iff.2 ((hb v).trans_le (min_le_left _ _)), mem_univ _⟩
  refine ⟨D ∘ Prod.map (ballParam 0 r) id, r, fun v => (shearTube F κ (ballParam 0 r v, m)).1,
    min a (m - 5 * δ), m + δ, c, hr, (min_le_right _ _).trans (by linarith), fun p => ?_,
    fun p q hpq => ?_, fun v s => ?_, fun v s hs => ?_, fun v s hs => ?_⟩
  · exact ((isLocalDiffeomorph_ballParam 0 hr).prodMap
      (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph p).comp _ _ (hrd _ (hb₂ p.1 p.2))
  · have h5 := hri (hb₂ p.1 p.2) (hb₂ q.1 q.2) hpq
    have h6 := congrArg (fun p : Euc n × ℝ => p.2) h5
    exact Prod.ext (injective_ballParam 0 r (congrArg (fun p : Euc n × ℝ => p.1) h5)) h6
  · change D (ballParam 0 r _, s) = K (D (ballParam 0 r v, s))
    rw [linInvolution_ballParam (map_zero _) hr]
    exact hDe _ s ((hb v).trans_le (min_le_right _ _))
  · exact (hDF _ s ((hs.trans (min_le_right _ _)).trans (by linarith))).trans
      (ha _ s (hs.trans (min_le_left _ _)))
  · change D (ballParam 0 r v, s) = _
    simp only [hDd, straightTube, (h3 s hs).1, (h3 s hs).2, hρ1 s (by linarith), sub_self,
      zero_mul, add_zero]

end TopComb
