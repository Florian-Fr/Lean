module

public import TopComb.FixedSetClosing.EndSums
public import TopComb.FixedSetClosing.OverlapContraction
public import TopComb.FramedSurgery.FramingUnion

@[expose] public section

/-!
# Stable framings of a union with a one-handle

Let `Y` be obtained from `N` by a one-handle that connects two different parts of `N`. A framing
`T_x N ⊕ V ≅ W` gives a framing of `Y` (`TopComb.FixedSetClosing.IsHandleSum.hasFraming`): on each
of the two parts of `N` the framing is changed by a constant such that it corresponds to the
standard framing of the handle at the centre of the overlap, and on the overlap the framings are
connected with each other along the segments to the centre.
-/

noncomputable section

open Set Function Filter Topology Manifold TauCeti

open scoped ContDiff Manifold

namespace TopComb.FixedSetClosing

open TopComb.FramedSurgery

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {e : E ≃L[ℝ] ℝ × Euc d}

/-- **The function `G` tends to zero at the boundary of the overlap.** -/
theorem eventually_gauge_lt {p : E} (hp : p ∉ overlap e) {ε : ℝ} (hε : 0 < ε) (b : Bool) :
    ∀ᶠ q in 𝓝 p, (side b (e q)).1 < 0 → gauge (handleCoord b (e q)) < ε := by
  by_contra hcon
  let T : Type := {q : E // (side b (e q)).1 < 0 ∧ ε ≤ gauge (handleCoord b (e q))}
  let l₀ : Filter T := comap Subtype.val (𝓝 p)
  have hl₀ : l₀.NeBot := by
    refine comap_neBot fun U hU ↦ ?_
    by_contra h
    refine hcon (mem_of_superset hU fun q hq hq' ↦ ?_)
    by_contra h'
    exact h ⟨⟨q, hq', not_lt.1 h'⟩, hq⟩
  let l : Filter T := Ultrafilter.of l₀
  have h2 : Tendsto (fun q : T ↦ (q : E)) l (𝓝 p) := tendsto_comap.mono_left (Ultrafilter.of_le l₀)
  have h3 : Tendsto (fun q : T ↦ side b (e q)) l (𝓝 (side b (e p))) :=
    (((side b).continuous.comp e.continuous).tendsto p).comp h2
  have h4 : (side b (e p)).1 ≤ 0 :=
    le_of_tendsto ((continuous_fst.tendsto _).comp h3) (.of_forall fun q ↦ q.2.1.le)
  rcases h4.lt_or_eq with h5 | h5
  · have h6 : Tendsto (fun q : T ↦ gauge (handleCoord b (e q))) l
        (𝓝 (gauge (handleCoord b (e p)))) :=
      (continuous_gauge.continuousAt.comp ((continuousAt_handleCoord h5).comp
        e.continuous.continuousAt)).tendsto.comp h2
    exact hp ⟨b, h5, hε.trans_le (ge_of_tendsto h6 (.of_forall fun q ↦ q.2.2))⟩
  · let M : ℝ := (‖(side b (e p)).2‖ ^ 2 + 1) + Real.exp 3
    have hM : ∀ᶠ q : T in l, handleCoord b (e q) ∈ Metric.closedBall (0 : ℝ × Euc d) M := by
      have h6 : Tendsto (fun q : T ↦ ‖(side b (e q)).2‖ ^ 2 - (side b (e q)).1 ^ 2) l
          (𝓝 (‖(side b (e p)).2‖ ^ 2 - (side b (e p)).1 ^ 2)) :=
        (((continuous_snd.norm.pow 2).sub (continuous_fst.pow 2)).tendsto _).comp h3
      rw [h5, zero_pow two_ne_zero, sub_zero] at h6
      have h7 : Tendsto (fun q : T ↦ (side b (e q)).1) l (𝓝 0) := by
        have h8 := (continuous_fst.tendsto _).comp h3
        rwa [h5] at h8
      filter_upwards [h6.eventually (Ioo_mem_nhds (sub_one_lt _) (lt_add_one _)),
        h7.eventually (Ioo_mem_nhds (neg_lt_zero.2 one_pos) one_pos)] with q h8 h9
      rw [mem_closedBall_zero_iff, Prod.norm_def]
      have h10 := Real.exp_pos 3
      have h11 := sq_nonneg ‖(side b (e p)).2‖
      refine max_le ?_ ?_
      · change |‖(side b (e q)).2‖ ^ 2 - (side b (e q)).1 ^ 2| ≤ M
        rw [abs_le]
        constructor <;> simp only [M] <;> linarith [h8.1, h8.2]
      · refine (norm_snd_handleMap_le q.2.1).trans ?_
        have : Real.exp (2 - (side b (e q)).1) ≤ Real.exp 3 :=
          Real.exp_le_exp.2 (by linarith [h9.1])
        simp only [M]
        linarith
    obtain ⟨q₀, -, hq₀⟩ := (isCompact_closedBall (0 : ℝ × Euc d) M).ultrafilter_le_nhds
      ((Ultrafilter.of l₀).map fun q : T ↦ handleCoord b (e q)) (le_principal_iff.2 hM)
    have h6 : Tendsto (fun q : T ↦ handleCoord b (e q)) l (𝓝 q₀) := hq₀
    exact (gauge_le_of_tendsto (fun q : T ↦ q.2.1) h5 h3 h6).not_gt (hε.trans_le
      (ge_of_tendsto ((continuous_gauge.tendsto _).comp h6) (.of_forall fun q ↦ q.2.2)))

variable (e) in
open Classical in
/-- The function `G` on the overlap, extended by zero to the handle. -/
def overlapGauge (p : E) : ℝ :=
  if p ∈ overlap e then
    if (side true (e p)).1 < 0 then gauge (handleCoord true (e p)) else
      gauge (handleCoord false (e p)) else 0

theorem overlapGauge_eq {p : E} {b : Bool} (h : (side b (e p)).1 < 0) (hp : p ∈ overlap e) :
    overlapGauge e p = gauge (handleCoord b (e p)) := by
  refine (ite_eq_left hp).trans ?_
  cases b
  · refine ite_eq_right fun h' ↦ ?_
    exact absurd (side_eq_of_neg h' h) (by decide)
  · exact ite_eq_left h

theorem overlapGauge_pos {p : E} (hp : p ∈ overlap e) : 0 < overlapGauge e p := by
  obtain ⟨b, hb, h⟩ := hp
  rwa [overlapGauge_eq hb ⟨b, hb, h⟩]

theorem continuous_overlapGauge : Continuous (overlapGauge e) := by
  refine continuous_iff_continuousAt.2 fun p ↦ ?_
  by_cases hp : p ∈ overlap e
  · obtain ⟨b, hb, h⟩ := hp
    have h1 : ContinuousAt (fun p ↦ gauge (handleCoord b (e p))) p :=
      continuous_gauge.continuousAt.comp ((continuousAt_handleCoord hb).comp
        e.continuous.continuousAt)
    refine h1.congr ?_
    filter_upwards [isOpen_overlap.mem_nhds ⟨b, hb, h⟩, (isOpen_sideNeg b).mem_nhds hb]
      with q hq hq' using (overlapGauge_eq hq' hq).symm
  · have h0 : overlapGauge e p = 0 := ite_eq_right hp
    rw [ContinuousAt, h0]
    refine tendsto_order.2 ⟨fun a ha ↦ .of_forall fun q ↦ ?_, fun a ha ↦ ?_⟩
    · by_cases hq : q ∈ overlap e
      · exact ha.trans (overlapGauge_pos hq)
      · rwa [show overlapGauge e q = 0 from ite_eq_right hq]
    · filter_upwards [eventually_gauge_lt hp ha true, eventually_gauge_lt hp ha false]
        with q h1 h2
      by_cases hq : q ∈ overlap e
      · obtain ⟨b, hb, h⟩ := hq
        rw [overlapGauge_eq hb ⟨b, hb, h⟩]
        cases b
        · exact h2 hb
        · exact h1 hb
      · rwa [show overlapGauge e q = 0 from ite_eq_right hq]

/-- **The extension of a family over the handle.** A continuous family of isomorphisms on the
overlap that is the identity at the two centres agrees on `{G ≥ 1}` with a family on the handle. -/
theorem exists_family_extension {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : overlap e → W ≃ₗ[ℝ] W} (hA : IsContinuousFamily A)
    (h1 : ∀ (p : overlap e) b, (side b (e p)).1 < 0 → handleCoord b (e p) = (-1, 0) →
      A p = .refl ℝ W) :
    ∃ L : E → W ≃ₗ[ℝ] W, IsContinuousFamily L ∧
      ∀ p : overlap e, 1 ≤ overlapGauge e p → L p = A p := by
  classical
  obtain ⟨z, G, hG, hG1, hz, hG0⟩ := exists_contraction e
  let u : E → unitInterval := fun p ↦ projIcc 0 1 zero_le_one (2 * overlapGauge e p - 1)
  have hu : Continuous u := continuous_projIcc.comp (by
    have := continuous_overlapGauge (e := e)
    fun_prop)
  let L : E → W ≃ₗ[ℝ] W := fun p ↦ if h : p ∈ overlap e then A (G (u p, ⟨p, h⟩)) else .refl ℝ W
  refine ⟨L, continuous_iff_continuousAt.2 fun ⟨p, w⟩ ↦ ?_, fun p hp ↦ ?_⟩
  · by_cases hp : p ∈ overlap e
    · have h2 : IsOpenEmbedding (Prod.map (Subtype.val : overlap e → E) (id : W → W)) :=
        isOpen_overlap.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
      have h3 : ContinuousAt ((fun q : E × W ↦ L q.1 q.2) ∘ Prod.map (Subtype.val : overlap e → E)
          (id : W → W)) (⟨p, hp⟩, w) := by
        have h4 : Continuous fun q : overlap e × W ↦ A (G (u q.1, q.1)) q.2 :=
          hA.continuous.comp ((hG.comp ((hu.comp (continuous_subtype_val.comp
            continuous_fst)).prodMk continuous_fst)).prodMk continuous_snd)
        refine h4.continuousAt.congr (.of_forall fun q ↦ ?_)
        have h5 : L q.1 = A (G (u q.1, q.1)) := dite_eq_left q.1.2
        exact (congrArg (fun T : W ≃ₗ[ℝ] W ↦ T q.2) h5).symm
      exact h2.continuousAt_iff.1 h3
    · refine continuousAt_snd.congr ?_
      have h0 : overlapGauge e p < 1 / 2 := by
        rw [show overlapGauge e p = 0 from ite_eq_right hp]
        norm_num
      have h2 : ∀ᶠ q : E × W in 𝓝 (p, w), overlapGauge e q.1 < 1 / 2 :=
        ((isOpen_lt continuous_overlapGauge continuous_const).preimage continuous_fst).mem_nhds h0
      filter_upwards [h2] with q hq
      have h3 : L q.1 = .refl ℝ W := by
        by_cases hq' : q.1 ∈ overlap e
        · refine (dite_eq_left hq').trans ?_
          have h4 : u q.1 = 0 := projIcc_of_le_left _ (by linarith)
          obtain ⟨b, hb, h5⟩ := id hq'
          rw [h4, hG0 b _ hb]
          exact h1 _ b (hz b).1 (hz b).2
        · exact dite_eq_right hq'
      rw [h3]
      rfl
  · refine (dite_eq_left p.2).trans ?_
    have h4 : u p = 1 := projIcc_of_right_le _ (by linarith)
    rw [h4, hG1]

variable {N Y : Type} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y] [FiniteDimensional ℝ E]
  {B : Bool → ℝ × Euc d → N} {s₁ : N → Y} {s₂ : E → Y}
  {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

omit [IsManifold 𝓘(ℝ, E) ∞ N] [IsManifold 𝓘(ℝ, E) ∞ Y] [FiniteDimensional ℝ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [TopologicalSpace N] [ChartedSpace E N] in
/-- The points of the two cylinders in the complement of `{G ≤ 0}` belong to the overlap. -/
theorem exists_overlapGauge_eq {b : Bool} {q : ℝ × Euc d} (hq : 0 < gauge q) :
    ∃ p ∈ overlap e, attach e B p = B b q ∧ overlapGauge e p = gauge q := by
  obtain ⟨p, hp, hpq⟩ := exists_handleMap_of_gauge hq
  have h5 : (side b (e (e.symm (side b p)))).1 < 0 := by
    rwa [e.apply_symm_apply, side_side]
  have h6 : handleCoord b (e (e.symm (side b p))) = q := by
    rw [e.apply_symm_apply, handleCoord, side_side, hpq]
  have h7 : e.symm (side b p) ∈ overlap e := ⟨b, h5, h6.symm ▸ hq⟩
  exact ⟨_, h7, by rw [attach_eq h5, h6], by rw [overlapGauge_eq h5 h7, h6]⟩

omit [IsManifold 𝓘(ℝ, E) ∞ N] [IsManifold 𝓘(ℝ, E) ∞ Y] [FiniteDimensional ℝ E]
  [TopologicalSpace Y] [ChartedSpace E Y] in
theorem gauge_eq_overlapGauge (hB : IsCylinderPair E B) {p : E} (hp : p ∈ overlap e) {b : Bool}
    {q : ℝ × Euc d} (hq : B b q = attach e B p) : gauge q = overlapGauge e p := by
  obtain ⟨b', hb, h'⟩ := hp
  rw [attach_eq hb] at hq
  obtain rfl := hB.eq_of_eq _ _ _ _ hq
  rw [hB.injective _ hq, overlapGauge_eq hb ⟨_, hb, h'⟩]

omit [IsManifold 𝓘(ℝ, E) ∞ N] [IsManifold 𝓘(ℝ, E) ∞ Y] [FiniteDimensional ℝ E] in
/-- The three types of points of the union. -/
theorem IsHandleSum.point_cases (hY : IsHandleSum e B s₁ s₂) (y : Y) :
    (∃ p, s₂ p = y ∧ overlapGauge e p < 1) ∨
      (∃ p ∈ overlap e, s₂ p = y ∧ 1 ≤ overlapGauge e p) ∨
      ∃ x ∈ footCompl B, s₁ x = y ∧ ∀ b q, B b q ≠ x := by
  have h1 : ∀ p, s₂ p = y → (∃ p, s₂ p = y ∧ overlapGauge e p < 1) ∨
      (∃ p ∈ overlap e, s₂ p = y ∧ 1 ≤ overlapGauge e p) := fun p hp ↦ by
    rcases lt_or_ge (overlapGauge e p) 1 with h | h
    · exact .inl ⟨p, hp, h⟩
    · refine .inr ⟨p, ?_, hp, h⟩
      by_contra h'
      rw [show overlapGauge e p = 0 from ite_eq_right h'] at h
      exact absurd h (by norm_num)
  rcases hY.cover y with ⟨x, hx, hxy⟩ | ⟨p, hp⟩
  · by_cases h : ∃ b q, B b q = x
    · obtain ⟨b, q, rfl⟩ := h
      obtain ⟨p, hp, hpq, -⟩ := exists_overlapGauge_eq (e := e) (B := B) (b := b) (hx b q rfl)
      exact or_assoc.1 (.inl (h1 p (by rw [← hY.glue p hp, hpq, hxy])))
    · push Not at h
      exact .inr (.inr ⟨x, hx, hxy, h⟩)
  · exact or_assoc.1 (.inl (h1 p hp))

/-- **The union of a framed manifold with a one-handle** that connects two different parts of the
manifold has a framing. -/
theorem IsHandleSum.hasFraming (hY : IsHandleSum e B s₁ s₂) (hB : IsCylinderPair E B)
    (hB1 : ∀ b, IsClosed (B b '' {q | gauge q ≤ 1})) (κ : C(N, Bool)) (hκ : ∀ b q, κ (B b q) = b)
    (h : HasFraming 𝓘(ℝ, E) N V W) : HasFraming 𝓘(ℝ, E) Y V W := by
  classical
  have : IsManifold 𝓘(ℝ, E) 1 N := .of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℝ, E) 1 Y := .of_le (n := ∞) (by simp)
  obtain ⟨θ, hθ⟩ : ∃ θ : (∀ x : N, TangentSpace 𝓘(ℝ, E) x × V →ₗ[ℝ] W), IsFraming θ := h
  let O : TopologicalSpace.Opens N := ⟨footCompl B, hY.isOpen₁⟩
  let Ω : TopologicalSpace.Opens E := ⟨overlap e, hY.isOpen₂⟩
  let x₀ : N := B true 0
  let L₀ : (E × V) ≃ₗ[ℝ] W := .ofBijective (θ x₀) (hθ.1 x₀)
  -- the constant framing of the handle
  have hE : IsFraming (I := 𝓘(ℝ, E)) (M := E) (V := V) (W := W) fun _ ↦ L₀.toLinearMap := by
    refine ⟨fun _ ↦ L₀.bijective, ?_⟩
    have h1 := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E) (H := E)).continuous
    exact L₀.toLinearMap.continuous_of_finiteDimensional.comp
      ((continuous_snd.comp (h1.comp continuous_fst)).prodMk continuous_snd)
  have hΩv : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (Subtype.val : Ω → E) :=
    isLocalDiffeomorph_subtype_val
  have hOv : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (Subtype.val : O → N) :=
    isLocalDiffeomorph_subtype_val
  have hfΩ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (attach e B ∘ (Subtype.val : Ω → E)) :=
    fun p ↦ (hΩv p).comp (hg := hY.isLocalDiffeomorphAt p p.2)
  obtain ⟨A₀, hA₀, hA₀'⟩ := (isFraming_pullback hE hΩv).exists_comparison
    (isFraming_pullback hθ hfΩ)
  -- the normalization of the framing
  obtain ⟨z, G, -, -, hz, -⟩ := exists_contraction e
  let C : Bool → W ≃ₗ[ℝ] W := fun b ↦ (A₀ (z b)).symm
  have hC : IsContinuousFamily fun x : N ↦ C (κ x) := by
    refine IsContinuousFamily.comp (L := C) ?_ κ.continuous
    exact continuous_prod_of_discrete_left.2 fun b ↦
      (C b).toLinearMap.continuous_of_finiteDimensional
  have hθ' := isFraming_family_comp hθ hC
  let A : Ω → W ≃ₗ[ℝ] W := fun p ↦ (A₀ p).trans (C (κ (attach e B p)))
  have hA : IsContinuousFamily A :=
    hA₀.trans (hC.comp hfΩ.contMDiff.continuous)
  have hA1 : ∀ (p : overlap e) b, (side b (e p)).1 < 0 → handleCoord b (e p) = (-1, 0) →
      A p = .refl ℝ W := by
    intro p b hb hp
    have h1 : p = z b := Subtype.ext (e.injective (injOn_handleCoord b (mem_sidePart_of_neg hb)
      (mem_sidePart_of_neg (hz b).1) (hp.trans (hz b).2.symm)))
    have h2 : κ (attach e B p) = b := by rw [attach_eq hb, hκ]
    change (A₀ p).trans (C (κ (attach e B p))) = _
    rw [h2, h1]
    exact (A₀ (z b)).self_trans_symm
  obtain ⟨L, hL, hL1⟩ := exists_family_extension hA hA1
  have hE' := isFraming_family_comp hE hL
  have hO' := isFraming_pullback hθ' hOv
  let C₁ : Set O := {x | ∀ b q, B b q = x → 1 ≤ gauge q}
  let C₂ : Set E := {p | overlapGauge e p ≤ 1}
  have hs₁ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (s₁ ∘ (Subtype.val : O → N)) :=
    fun x ↦ (hOv x).comp (hg := hY.isLocalDiffeomorphAt₁ x x.2)
  have hg : ∀ p ∈ overlap e, ∀ b q, B b q = attach e B p → gauge q = overlapGauge e p :=
    fun p hp b q hq ↦ gauge_eq_overlapGauge hB hp hq
  have hO0 : Nonempty O := ⟨⟨_, hY.mapsTo (z true).2⟩⟩
  have hm : ∀ p (hp : p ∈ overlap e), 1 ≤ overlapGauge e p →
      s₂ p ∈ (s₁ ∘ (Subtype.val : O → N)) '' C₁ := fun p hp h ↦
    ⟨⟨_, hY.mapsTo hp⟩, fun b q hq ↦ by rwa [hg p hp b q hq], hY.glue p hp⟩
  -- the two closed sets
  have hcl₁ : IsClosed ((s₁ ∘ (Subtype.val : O → N)) '' C₁) := by
    have h1 : ((s₁ ∘ (Subtype.val : O → N)) '' C₁)ᶜ = s₂ '' {p | overlapGauge e p < 1} := by
      ext y
      constructor
      · intro hy
        rcases hY.point_cases y with ⟨p, rfl, h⟩ | ⟨p, hp, rfl, h⟩ | ⟨x, hx, rfl, h⟩
        · exact ⟨p, h, rfl⟩
        · exact (hy (hm p hp h)).elim
        · exact (hy ⟨⟨x, hx⟩, fun b q hq ↦ (h b q hq).elim, rfl⟩).elim
      · rintro ⟨p, hp, rfl⟩ ⟨x, hx, hxp⟩
        have hp' := hY.mem_of_eq x x.2 p hxp
        have h2 := hY.eq_of_eq x.2 hxp
        obtain ⟨b, hb, h'⟩ := id hp'
        have h3 := hx b _ ((attach_eq hb).symm.trans h2)
        rw [← overlapGauge_eq hb hp'] at h3
        exact absurd (show overlapGauge e p < 1 from hp) (not_lt.2 h3)
    rw [← isOpen_compl_iff, h1]
    exact hY.isOpenEmbedding₂.isOpenMap _ (isOpen_lt continuous_overlapGauge continuous_const)
  have hcl₂ : IsClosed (s₂ '' C₂) := by
    let U : Set N := ⋂ b, (B b '' {q | gauge q ≤ 1})ᶜ
    have hU : IsOpen U := isOpen_iInter_of_finite fun b ↦ (hB1 b).isOpen_compl
    have hU' : ∀ x ∈ U, ∀ b q, B b q = x → 1 < gauge q := fun x hx b q hq ↦ by
      by_contra h2
      exact mem_iInter.1 hx b ⟨q, not_lt.1 h2, hq⟩
    have h1 : (s₂ '' C₂)ᶜ = s₁ '' U := by
      ext y
      constructor
      · intro hy
        rcases hY.point_cases y with ⟨p, rfl, h⟩ | ⟨p, hp, rfl, h⟩ | ⟨x, hx, rfl, h⟩
        · exact (hy ⟨p, h.le, rfl⟩).elim
        · refine ⟨_, mem_iInter.2 ?_, hY.glue p hp⟩
          rintro b ⟨q, hq, hqp⟩
          refine hy ⟨p, ?_, rfl⟩
          change overlapGauge e p ≤ 1
          rwa [← hg p hp b q hqp]
        · refine ⟨x, mem_iInter.2 ?_, rfl⟩
          rintro b ⟨q, hq, hqp⟩
          exact h b q hqp
      · rintro ⟨x, hx, rfl⟩ ⟨p, hp, hpx⟩
        have hxO : x ∈ footCompl B := fun b q hq ↦ one_pos.trans (hU' x hx b q hq)
        have hp' := hY.mem_of_eq x hxO p hpx.symm
        have h2 := hY.eq_of_eq hxO hpx.symm
        obtain ⟨b, hb, h'⟩ := id hp'
        have h3 := hU' x hx b _ ((attach_eq hb).symm.trans h2)
        rw [← overlapGauge_eq hb hp'] at h3
        exact h3.not_ge hp
    rw [← isOpen_compl_iff, h1]
    exact hY.isOpen_image hU fun x hx b q hq ↦ one_pos.trans (hU' x hx b q hq)
  have hun : (s₁ ∘ (Subtype.val : O → N)) '' C₁ ∪ s₂ '' C₂ = univ := by
    refine eq_univ_of_forall fun y ↦ ?_
    rcases hY.point_cases y with ⟨p, rfl, h⟩ | ⟨p, hp, rfl, h⟩ | ⟨x, hx, rfl, h⟩
    · exact .inr ⟨p, h.le, rfl⟩
    · exact .inl (hm p hp h)
    · exact .inl ⟨⟨x, hx⟩, fun b q hq ↦ (h b q hq).elim, rfl⟩
  have ho₁ : IsOpenEmbedding (s₁ ∘ (Subtype.val : O → N)) := hY.isOpenEmbedding₁
  obtain ⟨Θ, hΘ, -, -⟩ := exists_framing_of_union ho₁ hY.isOpenEmbedding₂ hs₁
    hY.isLocalDiffeomorph₂ hO' hE' hcl₁ hcl₂ hun (by
      rintro ⟨x, hxO⟩ hx p hp hxp ξ₁ ξ₂ v hξ
      have hpΩ : p ∈ overlap e := hY.mem_of_eq x hxO p hxp
      obtain rfl : attach e B p = x := hY.eq_of_eq hxO hxp
      have h1 : 1 ≤ overlapGauge e p := by
        obtain ⟨b, hb, h'⟩ := id hpΩ
        rw [overlapGauge_eq hb hpΩ]
        exact hx b _ (attach_eq hb).symm
      have hd₁ := hY.isLocalDiffeomorphAt₁ _ hxO
      have hdf := hY.isLocalDiffeomorphAt p hpΩ
      have h2 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : O → N) ⟨attach e B p, hxO⟩ ξ₁ : E) =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (attach e B) p ξ₂ := by
        have h3 : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) s₁ (attach e B p)) := by
          rw [← hd₁.mfderivToContinuousLinearEquiv_coe (by simp)]
          exact ContinuousLinearEquiv.injective _
        refine h3 ?_
        have h4 := mfderiv_comp (⟨attach e B p, hxO⟩ : O) (hd₁.mdifferentiableAt (by simp))
          ((hOv ⟨attach e B p, hxO⟩).mdifferentiableAt (by simp))
        have h5 := mfderiv_comp p (hd₁.mdifferentiableAt (by simp))
          (hdf.mdifferentiableAt (by simp))
        have h6 : s₁ ∘ attach e B =ᶠ[𝓝 p] s₂ := by
          filter_upwards [hY.isOpen₂.mem_nhds hpΩ] with q hq using hY.glue q hq
        rw [h6.mfderiv_eq] at h5
        rw [h4] at hξ
        exact Eq.trans (b := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) s₂ p ξ₂ : E)) hξ
          (congrArg (fun T : E →L[ℝ] E ↦ T ξ₂) h5)
      obtain ⟨η, hη⟩ := (bijective_mfderiv_of_isLocalDiffeomorph hΩv ⟨p, hpΩ⟩).2 ξ₂
      have h7 := hA₀' ⟨p, hpΩ⟩ (η, v)
      have h8 := mfderiv_comp (⟨p, hpΩ⟩ : Ω) (hdf.mdifferentiableAt (by simp))
        ((hΩv ⟨p, hpΩ⟩).mdifferentiableAt (by simp))
      have h9 : A₀ ⟨p, hpΩ⟩ (L₀ (ξ₂, v)) = θ (attach e B p)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (attach e B) p ξ₂, v) := by
        have h10 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (attach e B ∘ (Subtype.val : Ω → E)) ⟨p, hpΩ⟩ η : E) =
            mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (attach e B) p ξ₂ := by
          rw [h8, ← hη]
          rfl
        rw [← h10, ← hη]
        exact h7
      have h11 : L p = A ⟨p, hpΩ⟩ := hL1 ⟨p, hpΩ⟩ h1
      change C (κ (attach e B p)) (θ (attach e B p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
        (Subtype.val : O → N) ⟨attach e B p, hxO⟩ ξ₁, v)) = L p (L₀ (ξ₂, v))
      rw [h11]
      change _ = C (κ (attach e B p)) (A₀ ⟨p, hpΩ⟩ (L₀ (ξ₂, v)))
      rw [h9]
      exact congrArg (fun ζ : E ↦ C (κ (attach e B p)) (θ (attach e B p) (ζ, v))) h2)
  exact ⟨Θ, hΘ⟩

end TopComb.FixedSetClosing
