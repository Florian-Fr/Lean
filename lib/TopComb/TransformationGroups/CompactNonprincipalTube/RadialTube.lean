module

public import TopComb.TransformationGroups.CompactNonprincipalTube.RadialEndPoint
public import TopComb.TransformationGroups.NonprincipalTube.Tube

/-!
# Foliated tubes for radial functions

Let a group `G` act on a manifold `M` which is realized equivariantly in an orthogonal
representation (`Realization`), and let `f` be a radial function on the image of `M`. For small `c`
the part of `M` where `f ≤ c` is foliated by the flow lines of the normalized gradient field from
the level `f = c` to the zero set (`isFoliatedTube_of_isRadialFunction`). Through every point with
`0 < f ≤ c₁/2` there is a smooth curve along which `f` has a positive derivative
(`exists_curve_of_isRadialFunction`).
-/

@[expose] public section

noncomputable section

open Set Topology Filter Metric Manifold
open TopComb.NonprincipalTube (Realization IsFoliatedTube fixedLocus InvariantRetraction flatCurve
  flatCurve_of_pos flatCurve_of_nonpos mul_exp_le_of_nonpos)
open scoped ContDiff

namespace TopComb.CompactNonprincipalTube

variable {G M E B V : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace B]
  {I : ModelWithCorners ℝ E B} [TopologicalSpace M] [ChartedSpace B M] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {τ : G →* Equiv.Perm M} {ρ : G →* (V ≃L[ℝ] V)} {W : Set V} {i : M → V} {r : V → M}
  {f a : V → ℝ} {c₁ : ℝ} {Φ : V → ℝ → V} {e : V → V}

omit [TopologicalSpace M] in
theorem mem_fixedLocus_bot (x : M) : x ∈ fixedLocus τ (⊥ : Subgroup G) := by
  intro k hk
  rw [Subgroup.mem_bot.mp hk, map_one]
  rfl

variable (h : Realization I τ ρ W i r)

include h

omit [FiniteDimensional ℝ V] in
theorem apply_retract' {z : V} (hz : z ∈ range i) : i (r z) = z := by
  obtain ⟨x, rfl⟩ := hz
  rw [h.leftInverse]

omit [FiniteDimensional ℝ V] in
theorem retract_apply (n : G) {z : V} (hz : z ∈ range i) : r (ρ n z) = τ n (r z) := by
  obtain ⟨x, rfl⟩ := hz
  rw [← h.equivariant, h.leftInverse, h.leftInverse]

/-- Smoothness of the flow on the submanifold, for smooth initial points and times. -/
theorem contMDiffWithinAt_flow (hΦ : IsFlowLines ρ f (i ∘ r) (range i) c₁ Φ)
    {E' B' X : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace B']
    {I' : ModelWithCorners ℝ E' B'} [TopologicalSpace X] [ChartedSpace B' X] {g : X → M}
    {s : X → ℝ} {A : Set X} {x : X} (hx : x ∈ A) (hg : ContMDiffWithinAt I' I ∞ g A x)
    (hs : ContMDiffWithinAt I' 𝓘(ℝ, ℝ) ∞ s A x)
    (hA : ∀ x ∈ A, 0 < f (i (g x)) ∧
      f (i (g x)) ≤ c₁ ∧
      f (i (g x)) * Real.exp (s x) ≤ c₁) :
    ContMDiffWithinAt I' I ∞ (fun x => r (Φ (i (g x)) (s x))) A x := by
  obtain ⟨h2, h3, h4⟩ := hA x hx
  have h1' := mem_range_self (f := i) (g x)
  obtain ⟨Ψ, hΨ, he⟩ := hΦ.smooth _ h1' h2 h3 _ h4
  have h5 : ContMDiffWithinAt I' 𝓘(ℝ, V × ℝ) ∞ (fun x => (i (g x), s x)) A x :=
    ((h.smooth _).comp_contMDiffWithinAt x hg).prodMk_space hs
  have h6 : ContMDiffWithinAt I' 𝓘(ℝ, V) ∞ (fun x => Ψ (i (g x), s x)) A x :=
    (hΨ.contMDiff _).comp_contMDiffWithinAt x h5
  have h7 : ∀ᶠ y in 𝓝[A] x, Φ (i (g y)) (s y) = Ψ (i (g y), s y) := by
    filter_upwards [h5.continuousWithinAt.tendsto.eventually he, self_mem_nhdsWithin] with y hy hyA
    obtain ⟨-, h9, h10⟩ := hA y hyA
    exact hy (mem_range_self (f := i) (g y)) h9 h10
  have h8 : Φ (i (g x)) (s x) = Ψ (i (g x), s x) := h7.self_of_nhdsWithin hx
  have h9 := (h.retract_smooth.contMDiffAt (h.isOpen.mem_nhds
    (h.invariant.subset (hΦ.mem _ h1' h2 h3 _ h4))))
  rw [h8] at h9
  refine (h9.comp_contMDiffWithinAt (f := fun x => Ψ (i (g x), s x)) x h6).congr_of_eventuallyEq
    ?_ ?_
  · filter_upwards [h7] with y hy
    rw [hy]
    rfl
  · rw [h8]
    rfl

/-- **Foliated tubes in a realization.** -/
theorem isFoliatedTube_of_isRadialFunction (hf : IsRadialFunction ρ f a (i ∘ r) (range i) c₁)
    (hΦ : IsFlowLines ρ f (i ∘ r) (range i) c₁ Φ)
    (he : IsEndPoint f (range i) c₁ Φ e) {c : ℝ} (hc : 0 < c) (hcc : c < c₁) :
    IsFoliatedTube I τ ⊥ (fun x => f (i x)) c
      (fun x t => r (flatCurve (Φ (i x)) (e (i x)) t)) (fun y => r (e (i y)))
      (fun y => r (Φ (i y) (Real.log (c / f (i y))))) := by
  have hinv := h.invariant
  have hM (x : M) : x ∈ fixedLocus τ (⊥ : Subgroup G) := mem_fixedLocus_bot x
  have hs {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : 1 - t⁻¹ ≤ 0 :=
    sub_nonpos.mpr ((one_le_inv₀ ht.1).mpr ht.2)
  have hle {a s : ℝ} (ha : 0 < a) (ha' : a ≤ c) (hs : s ≤ 0) : a * Real.exp s < c₁ :=
    ((mul_exp_le_of_nonpos ha.le hs).trans ha').trans_lt hcc
  -- the points of the curves
  have hcurve : ∀ x, f (i x) = c → ∀ t ∈ Ioc (0 : ℝ) 1,
      flatCurve (Φ (i x)) (e (i x)) t = Φ (i x) (1 - t⁻¹) ∧
      Φ (i x) (1 - t⁻¹) ∈ range i ∧
      f (Φ (i x) (1 - t⁻¹)) = c * Real.exp (1 - t⁻¹) := by
    intro x hxc t ht
    have h0 : 0 < f (i x) := hxc ▸ hc
    have h1 := (hle h0 hxc.le (hs ht)).le
    have h2 : f (i x) ≤ c₁ := hxc.trans_le hcc.le
    refine ⟨flatCurve_of_pos ht.1, hΦ.mem _ (mem_range_self x) h0 h2 _ h1, ?_⟩
    rw [hΦ.prod _ (mem_range_self x) h0 h2 _ h1, hxc]
  have hend : ∀ x, f (i x) ≤ c →
      e (i x) ∈ range i ∧ f (e (i x)) = 0 := by
    intro x hxc
    rcases (hf.nonneg (i x)).eq_or_lt' with h0 | h0
    · rw [he.fixed _ h0]
      exact ⟨mem_range_self x, h0⟩
    · exact he.mem hf hinv hΦ (mem_range_self x) h0 (hxc.trans_lt hcc)
  have hall : ∀ x, f (i x) = c → ∀ t ∈ Icc (0 : ℝ) 1,
      flatCurve (Φ (i x)) (e (i x)) t ∈ range i := by
    intro x hxc t ht
    rcases ht.1.eq_or_lt with rfl | h0
    · rw [flatCurve_of_nonpos le_rfl]
      exact (hend x hxc.le).1
    · obtain ⟨h1, h2, -⟩ := hcurve x hxc t ⟨h0, ht.2⟩
      rwa [h1]
  -- the time to the level `c`
  have hlog : ∀ y, 0 < f (i y) → f (i y) * Real.exp (Real.log (c / f (i y))) = c := by
    intro y hy
    rw [Real.exp_log (div_pos hc hy), mul_div_cancel₀ _ hy.ne']
  have hfoot : ∀ y, 0 < f (i y) → f (i y) ≤ c →
      Φ (i y) (Real.log (c / f (i y))) ∈ range i ∧
      f (Φ (i y) (Real.log (c / f (i y)))) = c := by
    intro y h0 hyc
    have h1 := (hlog y h0).trans_le hcc.le
    refine ⟨hΦ.mem _ (mem_range_self y) h0 (hyc.trans hcc.le) _ h1, ?_⟩
    rw [hΦ.prod _ (mem_range_self y) h0 (hyc.trans hcc.le) _ h1, hlog y h0]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx hxc
    rw [flatCurve_of_pos one_pos, inv_one, sub_self, hΦ.zero, h.leftInverse]
  · exact fun x hx hxc t ht => hM _
  · intro x hx hxc t ht
    obtain ⟨h1, h2, h3⟩ := hcurve x hxc t ht
    rw [h1, apply_retract' h h2, h3]
  · intro x hx hxc
    obtain ⟨h1, h2⟩ := hend x hxc.le
    rw [flatCurve_of_nonpos le_rfl, apply_retract' h h1, h2]
  · intro x hx hxc
    obtain ⟨t₁, ht₁, h1⟩ := he.smooth (i x) (mem_range_self x) (hc.trans_eq hxc.symm)
      (hxc.trans_lt hcc)
    have h2 := (h1.mono fun t (ht : t ∈ Icc (0 : ℝ) 1) => ht.2.trans_lt ht₁).contMDiffOn
    exact h.retract_smooth.comp h2 fun t ht => hinv.subset (hall x hxc t ht)
  · have h1 : ContinuousOn (fun p : M × ℝ => flatCurve (Φ (i p.1)) (e (i p.1)) p.2)
        ({x ∈ fixedLocus τ (⊥ : Subgroup G) | f (i x) = c} ×ˢ Icc 0 1) :=
      (he.continuousOn_flatCurve hf hΦ).comp (f := fun p : M × ℝ => (i p.1, p.2))
        ((h.smooth.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
        fun p hp => ⟨⟨mem_range_self p.1, by rw [hp.1.2]; exact ⟨hc, hcc⟩⟩, hp.2.2⟩
    exact h.retract_smooth.continuousOn.comp h1 fun p hp =>
      hinv.subset (hall p.1 hp.1.2 p.2 hp.2)
  · intro p hp
    refine ContMDiffWithinAt.congr (contMDiffWithinAt_flow h hΦ (I' := I.prod 𝓘(ℝ, ℝ))
      (g := Prod.fst) (s := fun p => 1 - p.2⁻¹) hp contMDiffWithinAt_fst ?_ ?_) ?_ ?_
    · have h1 : ContDiffAt ℝ ∞ (fun t : ℝ => 1 - t⁻¹) p.2 :=
        contDiffAt_const.sub (contDiffAt_inv ℝ hp.2.1.ne')
      exact h1.contMDiffAt.comp_contMDiffWithinAt p contMDiffWithinAt_snd
    · intro x hx
      have h0 : 0 < f (i x.1) := hx.1.2 ▸ hc
      exact ⟨h0, hx.1.2.trans_le hcc.le, (hle h0 hx.1.2.le (hs hx.2)).le⟩
    · intro x hx
      rw [(hcurve x.1 hx.1.2 x.2 hx.2).1]
    · rw [(hcurve p.1 hp.1.2 p.2 hp.2).1]
  · intro n hn x hx hxc t ht
    rw [← retract_apply h n (hall x hxc t ht), h.equivariant]
    congr 1
    have h0 : 0 < f (i x) := hxc ▸ hc
    rcases ht.1.eq_or_lt with rfl | h1
    · rw [flatCurve_of_nonpos le_rfl, flatCurve_of_nonpos le_rfl,
        he.smul hf hinv hΦ n (mem_range_self x) (hxc.trans_lt hcc)]
    · rw [flatCurve_of_pos h1, flatCurve_of_pos h1]
      exact hΦ.smul n _ (mem_range_self x) h0 (hxc.trans_le hcc.le) _
        (hle h0 hxc.le (hs ⟨h1, ht.2⟩)).le
  · intro y hy h0 hyc
    obtain ⟨h1, h2⟩ := hfoot y h0 hyc
    exact ⟨hM _, by rw [apply_retract' h h1, h2]⟩
  · intro y hy
    refine contMDiffWithinAt_flow h hΦ (g := id) hy contMDiffWithinAt_id ?_ fun x hx =>
      ⟨hx.2.1, hx.2.2.trans hcc.le, (hlog x hx.2.1).trans_le hcc.le⟩
    have h1 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => f (i y)) y :=
      (hf.smooth.contDiffAt (hf.isOpen_pos.mem_nhds hy.2.1)).contMDiffAt.comp y (h.smooth y)
    have h2 : ContDiffAt ℝ ∞ (fun a : ℝ => Real.log (c / a)) (f (i y)) :=
      (contDiffAt_const.div contDiffAt_id hy.2.1.ne').log (div_pos hc hy.2.1).ne'
    exact (h2.contMDiffAt.comp y h1).contMDiffWithinAt
  · intro y hy h0 hyc
    obtain ⟨h1, h2⟩ := hfoot y h0 hyc
    have h3 : Real.log (f (i y) / c) = -Real.log (c / f (i y)) := by
      rw [← Real.log_inv, inv_div]
    have h4 : Real.log (f (i y) / c) ≤ 0 :=
      Real.log_nonpos (div_nonneg h0.le hc.le) ((div_le_one hc).mpr hyc)
    rw [apply_retract' h h1, flatCurve_of_pos (inv_pos.mpr (by linarith)), inv_inv, h3,
      show (1 : ℝ) - (1 - -Real.log (c / f (i y))) = -Real.log (c / f (i y)) by ring,
      hΦ.add _ (mem_range_self y) h0 (hyc.trans hcc.le) _ _ ((hlog y h0).trans_le hcc.le),
      add_neg_cancel,
      hΦ.zero, h.leftInverse]
    rw [add_neg_cancel, Real.exp_zero, mul_one]
    exact hyc.trans hcc.le
  · intro x hx hxc t ht
    obtain ⟨h1, h2, h3⟩ := hcurve x hxc t ht
    have h0 : 0 < f (i x) := hxc ▸ hc
    have h4 : Real.log (c / (c * Real.exp (1 - t⁻¹))) = -(1 - t⁻¹) := by
      rw [div_mul_cancel_left₀ hc.ne', Real.log_inv, Real.log_exp]
    rw [h1, apply_retract' h h2, h3, h4, hΦ.add _ (mem_range_self x) h0 (hxc.trans_le hcc.le) _ _
      (hle h0 hxc.le (hs ht)).le, add_neg_cancel, hΦ.zero, h.leftInverse]
    rw [add_neg_cancel, Real.exp_zero, mul_one]
    exact hxc.trans_le hcc.le
  · intro y hy hyc
    obtain ⟨h1, h2⟩ := hend y hyc
    exact ⟨hM _, by rw [apply_retract' h h1, h2]⟩
  · intro y hy h0
    rw [he.fixed _ h0, h.leftInverse]
  · intro x hx hxc t ht
    have h0 : 0 < f (i x) := hxc ▸ hc
    rw [flatCurve_of_nonpos le_rfl]
    rcases ht.1.eq_or_lt with rfl | h1
    · obtain ⟨h2, h3⟩ := hend x hxc.le
      rw [flatCurve_of_nonpos le_rfl, apply_retract' h h2, he.fixed _ h3]
    · obtain ⟨h2, h3, -⟩ := hcurve x hxc t ⟨h1, ht.2⟩
      rw [h2, apply_retract' h h3, he.flow hΦ (mem_range_self x) h0 (hxc.trans_lt hcc)
        (hle h0 hxc.le (hs ⟨h1, ht.2⟩))]
  · have h1 := (he.continuousOn hf hΦ).comp (f := i) h.smooth.continuous.continuousOn
      (s := {y ∈ fixedLocus τ (⊥ : Subgroup G) | f (i y) ≤ c}) fun y hy =>
        ⟨mem_range_self y, hy.2.trans_lt hcc⟩
    exact h.retract_smooth.continuousOn.comp h1 fun y hy => hinv.subset (hend y hy.2).1
  · intro n hn y hy hyc
    rw [h.equivariant, he.smul hf hinv hΦ n (mem_range_self y) (hyc.trans_lt hcc),
      retract_apply h n (hend y hyc).1]

/-- Through the points with small positive values of `f` there are smooth curves along which the
derivative of `f` is the value of `f`. -/
theorem exists_curve_of_isRadialFunction (hΦ : IsFlowLines ρ f (i ∘ r) (range i) c₁ Φ) {x : M}
    (h0 : 0 < f (i x)) (h2 : f (i x) < c₁) :
    ∃ σ : ℝ → M, σ 0 = x ∧ ContMDiffAt 𝓘(ℝ, ℝ) I ∞ σ 0 ∧
      HasDerivAt (fun s => f (i (σ s))) (f (i x)) 0 := by
  have hxY := mem_range_self (f := i) x
  let A : Set ℝ := {s | f (i x) * Real.exp s < c₁}
  have hA : IsOpen A := isOpen_lt (continuous_const.mul Real.continuous_exp) continuous_const
  have hA0 : (0 : ℝ) ∈ A := by simpa [A] using h2
  refine ⟨fun s => r (Φ (i x) s), ?_, ?_, ?_⟩
  · simp only
    rw [hΦ.zero, h.leftInverse]
  · exact (contMDiffWithinAt_flow h hΦ (g := fun _ => x) (s := id) hA0 contMDiffWithinAt_const
      contMDiffWithinAt_id fun s hs => ⟨h0, h2.le, hs.le⟩).contMDiffAt (hA.mem_nhds hA0)
  · have h3 := (Real.hasDerivAt_exp 0).const_mul (f (i x))
    rw [Real.exp_zero, mul_one] at h3
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [hA.mem_nhds hA0] with s hs
    rw [apply_retract' h (hΦ.mem _ hxY h0 h2.le s hs.le), hΦ.prod _ hxY h0 h2.le s hs.le]

end TopComb.CompactNonprincipalTube
