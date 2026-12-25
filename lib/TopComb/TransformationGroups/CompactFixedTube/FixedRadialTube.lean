module

public import TopComb.TransformationGroups.CompactFixedTube.FixedRetraction
public import TopComb.TransformationGroups.CompactNonprincipalTube.RadialEndPoint
public import TopComb.TransformationGroups.NonprincipalTube.Tube

/-!
# Foliated tubes in fixed point sets for radial functions

Let a group `G` act on a manifold `M` which is realized equivariantly in an orthogonal
representation (`Realization`), let `H` be a subgroup, and let `f` be a radial function on the image
of `M^H`, invariant under the normalizer `N(H)`. For small `c` the part of `M^H` where `f ≤ c` is
foliated by the flow lines of the normalized gradient field from the level `f = c` to the zero set,
and the foliation is equivariant under `N(H)` (`isFoliatedTube_of_isRadialFunction`). Through every
point of `M^H` with small positive value of `f` there is a smooth curve in `M^H` along which `f` has
a positive derivative (`exists_curve_of_isRadialFunction`). For `H = 1` this is the case treated in
`TopComb.TransformationGroups.CompactNonprincipalTube.RadialTube`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Metric Manifold
open TopComb.NonprincipalTube (Realization IsFoliatedTube fixedLocus fixedBase InvariantRetraction
  flatCurve flatCurve_of_pos flatCurve_of_nonpos mul_exp_le_of_nonpos)
open TopComb.CompactNonprincipalTube
open scoped ContDiff

namespace TopComb.CompactFixedTube

variable {G M E B V : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace B]
  {I : ModelWithCorners ℝ E B} [TopologicalSpace M] [ChartedSpace B M] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {τ : G →* Equiv.Perm M} {ρ : G →* (V ≃L[ℝ] V)} {W W' : Set V} {i : M → V} {r : V → M}
  {H : Subgroup G} {f a : V → ℝ} {R : V → V} {c₁ : ℝ} {Φ : V → ℝ → V} {e : V → V}

/-- A constant function whose value is zero or larger than `c` has foliated tubes. -/
theorem isFoliatedTube_const {b c : ℝ} (hc : 0 < c) (hb : b = 0 ∨ c < b) :
    IsFoliatedTube I τ H (fun _ => b) c (fun x _ => x) id id := by
  have h1 : b ≠ c := fun h => by rcases hb with h2 | h2 <;> linarith
  have h2 : b ≤ c → b = 0 := fun h => hb.resolve_right h.not_gt
  have h3 : 0 < b → ¬ b ≤ c := fun h h4 => h.ne' (h2 h4)
  exact
    { one := fun x _ _ => rfl
      mem := fun x hx _ _ _ => hx
      value := fun x _ hx => absurd hx h1
      value_zero := fun x _ hx => absurd hx h1
      smooth_curve := fun x _ hx => absurd hx h1
      continuousOn := continuous_fst.continuousOn
      smoothOn := contMDiff_fst.contMDiffOn
      smul := fun _ _ _ _ _ _ _ => rfl
      foot_mem := fun x _ h0 hx => absurd hx (h3 h0)
      foot_smooth := contMDiffOn_id
      curve_foot := fun x _ h0 hx => absurd hx (h3 h0)
      foot_curve := fun x _ _ _ _ => rfl
      proj_mem := fun x hx h0 => ⟨hx, h2 h0⟩
      proj_fixed := fun _ _ _ => rfl
      proj_curve := fun _ _ _ _ _ => rfl
      proj_continuousOn := continuousOn_id
      proj_smul := fun _ _ _ _ _ => rfl }

variable (h : Realization I τ ρ W i r)

include h

/-- Smoothness of the flow on the submanifold, for smooth initial points and times. -/
theorem contMDiffWithinAt_flow
    (hΦ : IsFlowLines (normalizerRep ρ H) f R (fixedBase ρ H (range i)) c₁ Φ)
    {E' B' X : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace B']
    {I' : ModelWithCorners ℝ E' B'} [TopologicalSpace X] [ChartedSpace B' X] {g : X → M}
    {s : X → ℝ} {A : Set X} {x : X} (hx : x ∈ A) (hg : ContMDiffWithinAt I' I ∞ g A x)
    (hs : ContMDiffWithinAt I' 𝓘(ℝ, ℝ) ∞ s A x)
    (hA : ∀ x ∈ A, g x ∈ fixedLocus τ H ∧ 0 < f (i (g x)) ∧
      f (i (g x)) ≤ c₁ ∧
      f (i (g x)) * Real.exp (s x) ≤ c₁) :
    ContMDiffWithinAt I' I ∞ (fun x => r (Φ (i (g x)) (s x))) A x := by
  obtain ⟨h1, h2, h3, h4⟩ := hA x hx
  have h1' := (h.mem_fixedBase_iff (ρ := ρ)).mpr h1
  obtain ⟨Ψ, hΨ, he⟩ := hΦ.smooth _ h1' h2 h3 _ h4
  have h5 : ContMDiffWithinAt I' 𝓘(ℝ, V × ℝ) ∞ (fun x => (i (g x), s x)) A x :=
    ((h.smooth _).comp_contMDiffWithinAt x hg).prodMk_space hs
  have h6 : ContMDiffWithinAt I' 𝓘(ℝ, V) ∞ (fun x => Ψ (i (g x), s x)) A x :=
    (hΨ.contMDiff _).comp_contMDiffWithinAt x h5
  have h7 : ∀ᶠ y in 𝓝[A] x, Φ (i (g y)) (s y) = Ψ (i (g y), s y) := by
    filter_upwards [h5.continuousWithinAt.tendsto.eventually he, self_mem_nhdsWithin] with y hy hyA
    obtain ⟨h8, -, h9, h10⟩ := hA y hyA
    exact hy ((h.mem_fixedBase_iff (ρ := ρ)).mpr h8) h9 h10
  have h8 : Φ (i (g x)) (s x) = Ψ (i (g x), s x) := h7.self_of_nhdsWithin hx
  have h9 := (h.retract_smooth.contMDiffAt (h.isOpen.mem_nhds
    (h.invariant.subset (hΦ.mem _ h1' h2 h3 _ h4).1)))
  rw [h8] at h9
  refine (h9.comp_contMDiffWithinAt (f := fun x => Ψ (i (g x), s x)) x h6).congr_of_eventuallyEq
    ?_ ?_
  · filter_upwards [h7] with y hy
    rw [hy]
    rfl
  · rw [h8]
    rfl

/-- **Foliated tubes in a realization.** -/
theorem isFoliatedTube_of_isRadialFunction
    (hinv : InvariantRetraction (normalizerRep ρ H) (fixedBase ρ H (range i)) W' R)
    (hf : IsRadialFunction (normalizerRep ρ H) f a R (fixedBase ρ H (range i)) c₁)
    (hΦ : IsFlowLines (normalizerRep ρ H) f R (fixedBase ρ H (range i)) c₁ Φ)
    (he : IsEndPoint f (fixedBase ρ H (range i)) c₁ Φ e) {c : ℝ} (hc : 0 < c) (hcc : c < c₁) :
    IsFoliatedTube I τ H (fun x => f (i x)) c
      (fun x t => r (flatCurve (Φ (i x)) (e (i x)) t)) (fun y => r (e (i y)))
      (fun y => r (Φ (i y) (Real.log (c / f (i y))))) := by
  have hY {x : M} : x ∈ fixedLocus τ H → i x ∈ fixedBase ρ H (range i) :=
    (h.mem_fixedBase_iff (ρ := ρ)).mpr
  have hs {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : 1 - t⁻¹ ≤ 0 :=
    sub_nonpos.mpr ((one_le_inv₀ ht.1).mpr ht.2)
  have hle {a s : ℝ} (ha : 0 < a) (ha' : a ≤ c) (hs : s ≤ 0) : a * Real.exp s < c₁ :=
    ((mul_exp_le_of_nonpos ha.le hs).trans ha').trans_lt hcc
  -- the points of the curves
  have hcurve : ∀ x ∈ fixedLocus τ H, f (i x) = c → ∀ t ∈ Ioc (0 : ℝ) 1,
      flatCurve (Φ (i x)) (e (i x)) t = Φ (i x) (1 - t⁻¹) ∧
      Φ (i x) (1 - t⁻¹) ∈ fixedBase ρ H (range i) ∧
      f (Φ (i x) (1 - t⁻¹)) = c * Real.exp (1 - t⁻¹) := by
    intro x hx hxc t ht
    have h0 : 0 < f (i x) := hxc ▸ hc
    have h1 := (hle h0 hxc.le (hs ht)).le
    have h2 : f (i x) ≤ c₁ := hxc.trans_le hcc.le
    refine ⟨flatCurve_of_pos ht.1, hΦ.mem _ (hY hx) h0 h2 _ h1, ?_⟩
    rw [hΦ.prod _ (hY hx) h0 h2 _ h1, hxc]
  have hend : ∀ x ∈ fixedLocus τ H, f (i x) ≤ c →
      e (i x) ∈ fixedBase ρ H (range i) ∧ f (e (i x)) = 0 := by
    intro x hx hxc
    rcases (hf.nonneg (i x)).eq_or_lt' with h0 | h0
    · rw [he.fixed _ h0]
      exact ⟨hY hx, h0⟩
    · exact he.mem hf hinv hΦ (hY hx) h0 (hxc.trans_lt hcc)
  have hall : ∀ x ∈ fixedLocus τ H, f (i x) = c → ∀ t ∈ Icc (0 : ℝ) 1,
      flatCurve (Φ (i x)) (e (i x)) t ∈ fixedBase ρ H (range i) := by
    intro x hx hxc t ht
    rcases ht.1.eq_or_lt with rfl | h0
    · rw [flatCurve_of_nonpos le_rfl]
      exact (hend x hx hxc.le).1
    · obtain ⟨h1, h2, -⟩ := hcurve x hx hxc t ⟨h0, ht.2⟩
      rwa [h1]
  -- the time to the level `c`
  have hlog : ∀ y, 0 < f (i y) → f (i y) * Real.exp (Real.log (c / f (i y))) = c := by
    intro y hy
    rw [Real.exp_log (div_pos hc hy), mul_div_cancel₀ _ hy.ne']
  have hfoot : ∀ y ∈ fixedLocus τ H, 0 < f (i y) → f (i y) ≤ c →
      Φ (i y) (Real.log (c / f (i y))) ∈ fixedBase ρ H (range i) ∧
      f (Φ (i y) (Real.log (c / f (i y)))) = c := by
    intro y hy h0 hyc
    have h1 := (hlog y h0).trans_le hcc.le
    refine ⟨hΦ.mem _ (hY hy) h0 (hyc.trans hcc.le) _ h1, ?_⟩
    rw [hΦ.prod _ (hY hy) h0 (hyc.trans hcc.le) _ h1, hlog y h0]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx hxc
    rw [flatCurve_of_pos one_pos, inv_one, sub_self, hΦ.zero, h.leftInverse]
  · exact fun x hx hxc t ht => h.retract_mem (hall x hx hxc t ht)
  · intro x hx hxc t ht
    obtain ⟨h1, h2, h3⟩ := hcurve x hx hxc t ht
    rw [h1, h.apply_retract h2, h3]
  · intro x hx hxc
    obtain ⟨h1, h2⟩ := hend x hx hxc.le
    rw [flatCurve_of_nonpos le_rfl, h.apply_retract h1, h2]
  · intro x hx hxc
    obtain ⟨t₁, ht₁, h1⟩ := he.smooth (i x) (hY hx) (hc.trans_eq hxc.symm) (hxc.trans_lt hcc)
    have h2 := (h1.mono fun t (ht : t ∈ Icc (0 : ℝ) 1) => ht.2.trans_lt ht₁).contMDiffOn
    exact h.retract_smooth.comp h2 fun t ht => h.invariant.subset (hall x hx hxc t ht).1
  · have h1 : ContinuousOn (fun p : M × ℝ => flatCurve (Φ (i p.1)) (e (i p.1)) p.2)
        ({x ∈ fixedLocus τ H | f (i x) = c} ×ˢ Icc 0 1) :=
      (he.continuousOn_flatCurve hf hΦ).comp (f := fun p : M × ℝ => (i p.1, p.2))
        ((h.smooth.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
        fun p hp => ⟨⟨hY hp.1.1, by rw [hp.1.2]; exact ⟨hc, hcc⟩⟩, hp.2.2⟩
    exact h.retract_smooth.continuousOn.comp h1 fun p hp =>
      h.invariant.subset (hall p.1 hp.1.1 hp.1.2 p.2 hp.2).1
  · intro p hp
    refine ContMDiffWithinAt.congr (contMDiffWithinAt_flow h hΦ (I' := I.prod 𝓘(ℝ, ℝ))
      (g := Prod.fst) (s := fun p => 1 - p.2⁻¹) hp contMDiffWithinAt_fst ?_ ?_) ?_ ?_
    · have h1 : ContDiffAt ℝ ∞ (fun t : ℝ => 1 - t⁻¹) p.2 :=
        contDiffAt_const.sub (contDiffAt_inv ℝ hp.2.1.ne')
      exact h1.contMDiffAt.comp_contMDiffWithinAt p contMDiffWithinAt_snd
    · intro x hx
      have h0 : 0 < f (i x.1) := hx.1.2 ▸ hc
      exact ⟨hx.1.1, h0, hx.1.2.trans_le hcc.le, (hle h0 hx.1.2.le (hs hx.2)).le⟩
    · intro x hx
      rw [(hcurve x.1 hx.1.1 hx.1.2 x.2 hx.2).1]
    · rw [(hcurve p.1 hp.1.1 hp.1.2 p.2 hp.2).1]
  · intro n hn x hx hxc t ht
    rw [← h.retract_smul n (hall x hx hxc t ht), h.equivariant]
    congr 1
    have h0 : 0 < f (i x) := hxc ▸ hc
    rcases ht.1.eq_or_lt with rfl | h1
    · rw [flatCurve_of_nonpos le_rfl, flatCurve_of_nonpos le_rfl]
      exact he.smul hf hinv hΦ ⟨n, hn⟩ (hY hx) (hxc.trans_lt hcc)
    · rw [flatCurve_of_pos h1, flatCurve_of_pos h1]
      exact hΦ.smul ⟨n, hn⟩ _ (hY hx) h0 (hxc.trans_le hcc.le) _ (hle h0 hxc.le (hs ⟨h1, ht.2⟩)).le
  · intro y hy h0 hyc
    obtain ⟨h1, h2⟩ := hfoot y hy h0 hyc
    exact ⟨h.retract_mem h1, by rw [h.apply_retract h1, h2]⟩
  · intro y hy
    refine contMDiffWithinAt_flow h hΦ (g := id) hy contMDiffWithinAt_id ?_ fun x hx =>
      ⟨hx.1, hx.2.1, hx.2.2.trans hcc.le, (hlog x hx.2.1).trans_le hcc.le⟩
    have h1 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => f (i y)) y :=
      (hf.smooth.contDiffAt (hf.isOpen_pos.mem_nhds hy.2.1)).contMDiffAt.comp y (h.smooth y)
    have h2 : ContDiffAt ℝ ∞ (fun a : ℝ => Real.log (c / a)) (f (i y)) :=
      (contDiffAt_const.div contDiffAt_id hy.2.1.ne').log (div_pos hc hy.2.1).ne'
    exact (h2.contMDiffAt.comp y h1).contMDiffWithinAt
  · intro y hy h0 hyc
    obtain ⟨h1, h2⟩ := hfoot y hy h0 hyc
    have h3 : Real.log (f (i y) / c) = -Real.log (c / f (i y)) := by
      rw [← Real.log_inv, inv_div]
    have h4 : Real.log (f (i y) / c) ≤ 0 :=
      Real.log_nonpos (div_nonneg h0.le hc.le) ((div_le_one hc).mpr hyc)
    rw [h.apply_retract h1, flatCurve_of_pos (inv_pos.mpr (by linarith)), inv_inv, h3,
      show (1 : ℝ) - (1 - -Real.log (c / f (i y))) = -Real.log (c / f (i y)) by ring,
      hΦ.add _ (hY hy) h0 (hyc.trans hcc.le) _ _ ((hlog y h0).trans_le hcc.le), add_neg_cancel,
      hΦ.zero, h.leftInverse]
    rw [add_neg_cancel, Real.exp_zero, mul_one]
    exact hyc.trans hcc.le
  · intro x hx hxc t ht
    obtain ⟨h1, h2, h3⟩ := hcurve x hx hxc t ht
    have h0 : 0 < f (i x) := hxc ▸ hc
    have h4 : Real.log (c / (c * Real.exp (1 - t⁻¹))) = -(1 - t⁻¹) := by
      rw [div_mul_cancel_left₀ hc.ne', Real.log_inv, Real.log_exp]
    rw [h1, h.apply_retract h2, h3, h4, hΦ.add _ (hY hx) h0 (hxc.trans_le hcc.le) _ _
      (hle h0 hxc.le (hs ht)).le, add_neg_cancel, hΦ.zero, h.leftInverse]
    rw [add_neg_cancel, Real.exp_zero, mul_one]
    exact hxc.trans_le hcc.le
  · intro y hy hyc
    obtain ⟨h1, h2⟩ := hend y hy hyc
    exact ⟨h.retract_mem h1, by rw [h.apply_retract h1, h2]⟩
  · intro y hy h0
    rw [he.fixed _ h0, h.leftInverse]
  · intro x hx hxc t ht
    have h0 : 0 < f (i x) := hxc ▸ hc
    rw [flatCurve_of_nonpos le_rfl]
    rcases ht.1.eq_or_lt with rfl | h1
    · obtain ⟨h2, h3⟩ := hend x hx hxc.le
      rw [flatCurve_of_nonpos le_rfl, h.apply_retract h2, he.fixed _ h3]
    · obtain ⟨h2, h3, -⟩ := hcurve x hx hxc t ⟨h1, ht.2⟩
      rw [h2, h.apply_retract h3, he.flow hΦ (hY hx) h0 (hxc.trans_lt hcc)
        (hle h0 hxc.le (hs ⟨h1, ht.2⟩))]
  · have h1 := (he.continuousOn hf hΦ).comp (f := i) h.smooth.continuous.continuousOn
      (s := {y ∈ fixedLocus τ H | f (i y) ≤ c}) fun y hy => ⟨hY hy.1, hy.2.trans_lt hcc⟩
    exact h.retract_smooth.continuousOn.comp h1 fun y hy =>
      h.invariant.subset (hend y hy.1 hy.2).1.1
  · intro n hn y hy hyc
    have h1 : e (ρ n (i y)) = ρ n (e (i y)) :=
      he.smul hf hinv hΦ ⟨n, hn⟩ (hY hy) (hyc.trans_lt hcc)
    rw [h.equivariant, h1, h.retract_smul n (hend y hy hyc).1]

/-- Through the points of `M^H` with small positive values of `f` there are smooth curves in `M^H`
along which the derivative of `f` is the value of `f`. -/
theorem exists_curve_of_isRadialFunction
    (hΦ : IsFlowLines (normalizerRep ρ H) f R (fixedBase ρ H (range i)) c₁ Φ) {x : M}
    (hx : x ∈ fixedLocus τ H) (h0 : 0 < f (i x)) (h2 : f (i x) < c₁) :
    ∃ σ : ℝ → M, σ 0 = x ∧ ContMDiffAt 𝓘(ℝ, ℝ) I ∞ σ 0 ∧ (∀ᶠ s in 𝓝 0, σ s ∈ fixedLocus τ H) ∧
      HasDerivAt (fun s => f (i (σ s))) (f (i x)) 0 := by
  have hxY := (h.mem_fixedBase_iff (ρ := ρ)).mpr hx
  let A : Set ℝ := {s | f (i x) * Real.exp s < c₁}
  have hA : IsOpen A := isOpen_lt (continuous_const.mul Real.continuous_exp) continuous_const
  have hA0 : (0 : ℝ) ∈ A := by simpa [A] using h2
  have hm : ∀ s ∈ A, Φ (i x) s ∈ fixedBase ρ H (range i) := fun s hs =>
    hΦ.mem _ hxY h0 h2.le s hs.le
  refine ⟨fun s => r (Φ (i x) s), ?_, ?_, ?_, ?_⟩
  · simp only
    rw [hΦ.zero, h.leftInverse]
  · exact (contMDiffWithinAt_flow h hΦ (g := fun _ => x) (s := id) hA0 contMDiffWithinAt_const
      contMDiffWithinAt_id fun s hs => ⟨hx, h0, h2.le, hs.le⟩).contMDiffAt (hA.mem_nhds hA0)
  · filter_upwards [hA.mem_nhds hA0] with s hs using h.retract_mem (hm s hs)
  · have h3 := (Real.hasDerivAt_exp 0).const_mul (f (i x))
    rw [Real.exp_zero, mul_one] at h3
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [hA.mem_nhds hA0] with s hs
    rw [h.apply_retract (hm s hs), hΦ.prod _ hxY h0 h2.le s hs.le]

end TopComb.CompactFixedTube
