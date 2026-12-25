module

public import TopComb.TransformationGroups.NonprincipalTube.EndPoint
public import TopComb.Index.EquivHopf.ManifoldRetraction
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Foliated tubes about the larger isotropy types

Let a finite group `G` act smoothly on a compact manifold `M` (without boundary) and let `H` be a
subgroup. On the fixed point set `M^H` consider the closed subset of the points whose isotropy group
is larger than `H`. It is the zero set in `M^H` of a smooth function `F ≥ 0` on `M`, invariant under
the normalizer `N(H)`, such that for all small `c` the part of `M^H` with `0 < F ≤ c` is the product
of the level `F = c` and `(0, 1]`: the factors `(0, 1]` are smooth curves that reach the zero set at
the parameter `0`, and the end point defines a continuous equivariant retraction to the zero set
(`exists_isFoliatedTube`). For `H = 1` this is a tube about the points of `M` with nontrivial
isotropy group.

This is the content of Lemmas 3.6, 3.7 and A and of Remarks 3.2 and 3.3 of A. Kushkuley and
Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*, Lecture Notes in
Mathematics 1632, Springer, 1996, pp. 58–61. The function used here is the product of the squared
displacements in an equivariant embedding in an orthogonal representation; the estimate of its
gradient gives the convergence of the flow lines and the continuity of the end point map.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Metric Manifold
open scoped ContDiff

namespace TopComb.NonprincipalTube

variable {G M : Type*} [Group G]

/-- The points of `M` fixed by the subgroup `H`. -/
def fixedLocus (τ : G →* Equiv.Perm M) (H : Subgroup G) : Set M := {x | ∀ k ∈ H, τ k x = x}

/-- The part `F ≤ c` of `M^H` is foliated by the curves `γ x`, `x` in the level `F = c`, with the
parameter in `[0,1]`; `π` is the projection to the end points at the parameter `0`, and `q`
assigns to a point with `0 < F ≤ c` the point of the level `F = c` on its curve. -/
structure IsFoliatedTube {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace B] (I : ModelWithCorners ℝ E B) [TopologicalSpace M] [ChartedSpace B M]
    (τ : G →* Equiv.Perm M) (H : Subgroup G) (F : M → ℝ) (c : ℝ) (γ : M → ℝ → M)
    (π q : M → M) : Prop where
  /-- The curves start in the level at the parameter `1`. -/
  one : ∀ x ∈ fixedLocus τ H, F x = c → γ x 1 = x
  mem : ∀ x ∈ fixedLocus τ H, F x = c → ∀ t ∈ Icc (0 : ℝ) 1, γ x t ∈ fixedLocus τ H
  value : ∀ x ∈ fixedLocus τ H, F x = c → ∀ t ∈ Ioc (0 : ℝ) 1,
    F (γ x t) = c * Real.exp (1 - t⁻¹)
  /-- The curves end in the zero set at the parameter `0`. -/
  value_zero : ∀ x ∈ fixedLocus τ H, F x = c → F (γ x 0) = 0
  smooth_curve : ∀ x ∈ fixedLocus τ H, F x = c → ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (γ x) (Icc 0 1)
  continuousOn : ContinuousOn (fun p : M × ℝ => γ p.1 p.2)
    ({x ∈ fixedLocus τ H | F x = c} ×ˢ Icc 0 1)
  smoothOn : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun p : M × ℝ => γ p.1 p.2)
    ({x ∈ fixedLocus τ H | F x = c} ×ˢ Ioc 0 1)
  smul : ∀ n ∈ Subgroup.normalizer (H : Set G), ∀ x ∈ fixedLocus τ H, F x = c →
    ∀ t ∈ Icc (0 : ℝ) 1, γ (τ n x) t = τ n (γ x t)
  /-- The inverse of `(x, t) ↦ γ x t`. -/
  foot_mem : ∀ y ∈ fixedLocus τ H, 0 < F y → F y ≤ c → q y ∈ fixedLocus τ H ∧ F (q y) = c
  foot_smooth : ContMDiffOn I I ∞ q {y ∈ fixedLocus τ H | 0 < F y ∧ F y ≤ c}
  curve_foot : ∀ y ∈ fixedLocus τ H, 0 < F y → F y ≤ c →
    γ (q y) (1 - Real.log (F y / c))⁻¹ = y
  foot_curve : ∀ x ∈ fixedLocus τ H, F x = c → ∀ t ∈ Ioc (0 : ℝ) 1, q (γ x t) = x
  /-- The projection to the zero set. -/
  proj_mem : ∀ y ∈ fixedLocus τ H, F y ≤ c → π y ∈ fixedLocus τ H ∧ F (π y) = 0
  proj_fixed : ∀ y ∈ fixedLocus τ H, F y = 0 → π y = y
  proj_curve : ∀ x ∈ fixedLocus τ H, F x = c → ∀ t ∈ Icc (0 : ℝ) 1, π (γ x t) = γ x 0
  proj_continuousOn : ContinuousOn π {y ∈ fixedLocus τ H | F y ≤ c}
  proj_smul : ∀ n ∈ Subgroup.normalizer (H : Set G), ∀ y ∈ fixedLocus τ H, F y ≤ c →
    π (τ n y) = τ n (π y)

section Realization

variable {E B V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace B]
  {I : ModelWithCorners ℝ E B} [TopologicalSpace M] [ChartedSpace B M] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable (I) in
/-- An equivariant realization of `M` in an orthogonal representation with a smooth equivariant
retraction of the open neighbourhood `W`. -/
structure Realization (τ : G →* Equiv.Perm M) (ρ : G →* (V ≃L[ℝ] V)) (W : Set V) (i : M → V)
    (r : V → M) : Prop where
  smooth : ContMDiff I 𝓘(ℝ, V) ∞ i
  equivariant : ∀ g x, i (τ g x) = ρ g (i x)
  isOpen : IsOpen W
  mem : ∀ x, i x ∈ W
  retract_smooth : ContMDiffOn 𝓘(ℝ, V) I ∞ r W
  leftInverse : ∀ x, r (i x) = x
  invariant : InvariantRetraction ρ (range i) W (i ∘ r)

namespace Realization

variable {τ : G →* Equiv.Perm M} {ρ : G →* (V ≃L[ℝ] V)} {W : Set V} {i : M → V} {r : V → M}
  {H : Subgroup G} {J : Finset G} {c₁ : ℝ} {Φ : V → ℝ → V} {e : V → V}
  (h : Realization I τ ρ W i r)

include h

omit [FiniteDimensional ℝ V] in
theorem apply_retract {z : V} (hz : z ∈ fixedBase ρ H (range i)) : i (r z) = z := by
  obtain ⟨x, rfl⟩ := hz.1
  rw [h.leftInverse]

omit [FiniteDimensional ℝ V] in
theorem mem_fixedBase_iff {x : M} : i x ∈ fixedBase ρ H (range i) ↔ x ∈ fixedLocus τ H := by
  refine ⟨fun hx k hk => ?_, fun hx => ⟨mem_range_self x, fun k hk => ?_⟩⟩
  · have h1 := hx.2 k hk
    rw [← h.equivariant] at h1
    rw [← h.leftInverse (τ k x), h1, h.leftInverse]
  · rw [← h.equivariant, hx k hk]

omit [FiniteDimensional ℝ V] in
theorem retract_mem {z : V} (hz : z ∈ fixedBase ρ H (range i)) : r z ∈ fixedLocus τ H := by
  rwa [← h.mem_fixedBase_iff (ρ := ρ), h.apply_retract hz]

omit [FiniteDimensional ℝ V] in
theorem retract_smul (n : G) {z : V} (hz : z ∈ fixedBase ρ H (range i)) :
    r (ρ n z) = τ n (r z) := by
  obtain ⟨x, rfl⟩ := hz.1
  rw [← h.equivariant, h.leftInverse, h.leftInverse]

/-- Smoothness of the flow on the submanifold, for smooth initial points and times. -/
theorem contMDiffWithinAt_flow (hΦ : IsFlowLines ρ (i ∘ r) H J (range i) c₁ Φ)
    {E' B' X : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace B']
    {I' : ModelWithCorners ℝ E' B'} [TopologicalSpace X] [ChartedSpace B' X] {g : X → M}
    {s : X → ℝ} {A : Set X} {x : X} (hx : x ∈ A) (hg : ContMDiffWithinAt I' I ∞ g A x)
    (hs : ContMDiffWithinAt I' 𝓘(ℝ, ℝ) ∞ s A x)
    (hA : ∀ x ∈ A, g x ∈ fixedLocus τ H ∧ 0 < displacementProd ρ (i ∘ r) J (i (g x)) ∧
      displacementProd ρ (i ∘ r) J (i (g x)) ≤ c₁ ∧
      displacementProd ρ (i ∘ r) J (i (g x)) * Real.exp (s x) ≤ c₁) :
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
theorem isFoliatedTube (hJ : ∀ g, g ∈ J ↔ g ∉ H)
    (hΦ : IsFlowLines ρ (i ∘ r) H J (range i) c₁ Φ)
    (he : IsEndPoint ρ (i ∘ r) H J (range i) c₁ Φ e) {c : ℝ} (hc : 0 < c) (hcc : c < c₁) :
    IsFoliatedTube I τ H (fun x => displacementProd ρ (i ∘ r) J (i x)) c
      (fun x t => r (flatCurve (Φ (i x)) (e (i x)) t)) (fun y => r (e (i y)))
      (fun y => r (Φ (i y) (Real.log (c / displacementProd ρ (i ∘ r) J (i y))))) := by
  set f := displacementProd ρ (i ∘ r) J with hf
  have hinv := h.invariant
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
    rw [hf, hΦ.prod _ (hY hx) h0 h2 _ h1, ← hf, hxc]
  have hend : ∀ x ∈ fixedLocus τ H, f (i x) ≤ c →
      e (i x) ∈ fixedBase ρ H (range i) ∧ f (e (i x)) = 0 := by
    intro x hx hxc
    rcases (displacementProd_nonneg ρ (i ∘ r) J (i x)).eq_or_lt' with h0 | h0
    · rw [he.fixed _ h0]
      exact ⟨hY hx, h0⟩
    · exact he.mem hinv hΦ (hY hx) h0 (hxc.trans_lt hcc)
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
    rw [hf, hΦ.prod _ (hY hy) h0 (hyc.trans hcc.le) _ h1, ← hf, hlog y h0]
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
    exact h.retract_smooth.comp h2 fun t ht => hinv.subset (hall x hx hxc t ht).1
  · have h1 : ContinuousOn (fun p : M × ℝ => flatCurve (Φ (i p.1)) (e (i p.1)) p.2)
        ({x ∈ fixedLocus τ H | f (i x) = c} ×ˢ Icc 0 1) :=
      (he.continuousOn_flatCurve hinv hΦ).comp (f := fun p : M × ℝ => (i p.1, p.2))
        ((h.smooth.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
        fun p hp => ⟨⟨hY hp.1.1, by rw [← hf, hp.1.2]; exact ⟨hc, hcc⟩⟩, hp.2.2⟩
    exact h.retract_smooth.continuousOn.comp h1 fun p hp =>
      hinv.subset (hall p.1 hp.1.1 hp.1.2 p.2 hp.2).1
  · intro p hp
    refine ContMDiffWithinAt.congr (h.contMDiffWithinAt_flow hΦ (I' := I.prod 𝓘(ℝ, ℝ))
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
    · rw [flatCurve_of_nonpos le_rfl, flatCurve_of_nonpos le_rfl,
        he.smul hinv hJ hΦ hn (hY hx) (hxc.trans_lt hcc)]
    · rw [flatCurve_of_pos h1, flatCurve_of_pos h1]
      exact hΦ.smul n hn _ (hY hx) h0 (hxc.trans_le hcc.le) _ (hle h0 hxc.le (hs ⟨h1, ht.2⟩)).le
  · intro y hy h0 hyc
    obtain ⟨h1, h2⟩ := hfoot y hy h0 hyc
    exact ⟨h.retract_mem h1, by rw [h.apply_retract h1, h2]⟩
  · intro y hy
    refine h.contMDiffWithinAt_flow hΦ (g := id) hy contMDiffWithinAt_id ?_ fun x hx =>
      ⟨hx.1, hx.2.1, hx.2.2.trans hcc.le, (hlog x hx.2.1).trans_le hcc.le⟩
    have h1 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => f (i y)) y :=
      ((hinv.contDiffOn_displacementProd (J := J)).contDiffAt
        (h.isOpen.mem_nhds (h.mem y))).contMDiffAt.comp y (h.smooth y)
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
  · have h1 := (he.continuousOn hinv hΦ).comp (f := i) h.smooth.continuous.continuousOn
      (s := {y ∈ fixedLocus τ H | f (i y) ≤ c}) fun y hy => ⟨hY hy.1, hy.2.trans_lt hcc⟩
    exact h.retract_smooth.continuousOn.comp h1 fun y hy => hinv.subset (hend y hy.1 hy.2).1.1
  · intro n hn y hy hyc
    rw [h.equivariant, he.smul hinv hJ hΦ hn (hY hy) (hyc.trans_lt hcc),
      h.retract_smul n (hend y hy hyc).1]

end Realization

end Realization

variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace B] {I : ModelWithCorners ℝ E B} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace B M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]

/-- **Foliated tubes about the larger isotropy types.** A finite group `G` acts smoothly on the
compact manifold `M`, and `H` is a subgroup. There is a smooth function `F ≥ 0` on `M`, invariant
under the normalizer of `H`, which vanishes exactly at the points fixed by an element outside `H`.
On `M^H` it has no critical points with small positive values, in the sense that a smooth curve in
`M^H` through such a point has the derivative `F(x) ≠ 0`. For all small `c` the part of `M^H` with
`F ≤ c` is foliated by smooth curves from the level `F = c` to the zero set, with a continuous
equivariant end point map (Kushkuley and Balanov, Lemmas 3.6 and A, Remarks 3.2 and 3.3,
pp. 58–61). -/
theorem exists_isFoliatedTube [Finite G] (τ : G →* Equiv.Perm M)
    (hτ : ∀ g, ContMDiff I I ∞ (τ g)) (H : Subgroup G) :
    ∃ F : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ F ∧ (∀ x, 0 ≤ F x) ∧
      (∀ n ∈ Subgroup.normalizer (H : Set G), ∀ x, F (τ n x) = F x) ∧
      (∀ x, F x = 0 ↔ ∃ g ∉ H, τ g x = x) ∧
      ∃ c₀ > 0, (∀ x ∈ fixedLocus τ H, 0 < F x → F x ≤ c₀ → ∃ σ : ℝ → M, σ 0 = x ∧
          ContMDiffAt 𝓘(ℝ, ℝ) I ∞ σ 0 ∧ (∀ᶠ s in 𝓝 0, σ s ∈ fixedLocus τ H) ∧
          HasDerivAt (fun s => F (σ s)) (F x) 0) ∧
        ∀ c, 0 < c → c ≤ c₀ → ∃ (γ : M → ℝ → M) (π q : M → M),
          IsFoliatedTube I τ H F c γ π q := by
  classical
  rcases isEmpty_or_nonempty M with hM | hM
  · refine ⟨fun _ => 0, contMDiff_const, fun _ => le_rfl, fun _ _ _ => rfl, isEmptyElim, 1,
      one_pos, isEmptyElim, fun c _ _ => ⟨isEmptyElim, id, id, ?_⟩⟩
    have h1 : ∀ s : Set M, s = ∅ := fun s => eq_empty_of_isEmpty s
    refine ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, ?_, ?_,
      fun _ _ => isEmptyElim, isEmptyElim, contMDiffOn_id, isEmptyElim, isEmptyElim, isEmptyElim,
      isEmptyElim, isEmptyElim, continuousOn_id, fun _ _ => isEmptyElim⟩
    · exact fun p => isEmptyElim p.1
    · exact fun p => isEmptyElim p.1
  let _ := Fintype.ofFinite G
  obtain ⟨m, i, δ, r, hi, hie, hr, hW, hre⟩ :=
    EquivHopf.exists_equivariant_smooth_embedding_retraction τ hτ
  set ρ := EquivHopf.shiftRepresentation G (EuclideanSpace ℝ (Fin m))
  have hmem : ∀ x, i x ∈ thickening δ (range i) := fun x =>
    self_subset_thickening hr.pos _ (mem_range_self x)
  have h : Realization I τ ρ (thickening δ (range i)) i r :=
    { smooth := hi.contMDiff
      equivariant := hie
      isOpen := isOpen_thickening
      mem := hmem
      retract_smooth := hr.smooth
      leftInverse := hr.leftInverse
      invariant :=
        { norm_map := EquivHopf.norm_shiftRepresentation
          isCompact := isCompact_range hi.contMDiff.continuous
          isOpen := isOpen_thickening
          subset := range_subset_iff.mpr hmem
          smooth := (hi.contMDiff.comp_contMDiffOn hr.smooth).contDiffOn
          mapsTo := fun z _ => mem_range_self (r z)
          fixed := by
            rintro _ ⟨x, rfl⟩
            exact congrArg i (hr.leftInverse x)
          smul_mem := hW
          equivariant := fun g z hz => by
            rw [Function.comp_apply, hre g z hz, hie, Function.comp_apply] } }
  have hinv := h.invariant
  let J : Finset G := Finset.univ.filter (· ∉ H)
  have hJ : ∀ g, g ∈ J ↔ g ∉ H := fun g => by simp [J]
  obtain ⟨c₁, c, hreg⟩ := exists_isRegularNear (H := H) (J := J) hinv
  obtain ⟨Φ, hΦ⟩ := exists_isFlowLines hinv hJ hreg
  obtain ⟨e, he⟩ := exists_isEndPoint hinv hreg hΦ
  have hsm : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x => displacementProd ρ (i ∘ r) J (i x) := fun x =>
    ((hinv.contDiffOn_displacementProd (J := J)).contDiffAt
      (h.isOpen.mem_nhds (h.mem x))).contMDiffAt.comp x (h.smooth x)
  refine ⟨fun x => displacementProd ρ (i ∘ r) J (i x), hsm,
    fun x => displacementProd_nonneg ρ _ J _, fun n hn x => ?_, fun x => ?_, c₁ / 2,
    half_pos hreg.pos, ?_, fun c hc hcc => ⟨_, _, _, h.isFoliatedTube hJ hΦ he hc
      (hcc.trans_lt (half_lt_self hreg.pos))⟩⟩
  · simp only
    rw [h.equivariant, hinv.displacementProd_conj (mem_iff_conj_mem hJ hn) (h.mem x)]
  · simp only
    rw [displacementProd_eq_zero_iff]
    refine exists_congr fun g => and_congr (hJ g) ?_
    rw [Function.comp_apply, h.leftInverse, ← h.equivariant]
    exact ⟨fun h1 => by rw [← h.leftInverse (τ g x), h1, h.leftInverse], fun h1 => by rw [h1]⟩
  · intro x hx h0 h1
    have hxY := (h.mem_fixedBase_iff (ρ := ρ)).mpr hx
    have h2 := h1.trans_lt (half_lt_self hreg.pos)
    let A : Set ℝ := {s | displacementProd ρ (i ∘ r) J (i x) * Real.exp s < c₁}
    have hA : IsOpen A := isOpen_lt (continuous_const.mul Real.continuous_exp) continuous_const
    have hA0 : (0 : ℝ) ∈ A := by simpa [A] using h2
    have hm : ∀ s ∈ A, Φ (i x) s ∈ fixedBase ρ H (range i) := fun s hs =>
      hΦ.mem _ hxY h0 h2.le s hs.le
    refine ⟨fun s => r (Φ (i x) s), ?_, ?_, ?_, ?_⟩
    · simp only
      rw [hΦ.zero, h.leftInverse]
    · exact (h.contMDiffWithinAt_flow hΦ (g := fun _ => x) (s := id) hA0 contMDiffWithinAt_const
        contMDiffWithinAt_id fun s hs => ⟨hx, h0, h2.le, hs.le⟩).contMDiffAt (hA.mem_nhds hA0)
    · filter_upwards [hA.mem_nhds hA0] with s hs using h.retract_mem (hm s hs)
    · have h3 := (Real.hasDerivAt_exp 0).const_mul (displacementProd ρ (i ∘ r) J (i x))
      rw [Real.exp_zero, mul_one] at h3
      refine h3.congr_of_eventuallyEq ?_
      filter_upwards [hA.mem_nhds hA0] with s hs
      rw [h.apply_retract (hm s hs), hΦ.prod _ hxY h0 h2.le s hs.le]

end TopComb.NonprincipalTube
