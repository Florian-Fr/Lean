module

public import TopComb.TransformationGroups.SmoothActions.Orbits
public import TopComb.TransformationGroups.SmoothBundles.NormalizerQuotient
public import TauCeti.Geometry.Manifold.SmoothApprox

/-!
# Maps into homogeneous spaces, given by representatives

Let `H` be a closed subgroup of a Lie group `G`. A function `s : E → G` defines the function
`y ↦ s(y)H` into `G ⧸ H`; the function `s` need not be continuous. This file has the smoothness of
such functions, expressed by local smooth representatives, and three tools for them:

* `TopComb.SmoothModAt`: `y ↦ s(y)H` is smooth at a point;
* `TopComb.exists_smoothMod_homotopy`: relative smoothing of maps into `Q ⧸ H`, for `H ≤ Q ≤ G`;
* `TopComb.exists_pushIntoSubgroup`: a neighbourhood of `Q` is
  deformed into `Q` by left multiplication with elements that depend on `gQ` only;
* `TopComb.exists_smooth_lift_sphere`: smooth lifts `S(V) → K` for a transitive representation.
-/

@[expose] public section

noncomputable section

open Set Function MulAction Manifold Topology Module Filter TauCeti

open scoped ContDiff Manifold

namespace TopComb

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ EG HG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Smooth maps into `G ⧸ H`.** The function `y ↦ s(y)H` is represented near `y₀` by a function
with values in `G` that is smooth at `y₀`. -/
def SmoothModAt (H : Subgroup G) (s : E → G) (y₀ : E) : Prop :=
  ∃ s' : E → G, ContMDiffAt 𝓘(ℝ, E) I ∞ s' y₀ ∧ ∀ᶠ y in 𝓝 y₀, (s' y : G ⧸ H) = s y

variable {I}

theorem SmoothModAt.congr {H : Subgroup G} {s t : E → G} {y₀ : E} (h : SmoothModAt I H s y₀)
    (hst : ∀ᶠ y in 𝓝 y₀, (t y : G ⧸ H) = s y) : SmoothModAt I H t y₀ := by
  obtain ⟨s', hs', hss'⟩ := h
  refine ⟨s', hs', ?_⟩
  filter_upwards [hst, hss'] with y h1 h2
  rw [h1, h2]

variable [LieGroup I ∞ G]

/-- Smooth maps into `G ⧸ H` are continuous. -/
theorem SmoothModAt.continuousAt {H : Subgroup G} {s : E → G} {y₀ : E} (h : SmoothModAt I H s y₀) :
    ContinuousAt (fun y ↦ (s y : G ⧸ H)) y₀ := by
  obtain ⟨s', hs', hss'⟩ := h
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  exact (continuous_quot_mk.continuousAt.comp hs'.continuousAt).congr hss'

variable [FiniteDimensional ℝ EG] [T2Space G] [I.Boundaryless]

/-! ### Relative smoothing -/

/-- **Relative smoothing of maps into `Q ⧸ H`.** Let `H ≤ Q` be closed subgroups of the compact
Lie group `G`. A continuous map `y ↦ s(y)H` from an open subset `U` of `E` into `Q ⧸ H` that is
smooth near the closed set `A` is homotopic, relative to `A`, to a smooth map into `Q ⧸ H`. -/
theorem exists_smoothMod_homotopy [CompactSpace G] [FiniteDimensional ℝ E] {H Q : Subgroup G}
    (hH : IsClosed (H : Set G)) (hQ : IsClosed (Q : Set G)) (hHQ : H ≤ Q) {U : Set E}
    (hU : IsOpen U) {s : E → G} (hsQ : ∀ y ∈ U, s y ∈ Q)
    (hs : ContinuousOn (fun y ↦ (s y : G ⧸ H)) U) {A O : Set E} (hA : IsClosed A) (hO : IsOpen O)
    (hAO : A ∩ U ⊆ O) (hsm : ∀ y ∈ O ∩ U, SmoothModAt I H s y) :
    ∃ Γ : ℝ → E → G, (∀ t, ∀ y ∈ U, Γ t y ∈ Q) ∧
      ContinuousOn (fun p : ℝ × E ↦ (Γ p.1 p.2 : G ⧸ H)) (univ ×ˢ U) ∧
      (∀ y ∈ U, (Γ 0 y : G ⧸ H) = s y) ∧ (∀ t, ∀ y ∈ A ∩ U, (Γ t y : G ⧸ H) = s y) ∧
      ∀ y ∈ U, SmoothModAt I H (Γ 1) y := by
  classical
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  -- The manifold `Q ⧸ H`.
  let _ := subgroupChartedSpace I hQ
  have := lieGroup_subgroupChartedSpace I hQ
  let H' : Subgroup Q := H.subgroupOf Q
  have hH' : IsClosed (H' : Set Q) := hH.preimage continuous_subtype_val
  let IQ := 𝓘(ℝ, SubgroupModelSpace I Q)
  let _ := Subgroup.quotientChartedSpaceOfIsClosed IQ hH'
  have := Subgroup.isManifold_quotientOfIsClosed (I := IQ) hH'
  have hsub := Subgroup.isSubmersion_quotientMk (I := IQ) hH'
  have : CompactSpace Q := isCompact_iff_compactSpace.1 hQ.isCompact
  have : T2Space (Q ⧸ H') := by
    have := hH'
    infer_instance
  have : T2Space (G ⧸ H) := by
    have := hH
    infer_instance
  let j : Q ⧸ H' → G ⧸ H := Quotient.map' (s₁ := QuotientGroup.leftRel H')
    (s₂ := QuotientGroup.leftRel H) (fun q ↦ (q : G)) fun a b hab ↦ by
      rw [QuotientGroup.leftRel_apply] at hab ⊢
      exact hab
  have hjmk : ∀ q : Q, j (q : Q ⧸ H') = ((q : G) : G ⧸ H) := fun q ↦ rfl
  have hjc : Continuous j :=
    (isQuotientMap_quotient_mk' (X := Q)
      (s := QuotientGroup.leftRel H')).continuous_iff.2
      (continuous_quot_mk.comp continuous_subtype_val)
  have hji : Injective j := by
    intro a b hab
    induction a using QuotientGroup.induction_on with | H a => ?_
    induction b using QuotientGroup.induction_on with | H b => ?_
    rw [hjmk, hjmk, QuotientGroup.eq] at hab
    exact QuotientGroup.eq.2 hab
  have hje : IsEmbedding j := (hjc.isClosedEmbedding hji).isEmbedding
  -- The map `f : U → Q ⧸ H`.
  let U' : TopologicalSpace.Opens E := ⟨U, hU⟩
  let f : C(U', Q ⧸ H') :=
    { toFun := fun y ↦ ((⟨s y, hsQ y y.2⟩ : Q) : Q ⧸ H')
      continuous_toFun := by
        rw [hje.continuous_iff]
        exact continuousOn_iff_continuous_domRestrict.1 hs }
  have hfsm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Subgroup.QuotientModelSpace IQ H') ∞ f
      ((↑) ⁻¹' O : Set U') := by
    rintro ⟨y, hy⟩ hyO
    obtain ⟨s', hs', hss'⟩ := hsm y ⟨hyO, hy⟩
    have hmem : ∀ z ∈ U, (s' z : G ⧸ H) = s z → s' z ∈ Q := fun z hz h ↦ by
      have h1 := hHQ (QuotientGroup.eq.1 h.symm)
      exact (Q.mul_mem_cancel_left (Q.inv_mem (hsQ z hz))).1 h1
    obtain ⟨r, hr, hrQ⟩ := exists_contMDiffAt_retraction_subgroup I hQ
      ⟨s' y, hmem y hy hss'.self_of_nhds⟩
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Subgroup.QuotientModelSpace IQ H') ∞
        (fun z ↦ (r (s' z) : Q ⧸ H')) y :=
      hsub.contMDiff.contMDiffAt.comp y (hr.comp y hs')
    have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Subgroup.QuotientModelSpace IQ H') ∞
        (fun z : U' ↦ (r (s' z) : Q ⧸ H')) ⟨y, hy⟩ :=
      ContMDiffAt.comp (g := fun z ↦ (r (s' z) : Q ⧸ H')) (f := ((↑) : U' → E)) ⟨y, hy⟩ h1
        contMDiff_subtype_val.contMDiffAt
    refine (h2.congr_of_eventuallyEq ?_).contMDiffWithinAt
    have h3 : ∀ᶠ z in 𝓝 y, ∀ hz : z ∈ U, f ⟨z, hz⟩ = (r (s' z) : Q ⧸ H') := by
      filter_upwards [hss', hs'.continuousAt.eventually hrQ] with z h4 h5 hz
      rw [h5 ⟨s' z, hmem z hz h4⟩ rfl]
      exact hji h4.symm
    filter_upwards [(continuous_subtype_val.tendsto (⟨y, hy⟩ : U')).eventually h3] with z hz
    exact hz z.2
  have : ProperSpace E := FiniteDimensional.proper_real E
  have : SecondCountableTopology E := secondCountable_of_proper
  have : LocallyCompactSpace U' := hU.locallyCompactSpace
  have : SigmaCompactSpace U' := sigmaCompactSpace_of_locallyCompact_secondCountable
  obtain ⟨g, hg, ⟨F⟩⟩ := f.exists_contMDiff_homotopicRel (I := 𝓘(ℝ, E))
    (J := 𝓘(ℝ, Subgroup.QuotientModelSpace IQ H')) (⊤ : ℕ∞) (S := (↑) ⁻¹' A) (U := (↑) ⁻¹' O)
    (hA.preimage continuous_subtype_val)
    ((hO.preimage continuous_subtype_val).mem_nhdsSet.2 fun y hy ↦ hAO ⟨hy, y.2⟩) hfsm
  let Γ : ℝ → E → G := fun t y ↦
    if hy : y ∈ U then ((F (projIcc 0 1 zero_le_one t, ⟨y, hy⟩)).out : Q) else 1
  have hΓ : ∀ t y (hy : y ∈ U),
      Γ t y = ((F (projIcc 0 1 zero_le_one t, ⟨y, hy⟩)).out : Q) := fun t y hy ↦ by
    simp only [Γ]
    rw [dite_eq_left hy]
  have hΓj : ∀ t y (hy : y ∈ U),
      (Γ t y : G ⧸ H) = j (F (projIcc 0 1 zero_le_one t, ⟨y, hy⟩)) := fun t y hy ↦ by
    rw [hΓ t y hy, ← hjmk, QuotientGroup.out_eq']
  have hjf : ∀ y (hy : y ∈ U), j (f ⟨y, hy⟩) = s y := fun y hy ↦ rfl
  refine ⟨Γ, fun t y hy ↦ ?_, ?_, fun y hy ↦ ?_, fun t y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rw [hΓ t y hy]
    exact Subtype.coe_prop _
  · rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous fun p : (univ ×ˢ U : Set (ℝ × E)) ↦
        j (F (projIcc 0 1 zero_le_one p.1.1, ⟨p.1.2, p.2.2⟩)) :=
      hjc.comp (F.continuous.comp (((continuous_projIcc).comp
        (continuous_fst.comp continuous_subtype_val)).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _)))
    exact h1.congr fun p ↦ (hΓj p.1.1 p.1.2 p.2.2).symm
  · rw [hΓj 0 y hy, projIcc_left, ← hjf y hy]
    exact congrArg j (F.apply_zero _)
  · rw [hΓj t y hy.2, ← hjf y hy.2]
    exact congrArg j (F.eq_fst _ (show (⟨y, hy.2⟩ : U') ∈ ((↑) ⁻¹' A : Set U') from hy.1))
  · let g' : E → Q ⧸ H' := fun z ↦ if hz : z ∈ U then g ⟨z, hz⟩ else (1 : Q)
    have hg' : ∀ z (hz : z ∈ U), g' z = g ⟨z, hz⟩ := fun z hz ↦ by
      simp only [g']
      rw [dite_eq_left hz]
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Subgroup.QuotientModelSpace IQ H') ∞ g' y := by
      refine (contMDiffAt_subtype_iff (U := U') (x := ⟨y, hy⟩)).1 ?_
      exact hg.contMDiffAt.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ hg' z z.2)
    obtain ⟨W, hW, hyW, l, -, hl, hlW⟩ := hsub.exists_contMDiffOn_section (g' y).out
    rw [QuotientGroup.out_eq'] at hyW
    refine ⟨fun z ↦ (l (g' z) : G), (contMDiff_subgroup_val I hQ).contMDiffAt.comp y
      ((hl.contMDiffAt (hW.mem_nhds hyW)).comp y h1), ?_⟩
    filter_upwards [h1.continuousAt (hW.mem_nhds hyW), hU.mem_nhds hy] with z hz hzU
    rw [hΓj 1 z hzU, projIcc_right, ← hjmk]
    refine congrArg j ((hlW _ hz).trans ((hg' z hzU).trans ?_))
    exact (F.apply_one _).symm

/-! ### Deformation into a subgroup -/

include I in
omit [T2Space G] in
/-- **Deformation of a neighbourhood of a closed subgroup into the subgroup.** Let `Q` be a closed
subgroup of a Lie group. There are an open neighbourhood `O` of `Q` and elements `δ(t, g)`,
`0 ≤ t ≤ 1`, that depend continuously on `t` and `g ∈ O`, such that `δ(1, g) = 1`,
`δ(0, g) g ∈ Q`, `δ(t, q) = 1` for `q ∈ Q`, and `δ(t, g q) = δ(t, g)` for `q ∈ Q`. -/
theorem exists_pushIntoSubgroup {Q : Subgroup G} (hQ : IsClosed (Q : Set G)) :
    ∃ (O : Set G) (δ : ℝ → G → G), IsOpen O ∧ (Q : Set G) ⊆ O ∧
      ContinuousOn (fun p : ℝ × G ↦ δ p.1 p.2) (Icc 0 1 ×ˢ O) ∧ (∀ g ∈ O, δ 1 g = 1) ∧
      (∀ g ∈ O, δ 0 g * g ∈ Q) ∧ (∀ t, ∀ q ∈ Q, δ t q = 1) ∧
      ∀ g ∈ O, ∀ q ∈ Q, g * q ∈ O ∧ ∀ t, δ t (g * q) = δ t g := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hQ
  have := Subgroup.isManifold_quotientOfIsClosed (I := I) hQ
  have hsub := Subgroup.isSubmersion_quotientMk (I := I) hQ
  obtain ⟨W, hW, h1W, l, hl1, hl, hlW⟩ := hsub.exists_contMDiffOn_section (1 : G)
  have hmkc : Continuous (QuotientGroup.mk : G → G ⧸ Q) := continuous_quot_mk
  let x₀ : G ⧸ Q := (1 : G)
  let c := extChartAt 𝓘(ℝ, Subgroup.QuotientModelSpace I Q) x₀
  have hc₀ : x₀ ∈ c.source := mem_extChartAt_source x₀
  have hct : IsOpen c.target := isOpen_extChartAt_target x₀
  have hcs : ContinuousOn c.symm c.target := continuousOn_extChartAt_symm x₀
  have hcc : ContinuousOn c c.source := continuousOn_extChartAt x₀
  have hcso : IsOpen c.source := isOpen_extChartAt_source x₀
  -- A ball in the chart whose points correspond to points of `W`.
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 (hcs.isOpen_inter_preimage hct hW) (c x₀)
    ⟨c.map_source hc₀, by rw [mem_preimage, c.left_inv hc₀]; exact h1W⟩
  let D : Set (G ⧸ Q) := c.source ∩ c ⁻¹' Metric.ball (c x₀) ε
  have hD : IsOpen D := hcc.isOpen_inter_preimage hcso Metric.isOpen_ball
  have hx₀D : x₀ ∈ D := ⟨hc₀, Metric.mem_ball_self hε⟩
  have hDW : D ⊆ W := fun x hx ↦ by
    have h1 := (hεW hx.2).2
    rwa [mem_preimage, c.left_inv hx.1] at h1
  let γ : ℝ × (G ⧸ Q) → Subgroup.QuotientModelSpace I Q := fun p ↦ c x₀ + p.1 • (c p.2 - c x₀)
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ D, γ (t, x) ∈ Metric.ball (c x₀) ε := by
    intro t ht x hx
    have h1 := (convex_ball (c x₀) ε).add_smul_sub_mem (Metric.mem_ball_self hε) hx.2 ht
    exact h1
  have hc2 : ContinuousOn (fun p : ℝ × (G ⧸ Q) ↦ c p.2) (Icc 0 1 ×ˢ D) :=
    ContinuousOn.comp (g := c) (t := c.source) hcc continuousOn_snd fun p hp ↦ hp.2.1
  have hγc : ContinuousOn γ (Icc 0 1 ×ˢ D) :=
    continuousOn_const.add (continuousOn_fst.smul (hc2.sub continuousOn_const))
  have hlc : ContinuousOn l W := hl.continuousOn
  let δ : ℝ → G → G := fun t g ↦ l (c.symm (γ (t, (g : G ⧸ Q)))) * (l (g : G ⧸ Q))⁻¹
  have hδ : ∀ t (g g' : G), (g : G ⧸ Q) = g' → δ t g = δ t g' := fun t g g' h ↦ by
    simp only [δ, h]
  have hδ1 : ∀ t, δ t 1 = 1 := fun t ↦ by
    have h1 : γ (t, x₀) = c x₀ := by simp [γ]
    change l (c.symm (γ (t, x₀))) * (l x₀)⁻¹ = 1
    rw [h1, c.left_inv hc₀, mul_inv_cancel]
  have hqmk : ∀ q ∈ Q, (q : G ⧸ Q) = x₀ := fun q hq ↦ by
    refine QuotientGroup.eq.2 ?_
    rw [mul_one]
    exact Q.inv_mem hq
  have hmulmk : ∀ (g : G), ∀ q ∈ Q, ((g * q : G) : G ⧸ Q) = g := fun g q hq ↦ by
    refine QuotientGroup.eq.2 ?_
    rw [mul_inv_rev, inv_mul_cancel_right]
    exact Q.inv_mem hq
  refine ⟨QuotientGroup.mk ⁻¹' D, δ, hD.preimage hmkc, fun q hq ↦ ?_, ?_, fun g hg ↦ ?_,
    fun g hg ↦ ?_, fun t q hq ↦ ?_, fun g hg q hq ↦ ⟨?_, fun t ↦ hδ t _ _ (hmulmk g q hq)⟩⟩
  · rw [mem_preimage, hqmk q hq]
    exact hx₀D
  · have h1 : ContinuousOn (fun p : ℝ × G ↦ γ (p.1, (p.2 : G ⧸ Q)))
        (Icc 0 1 ×ˢ (QuotientGroup.mk ⁻¹' D)) :=
      hγc.comp (continuous_fst.prodMk (hmkc.comp continuous_snd)).continuousOn
        fun p hp ↦ ⟨hp.1, hp.2⟩
    refine ContinuousOn.mul (hlc.comp (hcs.comp h1 fun p hp ↦ (hεW (hγ _ hp.1 _ hp.2)).1)
      fun p hp ↦ (hεW (hγ _ hp.1 _ hp.2)).2) (ContinuousOn.inv ?_)
    exact hlc.comp (hmkc.comp continuous_snd).continuousOn fun p hp ↦ hDW hp.2
  · have h1 : γ (1, (g : G ⧸ Q)) = c (g : G ⧸ Q) := by simp [γ]
    simp only [δ]
    rw [h1, c.left_inv hg.1, mul_inv_cancel]
  · have h1 : γ (0, (g : G ⧸ Q)) = c x₀ := by simp [γ]
    simp only [δ]
    rw [h1, c.left_inv hc₀]
    have h2 : l x₀ = 1 := hl1
    rw [h2, one_mul]
    exact QuotientGroup.eq.1 (hlW _ (hDW hg))
  · rw [hδ t q 1 (hqmk q hq), hδ1]
  · rw [mem_preimage, hmulmk g q hq]
    exact hg

include I in
omit [I.Boundaryless] in
/-- **Deformation of a neighbourhood of `Q` in `N` into `Q`**, for closed subgroups `Q ≤ N` of a
Lie group `G`. The elements `δ(t, g)` belong to `N` for `g ∈ N`, and they have the properties of
`TopComb.exists_pushIntoSubgroup` for `g ∈ O ∩ N`. -/
theorem exists_pushIntoSubgroup_of_le {Q N : Subgroup G} (hQ : IsClosed (Q : Set G))
    (hN : IsClosed (N : Set G)) (hQN : Q ≤ N) :
    ∃ (O : Set G) (δ : ℝ → G → G), IsOpen O ∧ (Q : Set G) ⊆ O ∧
      ContinuousOn (fun p : ℝ × G ↦ δ p.1 p.2) (Icc 0 1 ×ˢ (O ∩ N)) ∧
      (∀ t, ∀ g ∈ N, δ t g ∈ N) ∧ (∀ g, δ 1 g = 1) ∧
      (∀ g ∈ O ∩ N, δ 0 g * g ∈ Q) ∧ (∀ t, ∀ q ∈ Q, δ t q = 1) ∧
      ∀ g ∈ O ∩ N, ∀ q ∈ Q, g * q ∈ O ∧ ∀ t, δ t (g * q) = δ t g := by
  classical
  let _ := subgroupChartedSpace I hN
  have := lieGroup_subgroupChartedSpace I hN
  obtain ⟨O', δ', hO', hQO', hδ', hδ1', hδ0', hδQ', hδq'⟩ :=
    exists_pushIntoSubgroup (I := 𝓘(ℝ, SubgroupModelSpace I N)) (Q := Q.subgroupOf N)
      (hQ.preimage continuous_subtype_val)
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hO'
  let δ : ℝ → G → G := fun t g ↦ if hg : g ∈ O ∩ N then (δ' t ⟨g, hg.2⟩ : N) else 1
  have hδ : ∀ t g (hg : g ∈ O ∩ N), δ t g = (δ' t ⟨g, hg.2⟩ : N) := fun t g hg ↦ by
    simp only [δ]
    rw [dite_eq_left hg]
  have hδn : ∀ t g, g ∉ O ∩ N → δ t g = 1 := fun t g hg ↦ by
    simp only [δ]
    rw [dite_eq_right hg]
  refine ⟨O, δ, hO, fun q hq ↦ hQO' (show (⟨q, hQN hq⟩ : N) ∈ Q.subgroupOf N from hq), ?_,
    fun t g _ ↦ ?_, fun g ↦ ?_, fun g hg ↦ ?_, fun t q hq ↦ ?_, fun g hg q hq ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict] at hδ' ⊢
    have h1 : Continuous fun p : (Icc (0 : ℝ) 1 ×ˢ (O ∩ N) : Set (ℝ × G)) ↦
        (δ' p.1.1 ⟨p.1.2, p.2.2.2⟩ : G) := by
      let ι : (Icc (0 : ℝ) 1 ×ˢ (O ∩ N) : Set (ℝ × G)) →
          (Icc (0 : ℝ) 1 ×ˢ ((↑) ⁻¹' O) : Set (ℝ × N)) :=
        fun p ↦ ⟨(p.1.1, ⟨p.1.2, p.2.2.2⟩), ⟨p.2.1, p.2.2.1⟩⟩
      have hι : Continuous ι := Continuous.subtype_mk
        ((continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _)) _
      exact continuous_subtype_val.comp (hδ'.comp hι)
    exact h1.congr fun p ↦ (hδ _ _ p.2.2).symm
  · by_cases hg : g ∈ O ∩ N
    · rw [hδ t g hg]
      exact Subtype.coe_prop _
    · rw [hδn t g hg]
      exact N.one_mem
  · by_cases hg : g ∈ O ∩ N
    · rw [hδ 1 g hg, hδ1' _ hg.1]
      rfl
    · exact hδn 1 g hg
  · rw [hδ 0 g hg]
    exact hδ0' ⟨g, hg.2⟩ hg.1
  · by_cases hg : q ∈ O ∩ N
    · rw [hδ t q hg, hδQ' t _ (show (⟨q, hg.2⟩ : N) ∈ Q.subgroupOf N from hq)]
      rfl
    · exact hδn t q hg
  · obtain ⟨h1, h2⟩ := hδq' ⟨g, hg.2⟩ hg.1 ⟨q, hQN hq⟩ hq
    refine ⟨h1, fun t ↦ ?_⟩
    rw [hδ t g hg, hδ t (g * q) ⟨h1, N.mul_mem hg.2 (hQN hq)⟩]
    exact congrArg ((↑) : N → G) (h2 t)

/-! ### Lifts for transitive representations -/

variable {K : Subgroup G} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [DistribMulAction K V] [SMulCommClass K ℝ V] [ContinuousSMul K V]

omit [I.Boundaryless] in
/-- **Smooth lifts for transitive representations.** Let the compact group `K` act linearly on `V`
and transitively on the unit sphere, and let `v₀` be a unit vector. Near every unit vector `u₀`
there is a smooth function `κ` with values in `K`, defined on a neighbourhood `U`, such that
`κ(u) v₀ = u` for all unit vectors `u ∈ U`. -/
theorem exists_smooth_lift_sphere [CompactSpace G] (hK : IsClosed (K : Set G)) {v₀ : V}
    (htrans : ∀ u : V, ‖u‖ = 1 → ∃ k : K, k • v₀ = u) {u₀ : V} (hu₀ : ‖u₀‖ = 1) :
    ∃ (κ : V → K) (U : Set V), IsOpen U ∧ u₀ ∈ U ∧
      ContMDiffOn 𝓘(ℝ, V) I ∞ (fun u ↦ (κ u : G)) U ∧ ∀ u ∈ U, ‖u‖ = 1 → κ u • v₀ = u := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ := subgroupChartedSpace I hK
  have := lieGroup_subgroupChartedSpace I hK
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.isCompact
  let IK := 𝓘(ℝ, SubgroupModelSpace I K)
  have hsm : ContMDiffSMul IK 𝓘(ℝ, V) ∞ K V := isSmoothSubgroupAction_linear I hK V
  have hcl := isClosed_stabilizer_of_contMDiffSMul IK 𝓘(ℝ, V) (G := K) v₀
  let _ := Subgroup.quotientChartedSpaceOfIsClosed IK hcl
  have := Subgroup.isManifold_quotientOfIsClosed (I := IK) hcl
  have hsub := Subgroup.isSubmersion_quotientMk (I := IK) hcl
  have hemb := isSmoothEmbedding_ofQuotientStabilizer IK 𝓘(ℝ, V) (G := K) v₀
  obtain ⟨k₀, hk₀⟩ := htrans u₀ hu₀
  obtain ⟨W, hW, hk₀W, r, hr, hrW⟩ :=
    (hemb.isImmersion.isImmersionAt (k₀ : K ⧸ stabilizer K v₀)).exists_contMDiffOn_retraction
      hemb.isEmbedding
  rw [ofQuotientStabilizer_mk, hk₀] at hk₀W
  obtain ⟨W', hW', hk₀W', l, -, hl, hlW'⟩ := hsub.exists_contMDiffOn_section k₀
  have hr₀ : r u₀ = (k₀ : K ⧸ stabilizer K v₀) := by
    have h1 := hrW (k₀ : K ⧸ stabilizer K v₀) (by
      rw [ofQuotientStabilizer_mk, hk₀]
      exact hk₀W)
    rwa [ofQuotientStabilizer_mk, hk₀] at h1
  refine ⟨l ∘ r, W ∩ r ⁻¹' W', hr.continuousOn.isOpen_inter_preimage hW hW', ⟨hk₀W, ?_⟩,
    (contMDiff_subgroup_val I hK).comp_contMDiffOn
      (hl.comp (hr.mono inter_subset_left) fun u hu ↦ hu.2), ?_⟩
  · rw [mem_preimage, hr₀]
    exact hk₀W'
  · rintro u ⟨huW, hu⟩ hu1
    obtain ⟨k, hk⟩ := htrans u hu1
    have h2 : r u = (k : K ⧸ stabilizer K v₀) := by
      have h3 := hrW (k : K ⧸ stabilizer K v₀) (by
        rw [ofQuotientStabilizer_mk, hk]
        exact huW)
      rwa [ofQuotientStabilizer_mk, hk] at h3
    have h3 := hlW' _ hu
    have h4 := congrArg (ofQuotientStabilizer K v₀) (h3.trans h2)
    rwa [ofQuotientStabilizer_mk, ofQuotientStabilizer_mk, hk] at h4

end TopComb
