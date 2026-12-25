module

public import KushkuleyBalanov.Chapter3.InvariantFoliation
public import TopComb.Manifold.StrongWhitney.Kink
public import TopComb.TransformationGroups.CompactNonprincipalTube.Tube
public import TopComb.TransformationGroups.NonprincipalImages.Resolution

/-!
# Chapter 3, §3.3. Invariant foliations for compact Lie groups

Remark 3.4 extends Lemma 3.6 and Lemma A to the smooth actions of compact Lie groups. The compact
Lie group `G` acts smoothly on the closed manifold `M` with connected orbit space `M/G`, for example
on a connected manifold, and `M'` is the union of the nonprincipal orbits, that is, of the singular
and the exceptional orbits.

* `remark_3_4_lemma_3_6`: an invariant smooth function `f ≥ 0` on `M` with zero set `M'` and without
  critical points in `f⁻¹((0, c])`;
* `remark_3_4_lemma_A`: a closed invariant neighbourhood `U` of `M'`, inside any given one, with
  smooth boundary, and an invariant foliation of `U \ M'` by smooth curves which end in `M'`
  (`InvariantFoliation`);
* `remark_3_4_projection`: the projection `U → M'` along the curves is continuous and equivariant;
* `remark_3_4_orbit_types`: the same for every closed invariant set `N` in the place of `M'` for
  which `x ∈ N` depends only on the isotropy group of `x`;
* `remark_3_4_finite`: the case of finite groups, for which effectiveness is not needed.

The function is `exp(-1/F)`, where `F` is a regularized power of the distance to `M'` in an
equivariant embedding in an orthogonal representation. It takes the place of the integrals over
`G/H` of the functions of the distance to `M^H`. For a subgroup `H` which is not normal such an
integral can be positive at the points of `M'`, since it vanishes only at the points of `M^H` for
which the whole orbit lies in `M^H`. This happens for the action of `SO(3)` on the unit sphere `S⁴`
of the space of the symmetric `3 × 3` matrices with trace `0`: the nonprincipal isotropy groups are
conjugate to `O(2)`, and no point is fixed by all of these.

## Reference

A. Kushkuley, Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*, Lecture Notes
in Mathematics 1632, Springer, 1996, §3.3, pp. 58–61.
-/

@[expose] public section

noncomputable section

open TopComb TopComb.NonprincipalTube TopComb.CompactNonprincipalTube Set Topology MulAction Module
  Manifold
open TopComb.StrongWhitney.Kink (glue_strictMonoOn)
open scoped ContDiff

namespace KushkuleyBalanov

section Sublevel

variable {G M E : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [MulAction G M]

/-- The sublevel sets of a function `F` with foliated tubes, for which `exp(-1/F)` is smooth, are
neighbourhoods of the zero set as in Lemma A. -/
theorem invariantFoliation_of_isFoliatedTube {F : M → ℝ} {N : Set M} (hF : Continuous F)
    (hFN : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ F Nᶜ)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ fun x => expNegInvGlue (F x)) (h0 : ∀ x, 0 ≤ F x)
    (hi : ∀ (g : G) x, F (g • x) = F x) (hz : ∀ x, F x = 0 ↔ x ∈ N) {c : ℝ} (hc : 0 < c)
    (hr : ∀ x, F x = c → mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (fun x => expNegInvGlue (F x)) x ≠ 0)
    {γ : M → ℝ → M} {π q : M → M} (h : IsFoliatedTube 𝓘(ℝ, E) (toPermHom G M) ⊥ F c γ π q) :
    InvariantFoliation G E N {x | F x ≤ c} γ := by
  set f : M → ℝ := fun x => expNegInvGlue (F x) with hfdef
  have hfix : ∀ x : M, x ∈ fixedLocus (toPermHom G M) ⊥ := mem_fixedLocus_bot
  have hnorm : ∀ g : G, g ∈ Subgroup.normalizer ((⊥ : Subgroup G) : Set G) := fun g => by
    rw [Subgroup.mem_normalizer_iff]
    intro k
    simp only [Subgroup.mem_bot]
    exact conj_eq_one_iff.symm
  have heq : ∀ x, f x = expNegInvGlue c ↔ F x = c := fun x =>
    glue_strictMonoOn.injOn.eq_iff (h0 x) hc.le
  have hle : ∀ x, f x ≤ expNegInvGlue c ↔ F x ≤ c := fun x =>
    glue_strictMonoOn.le_iff_le (h0 x) hc.le
  have hNc : IsClosed N := by
    have h1 : N = {x | F x = 0} := by
      ext x
      exact (hz x).symm
    rw [h1]
    exact isClosed_eq hF continuous_const
  -- the boundary is the level `c`
  have hneg : ∀ x, -f x = -expNegInvGlue c → mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (fun y => -f y) x ≠ 0 :=
    fun x hx h1 => by
      refine hr x ((heq x).mp (neg_injective hx)) ?_
      have h2 := mfderiv_neg (I := 𝓘(ℝ, E)) (f := f) (x := x)
      exact neg_eq_zero.mp (h2.symm.trans h1)
  have hset : ({x | F x ≤ c} : Set M) = {x | -f x < -expNegInvGlue c}ᶜ := by
    ext x
    simp [← hle]
  have hfr : frontier {x | F x ≤ c} = {x | F x = c} := by
    have h1 := frontier_lt_eq_of_mfderiv_ne_zero (f := fun x => -f x) hf.continuous.neg
      (-expNegInvGlue c) hneg
    rw [hset, frontier_compl, h1]
    ext x
    exact neg_inj.trans (heq x)
  have hsm := exists_smoothEmbedding_frontier_lt (f := fun x => -f x) hf.neg (-expNegInvGlue c) hneg
    (d := finrank ℝ E - 1) rfl
  have hlevel : ({x ∈ fixedLocus (toPermHom G M) ⊥ | F x = c} : Set M) = {x | F x = c} := by
    ext x
    exact and_iff_right (hfix x)
  have hann : {x | F x ≤ c} \ N = {x ∈ fixedLocus (toPermHom G M) ⊥ | 0 < F x ∧ F x ≤ c} := by
    ext x
    refine ⟨fun hx => ⟨hfix x, (h0 x).lt_of_ne' fun h1 => hx.2 ((hz x).mp h1), hx.1⟩,
      fun hx => ⟨hx.2.2, fun h1 => hx.2.1.ne' ((hz x).mpr h1)⟩⟩
  have hcurve : ∀ x, F x = c → ∀ t ∈ Ioc (0 : ℝ) 1, 0 < F (γ x t) ∧ F (γ x t) ≤ c := by
    intro x hx t ht
    rw [h.value x (hfix x) hx t ht]
    refine ⟨mul_pos hc (Real.exp_pos _), mul_le_of_le_one_right hc.le (Real.exp_le_one_iff.mpr ?_)⟩
    exact sub_nonpos.mpr ((one_le_inv₀ ht.1).mpr ht.2)
  have htime : ∀ y, 0 < F y → F y ≤ c → 1 ≤ 1 - Real.log (F y / c) := fun y hy hyc => by
    linarith [Real.log_nonpos (div_nonneg hy.le hc.le) ((div_le_one hc).mpr hyc)]
  let κ : M → M × ℝ := fun y => (q y, (1 - Real.log (F y / c))⁻¹)
  have hinv : InvOn κ (fun p : M × ℝ => γ p.1 p.2) ({x | F x = c} ×ˢ Ioc 0 1)
      {x ∈ fixedLocus (toPermHom G M) ⊥ | 0 < F x ∧ F x ≤ c} := by
    refine ⟨fun p hp => Prod.ext (h.foot_curve p.1 (hfix _) hp.1 p.2 hp.2) ?_,
      fun y hy => h.curve_foot y (hfix y) hy.2.1 hy.2.2⟩
    change (1 - Real.log (F (γ p.1 p.2) / c))⁻¹ = p.2
    rw [h.value p.1 (hfix _) hp.1 p.2 hp.2, mul_div_cancel_left₀ _ hc.ne', Real.log_exp,
      sub_sub_cancel, inv_inv]
  refine ⟨hNc, fun g x hx => (hz _).mp ((hi g x).trans ((hz x).mpr hx)),
    isClosed_le hF continuous_const, fun x hx => ?_,
    fun g x hx => (hi g x).trans_le hx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact interior_maximal (t := {y | F y < c}) (fun y hy => (le_of_lt hy : F y ≤ c))
      (isOpen_lt hF continuous_const) (((hz x).mpr hx).trans_lt hc)
  · rw [hset, frontier_compl]
    exact hsm
  · rw [hfr]
    exact fun x hx => h.smooth_curve x (hfix x) hx
  · rw [hfr]
    exact fun x hx => h.one x (hfix x) hx
  · rw [hfr]
    exact fun x hx => (hz _).mp (h.value_zero x (hfix x) hx)
  · rw [hfr, ← hlevel]
    exact h.continuousOn
  · rw [hfr]
    exact fun g x hx t ht => h.smul g (hnorm g) x (hfix x) hx t ht
  · rw [hfr, ← hlevel]
    exact h.smoothOn
  · rw [hfr, hann]
    refine hinv.bijOn (fun p hp => ⟨hfix _, hcurve p.1 hp.1 p.2 hp.2⟩) fun y hy => ?_
    have h1 := htime y hy.2.1 hy.2.2
    exact ⟨(h.foot_mem y (hfix y) hy.2.1 hy.2.2).2, inv_pos.mpr (one_pos.trans_le h1),
      inv_le_one_of_one_le₀ h1⟩
  · rw [hfr, hann]
    refine ⟨κ, h.foot_smooth.prodMk fun y hy => ?_, hinv⟩
    have h1 : ContDiffAt ℝ ∞ (fun a : ℝ => (1 - Real.log (a / c))⁻¹) (F y) := by
      refine (contDiffAt_const.sub ((contDiffAt_id.div_const c).log
        (div_pos hy.2.1 hc).ne')).inv ?_
      exact (one_pos.trans_le (htime y hy.2.1 hy.2.2)).ne'
    have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ F y :=
      hFN.contMDiffAt (hNc.isOpen_compl.mem_nhds fun h3 => hy.2.1.ne' ((hz y).mpr h3))
    exact (h1.contMDiffAt.comp y h2).contMDiffWithinAt

end Sublevel

section Lie

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ EG HG) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [CompactSpace M] [MulAction G M] [ContMDiffSMul I 𝓘(ℝ, E) ∞ G M]

include I

/-- **Remark 3.4** (p. 60), for closed unions of orbit types. The compact Lie group `G` acts
smoothly on the closed manifold `M`, and `N` is a closed invariant subset for which `x ∈ N` depends
only on the isotropy group of `x`. There are a smooth invariant function `f` and a number `c > 0`
such that (a) `f` is nonnegative with zero set `N`, and (b) `f` has no critical points in
`f⁻¹((0, c])`. For `0 < b ≤ c` the set `f⁻¹([0, b])` is a closed invariant neighbourhood of `N` with
smooth boundary, and there is a family of smooth curves from its boundary to `N` which is an
invariant foliation of the complement of `N`. -/
theorem remark_3_4_orbit_types {N : Set M} (hN : IsClosed N) (hinv : ∀ (g : G), ∀ x ∈ N, g • x ∈ N)
    (htype : ∀ x y : M, stabilizer G x = stabilizer G y → x ∈ N → y ∈ N) :
    ∃ (f : M → ℝ) (c : ℝ), 0 < c ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f ∧ (∀ (g : G) x, f (g • x) = f x) ∧
      (∀ x, 0 ≤ f x) ∧ (∀ x, f x = 0 ↔ x ∈ N) ∧
      (∀ x, 0 < f x → f x ≤ c → mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x ≠ 0) ∧
      ∀ b, 0 < b → b ≤ c → ∃ γ : M → ℝ → M, InvariantFoliation G E N {x | f x ≤ b} γ := by
  obtain ⟨F, hF, hFN, hf, h0, hi, hz, c₀, hc₀, hσ, ht⟩ :=
    exists_isFoliatedTube_of_stabilizer I 𝓘(ℝ, E) hN hinv htype
  have hmono := glue_strictMonoOn
  have hpos : ∀ x, 0 < expNegInvGlue (F x) ↔ 0 < F x := fun x => by
    have h1 := hmono.lt_iff_lt (mem_Ici.mpr le_rfl) (h0 x)
    rwa [expNegInvGlue.zero] at h1
  have hreg : ∀ x, 0 < F x → F x ≤ c₀ →
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (fun x => expNegInvGlue (F x)) x ≠ 0 := by
    intro x hx hxc
    obtain ⟨σ, h1, h2, h3⟩ := hσ x hx hxc
    have h4 : HasDerivAt (fun s => expNegInvGlue (F (σ s)))
        (expNegInvGlue (F x) * (F x ^ 2)⁻¹ * F x) 0 := by
      have h5 := hasDerivAt_expNegInvGlue hx
      rw [← h1] at h5
      have h6 := h5.comp (0 : ℝ) h3
      rwa [h1] at h6
    refine mfderiv_ne_zero_of_curve hf h1 h2 (ne_of_gt ?_) h4
    have h5 := (hpos x).mpr hx
    positivity
  refine ⟨fun x => expNegInvGlue (F x), expNegInvGlue c₀, expNegInvGlue.pos_of_pos hc₀, hf,
    fun g x => congrArg expNegInvGlue (hi g x), fun x => expNegInvGlue.nonneg _, fun x => ?_,
    fun x hx hxc => hreg x ((hpos x).mp hx) ((hmono.le_iff_le (h0 x) hc₀.le).mp hxc),
    fun b hb hbc => ?_⟩
  · rw [← hz x]
    refine ⟨fun h1 => ?_, fun h1 => ?_⟩
    · by_contra h2
      exact ((hpos x).mpr ((h0 x).lt_of_ne' h2)).ne' h1
    · change expNegInvGlue (F x) = 0
      rw [h1, expNegInvGlue.zero]
  · -- every level `b` is the image of a level of `F`
    obtain ⟨a, ha, hab⟩ : ∃ a ∈ Icc 0 c₀, expNegInvGlue a = b :=
      intermediate_value_Icc hc₀.le (expNegInvGlue.contDiff (n := 0)).continuous.continuousOn
        ⟨expNegInvGlue.zero.trans_le hb.le, hbc⟩
    have ha0 : 0 < a := ha.1.lt_of_ne' fun h1 => by
      rw [h1, expNegInvGlue.zero] at hab
      exact hb.ne hab
    obtain ⟨γ, π, q, h⟩ := ht a ha0 ha.2
    have h1 : {x | expNegInvGlue (F x) ≤ b} = {x | F x ≤ a} := by
      ext x
      rw [← hab]
      exact hmono.le_iff_le (h0 x) ha.1
    rw [h1]
    exact ⟨γ, invariantFoliation_of_isFoliatedTube hF hFN hf h0 hi hz ha0
      (fun x hx => hreg x (ha0.trans_eq hx.symm) (hx.trans_le ha.2)) h⟩

variable [PreconnectedSpace (orbitRel.Quotient G M)]

/-- **Remark 3.4 for Lemma 3.6** (pp. 58–60). The compact Lie group `G` acts smoothly on the closed
manifold `M` with connected orbit space, and `M'` is the union of the nonprincipal orbits. There are
a closed invariant neighbourhood `U` of `M'`, a smooth invariant function `f` and a number `c > 0`
such that (a) `f` is nonnegative with zero set `M'`, and (b) `f` has no critical points in
`f⁻¹((0, c])`. The function is smooth on all of `M`, and `U = f⁻¹([0, c])`. -/
theorem remark_3_4_lemma_3_6 :
    ∃ (U : Set M) (f : M → ℝ) (c : ℝ), 0 < c ∧
      IsClosed U ∧ {x | ¬ IsPrincipalOrbit G x} ⊆ interior U ∧ (∀ (g : G), ∀ x ∈ U, g • x ∈ U) ∧
      U = {x | f x ≤ c} ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f ∧ (∀ (g : G) x, f (g • x) = f x) ∧
      (∀ x, 0 ≤ f x) ∧ (∀ x, f x = 0 ↔ ¬ IsPrincipalOrbit G x) ∧
      ∀ x, 0 < f x → f x ≤ c → mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x ≠ 0 := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := 𝓘(ℝ, E)) ∞
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  obtain ⟨f, c, hc, hf, hi, h0, hz, hr, -⟩ := remark_3_4_orbit_types I (E := E)
    (isClosed_nonprincipal I G 𝓘(ℝ, E) M)
    (fun g x hx h => hx ((isPrincipalOrbit_smul_iff g).mp h))
    (fun x y hxy hx h => hx (h.of_stabilizer_le hxy.le))
  refine ⟨{x | f x ≤ c}, f, c, hc, isClosed_le hf.continuous continuous_const, fun x hx => ?_,
    fun g x hx => (hi g x).trans_le hx, rfl, hf, hi, h0, hz, hr⟩
  exact interior_maximal (t := {y | f y < c}) (fun y hy => (le_of_lt hy : f y ≤ c))
    (isOpen_lt hf.continuous continuous_const) (((hz x).mpr hx).trans_lt hc)

/-- **Remark 3.4 for Lemma A** (p. 60). The compact Lie group `G` acts smoothly on the closed
manifold `M` with connected orbit space, and `M'` is the union of the nonprincipal orbits. In every
neighbourhood `V` of `M'` there is a closed invariant neighbourhood `U` of `M'` with smooth boundary
and with a family of smooth curves from `∂U` to `M'` which is an invariant foliation of `U \ M'`. -/
theorem remark_3_4_lemma_A {V : Set M} (hV : IsOpen V)
    (hMV : {x | ¬ IsPrincipalOrbit G x} ⊆ V) :
    ∃ (U : Set M) (γ : M → ℝ → M), U ⊆ V ∧
      InvariantFoliation G E {x | ¬ IsPrincipalOrbit G x} U γ := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := 𝓘(ℝ, E)) ∞
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  obtain ⟨f, c₀, hc₀, hf, -, h0, hz, -, ht⟩ := remark_3_4_orbit_types I (E := E)
    (isClosed_nonprincipal I G 𝓘(ℝ, E) M)
    (fun g x hx h => hx ((isPrincipalOrbit_smul_iff g).mp h))
    (fun x y hxy hx h => hx (h.of_stabilizer_le hxy.le))
  -- the function is bounded below outside `V`
  obtain ⟨c₁, hc₁, hV₁⟩ : ∃ c₁ > 0, ∀ x, f x ≤ c₁ → x ∈ V := by
    rcases (Vᶜ).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x _ => (compl_empty_iff.mp he) ▸ mem_univ x⟩
    · obtain ⟨y, hy, hmin⟩ :=
        hV.isClosed_compl.isCompact.exists_isMinOn hne hf.continuous.continuousOn
      have hpos : 0 < f y := (h0 y).lt_of_ne' fun h => hy (hMV ((hz y).mp h))
      refine ⟨f y / 2, half_pos hpos, fun x hx => ?_⟩
      by_contra hxV
      exact absurd (hmin hxV) (not_le.mpr (hx.trans_lt (half_lt_self hpos)))
  obtain ⟨γ, h⟩ := ht (min c₀ c₁) (lt_min hc₀ hc₁) (min_le_left _ _)
  exact ⟨{x | f x ≤ min c₀ c₁}, γ, fun x hx => hV₁ x (hx.trans (min_le_right _ _)), h⟩

/-- **Remark 3.4 for Remark 3.2** (p. 60), the continuous projection. In every neighbourhood `V` of
the union `M'` of the nonprincipal orbits there is a neighbourhood `U` as in Lemma A for which the
projection `π : U → M'` along the curves is continuous and equivariant. -/
theorem remark_3_4_projection {V : Set M} (hV : IsOpen V)
    (hMV : {x | ¬ IsPrincipalOrbit G x} ⊆ V) :
    ∃ (U : Set M) (γ : M → ℝ → M) (π : M → M), U ⊆ V ∧
      InvariantFoliation G E {x | ¬ IsPrincipalOrbit G x} U γ ∧
      MapsTo π U {x | ¬ IsPrincipalOrbit G x} ∧ (∀ y, ¬ IsPrincipalOrbit G y → π y = y) ∧
      (∀ x ∈ frontier U, ∀ t ∈ Icc (0 : ℝ) 1, π (γ x t) = γ x 0) ∧ ContinuousOn π U ∧
      ∀ g : G, ∀ y ∈ U, π (g • y) = g • π y := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := 𝓘(ℝ, E)) ∞
  obtain ⟨U, γ, hUV, h⟩ := remark_3_4_lemma_A I (E := E) hV hMV
  obtain ⟨π, h1, h2, h3, h4, h5, -⟩ := remark_3_2 h
  exact ⟨U, γ, π, hUV, h, h1, h2, h3, h4, h5⟩

end Lie

/-- **Remark 3.4 for finite groups.** The conclusions of Lemma 3.6 and Lemma A hold for the smooth
actions of a finite group on a closed manifold with connected orbit space; the action does not have
to be effective. -/
theorem remark_3_4_finite {G M E : Type*} [Group G] [Finite G] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [MulAction G M]
    [PreconnectedSpace (orbitRel.Quotient G M)]
    (hG : ∀ g : G, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ fun x : M => g • x) :
    (∃ (f : M → ℝ) (c : ℝ), 0 < c ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f ∧
      (∀ (g : G) x, f (g • x) = f x) ∧ (∀ x, 0 ≤ f x) ∧
      (∀ x, f x = 0 ↔ ¬ IsPrincipalOrbit G x) ∧
      ∀ x, 0 < f x → f x ≤ c → mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x ≠ 0) ∧
    ∀ V : Set M, IsOpen V → {x | ¬ IsPrincipalOrbit G x} ⊆ V →
      ∃ (U : Set M) (γ : M → ℝ → M), U ⊆ V ∧
        InvariantFoliation G E {x | ¬ IsPrincipalOrbit G x} U γ := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) G := ChartedSpace.ofDiscreteTopology
  have : IsManifold (𝓡 0) ∞ G := IsManifold.of_discreteTopology _
  have : LieGroup (𝓡 0) ∞ G :=
    { contMDiff_mul := contMDiff_of_discreteTopology
      contMDiff_inv := contMDiff_of_discreteTopology }
  have : ContMDiffSMul (𝓡 0) 𝓘(ℝ, E) ∞ G M := ⟨fun p => by
    refine (((hG p.1).comp contMDiff_snd) p).congr_of_eventuallyEq ?_
    have h : ∀ᶠ q : G × M in 𝓝 p, q.1 = p.1 :=
      continuous_fst.continuousAt.eventually (mem_nhds_discrete.2 rfl : {p.1} ∈ 𝓝 p.1)
    exact h.mono fun q hq => by simp [hq]⟩
  refine ⟨?_, fun V hV hMV => remark_3_4_lemma_A (𝓡 0) hV hMV⟩
  obtain ⟨-, f, c, hc, -, -, -, -, h⟩ := remark_3_4_lemma_3_6 (𝓡 0) (G := G) (E := E) (M := M)
  exact ⟨f, c, hc, h⟩

end KushkuleyBalanov
