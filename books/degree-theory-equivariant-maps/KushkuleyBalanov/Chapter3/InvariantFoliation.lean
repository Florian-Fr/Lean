module

public import TopComb.TransformationGroups.NonprincipalTube.Tube
public import TopComb.TransformationGroups.FiniteManifold
public import TopComb.TransformationGroups.PrincipalOrbit
public import TopComb.TransformationGroups.RegularSphereProduct

/-!
# Chapter 3, §3.3. Invariant foliations about the nonprincipal orbits

A finite group `G` acts smoothly and effectively on a compact connected manifold `M` (without
boundary), and `M'` is the union of the nonprincipal orbits.

* `lemma_3_6`: an invariant smooth function `f ≥ 0` on `M` with zero set `M'` and without critical
  points in `f⁻¹((0, c])`;
* `lemma_A`: a closed invariant neighbourhood `U` of `M'`, inside any given one, with smooth
  boundary, and an invariant foliation of `U \ M'` by smooth curves `γ(x, t)`, `x ∈ ∂U`, which end
  in `M'` at `t = 0` (`InvariantFoliation`);
* `remark_3_2`: the projection `π : U → M'` along the curves is continuous;
* `remark_3_3`: the same for the action of the normalizer of a subgroup `H` on `M^H` with the set
  `M^{>H}` of the points whose isotropy group is larger than `H`.

The function is the product of the squared displacements `‖gx - x‖²` in an equivariant embedding in
an orthogonal representation, in place of the product of functions of the distances to the fixed
point sets on pp. 58–59. In the place of parts (iii) and (iv) of Lemma 3.7 the length of the
gradient of `log f` is bounded below by a multiple of the inverse of the smallest displacement. With
this bound the lines of the gradient flow have finite length, uniformly, which gives the end points
and the continuity of `π`.

## Reference

A. Kushkuley, Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*, Lecture Notes
in Mathematics 1632, Springer, 1996, §3.3, pp. 58–61.
-/

@[expose] public section

noncomputable section

open TopComb TopComb.NonprincipalTube Set Topology MulAction Module Manifold
open scoped ContDiff

namespace KushkuleyBalanov

variable {G M E : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction G M]

/-- **The conclusion of Lemma A** (p. 60). The closed invariant neighbourhood `U` of `N` has a
smooth boundary, and `γ(x, t)`, `x ∈ ∂U`, `0 ≤ t ≤ 1`, is a family of smooth curves with
`γ(x, 1) = x` and `γ(x, 0) ∈ N` which for `0 < t ≤ 1` is an invariant foliation of `U \ N`: the map
`(x, t) ↦ γ(x, t)` is an equivariant smooth bijection of `∂U × (0, 1]` onto `U \ N` with a smooth
inverse. The family is continuous on `∂U × [0, 1]`. -/
structure InvariantFoliation (G : Type*) {M : Type*} (E : Type*) [Group G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [MulAction G M] (N U : Set M) (γ : M → ℝ → M) : Prop where
  isClosed_base : IsClosed N
  smul_mem_base : ∀ g : G, ∀ x ∈ N, g • x ∈ N
  isClosed : IsClosed U
  subset_interior : N ⊆ interior U
  smul_mem : ∀ g : G, ∀ x ∈ U, g • x ∈ U
  /-- (a) The boundary is a smooth submanifold, of codimension one. -/
  smooth_frontier : ∃ _ : ChartedSpace (Fin (finrank ℝ E - 1) → ℝ) (frontier U),
    IsManifold 𝓘(ℝ, Fin (finrank ℝ E - 1) → ℝ) ∞ (frontier U) ∧
    IsSmoothEmbedding 𝓘(ℝ, Fin (finrank ℝ E - 1) → ℝ) 𝓘(ℝ, E) ∞ ((↑) : frontier U → M)
  /-- (b) The curves are smooth on `[0, 1]`, from the boundary to `N`. -/
  smooth_curve : ∀ x ∈ frontier U, ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (γ x) (Icc 0 1)
  one : ∀ x ∈ frontier U, γ x 1 = x
  zero_mem : ∀ x ∈ frontier U, γ x 0 ∈ N
  continuousOn : ContinuousOn (fun p : M × ℝ => γ p.1 p.2) (frontier U ×ˢ Icc 0 1)
  smul : ∀ g : G, ∀ x ∈ frontier U, ∀ t ∈ Icc (0 : ℝ) 1, γ (g • x) t = g • γ x t
  /-- The curves with `0 < t ≤ 1` foliate `U \ N`. -/
  smoothOn : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞ (fun p : M × ℝ => γ p.1 p.2)
    (frontier U ×ˢ Ioc 0 1)
  bijOn : BijOn (fun p : M × ℝ => γ p.1 p.2) (frontier U ×ˢ Ioc 0 1) (U \ N)
  smooth_inverse : ∃ κ : M → M × ℝ,
    ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) ∞ κ (U \ N) ∧
    InvOn κ (fun p : M × ℝ => γ p.1 p.2) (frontier U ×ˢ Ioc 0 1) (U \ N)

/-- The differential of a function is not zero at a point through which there is a smooth curve
along which its derivative is not zero. -/
theorem mfderiv_ne_zero_of_curve {F : M → ℝ} (hF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ F) {x : M}
    {σ : ℝ → M} (h0 : σ 0 = x) (hσ : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, E) ∞ σ 0) {a : ℝ} (ha : a ≠ 0)
    (hd : HasDerivAt (fun s => F (σ s)) a 0) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) F x ≠ 0 := by
  intro hx
  subst h0
  have h1 := ((hF.mdifferentiable (by simp)) (σ 0)).hasMFDerivAt.comp (0 : ℝ)
    (hσ.mdifferentiableAt (by simp)).hasMFDerivAt
  rw [hx] at h1
  have h2 := hd.hasFDerivAt.unique (hasMFDerivAt_iff_hasFDerivAt.mp h1)
  have h3 : ContinuousLinearMap.toSpanSingleton ℝ a (1 : ℝ) = 0 := DFunLike.congr_fun h2 (1 : ℝ)
  exact ha (by simpa using h3)

section Effective

variable [Finite G] [FiniteDimensional ℝ E] [T2Space M] [ConnectedSpace M] [FaithfulSMul G M]

variable (E) in
include E in
/-- For an effective action of a finite group on a connected manifold the nonprincipal orbits are
those with nontrivial isotropy groups. -/
theorem not_isPrincipalOrbit_iff [ContinuousConstSMul G M] (x : M) :
    ¬ IsPrincipalOrbit G x ↔ ∃ g : G, g ≠ 1 ∧ g • x = x := by
  have hk : actionKernel G M = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall _).mpr fun g hg => ?_
    exact FaithfulSMul.eq_of_smul_eq_smul (α := M) fun y => by
      rw [mem_actionKernel_iff.mp hg y, one_smul]
  have h1 : IsPrincipalOrbit G x ↔ stabilizer G x = ⊥ := by
    refine ⟨fun h => (h.eq_actionKernel_topological (E := E)).trans hk, fun h => ?_⟩
    have h2 := isPrincipalIsotropy_actionKernel_topological (G := G) (M := M) (E := E)
    rwa [hk, ← h] at h2
  rw [h1, Subgroup.eq_bot_iff_forall]
  push Not
  simp only [mem_stabilizer_iff, and_comm]

variable [CompactSpace M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The function of Lemma 3.6 with the curves of its normalized gradient flow. -/
theorem exists_nonprincipal_tube (hG : ∀ g : G, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ fun x : M => g • x) :
    ∃ (f : M → ℝ) (c₀ : ℝ), 0 < c₀ ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f ∧
      (∀ (g : G) x, f (g • x) = f x) ∧ (∀ x, 0 ≤ f x) ∧
      (∀ x, f x = 0 ↔ ¬ IsPrincipalOrbit G x) ∧
      (∀ x, 0 < f x → f x ≤ c₀ → mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x ≠ 0) ∧
      ∀ c, 0 < c → c ≤ c₀ → ∃ (γ : M → ℝ → M) (π q : M → M),
        IsFoliatedTube 𝓘(ℝ, E) (toPermHom G M) ⊥ f c γ π q := by
  have : ContinuousConstSMul G M := ⟨fun g => (hG g).continuous⟩
  obtain ⟨f, hf, h0, hi, hz, c₀, hc₀, hr, ht⟩ :=
    exists_isFoliatedTube (I := 𝓘(ℝ, E)) (toPermHom G M) hG ⊥
  have hfix : ∀ x : M, x ∈ fixedLocus (toPermHom G M) ⊥ := fun x k hk => by
    rw [Subgroup.mem_bot.mp hk, map_one]
    rfl
  refine ⟨f, c₀, hc₀, hf, fun g x => hi g ?_ x, h0, fun x => ?_, fun x hx hxc => ?_, ht⟩
  · rw [Subgroup.mem_normalizer_iff]
    intro k
    simp only [Subgroup.mem_bot]
    exact conj_eq_one_iff.symm
  · rw [hz, not_isPrincipalOrbit_iff E]
    simp only [Subgroup.mem_bot]
    rfl
  · obtain ⟨σ, h1, h2, -, h3⟩ := hr x (hfix x) hx hxc
    exact mfderiv_ne_zero_of_curve hf h1 h2 hx.ne' h3

/-- **Lemma 3.6** (pp. 58–60). A finite group `G` acts effectively and smoothly on the compact
connected manifold `M`, and `M'` is the union of the nonprincipal orbits. There are a closed
invariant neighbourhood `U` of `M'`, a smooth invariant function `f` and a number `c > 0` such that
(a) `f` is nonnegative with zero set `M'`, and (b) `f` has no critical points in `f⁻¹((0, c])`. The
function is smooth on all of `M`, and `U = f⁻¹([0, c])`. -/
theorem lemma_3_6 (hG : ∀ g : G, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ fun x : M => g • x) :
    ∃ (U : Set M) (f : M → ℝ) (c : ℝ), 0 < c ∧
      IsClosed U ∧ {x | ¬ IsPrincipalOrbit G x} ⊆ interior U ∧ (∀ (g : G), ∀ x ∈ U, g • x ∈ U) ∧
      U = {x | f x ≤ c} ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f ∧ (∀ (g : G) x, f (g • x) = f x) ∧
      (∀ x, 0 ≤ f x) ∧ (∀ x, f x = 0 ↔ ¬ IsPrincipalOrbit G x) ∧
      ∀ x, 0 < f x → f x ≤ c → mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x ≠ 0 := by
  obtain ⟨f, c, hc, hf, hi, h0, hz, hr, -⟩ := exists_nonprincipal_tube hG
  refine ⟨{x | f x ≤ c}, f, c, hc, isClosed_le hf.continuous continuous_const, fun x hx => ?_,
    fun g x hx => (hi g x).trans_le hx, rfl, hf, hi, h0, hz, hr⟩
  exact interior_maximal (t := {y | f y < c}) (fun y hy => (le_of_lt hy : f y ≤ c))
    (isOpen_lt hf.continuous continuous_const)
    (((hz x).mpr hx).trans_lt hc)

/-- **Lemma A** on a generalized invariant tubular neighbourhood (p. 60). A finite group `G` acts
effectively and smoothly on the compact connected manifold `M`, and `M'` is the union of the
nonprincipal orbits. In every neighbourhood `V` of `M'` there is a closed invariant neighbourhood
`U` of `M'` with smooth boundary and with a family of smooth curves from `∂U` to `M'` which is an
invariant foliation of `U \ M'`. -/
theorem lemma_A (hG : ∀ g : G, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ fun x : M => g • x) {V : Set M}
    (hV : IsOpen V) (hMV : {x | ¬ IsPrincipalOrbit G x} ⊆ V) :
    ∃ (U : Set M) (γ : M → ℝ → M), U ⊆ V ∧
      InvariantFoliation G E {x | ¬ IsPrincipalOrbit G x} U γ := by
  obtain ⟨f, c₀, hc₀, hf, hi, h0, hz, hr, ht⟩ := exists_nonprincipal_tube hG
  have hcf := hf.continuous
  -- the function is bounded below outside `V`
  obtain ⟨c₁, hc₁, hV₁⟩ : ∃ c₁ > 0, ∀ x, f x ≤ c₁ → x ∈ V := by
    rcases (Vᶜ).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x _ => (compl_empty_iff.mp he) ▸ mem_univ x⟩
    · obtain ⟨y, hy, hmin⟩ := hV.isClosed_compl.isCompact.exists_isMinOn hne hcf.continuousOn
      have hpos : 0 < f y := (h0 y).lt_of_ne' fun h => hy (hMV ((hz y).mp h))
      refine ⟨f y / 2, half_pos hpos, fun x hx => ?_⟩
      by_contra hxV
      exact absurd (hmin hxV) (not_le.mpr (hx.trans_lt (half_lt_self hpos)))
  set c := min c₀ c₁
  have hc : 0 < c := lt_min hc₀ hc₁
  obtain ⟨γ, π, q, h⟩ := ht c hc (min_le_left _ _)
  have hfix : ∀ x : M, x ∈ fixedLocus (toPermHom G M) ⊥ := fun x k hk => by
    rw [Subgroup.mem_bot.mp hk, map_one]
    rfl
  have hnorm : ∀ g : G, g ∈ Subgroup.normalizer ((⊥ : Subgroup G) : Set G) := fun g => by
    rw [Subgroup.mem_normalizer_iff]
    intro k
    simp only [Subgroup.mem_bot]
    exact conj_eq_one_iff.symm
  have hlev : ∀ x, f x = c → mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x ≠ 0 := fun x hx =>
    hr x (hc.trans_eq hx.symm) (hx.trans_le (min_le_left _ _))
  -- the boundary is the level `c`
  have hneg : ∀ x, -f x = -c → mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (fun y => -f y) x ≠ 0 := fun x hx h1 => by
    refine hlev x (neg_injective hx) ?_
    have h2 := mfderiv_neg (I := 𝓘(ℝ, E)) (f := f) (x := x)
    exact neg_eq_zero.mp (h2.symm.trans h1)
  have hset : ({x | f x ≤ c} : Set M) = {x | -f x < -c}ᶜ := by
    ext x
    simp
  have hfr : frontier {x | f x ≤ c} = {x | f x = c} := by
    have h1 := frontier_lt_eq_of_mfderiv_ne_zero (f := fun x => -f x) hcf.neg (-c) hneg
    rw [hset, frontier_compl, h1]
    ext x
    exact neg_inj
  have hsm := exists_smoothEmbedding_frontier_lt (f := fun x => -f x) hf.neg (-c) hneg
    (d := finrank ℝ E - 1) rfl
  have hlevel : ({x ∈ fixedLocus (toPermHom G M) ⊥ | f x = c} : Set M) = {x | f x = c} := by
    ext x
    exact and_iff_right (hfix x)
  have hann : {x | f x ≤ c} \ {x | ¬ IsPrincipalOrbit G x} =
      {x ∈ fixedLocus (toPermHom G M) ⊥ | 0 < f x ∧ f x ≤ c} := by
    ext x
    refine ⟨fun hx => ⟨hfix x, (h0 x).lt_of_ne' fun h1 => hx.2 ((hz x).mp h1), hx.1⟩,
      fun hx => ⟨hx.2.2, fun h1 => hx.2.1.ne' ((hz x).mpr h1)⟩⟩
  have hcurve : ∀ x, f x = c → ∀ t ∈ Ioc (0 : ℝ) 1, 0 < f (γ x t) ∧ f (γ x t) ≤ c := by
    intro x hx t ht
    rw [h.value x (hfix x) hx t ht]
    refine ⟨mul_pos hc (Real.exp_pos _), mul_le_of_le_one_right hc.le (Real.exp_le_one_iff.mpr ?_)⟩
    exact sub_nonpos.mpr ((one_le_inv₀ ht.1).mpr ht.2)
  have htime : ∀ y, 0 < f y → f y ≤ c → 1 ≤ 1 - Real.log (f y / c) := fun y hy hyc => by
    linarith [Real.log_nonpos (div_nonneg hy.le hc.le) ((div_le_one hc).mpr hyc)]
  let κ : M → M × ℝ := fun y => (q y, (1 - Real.log (f y / c))⁻¹)
  have hinv : InvOn κ (fun p : M × ℝ => γ p.1 p.2) ({x | f x = c} ×ˢ Ioc 0 1)
      {x ∈ fixedLocus (toPermHom G M) ⊥ | 0 < f x ∧ f x ≤ c} := by
    refine ⟨fun p hp => Prod.ext (h.foot_curve p.1 (hfix _) hp.1 p.2 hp.2) ?_,
      fun y hy => h.curve_foot y (hfix y) hy.2.1 hy.2.2⟩
    change (1 - Real.log (f (γ p.1 p.2) / c))⁻¹ = p.2
    rw [h.value p.1 (hfix _) hp.1 p.2 hp.2, mul_div_cancel_left₀ _ hc.ne', Real.log_exp,
      sub_sub_cancel, inv_inv]
  refine ⟨{x | f x ≤ c}, γ, fun x hx => hV₁ x (hx.trans (min_le_right _ _)), ?_⟩
  refine ⟨?_, fun g x hx => (hz _).mp ((hi g x).trans ((hz x).mpr hx)),
    isClosed_le hcf continuous_const, fun x hx => ?_,
    fun g x hx => (hi g x).trans_le hx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : {x | ¬ IsPrincipalOrbit G x} = {x | f x = 0} := by
      ext x
      exact (hz x).symm
    rw [h1]
    exact isClosed_eq hcf continuous_const
  · exact interior_maximal (t := {y | f y < c}) (fun y hy => (le_of_lt hy : f y ≤ c))
      (isOpen_lt hcf continuous_const)
      (((hz x).mpr hx).trans_lt hc)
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
    have h1 : ContDiffAt ℝ ∞ (fun a : ℝ => (1 - Real.log (a / c))⁻¹) (f y) := by
      refine (contDiffAt_const.sub ((contDiffAt_id.div_const c).log
        (div_pos hy.2.1 hc).ne')).inv ?_
      exact (one_pos.trans_le (htime y hy.2.1 hy.2.2)).ne'
    exact (h1.contMDiffAt.comp y (hf y)).contMDiffWithinAt

end Effective

/-- **Remark 3.2** (p. 60), the continuous projection. For every closed neighbourhood `U` of the
closed set `N` with curves `γ` as in Lemma A there is a unique map `π : U → N` with `π(y) = y` for
`y ∈ N` and `π(γ(x, t)) = γ(x, 0)`, and it is continuous and equivariant. -/
theorem remark_3_2 [CompactSpace M] [T2Space M] [ContinuousConstSMul G M] {N U : Set M}
    {γ : M → ℝ → M} (h : InvariantFoliation G E N U γ) :
    ∃ π : M → M, MapsTo π U N ∧ (∀ y ∈ N, π y = y) ∧
      (∀ x ∈ frontier U, ∀ t ∈ Icc (0 : ℝ) 1, π (γ x t) = γ x 0) ∧ ContinuousOn π U ∧
      (∀ g : G, ∀ y ∈ U, π (g • y) = g • π y) ∧
      ∀ π' : M → M, (∀ y ∈ N, π' y = y) →
        (∀ x ∈ frontier U, ∀ t ∈ Ioc (0 : ℝ) 1, π' (γ x t) = γ x 0) → EqOn π' π U := by
  classical
  obtain ⟨κ, -, hκ⟩ := h.smooth_inverse
  let π : M → M := fun y => if y ∈ N then y else γ (κ y).1 0
  have hN : ∀ y ∈ N, π y = y := fun y hy => ite_eq_left hy
  have hγ : ∀ x ∈ frontier U, ∀ t ∈ Icc (0 : ℝ) 1, π (γ x t) = γ x 0 := by
    intro x hx t ht
    rcases ht.1.eq_or_lt with rfl | h0
    · exact hN _ (h.zero_mem x hx)
    · have h1 : (x, t) ∈ frontier U ×ˢ Ioc (0 : ℝ) 1 := ⟨hx, h0, ht.2⟩
      have h2 : π (γ x t) = γ (κ (γ x t)).1 0 := ite_eq_right (h.bijOn.mapsTo h1).2
      have h3 : κ (γ x t) = (x, t) := hκ.1 h1
      rw [h2, h3]
  have hcases : ∀ y ∈ U, y ∈ N ∨ ∃ x ∈ frontier U, ∃ t ∈ Ioc (0 : ℝ) 1, γ x t = y := by
    intro y hy
    by_cases hyN : y ∈ N
    · exact Or.inl hyN
    · obtain ⟨p, hp, hpy⟩ := h.bijOn.surjOn ⟨hy, hyN⟩
      exact Or.inr ⟨p.1, hp.1, p.2, hp.2, hpy⟩
  have hsub : ∀ x ∈ frontier U, ∀ t ∈ Icc (0 : ℝ) 1, γ x t ∈ U := by
    intro x hx t ht
    rcases ht.1.eq_or_lt with rfl | h0
    · exact interior_subset (h.subset_interior (h.zero_mem x hx))
    · exact (h.bijOn.mapsTo (show (x, t) ∈ frontier U ×ˢ Ioc (0 : ℝ) 1 from ⟨hx, h0, ht.2⟩)).1
  have hC : IsCompact (frontier U ×ˢ Icc (0 : ℝ) 1) :=
    isClosed_frontier.isCompact.prod isCompact_Icc
  refine ⟨π, fun y hy => ?_, hN, hγ, ?_, fun g y hy => ?_, fun π' h1 h2 y hy => ?_⟩
  · rcases hcases y hy with h1 | ⟨x, hx, t, ht, rfl⟩
    · rwa [hN y h1]
    · rw [hγ x hx t (Ioc_subset_Icc_self ht)]
      exact h.zero_mem x hx
  · -- `U` is a quotient of the union of `N` and the compact set `∂U × [0,1]`
    rw [continuousOn_iff_isClosed]
    intro T hT
    have h1 : ContinuousOn (fun p : M × ℝ => γ p.1 0) (frontier U ×ˢ Icc (0 : ℝ) 1) :=
      h.continuousOn.comp (f := fun p : M × ℝ => (p.1, (0 : ℝ)))
        (continuous_fst.prodMk continuous_const).continuousOn
        fun p hp => ⟨hp.1, left_mem_Icc.mpr zero_le_one⟩
    have h2 : IsCompact ((frontier U ×ˢ Icc (0 : ℝ) 1) ∩ (fun p : M × ℝ => γ p.1 0) ⁻¹' T) :=
      hC.of_isClosed_subset (h1.preimage_isClosed_of_isClosed hC.isClosed hT) inter_subset_left
    refine ⟨(N ∩ T) ∪ (fun p : M × ℝ => γ p.1 p.2) ''
      ((frontier U ×ˢ Icc (0 : ℝ) 1) ∩ (fun p : M × ℝ => γ p.1 0) ⁻¹' T),
      (h.isClosed_base.inter hT).union
        (h2.image_of_continuousOn (h.continuousOn.mono inter_subset_left)).isClosed, ?_⟩
    ext y
    constructor
    · rintro ⟨hyT, hy⟩
      refine ⟨?_, hy⟩
      rcases hcases y hy with h3 | ⟨x, hx, t, ht, rfl⟩
      · exact Or.inl ⟨h3, by rwa [mem_preimage, hN y h3] at hyT⟩
      · refine Or.inr ⟨(x, t), ⟨⟨hx, Ioc_subset_Icc_self ht⟩, ?_⟩, rfl⟩
        rwa [mem_preimage, hγ x hx t (Ioc_subset_Icc_self ht)] at hyT
    · rintro ⟨h3 | ⟨p, ⟨hp, hpT⟩, rfl⟩, hy⟩
      · exact ⟨by rw [mem_preimage, hN y h3.1]; exact h3.2, hy⟩
      · exact ⟨by rw [mem_preimage, hγ p.1 hp.1 p.2 hp.2]; exact hpT, hy⟩
  · have hfr : ∀ x ∈ frontier U, g • x ∈ frontier U := by
      have h1 : (g • ·) ⁻¹' U = U := by
        ext x
        refine ⟨fun hx => ?_, h.smul_mem g x⟩
        have h2 := h.smul_mem g⁻¹ _ hx
        rwa [inv_smul_smul] at h2
      have h2 := (Homeomorph.smul g).preimage_frontier U
      rw [show Homeomorph.smul g ⁻¹' U = U from h1] at h2
      exact fun x hx => h2.symm.subset hx
    rcases hcases y hy with h1 | ⟨x, hx, t, ht, rfl⟩
    · rw [hN y h1, hN _ (h.smul_mem_base g y h1)]
    · have ht' := Ioc_subset_Icc_self ht
      rw [← h.smul g x hx t ht', hγ x hx t ht', hγ _ (hfr x hx) t ht',
        h.smul g x hx 0 (left_mem_Icc.mpr zero_le_one)]
  · rcases hcases y hy with h3 | ⟨x, hx, t, ht, rfl⟩
    · rw [h1 y h3, hN y h3]
    · rw [h2 x hx t ht, hγ x hx t (Ioc_subset_Icc_self ht)]

/-- **Remark 3.3** (p. 60). Let `H` be a subgroup of the finite group `G`, which acts smoothly on
the compact manifold `M`; let `M^H` be the set of the fixed points of `H` and `M^{>H}` the set of
the points of `M^H` whose isotropy group is larger than `H`. There is a smooth function `f ≥ 0` on
`M`, invariant under the normalizer of `H`, whose zero set in `M^H` is `M^{>H}`, and which has no
critical points on the part of `M^H` with `0 < f ≤ c₀`: through each such point there is a smooth
curve in `M^H` along which the derivative of `f` is not zero. For `0 < c ≤ c₀` the set
`{x ∈ M^H | 0 < f(x) ≤ c}` is foliated by smooth curves from the level `f = c` which end in
`M^{>H}`, with a continuous projection `π_H : {x ∈ M^H | f(x) ≤ c} → M^{>H}`; everything is
equivariant under the normalizer of `H`, and so under `W(H) = N(H)/H`. The set `M^H` may have
components of several dimensions, and connectedness and effectiveness are not needed. -/
theorem remark_3_3 [Finite G] [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]
    [IsManifold 𝓘(ℝ, E) ∞ M] (hG : ∀ g : G, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ fun x : M => g • x)
    (H : Subgroup G) :
    ∃ (f : M → ℝ) (c₀ : ℝ), 0 < c₀ ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f ∧ (∀ x, 0 ≤ f x) ∧
      (∀ n ∈ Subgroup.normalizer (H : Set G), ∀ x, f (n • x) = f x) ∧
      (∀ x : M, H ≤ stabilizer G x → (f x = 0 ↔ H < stabilizer G x)) ∧
      (∀ x : M, H ≤ stabilizer G x → 0 < f x → f x ≤ c₀ → ∃ σ : ℝ → M, σ 0 = x ∧
        ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, E) ∞ σ 0 ∧ (∀ᶠ s in 𝓝 0, H ≤ stabilizer G (σ s)) ∧
        HasDerivAt (fun s => f (σ s)) (f x) 0) ∧
      (∀ x : M, x ∈ fixedLocus (toPermHom G M) H ↔ H ≤ stabilizer G x) ∧
      ∀ c, 0 < c → c ≤ c₀ → ∃ (γ : M → ℝ → M) (π q : M → M),
        IsFoliatedTube 𝓘(ℝ, E) (toPermHom G M) H f c γ π q := by
  obtain ⟨f, hf, h0, hi, hz, c₀, hc₀, hr, ht⟩ :=
    exists_isFoliatedTube (I := 𝓘(ℝ, E)) (toPermHom G M) hG H
  have hfix : ∀ x : M, x ∈ fixedLocus (toPermHom G M) H ↔ H ≤ stabilizer G x := fun x => Iff.rfl
  refine ⟨f, c₀, hc₀, hf, h0, hi, fun x hx => ?_, hr, hfix, ht⟩
  rw [hz, IsConcreteLE.lt_iff_le_and_exists]
  exact ⟨fun ⟨g, hg, hgx⟩ => ⟨hx, g, hgx, hg⟩, fun ⟨_, g, hgx, hg⟩ => ⟨g, hg, hgx⟩⟩

end KushkuleyBalanov
