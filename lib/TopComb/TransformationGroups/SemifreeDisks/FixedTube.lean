module

public import TopComb.TransformationGroups.SemifreeDisks.FixedPointFlow
public import TopComb.TransformationGroups.SemifreeDisks.FixedSubspace
public import TopComb.TransformationGroups.SemifreeDisks.StripRemoval

/-!
# The tube about the fixed points of a strip

Let the circle act smoothly on a boundaryless manifold `N`, and let `ψ : N → ℝ` be a smooth
invariant function whose sublevel set `ψ ≤ 1` is a linear ball: in an equivariant chart `χ` with
values in an orthogonal representation `V` of the circle it is the unit ball, and `ψ = ‖χ‖²` near it
(`LinearBall`). If the strip `ψ⁻¹[1, b]` is compact and `ψ` has no critical points on the fixed
point set in the strip, this fixed point set has an invariant open tube in the strip that is
equivariantly homeomorphic to `Z × S × [1, b]` (`nonempty_stripTube`). Here `Z` is a ball in the
orthogonal complement of the fixed subspace of `V` and `S` is the unit sphere of the fixed subspace.
The tube is obtained from the flow of an invariant field.
-/

@[expose] public section

noncomputable section

open Set Filter Function Bundle Manifold MulAction Topology
open scoped ContDiff Manifold
open DifferentialGeometry.Topology.Morse

namespace TopComb.SemifreeDisks

variable {V : Type} [NormedAddCommGroup V] [DistribMulAction Circle V]

/-- **A linear ball as a sublevel set.** The sublevel set `ψ ≤ 1` is the unit ball of the
equivariant chart `χ`, and `ψ = ‖χ‖²` on the ball of radius `r > 1`. -/
structure LinearBall {N : Type} [TopologicalSpace N] [MulAction Circle N]
    (χ : OpenPartialHomeomorph N V) (ψ : N → ℝ) (r : ℝ) : Prop where
  one_lt : 1 < r
  smul_mem : ∀ (g : Circle), ∀ x ∈ χ.source, g • x ∈ χ.source
  map_smul : ∀ (g : Circle), ∀ x ∈ χ.source, χ (g • x) = g • χ x
  ball_subset : Metric.ball 0 r ⊆ χ.target
  value : ∀ x ∈ χ.source, ‖χ x‖ < r → ψ x = ‖χ x‖ ^ 2
  sublevel : ∀ x, ψ x ≤ 1 → x ∈ χ.source ∧ ‖χ x‖ ≤ 1

namespace LinearBall

variable {N : Type} [TopologicalSpace N] [MulAction Circle N]
  {χ : OpenPartialHomeomorph N V} {ψ : N → ℝ} {r : ℝ} (h : LinearBall χ ψ r)

include h

theorem mem_target {v : V} (hv : ‖v‖ < r) : v ∈ χ.target :=
  h.ball_subset (by simpa using hv)

theorem value_symm {v : V} (hv : ‖v‖ < r) : ψ (χ.symm v) = ‖v‖ ^ 2 := by
  have h1 := h.value (χ.symm v) (χ.map_target (h.mem_target hv))
  rw [χ.right_inv (h.mem_target hv)] at h1
  exact h1 hv

theorem norm_eq_one {x : N} (hx : ψ x = 1) : x ∈ χ.source ∧ ‖χ x‖ = 1 := by
  obtain ⟨h1, h2⟩ := h.sublevel x hx.le
  refine ⟨h1, ?_⟩
  have h3 := h.value x h1 (h2.trans_lt h.one_lt)
  rw [hx] at h3
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [← h3, one_pow])

variable (hiso : ∀ (g : Circle) (v : V), ‖g • v‖ = ‖v‖)

include hiso

theorem smul_symm (g : Circle) {v : V} (hv : ‖v‖ < r) : g • χ.symm v = χ.symm (g • v) := by
  have h1 := h.mem_target hv
  have h2 := h.mem_target (v := g • v) (by rwa [hiso])
  refine χ.injOn (h.smul_mem g _ (χ.map_target h1)) (χ.map_target h2) ?_
  rw [h.map_smul g _ (χ.map_target h1), χ.right_inv h1, χ.right_inv h2]

end LinearBall

variable [InnerProductSpace ℝ V] [SMulCommClass Circle ℝ V] [FiniteDimensional ℝ V]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless]
  {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N] [T2Space N]
  [SigmaCompactSpace N] [MulAction Circle N] [ContMDiffSMul (𝓡 1) J ∞ Circle N]

variable (V) in
/-- The unit sphere of the fixed subspace. -/
abbrev FixedSphere : Type := {s : V // s ∈ fixedSubspace V ∧ ‖s‖ = 1}

/-- **The tube about the fixed points of a strip** over `[1, b]` whose lower end is the boundary of
a linear ball. -/
theorem nonempty_stripTube (hiso : ∀ (g : Circle) (v : V), ‖g • v‖ = ‖v‖)
    {ψ : N → ℝ} (hψ : ContMDiff J 𝓘(ℝ, ℝ) ∞ ψ) (hψG : ∀ (g : Circle) x, ψ (g • x) = ψ x)
    {b : ℝ} (hX : IsCompact (ψ ⁻¹' Icc 1 b))
    (hfix : ∀ x, ψ x ∈ Icc 1 b → (∀ g : Circle, g • x = x) → ¬ IsCriticalPointAt J ψ x)
    {χ : OpenPartialHomeomorph N V} {r : ℝ} (hχ : LinearBall χ ψ r)
    (X : SubMulAction Circle N) (hXψ : ∀ x, x ∈ X ↔ ψ x ∈ Icc 1 b) :
    ∃ ε : ℝ, 0 < ε ∧ Nonempty (StripTube (freeSub X) (fun x : X ↦ ψ x)
      (puncturedSub (fixedSubspace V)ᗮ (smul_mem_orthogonal hiso) hiso ε) (FixedSphere V) 1 b) := by
  have hcont : ContinuousSMul Circle N :=
    ⟨(contMDiff_smul (I := 𝓡 1) (I' := J) (n := ∞)).continuous⟩
  obtain ⟨Y, O, hY, hYc, hO, hOG, hFO, hYr, hYO, hYG⟩ :=
    exists_field_near_fixedPoints hψ hψG hX hfix
  obtain ⟨Θ, hΘ, hΘ0, hΘadd, hΘG, hΘY⟩ :=
    exists_equivariant_flow_of_invariant (I := 𝓡 1) hY hYc hYG
  have hΘc : Continuous (uncurry Θ) := hΘ.continuous
  have hψc : Continuous ψ := hψ.continuous
  have hd (x : N) := hasDerivAt_along hψ (hΘY x)
  have hrate {x : N} {s t : ℝ} (hst : s ≤ t) :
      ψ (Θ t x) ≤ ψ (Θ s x) ∧ ψ (Θ s x) - (t - s) ≤ ψ (Θ t x) :=
    le_of_deriv_mem_Icc (hd x) (fun t ↦ hYr _) hst
  have heq {x : N} {s t : ℝ} (hst : s ≤ t) (h : ∀ ρ ∈ Icc s t, Θ ρ x ∈ O) :
      ψ (Θ t x) = ψ (Θ s x) - (t - s) :=
    eq_sub_of_deriv_eq (hd x) hst fun ρ hρ ↦ hYO _ (h ρ hρ)
  have hΘfix {x : N} (hx : ∀ g : Circle, g • x = x) (t : ℝ) (g : Circle) : g • Θ t x = Θ t x := by
    rw [← hΘG, hx]
  -- The points that flow down to the lower level in `O`.
  let y : N → N := fun x ↦ Θ (ψ x - 1) x
  have hyc : Continuous y := hΘc.comp ((hψc.sub continuous_const).prodMk continuous_id)
  let O₁ : Set N := {x | ∀ ρ ∈ Icc (0 : ℝ) 1, Θ (ρ * (ψ x - 1)) x ∈ O}
  have hO₁ : IsOpen O₁ := by
    refine isOpen_iff_mem_nhds.2 fun x hx ↦ ?_
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun ρ hρ ↦ ?_
    have hc : Continuous fun p : N × ℝ ↦ Θ (p.2 * (ψ p.1 - 1)) p.1 :=
      hΘc.comp ((continuous_snd.mul ((hψc.comp continuous_fst).sub continuous_const)).prodMk
        continuous_fst)
    exact hc.continuousAt.eventually (hO.mem_nhds (hx ρ hρ))
  have hO₁ψ {x : N} (hx : x ∈ O₁) (h1 : 1 ≤ ψ x) : ψ (y x) = 1 := by
    have h2 := heq (x := x) (sub_nonneg.2 h1) fun ρ hρ ↦ by
      rcases h1.eq_or_lt with h | h
      · have h3 : ρ = 0 := le_antisymm (by simpa [← h] using hρ.2) hρ.1
        have := hx 0 (by simp)
        rwa [zero_mul, ← h3] at this
      · have h' : 0 < ψ x - 1 := sub_pos.2 h
        have := hx (ρ / (ψ x - 1)) ⟨div_nonneg hρ.1 h'.le, (div_le_one h').2 hρ.2⟩
        rwa [div_mul_cancel₀ _ h'.ne'] at this
    rw [hΘ0] at h2
    change ψ (Θ (ψ x - 1) x) = 1
    linarith
  -- The unit vectors whose trajectories stay in `O`.
  let D : V → Prop := fun v ↦ ∀ s ∈ Icc 0 (b - 1), Θ (-s) (χ.symm v) ∈ O
  have hDopen {v : V} (hv : ‖v‖ < r) (hvD : D v) : ∀ᶠ w in 𝓝 v, D w := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs ↦ ?_
    have h1 : ContinuousAt (fun p : V × ℝ ↦ χ.symm p.1) (v, s) :=
      ContinuousAt.comp (g := χ.symm) (χ.continuousAt_symm (hχ.mem_target hv)) continuousAt_fst
    have hc : ContinuousAt (fun p : V × ℝ ↦ Θ (-p.2) (χ.symm p.1)) (v, s) :=
      ContinuousAt.comp (g := uncurry Θ) (f := fun p : V × ℝ ↦ (-p.2, χ.symm p.1))
        hΘc.continuousAt (continuousAt_snd.neg.prodMk h1)
    exact hc.eventually (hO.mem_nhds (hvD s hs))
  obtain ⟨ε, hε, hε1, hεD⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ v : V, ‖v‖ = 1 → ‖normalPart v‖ < ε → D v := by
    let G : Set V := {v | ‖v‖ < r ∧ D v}
    have hG : IsOpen G := by
      refine isOpen_iff_mem_nhds.2 fun v hv ↦ ?_
      exact ((continuous_norm.tendsto v).eventually_lt_const hv.1).and (hDopen hv.1 hv.2)
    have hBad : IsCompact (Metric.sphere (0 : V) 1 \ G) := (isCompact_sphere 0 1).diff hG
    rcases (Metric.sphere (0 : V) 1 \ G).eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, le_rfl, fun v hv _ ↦ ?_⟩
      have h1 : v ∈ G := by
        by_contra h2
        exact (h ▸ (⟨by simpa using hv, h2⟩ : v ∈ Metric.sphere (0 : V) 1 \ G) : v ∈ (∅ : Set V))
      exact h1.2
    · obtain ⟨v₁, hv₁, hmin⟩ := hBad.exists_isMinOn h continuous_normalPart.norm.continuousOn
      have hv₁1 : ‖v₁‖ = 1 := by simpa using hv₁.1
      have hv₁r : ‖v₁‖ < r := hv₁1 ▸ hχ.one_lt
      have hpos : 0 < ‖normalPart v₁‖ := by
        refine norm_pos_iff.2 fun h0 ↦ hv₁.2 ⟨hv₁r, fun s hs ↦ ?_⟩
        have hfx (g : Circle) : g • χ.symm v₁ = χ.symm v₁ := by
          rw [hχ.smul_symm hiso g hv₁r, normalPart_eq_zero_iff.1 h0 g]
        have h1 := hrate (x := χ.symm v₁) (neg_nonpos.2 hs.1)
        rw [hΘ0, hχ.value_symm hv₁r, hv₁1] at h1
        exact hFO _ ⟨by linarith [h1.1], by linarith [h1.2, hs.2]⟩ (hΘfix hfx _)
      refine ⟨min 1 ‖normalPart v₁‖, lt_min one_pos hpos, min_le_left _ _, fun v hv hvε ↦ ?_⟩
      by_contra h2
      have h3 : ‖normalPart v₁‖ ≤ ‖normalPart v‖ := hmin ⟨by simpa using hv, fun h ↦ h2 h.2⟩
      exact absurd (hvε.trans_le (min_le_right _ _)) (not_lt.2 h3)
  -- The trajectories of the unit vectors near the fixed subspace.
  have htraj {v : V} (hv : ‖v‖ = 1) (hvε : ‖normalPart v‖ < ε) {h : ℝ} (hh : h ∈ Icc 1 b) :
      ψ (Θ (-(h - 1)) (χ.symm v)) = h ∧ y (Θ (-(h - 1)) (χ.symm v)) = χ.symm v ∧
        Θ (-(h - 1)) (χ.symm v) ∈ O₁ := by
    have h1 : ψ (Θ (-(h - 1)) (χ.symm v)) = h := by
      have h2 := heq (x := χ.symm v) (neg_nonpos.2 (sub_nonneg.2 hh.1)) fun ρ hρ ↦ by
        have := hεD v hv hvε (-ρ) ⟨neg_nonneg.2 hρ.2, by linarith [hρ.1, hh.2]⟩
        rwa [neg_neg] at this
      rw [hΘ0, hχ.value_symm (hv ▸ hχ.one_lt), hv] at h2
      linarith
    refine ⟨h1, ?_, fun ρ hρ ↦ ?_⟩
    · change Θ (ψ _ - 1) _ = _
      rw [h1, ← hΘadd, add_neg_cancel, hΘ0]
    · rw [h1, ← hΘadd]
      have := hεD v hv hvε ((1 - ρ) * (h - 1))
        ⟨mul_nonneg (by linarith [hρ.2]) (by linarith [hh.1]),
          by nlinarith [hρ.1, hρ.2, hh.1, hh.2]⟩
      convert this using 2
      ring
  have hyG (g : Circle) (x : N) : y (g • x) = g • y x := by
    change Θ (ψ (g • x) - 1) (g • x) = g • Θ (ψ x - 1) x
    rw [hψG, hΘG]
  have hyΘ (x : N) : Θ (-(ψ x - 1)) (y x) = x := by
    rw [← hΘadd, neg_add_cancel, hΘ0]
  let U : SubMulAction Circle X :=
    { carrier := {x | (x : N) ∈ O₁ ∧ y x ∈ χ.source ∧ ‖normalPart (χ (y x))‖ < ε}
      smul_mem' := fun g x hx ↦ by
        refine ⟨fun ρ hρ ↦ ?_, ?_, ?_⟩
        · change Θ (ρ * (ψ (g • (x : N)) - 1)) (g • (x : N)) ∈ O
          rw [hψG, hΘG]
          exact hOG g _ (hx.1 ρ hρ)
        · change y (g • (x : N)) ∈ χ.source
          rw [hyG]
          exact hχ.smul_mem g _ hx.2.1
        · change ‖normalPart (χ (y (g • (x : N))))‖ < ε
          rw [hyG, hχ.map_smul g _ hx.2.1, normalPart_smul hiso, hiso]
          exact hx.2.2 }
  have hUv (x : U) : ‖χ (y x.1)‖ = 1 :=
    (hχ.norm_eq_one (hO₁ψ x.2.1 ((hXψ _).1 x.1.2).1)).2
  have hfp (x : U) : ‖fixedPart (χ (y x.1))‖ ≠ 0 :=
    norm_ne_zero_iff.2 (fixedPart_ne_zero (hUv x) (x.2.2.2.trans_le hε1))
  have hχy : Continuous fun x : U ↦ χ (y x.1) :=
    χ.continuousOn.comp_continuous (hyc.comp (continuous_subtype_val.comp continuous_subtype_val))
      fun x ↦ x.2.2.1
  let Z := ballSub (fixedSubspace V)ᗮ (smul_mem_orthogonal hiso) hiso ε
  have hj (p : Z × (FixedSphere V × Icc 1 b)) : ‖joinVec (p.1 : V) p.2.1‖ = 1 ∧
      normalPart (joinVec (p.1 : V) p.2.1) = p.1 :=
    ⟨norm_joinVec p.1.2.1 p.2.1.2.1 p.2.1.2.2 (p.1.2.2.trans_le hε1),
      normalPart_joinVec p.1.2.1 p.2.1.2.1⟩
  have hj' (p : Z × (FixedSphere V × Icc 1 b)) := htraj (hj p).1
    (by rw [(hj p).2]; exact p.1.2.2) p.2.2.2
  let e : U ≃ₜ Z × (FixedSphere V × Icc 1 b) :=
    { toFun := fun x ↦ (⟨normalPart (χ (y x.1)), normalPart_mem _, x.2.2.2⟩,
        (⟨‖fixedPart (χ (y x.1))‖⁻¹ • fixedPart (χ (y x.1)),
          Submodule.smul_mem _ _ (fixedPart_mem _), by
            rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hfp x)]⟩,
        ⟨ψ x.1, (hXψ _).1 x.1.2⟩))
      invFun := fun p ↦ ⟨⟨Θ (-((p.2.2 : ℝ) - 1)) (χ.symm (joinVec (p.1 : V) p.2.1)),
          (hXψ _).2 (by rw [(hj' p).1]; exact p.2.2.2)⟩, (hj' p).2.2, by
          rw [(hj' p).2.1]
          exact χ.map_target (hχ.mem_target ((hj p).1.trans_lt hχ.one_lt)), by
          rw [(hj' p).2.1, χ.right_inv (hχ.mem_target ((hj p).1.trans_lt hχ.one_lt)), (hj p).2]
          exact p.1.2.2⟩
      left_inv := fun x ↦ Subtype.ext (Subtype.ext (by
        change Θ (-(ψ x.1 - 1)) (χ.symm (joinVec (normalPart (χ (y x.1)))
          (‖fixedPart (χ (y x.1))‖⁻¹ • fixedPart (χ (y x.1))))) = x.1
        rw [joinVec_eq (hUv x) (x.2.2.2.trans_le hε1), χ.left_inv x.2.2.1, hyΘ]))
      right_inv := fun p ↦ by
        have h1 : χ (y (Θ (-((p.2.2 : ℝ) - 1)) (χ.symm (joinVec (p.1 : V) p.2.1)))) =
            joinVec (p.1 : V) p.2.1 := by
          rw [(hj' p).2.1, χ.right_inv (hχ.mem_target ((hj p).1.trans_lt hχ.one_lt))]
        refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) (Subtype.ext (hj' p).1))
        · change normalPart (χ (y _)) = _
          rw [h1, (hj p).2]
        · change ‖fixedPart (χ (y _))‖⁻¹ • fixedPart (χ (y _)) = _
          rw [h1]
          exact direction_joinVec p.1.2.1 p.2.1.2.1 p.2.1.2.2 (p.1.2.2.trans_le hε1)
      continuous_toFun := by
        have h1 := continuous_fixedPart.comp hχy
        refine (Continuous.subtype_mk (continuous_normalPart.comp hχy) _).prodMk
          ((Continuous.subtype_mk ((h1.norm.inv₀ hfp).smul h1) _).prodMk
          (Continuous.subtype_mk (hψc.comp
            (continuous_subtype_val.comp continuous_subtype_val)) _))
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        refine hΘc.comp (Continuous.prodMk (by fun_prop) ?_)
        refine χ.symm.continuousOn.comp_continuous (continuous_joinVec.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk
            (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))) fun p ↦ ?_
        exact hχ.mem_target ((hj p).1.trans_lt hχ.one_lt) }
  refine ⟨ε, hε, ⟨⟨U, isOpen_freeSub X, ?_, ?_, e, fun g x ↦ ?_, fun x ↦ rfl, fun x ↦ ?_⟩⟩⟩
  · have h1 : IsOpen (χ.source ∩ χ ⁻¹' {v | ‖normalPart v‖ < ε}) :=
      χ.continuousOn.isOpen_inter_preimage χ.open_source
        (isOpen_lt continuous_normalPart.norm continuous_const)
    exact (hO₁.inter (h1.preimage hyc)).preimage continuous_subtype_val
  · refine eq_univ_of_forall fun x ↦ ?_
    by_cases hx : x ∈ freeSub X
    · exact Or.inl hx
    · have hfx (g : Circle) : g • (x : N) = x := by
        by_contra h
        exact hx ⟨g, fun h' ↦ h (congrArg Subtype.val h')⟩
      have hx1 := (hXψ x).1 x.2
      have hxO : (x : N) ∈ O₁ := fun ρ hρ ↦ by
        have h0 : 0 ≤ ρ * (ψ x - 1) := mul_nonneg hρ.1 (sub_nonneg.2 hx1.1)
        have h1 := hrate (x := (x : N)) h0
        rw [hΘ0] at h1
        refine hFO _ ⟨?_, h1.1.trans hx1.2⟩ (hΘfix hfx _)
        nlinarith [h1.2, hρ.2, hx1.1]
      obtain ⟨h1, -⟩ := hχ.norm_eq_one (hO₁ψ hxO hx1.1)
      refine Or.inr ⟨hxO, h1, ?_⟩
      have h2 : normalPart (χ (y x)) = 0 := normalPart_eq_zero_iff.2 fun g ↦ by
        rw [← hχ.map_smul g _ h1, hΘfix hfx]
      rw [h2, norm_zero]
      exact hε
  · have h1 : χ (y (g • x).1) = g • χ (y x.1) := by
      change χ (y (g • (x.1 : N))) = _
      rw [hyG, hχ.map_smul g _ x.2.2.1]
    refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) (Subtype.ext (hψG g _)))
    · change normalPart (χ (y (g • x).1)) = g • normalPart (χ (y x.1))
      rw [h1, normalPart_smul hiso]
    · change ‖fixedPart (χ (y (g • x).1))‖⁻¹ • fixedPart (χ (y (g • x).1)) = _
      rw [h1, fixedPart_smul hiso]
      rfl
  · change (∃ g : Circle, g • x.1 ≠ x.1) ↔ normalPart (χ (y x.1)) ≠ 0
    constructor
    · rintro ⟨g, hg⟩ h0
      refine hg (Subtype.ext ?_)
      have h1 : g • y x.1 = y x.1 := by
        refine χ.injOn (hχ.smul_mem g _ x.2.2.1) x.2.2.1 ?_
        rw [hχ.map_smul g _ x.2.2.1, normalPart_eq_zero_iff.1 h0 g]
      change g • (x.1 : N) = x.1
      rw [← hyΘ x.1, ← hΘG, h1]
    · intro h0
      by_contra hne
      refine h0 (normalPart_eq_zero_iff.2 fun g ↦ ?_)
      have hfx : g • (x.1 : N) = x.1 := by
        by_contra h
        exact hne ⟨g, fun h' ↦ h (congrArg Subtype.val h')⟩
      rw [← hχ.map_smul g _ x.2.2.1, ← hyG, hfx]

end TopComb.SemifreeDisks
