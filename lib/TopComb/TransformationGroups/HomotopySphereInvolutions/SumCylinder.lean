module

public import TopComb.TransformationGroups.HomotopySphereInvolutions.Gluing
public import TopComb.TransformationGroups.HomotopySphereInvolutions.OpenUnion
public import TopComb.TransformationGroups.HomotopySphereInvolutions.SumExistence
public import TopComb.TransformationGroups.HomotopySphereInvolutions.TubeEnds

/-!
# The connected sum of a cylinder and a product along a line

Let `K` be a cylinder between involutions `A` and `A'` of `M`, let `D` be an invariant tube in `K`
and `ψ` a positive chart of `B`. The union `W` of `M × ℝ ∖ D(0 × ℝ)` and `(N ∖ ψ(0)) × ℝ` along the
map `D(v, s) ↦ (ψ(v'), s)`, where `v'` is the inversion of `v`, is a manifold with an involution,
which is oriented and has an oriented fixed set.

* `TopComb.SmoothInvolution.IsNormalTube`: tubes that do not return to the ends;
* `TopComb.SmoothInvolution.Cylinder.exists_isNormalTube`: they exist;
* `TopComb.SmoothInvolution.IsSumCylinder`: the manifold `W`;
* `TopComb.SmoothInvolution.IsNormalTube.exists_sumCylinder`: it exists.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module Function

open scoped Manifold ContDiff

namespace TopComb.SmoothInvolution

open SphereInvolution (inversion)

variable {n k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Euc n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M] {A A' : SmoothInvolution n k M}

/-- **Tubes that do not return to the ends**: an invariant tube `D` in the cylinder `K` with product
ends below `a` and above `b`, where `K` is a product, such that `D(v, s)` lies above the level `a`
for `s > a` and below the level `b + c` for `s < b`. -/
structure IsNormalTube (K : Cylinder A A') (hk : k ≤ n) (D : Euc n × ℝ → M × ℝ)
    (φ₀ φ₁ : Euc n → M) (a b c : ℝ) : Prop extends IsTube K hk D φ₀ φ₁ a b c where
  lt_snd : ∀ v s, a < s → a < (D (v, s)).2
  snd_lt : ∀ v s, s < b → (D (v, s)).2 < b + c
  le_lo : a ≤ K.lo
  hi_le : K.hi ≤ b + c

/-- **Tubes that do not return to the ends exist.** -/
theorem Cylinder.exists_isNormalTube (hM : Cech.IsModCohomologySphere 2 M n) (hk0 : k ≠ 0)
    (hk : k < n) (K : Cylinder A A') : ∃ D φ₀ φ₁ a b c, IsNormalTube K hk.le D φ₀ φ₁ a b c := by
  obtain ⟨D, e₀, e₁, a, b, c, h⟩ := K.exists_isTube hM hk0 hk
  obtain ⟨R, hR⟩ := ((isCompact_closedBall (0 : Euc n) 1).prod (isCompact_Icc (a := a) (b := b))
    ).exists_bound_of_continuousOn (f := fun p => (D p).2)
      (continuous_snd.comp h.isLocalDiffeomorph.contMDiff.continuous).continuousOn
  let β : Euc n → Euc n := ballParam 0 1
  have hβ : ∀ v, β v ∈ closedBall (0 : Euc n) 1 := fun v =>
    ball_subset_closedBall (ballParam_mem _ one_pos v)
  have hL0 : linInvolution n k 0 = (0 : Euc n) := map_zero _
  let D' : Euc n × ℝ → M × ℝ := D ∘ Prod.map β id
  have hc₀ := h.chart₀.comp_ballParam hk.le hL0 one_pos
  have hc₁ := h.chart₁.comp_ballParam hk.le hL0 one_pos
  set a' := min a (min K.lo (-R)) - 1 with ha'
  set b' := max b (max (K.hi - c) (R - c)) + 1 with hb'
  have h1 : a' < a ∧ a' < K.lo ∧ a' < -R := by
    refine ⟨?_, ?_, ?_⟩ <;> linarith [min_le_left a (min K.lo (-R)), min_le_right a (min K.lo (-R)),
      min_le_left K.lo (-R), min_le_right K.lo (-R)]
  have h2 : b < b' ∧ K.hi - c < b' ∧ R - c < b' := by
    refine ⟨?_, ?_, ?_⟩ <;> linarith [le_max_left b (max (K.hi - c) (R - c)),
      le_max_right b (max (K.hi - c) (R - c)), le_max_left (K.hi - c) (R - c),
      le_max_right (K.hi - c) (R - c)]
  have hab := h.le
  have hbd : ∀ v, ∀ s ∈ Icc a b, |(D' (v, s)).2| ≤ R := fun v s hs => hR (β v, s) ⟨hβ v, hs⟩
  have hlo : ∀ v, ∀ s ≤ a, D' (v, s) = (e₀ (β v), s) := fun v s hs => h.eq_lo _ s hs
  have hhi : ∀ v s, b ≤ s → D' (v, s) = (e₁ (β v), s + c) := fun v s hs => h.eq_hi _ s hs
  have hbR : b + c ≤ R := by
    have := hbd 0 b ⟨hab, le_rfl⟩
    rw [hhi 0 b le_rfl] at this
    exact (abs_le.1 this).2
  have haR : -R ≤ a := by
    have := hbd 0 a ⟨le_rfl, hab⟩
    rw [hlo 0 a le_rfl] at this
    exact (abs_le.1 this).1
  have hD : IsLocalDiffeomorph (modelQ n) (modelQ n) ∞ D' := fun p =>
    ((isLocalDiffeomorph_ballParam 0 one_pos p.1).prodMap
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph p.2)).comp
        (hg := h.isLocalDiffeomorph _)
  have hDK : ∀ v s, D' (linInvolution n k v, s) = K (D' (v, s)) := fun v s =>
    (congrArg (fun w => D (w, s)) (linInvolution_ballParam hL0 one_pos v)).trans (h.apply_eq _ s)
  refine ⟨D', _, _, a', b', c, ⟨hD, h.injective.comp ((injective_ballParam 0 1).prodMap
    injective_id), hDK, hc₀, hc₁, by linarith, fun v s hs => hlo v s (by linarith),
    fun v s hs => hhi v s (by linarith), ?_⟩, fun v s hs => ?_, fun v s hs => ?_, h1.2.1.le,
    by linarith⟩
  · refine preserves_linLine hk.le hD (K.contMDiff.mdifferentiable (by simp)) hDK hL0
      (hc₀.contMDiff.mdifferentiable (by simp) 0) (s := a') (c := 0) ?_ ?_
    · filter_upwards [(continuous_snd.tendsto ((0 : Euc n), a')).eventually (gt_mem_nhds h1.1)]
        with p hp
      rw [add_zero]
      exact hlo p.1 p.2 (le_of_lt hp)
    · rw [add_zero]
      exact K.pos_lo _ _ h1.2.1 _ (hc₀.fixedPositive 0 hL0)
  · rcases le_total s a with h3 | h3
    · rwa [hlo v s h3]
    rcases le_total s b with h4 | h4
    · linarith [(abs_le.1 (hbd v s ⟨h3, h4⟩)).1]
    · rw [hhi v s h4]
      have := hbd 0 b ⟨hab, le_rfl⟩
      rw [hhi 0 b le_rfl] at this
      linarith [(abs_le.1 this).1]
  · rcases le_total b s with h3 | h3
    · rw [hhi v s h3]
      linarith
    rcases le_total a s with h4 | h4
    · linarith [(abs_le.1 (hbd v s ⟨h4, h3⟩)).2]
    · rw [hlo v s h4]
      have := hbd 0 a ⟨le_rfl, hab⟩
      rw [hlo 0 a le_rfl] at this
      linarith [(abs_le.1 this).2]

namespace IsNormalTube

variable {K : Cylinder A A'} {hk : k ≤ n} {D : Euc n × ℝ → M × ℝ} {φ₀ φ₁ : Euc n → M} {a b c : ℝ}

omit [T2Space M] in
omit [CompactSpace M] in
theorem isOpenEmbedding (h : IsNormalTube K hk D φ₀ φ₁ a b c) : IsOpenEmbedding D :=
  .of_continuous_injective_isOpenMap h.isLocalDiffeomorph.contMDiff.continuous h.injective
    h.isLocalDiffeomorph.isOpenMap

omit [CompactSpace M] in
/-- The axis of the tube is closed. -/
theorem isClosed_axisLine (h : IsNormalTube K hk D φ₀ φ₁ a b c) : IsClosed (axisLine D) := by
  have hc := h.isLocalDiffeomorph.contMDiff.continuous
  have h1 : axisLine D = ({φ₀ 0} ×ˢ Iic a ∪ {φ₁ 0} ×ˢ Ici (b + c)) ∪ D '' ({0} ×ˢ Icc a b) := by
    ext p
    constructor
    · rintro ⟨⟨v, s⟩, hv, rfl⟩
      obtain rfl : v = 0 := hv
      rcases le_total s a with h2 | h2
      · exact .inl (.inl (by rw [h.eq_lo _ s h2]; exact ⟨rfl, h2⟩))
      rcases le_total b s with h3 | h3
      · exact .inl (.inr (by rw [h.eq_hi _ s h3]; exact ⟨rfl, add_le_add_left h3 c⟩))
      · exact .inr ⟨(0, s), ⟨mem_singleton _, h2, h3⟩, rfl⟩
    · rintro ((⟨h2, h3⟩ | ⟨h2, h3⟩) | ⟨q, hq, rfl⟩)
      · exact ⟨(0, p.2), rfl, (h.eq_lo _ _ h3).trans (Prod.ext h2.symm rfl)⟩
      · refine ⟨(0, p.2 - c), rfl, (h.eq_hi _ _ ?_).trans (Prod.ext h2.symm (sub_add_cancel _ _))⟩
        have h4 : b + c ≤ p.2 := h3
        linarith
      · exact ⟨q, hq.1, rfl⟩
  rw [h1]
  exact ((isClosed_singleton.prod isClosed_Iic).union (isClosed_singleton.prod isClosed_Ici)).union
    ((isCompact_singleton.prod isCompact_Icc).image hc).isClosed

omit [T2Space M] in
omit [CompactSpace M] in
theorem apply_mem_compl (h : IsNormalTube K hk D φ₀ φ₁ a b c) {p : M × ℝ}
    (hp : p ∈ (axisLine D)ᶜ) : K p ∈ (axisLine D)ᶜ := by
  rintro ⟨⟨v, s⟩, hv, hvp⟩
  obtain rfl : v = 0 := hv
  refine hp ⟨(0, s), rfl, ?_⟩
  rw [← K.involutive p, ← hvp, ← h.apply_eq, map_zero]

variable {N : Type} [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N]
  {B : SmoothInvolution n k N} {ψ : Euc n → N}

/-- **The sum of a cylinder and a product along a line.** The manifold `W` is the union of
`M × ℝ ∖ D(0 × ℝ)` and `(N ∖ ψ(0)) × ℝ`, with an involution `J` that is `K` on the first part and
`B × id` on the second. The embeddings preserve the orientations `o` of `W` and `o'` of the fixed
set. -/
structure _root_.TopComb.SmoothInvolution.IsSumCylinder (K : Cylinder A A') (D : Euc n × ℝ → M × ℝ)
    (B : SmoothInvolution n k N) (ψ : Euc n → N) {W : Type} [TopologicalSpace W]
    [ChartedSpace (ModelProd (Euc n) ℝ) W] [IsManifold (modelQ n) ∞ W] (j₁ : M × ℝ → W)
    (j₂ : N × ℝ → W) {J : W → W} (o : FixedOrientation (modelQ n) (id : W → W) (n + 1))
    (o' : FixedOrientation (modelQ n) J (k + 1)) : Prop where
  isGluing : IsGluing (modelQ n) {p : Euc n × ℝ | p.1 ≠ 0} (axisLine D)ᶜ {p : N × ℝ | p.1 ≠ ψ 0} D
    (Prod.map (ψ ∘ inversion n) id) j₁ j₂
  contMDiff : ContMDiff (modelQ n) (modelQ n) ∞ J
  involutive : Involutive J
  apply₁ : ∀ p ∈ (axisLine D)ᶜ, j₁ (K p) = J (j₁ p)
  apply₂ : ∀ p : N × ℝ, p.1 ≠ ψ 0 → j₂ (Prod.map B id p) = J (j₂ p)
  positive₁ : ∀ p ∈ (axisLine D)ᶜ, ∀ b, (A.orientation.prodLine mdifferentiable_id).Positive p b →
    o.Positive (j₁ p) fun i => mfderiv (modelQ n) (modelQ n) j₁ p (b i)
  fixedPositive₁ : ∀ p ∈ (axisLine D)ᶜ, ∀ b, K.fo.Positive p b →
    o'.Positive (j₁ p) fun i => mfderiv (modelQ n) (modelQ n) j₁ p (b i)
  positive₂ : ∀ p : N × ℝ, p.1 ≠ ψ 0 → ∀ b,
    (B.orientation.prodLine mdifferentiable_id).Positive p b →
      o.Positive (j₂ p) fun i => mfderiv (modelQ n) (modelQ n) j₂ p (b i)
  fixedPositive₂ : ∀ p : N × ℝ, p.1 ≠ ψ 0 → ∀ b,
    (B.fixedOrientation.prodLine B.mdifferentiable).Positive p b →
      o'.Positive (j₂ p) fun i => mfderiv (modelQ n) (modelQ n) j₂ p (b i)

/-- **The sum of a cylinder and a product along a line exists.** -/
theorem exists_sumCylinder [T2Space N] [CompactSpace N] (hk0 : k ≠ 0)
    (h : IsNormalTube K hk D φ₀ φ₁ a b c) (hψ : B.IsPositiveChart ψ) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (ModelProd (Euc n) ℝ) W)
      (_ : IsManifold (modelQ n) ∞ W), T2Space W ∧ SecondCountableTopology W ∧
      ∃ (j₁ : M × ℝ → W) (j₂ : N × ℝ → W) (J : W → W)
        (o : FixedOrientation (modelQ n) (id : W → W) (n + 1))
        (o' : FixedOrientation (modelQ n) J (k + 1)), IsSumCylinder K D B ψ j₁ j₂ o o' := by
  have hDc := h.isLocalDiffeomorph.contMDiff.continuous
  have hU₁ : IsOpen (axisLine D)ᶜ := h.isClosed_axisLine.isOpen_compl
  have hU₂ : IsOpen {p : N × ℝ | p.1 ≠ ψ 0} := isOpen_ne.preimage continuous_fst
  have hO : IsOpen {p : Euc n × ℝ | p.1 ≠ 0} := isOpen_ne.preimage continuous_fst
  let g : Euc n × ℝ → N × ℝ := Prod.map (ψ ∘ inversion n) id
  have hsc₁ : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (Euc n) M
  have hsc₂ : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (Euc n) N
  obtain ⟨e, he, heL⟩ := exists_ne_zero_linInvolution hk0 hk
  have hm₁ : MapsTo D {p : Euc n × ℝ | p.1 ≠ 0} (axisLine D)ᶜ := fun p hp ⟨q, hq, hqp⟩ =>
    hp (h.injective hqp ▸ hq)
  have hm₂ : MapsTo g {p : Euc n × ℝ | p.1 ≠ 0} {p : N × ℝ | p.1 ≠ ψ 0} := fun p hp h0 =>
    inversion_ne_zero hp (hψ.injective h0)
  have hinv : ∀ {v w : Euc n}, v ≠ 0 → w ≠ 0 → inversion n v = inversion n w → v = w :=
    fun {v w} _ _ hvw => by rw [← inversion_inversion v, hvw, inversion_inversion]
  have hgd : ∀ p ∈ {p : Euc n × ℝ | p.1 ≠ 0},
      IsLocalDiffeomorphAt (modelQ n) (modelQ n) ∞ g p := fun p hp =>
    ((isLocalDiffeomorphAt_inversion hp).comp (hg := hψ.isLocalDiffeomorph _)).prodMap
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph p.2)
  obtain ⟨W, i1, i2, i3, i4, i5, j₁, j₂, hG⟩ := exists_gluing (I := modelQ n) (I' := modelQ n)
    hO hU₁ hU₂ ⟨D (e, 0), hm₁ he⟩ hm₁ hm₂ h.injective.injOn
    (fun p hp q hq hpq => Prod.ext (hinv hp hq (hψ.injective (Prod.mk.inj hpq).1))
      (Prod.mk.inj hpq).2) (fun p _ => h.isLocalDiffeomorph p) hgd (fun x hx y hy hxy => by
      -- The points of the tube near a given pair of points lie in a compact set.
      obtain ⟨r, hr, hyr⟩ := hψ.exists_notMem_closedBall hy
      obtain ⟨ε, hε, hxε⟩ : ∃ ε > 0, x ∉ D '' (closedBall 0 ε ×ˢ Icc (y.2 - 1) (y.2 + 1)) := by
        by_cases h1 : x ∈ range D
        · obtain ⟨⟨v, s⟩, rfl⟩ := h1
          have hv : 0 < ‖v‖ := norm_pos_iff.2 fun h0 => hx ⟨_, h0, rfl⟩
          refine ⟨‖v‖ / 2, by positivity, ?_⟩
          rintro ⟨q, hq, hqv⟩
          have h2 := mem_closedBall_zero_iff.1 hq.1
          rw [h.injective hqv] at h2
          change ‖v‖ ≤ ‖v‖ / 2 at h2
          linarith
        · exact ⟨1, one_pos, fun ⟨q, _, hq⟩ => h1 ⟨q, hq⟩⟩
      have h1 : IsClosed (D '' (closedBall 0 ε ×ˢ Icc (y.2 - 1) (y.2 + 1))) :=
        (((isCompact_closedBall _ _).prod isCompact_Icc).image hDc).isClosed
      have h2 : IsClosed (ψ '' closedBall 0 r) :=
        ((isCompact_closedBall _ _).image hψ.contMDiff.continuous).isClosed
      let S : Set (Euc n × ℝ) :=
        (closedBall 0 r⁻¹ ∩ (ball 0 ε)ᶜ) ×ˢ Icc (y.2 - 1) (y.2 + 1)
      have hS : IsCompact S :=
        ((isCompact_closedBall _ _).inter_right isOpen_ball.isClosed_compl).prod isCompact_Icc
      have hSO : S ⊆ {p : Euc n × ℝ | p.1 ≠ 0} := fun p hp h0 =>
        hp.1.2 (by rw [h0]; exact mem_ball_self hε)
      obtain ⟨o, ho, hoz⟩ := exists_of_mem_closure_of_isCompact hxy hS hSO
        (fun p hp => (hDc.continuousAt.prodMk
          (hgd p (hSO hp)).contMDiffAt.continuousAt).continuousWithinAt) (by
        filter_upwards [continuous_fst.continuousAt.eventually (h1.isOpen_compl.mem_nhds hxε),
          (continuous_fst.comp continuous_snd).continuousAt.eventually
            (h2.isOpen_compl.mem_nhds hyr),
          (continuous_snd.comp continuous_snd).continuousAt.eventually
            (Icc_mem_nhds (sub_one_lt y.2) (lt_add_one y.2))] with q hq1 hq2 hq3
        rintro o ho rfl
        refine ⟨⟨?_, fun h3 => hq1 ⟨o, ⟨ball_subset_closedBall h3, hq3⟩, rfl⟩⟩, hq3⟩
        have h4 : r < ‖inversion n o.1‖ := not_le.1 fun h4 =>
          hq2 ⟨_, mem_closedBall_zero_iff.2 h4, rfl⟩
        rw [norm_inversion] at h4
        rw [mem_closedBall_zero_iff]
        exact (le_inv_comm₀ (norm_pos_iff.2 ho) hr).2 h4.le)
      exact ⟨o, ho, (Prod.mk.inj hoz).1, (Prod.mk.inj hoz).2⟩)
  -- The involution.
  have hB : ∀ p : N × ℝ, p.1 ≠ ψ 0 → (Prod.map B id p).1 ≠ ψ 0 := fun p hp h0 => hp (by
    rw [← B.involutive p.1]
    exact (congrArg B h0).trans hψ.apply_zero)
  have hglue : ∀ v s, v ≠ 0 → j₁ (D (v, s)) = j₂ (ψ (inversion n v), s) := fun v s hv =>
    (hG.eq_iff _ (hm₁ (x := (v, s)) hv) _ (hm₂ (x := (v, s)) hv)).2 ⟨(v, s), hv, rfl, rfl⟩
  obtain ⟨J, hJ₁, hJ₂⟩ := hG.exists_map (F₁ := j₁ ∘ K) (F₂ := j₂ ∘ Prod.map B id) (by
    rintro ⟨v, s⟩ hv
    have hLv : linInvolution n k v ≠ 0 := fun h0 => hv ((linInvolution n k).map_eq_zero_iff.1 h0)
    change j₁ (K (D (v, s))) = j₂ (B (ψ (inversion n v)), s)
    rw [← h.apply_eq, hglue _ s hLv, ← hψ.apply_eq, linInvolution_inversion])
  have hJs : ContMDiff (modelQ n) (modelQ n) ∞ J := hG.contMDiff hU₁ hU₂ hJ₁ hJ₂
    (fun p hp => ((hG.diffeo₁ _ (h.apply_mem_compl hp)).contMDiffAt).comp p K.contMDiff.contMDiffAt)
    fun p hp => ((hG.diffeo₂ _ (hB p hp)).contMDiffAt).comp p
      (B.contMDiff.prodMap contMDiff_id).contMDiffAt
  have hJi : Involutive J := fun w => by
    rcases hG.cover w with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · rw [hJ₁ p hp, comp_apply, hJ₁ _ (h.apply_mem_compl hp), comp_apply, K.involutive]
    · rw [hJ₂ p hp, comp_apply, hJ₂ _ (hB p hp), comp_apply]
      exact congrArg j₂ (Prod.ext (B.involutive _) rfl)
  -- The frames at the common points.
  have hframe : ∀ {m : ℕ} (v : Euc n) (s : ℝ), v ≠ 0 → ∀ i : Fin (m + 1),
      (mfderiv (modelQ n) (modelQ n) j₁ (D (v, s)) (mfderiv (modelQ n) (modelQ n) D (v, s)
        (consFrame (0, 1) (stdFrame n m) i)) : Euc n × ℝ) =
      mfderiv (modelQ n) (modelQ n) j₂ (ψ (inversion n v), s) (consFrame (0, 1) (fun i =>
        (mfderiv (𝓡 n) (𝓡 n) (ψ ∘ inversion n) v (stdFrame n m i : Euc n) : Euc n)) i) := by
    intro m v s hv i
    have h1 : j₁ ∘ D =ᶠ[𝓝 (v, s)] j₂ ∘ g := by
      filter_upwards [hO.mem_nhds (show (v, s) ∈ {p : Euc n × ℝ | p.1 ≠ 0} from hv)] with p hp
        using hglue p.1 p.2 hp
    have h2 := mfderiv_comp_apply (v, s)
      ((hG.diffeo₁ _ (hm₁ (x := (v, s)) hv)).mdifferentiableAt (by simp))
      ((h.isLocalDiffeomorph (v, s)).mdifferentiableAt (by simp))
      (consFrame (0, 1) (stdFrame n m) i)
    have h3 := mfderiv_comp_apply (v, s)
      ((hG.diffeo₂ _ (hm₂ (x := (v, s)) hv)).mdifferentiableAt (by simp))
      ((hgd (v, s) hv).mdifferentiableAt (by simp)) (consFrame (0, 1) (stdFrame n m) i)
    rw [h1.mfderiv_eq] at h2
    refine h2.symm.trans (h3.trans ?_)
    refine congrArg (fun w => (mfderiv (modelQ n) (modelQ n) j₂ (ψ (inversion n v), s) w :
      Euc n × ℝ)) ?_
    refine (mfderiv_prodMap_line (((isLocalDiffeomorphAt_inversion hv).comp
      (hg := hψ.isLocalDiffeomorph _)).mdifferentiableAt (by simp)) (hasDerivAt_id s) _).trans ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · exact Prod.ext (map_zero _) (one_mul 1)
    · exact Prod.ext rfl (zero_mul 1)
  have hpair : ∀ p ∈ (axisLine D)ᶜ, ∀ q : N × ℝ, q.1 ≠ ψ 0 → j₁ p = j₂ q →
      ∃ v s, v ≠ 0 ∧ p = D (v, s) ∧ q = (ψ (inversion n v), s) := fun p hp q hq hpq => by
    obtain ⟨⟨v, s⟩, hv, rfl, rfl⟩ := (hG.eq_iff p hp q hq).1 hpq
    exact ⟨v, s, hv, rfl, rfl⟩
  have hn0 : n ≠ 0 := by omega
  -- The tube preserves the orientation of the manifold.
  have hP : (linLine le_rfl).Preserves (A.orientation.prodLine mdifferentiable_id :
      FixedOrientation (modelQ n) (id : M × ℝ → M × ℝ) (n + 1)) D := by
    refine preserves_linLine le_rfl h.isLocalDiffeomorph mdifferentiable_id
      (fun v s => by rw [linInvolution_self]; rfl) (map_zero _)
      (h.chart₀.contMDiff.mdifferentiable (by simp) 0) (s := a - 1) (c := 0) ?_ ?_
    · filter_upwards [(continuous_snd.tendsto ((0 : Euc n), a - 1)).eventually
        (gt_mem_nhds (sub_one_lt a))] with p hp
      rw [add_zero]
      exact h.eq_lo p.1 p.2 (le_of_lt hp)
    · exact FixedOrientation.prodLine_positive_consFrame.2 (h.chart₀.positive 0)
  obtain ⟨o, ho₁, ho₂⟩ := FixedOrientation.exists_of_cover (I := modelQ n) hU₁ hU₂ hG.diffeo₁
    hG.diffeo₂ hG.injOn₁ hG.injOn₂ hG.cover (T₁ := id) (T₂ := id) (J := id) mdifferentiable_id
    mdifferentiable_id mdifferentiable_id (fun _ h => h) (fun _ h => h) (fun _ _ => rfl)
    (fun _ _ => rfl) (A.orientation.prodLine mdifferentiable_id)
    (B.orientation.prodLine mdifferentiable_id) (by
      intro p hp q hq hpq _
      obtain ⟨v, s, hv, rfl, rfl⟩ := hpair p hp q hq hpq
      exact ⟨_, _, hP (v, s) _ (FixedOrientation.prodLine_positive_consFrame.2
        ⟨linInvolution_self v, .refl _⟩), FixedOrientation.prodLine_positive_consFrame.2
          (hψ.positive_comp_inversion hk0 hk hv).1, hframe v s hv⟩)
  obtain ⟨o', ho₁', ho₂'⟩ := FixedOrientation.exists_of_cover (I := modelQ n) hU₁ hU₂ hG.diffeo₁
    hG.diffeo₂ hG.injOn₁ hG.injOn₂ hG.cover (T₁ := K) (T₂ := Prod.map B id) (J := J)
    (K.contMDiff.mdifferentiable (by simp)) (B.mdifferentiable.prodMap mdifferentiable_id)
    (hJs.mdifferentiable (by simp)) (fun _ hp => h.apply_mem_compl hp) hB
    (fun p hp => (hJ₁ p hp).symm) (fun p hp => (hJ₂ p hp).symm) K.fo
    (B.fixedOrientation.prodLine B.mdifferentiable) (by
      intro p hp q hq hpq hKp
      obtain ⟨v, s, hv, rfl, rfl⟩ := hpair p hp q hq hpq
      have hLv : linInvolution n k v = v := by
        rw [← h.apply_eq] at hKp
        exact (Prod.mk.inj (h.injective hKp)).1
      exact ⟨_, _, h.preserves (v, s) _ (FixedOrientation.prodLine_positive_consFrame.2
        ⟨hLv, .refl _⟩), FixedOrientation.prodLine_positive_consFrame.2
          ((hψ.positive_comp_inversion hk0 hk hv).2 hLv), hframe v s hv⟩)
  exact ⟨W, i1, i2, i3, i4, i5, j₁, j₂, J, o, o', hG, hJs, hJi,
    fun p hp => (hJ₁ p hp).symm, fun p hp => (hJ₂ p hp).symm, ho₁, ho₁', ho₂, ho₂'⟩

end IsNormalTube

end TopComb.SmoothInvolution
