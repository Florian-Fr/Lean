module

public import TopComb.Cech.DoubleCoverStrata
public import TopComb.TransformationGroups.OrientableOrbitsQuotient
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Colourings of the complement of the strata of codimension one

Let `M` have charts adapted to the strata of a group action (`TopComb.IsStrataChart`), and let
`κ = stratumCodim G n`. The strata of codimension one form a hypersurface `D = {κ = 1}` that is
two-sided near its points. A colouring near `z` is a function `h : M → ZMod 2` that is locally
constant on `{κ = 0}` and changes its value across `D` near `z` (`TopComb.ColoursNear`).

* `TopComb.exists_coloursNear`: colourings exist near the points `z` with `κ(z) ≤ 2`. For
  `κ(z) = 2`, the points of `D` in a chart at `z` lie on finitely many hyperplanes that contain the
  subspace `F` of codimension two, and one takes the sum over these hyperplanes of the indicator
  functions of open half-spaces.
* `TopComb.ColoursNear.exists_sub_eq`: two colourings near `z` differ by a constant on
  `{κ = 0}` near `z`.
* `TopComb.stratumCodim_ne_one`: so the colourings define a double cover of `{κ ≤ 2}`. If `M` has
  only trivial double covers, then so has `{κ ≤ 2}`, and there is a colouring near all points of
  `{κ ≤ 2}`; if `{κ = 0}` is connected, this colouring is constant, and `D = ∅`.
-/

noncomputable section

open Set Filter Topology MulAction Function Module

namespace TopComb

/-! ### Hyperplanes -/

section Hyperplane

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A subspace of codimension one is the kernel of a linear form. -/
theorem exists_clm_mem_iff_eq_zero {F : Submodule ℝ E} (hF : finrank ℝ F + 1 = finrank ℝ E) :
    ∃ l : E →L[ℝ] ℝ, ∀ p, p ∈ F ↔ l p = 0 := by
  have h1 : finrank ℝ Fᗮ = 1 := by
    have := F.finrank_add_finrank_orthogonal
    omega
  obtain ⟨⟨u, huF⟩, hu0, hu⟩ := finrank_eq_one_iff'.1 h1
  refine ⟨innerSL ℝ u, fun p => ⟨fun hp => ?_, fun hp => ?_⟩⟩
  · rw [innerSL_apply_apply]
    exact F.inner_left_of_mem_orthogonal hp huF
  · rw [← F.orthogonal_orthogonal, Submodule.mem_orthogonal]
    intro v hv
    obtain ⟨c, hc⟩ := hu ⟨v, hv⟩
    have hc' : c • u = v := congrArg Subtype.val hc
    rw [← hc', inner_smul_left]
    rw [innerSL_apply_apply] at hp
    rw [hp, mul_zero]

omit [FiniteDimensional ℝ E] in
theorem mem_sup_span_singleton {F : Submodule ℝ E} {w p : E} :
    p ∈ F ⊔ Submodule.span ℝ {w} ↔ ∃ a ∈ F, ∃ t : ℝ, p = t • w + a := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨a, ha, y, hy, rfl⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hy
    exact ⟨a, ha, t, add_comm _ _⟩
  · rintro ⟨a, ha, t, rfl⟩
    exact ⟨a, ha, t • w, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w), add_comm _ _⟩

end Hyperplane

/-! ### The hypersurface of codimension one in a chart -/

section Chart

variable {G M : Type*} [Group G] [TopologicalSpace M] [MulAction G M] {n : ℕ} {z : M}
  {e : EuclideanSpace ℝ (Fin n) → M} {F : Submodule ℝ (EuclideanSpace ℝ (Fin n))}

/-- The codimension of the stratum is upper semicontinuous. -/
theorem IsStrataChart.eventually_le (h : IsStrataChart G n z e F) :
    ∀ᶠ y in 𝓝 z, stratumCodim G n y ≤ stratumCodim G n z := by
  filter_upwards [h.isOpenEmbedding.isOpen_range.mem_nhds ⟨0, h.apply_zero⟩]
  rintro _ ⟨p, rfl⟩
  by_cases hp : p ∈ F
  · exact (h.stratumCodim_eq_of_mem hp).le
  · exact (h.codim_lt p hp).le

/-- **Strata near a linear piece of themselves** (invariance of domain): let `H` be a linear
subspace of the source of a chart `e`, of codimension `κ(e(p₀))` with `p₀ ∈ H`, such that
`κ(e(p)) = κ(e(p₀))` for `p ∈ H` near `p₀`. Then all `p` near `p₀` with `κ(e(p)) = κ(e(p₀))`
lie in `H`. -/
theorem eventually_mem_of_stratumCodim_eq (hch : ∀ z : M, ∃ e F, IsStrataChart G n z e F)
    (he : IsOpenEmbedding e) {H : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {p₀ : EuclideanSpace ℝ (Fin n)} (hp₀ : p₀ ∈ H)
    (hH : finrank ℝ H + stratumCodim G n (e p₀) = n)
    (hHκ : ∀ᶠ p in 𝓝 p₀, p ∈ H → stratumCodim G n (e p) = stratumCodim G n (e p₀)) :
    ∀ᶠ p in 𝓝 p₀, stratumCodim G n (e p) = stratumCodim G n (e p₀) → p ∈ H := by
  obtain ⟨e', F', h'⟩ := hch (e p₀)
  have he' := h'.isOpenEmbedding
  let c := he'.toOpenPartialHomeomorph e'
  let g : M → EuclideanSpace ℝ (Fin n) := c.symm
  have hg : ∀ x, g (e' x) = x := fun x => he'.toOpenPartialHomeomorph_left_inv
  have hg' : ∀ y ∈ range e', e' (g y) = y := by
    rintro _ ⟨x, rfl⟩
    rw [hg]
  have hgc : ContinuousOn g (range e') := by
    have := c.continuousOn_symm
    rwa [he'.toOpenPartialHomeomorph_target] at this
  have hr₀ : range e' ∈ 𝓝 (e p₀) := he'.isOpen_range.mem_nhds ⟨0, h'.apply_zero⟩
  have hg0 : g (e p₀) = 0 := by rw [← h'.apply_zero, hg]
  -- the transition map, followed by the projection to `F'`
  let f : EuclideanSpace ℝ (Fin n) → F' := fun p => F'.orthogonalProjectionOnto (g (e p))
  have hfc : ∀ p, e p ∈ range e' → ContinuousAt f p := fun p hp =>
    F'.orthogonalProjectionOnto.continuous.continuousAt.comp
      ((hgc.continuousAt (he'.isOpen_range.mem_nhds hp)).comp he.continuous.continuousAt)
  have hfF : ∀ p, e p ∈ range e' → stratumCodim G n (e p) = stratumCodim G n (e p₀) →
      (f p : EuclideanSpace ℝ (Fin n)) = g (e p) := fun p hp hκ => by
    have : g (e p) ∈ F' := (h'.mem_iff _).2 (by rw [hg' _ hp, hκ])
    exact F'.starProjection_eq_self_iff.2 this
  obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1
    (hHκ.and (he.continuous.continuousAt.eventually hr₀))
  have himg : IsOpen (f '' (U ∩ H)) := by
    have h1 : f '' (U ∩ H) = (fun q : H => f q) '' (Subtype.val ⁻¹' U) := by
      ext y
      constructor
      · rintro ⟨p, ⟨hpU, hpH⟩, rfl⟩
        exact ⟨⟨p, hpH⟩, hpU, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q, ⟨hq, q.2⟩, rfl⟩
    rw [h1]
    refine IsOpen.image_of_continuousOn_of_injOn (E := H) (F := F')
      (hUo.preimage continuous_subtype_val) (fun q hq => ?_) (fun q hq q' hq' hqq => ?_) ?_
    · exact ((hfc q (hU q hq).2).comp continuous_subtype_val.continuousAt).continuousWithinAt
    · have h2 := congrArg (Subtype.val (p := (· ∈ F'))) hqq
      rw [hfF _ (hU q hq).2 ((hU q hq).1 q.2), hfF _ (hU q' hq').2 ((hU q' hq').1 q'.2)] at h2
      have h3 := congrArg e' h2
      rw [hg' _ (hU q hq).2, hg' _ (hU q' hq').2] at h3
      exact Subtype.ext (he.injective h3)
    · have := h'.finrank_add
      omega
  have hmem : f '' (U ∩ H) ∈ 𝓝 (f p₀) := himg.mem_nhds ⟨p₀, ⟨hpU, hp₀⟩, rfl⟩
  filter_upwards [hUo.mem_nhds hpU, (hfc p₀ (hU p₀ hpU).2).eventually hmem] with p hpU' hp hκ
  obtain ⟨q, ⟨hqU, hqH⟩, hqp⟩ := hp
  have h2 := congrArg (Subtype.val (p := (· ∈ F'))) hqp
  rw [hfF _ (hU q hqU).2 ((hU q hqU).1 hqH), hfF _ (hU p hpU').2 hκ] at h2
  have h3 := congrArg e' h2
  rw [hg' _ (hU q hqU).2, hg' _ (hU p hpU').2] at h3
  exact he.injective h3 ▸ hqH

end Chart

/-! ### Colourings -/

section Colouring

variable {M : Type*} [TopologicalSpace M]

/-- **Colourings**: `h` is a colouring at `y` if it is constant near `y` when `κ(y) = 0`, and takes
both values on `{κ = 0}` near `y` when `κ(y) = 1`. -/
def ColoursAt (κ : M → ℕ) (h : M → ZMod 2) (y : M) : Prop :=
  (κ y = 0 → ∀ᶠ x in 𝓝 y, h x = h y) ∧
    (κ y = 1 → ¬∃ c, ∀ᶠ x in 𝓝 y, κ x = 0 → h x = c)

/-- `h` is a colouring at all points near `z`. -/
def ColoursNear (κ : M → ℕ) (h : M → ZMod 2) (z : M) : Prop :=
  ∀ᶠ y in 𝓝 z, ColoursAt κ h y

variable {κ : M → ℕ} {h h' : M → ZMod 2}

theorem ColoursAt.of_eventually_eq {y : M} (hh : ColoursAt κ h y) (hy : ∀ᶠ x in 𝓝 y, κ y = 0 →
    κ x = 0) {c : ZMod 2} (hc : ∀ᶠ x in 𝓝 y, κ x = 0 → h' x = h x + c) : ColoursAt κ h' y := by
  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · filter_upwards [hh.1 h0, hy, hc] with x h2 h3 h4
    rw [h4 (h3 h0), hc.self_of_nhds h0, h2]
  · rintro ⟨a, ha⟩
    refine hh.2 h1 ⟨a - c, ?_⟩
    filter_upwards [hc, ha] with x h2 h3 h0
    rw [← h3 h0, h2 h0, add_sub_cancel_right]

end Colouring

section Compare

variable {G M : Type*} [Group G] [TopologicalSpace M] [MulAction G M] {n : ℕ}

/-- The set `{κ = 0}` is dense. -/
theorem exists_stratumCodim_eq_zero (hch : ∀ z : M, ∃ e F, IsStrataChart G n z e F) (z : M)
    {N : Set M} (hN : N ∈ 𝓝 z) : ∃ y ∈ N, stratumCodim G n y = 0 := by
  induction hk : stratumCodim G n z using Nat.strong_induction_on generalizing z N with
  | _ k ih =>
  obtain rfl | hk0 := Nat.eq_zero_or_pos k
  · exact ⟨z, mem_of_mem_nhds hN, hk⟩
  obtain ⟨e₀, F, h₀⟩ := hch z
  obtain ⟨e, h, hr⟩ := h₀.exists_subset hN
  obtain ⟨p, hp⟩ : ∃ p, p ∉ F := by
    by_contra hF
    push Not at hF
    have h1 := h.finrank_add
    rw [(Submodule.eq_top_iff'.2 hF), finrank_top, finrank_euclideanSpace_fin] at h1
    omega
  exact ih _ (hk ▸ h.codim_lt p hp) (e p)
    (mem_of_superset (h.isOpenEmbedding.isOpen_range.mem_nhds ⟨p, rfl⟩) hr) rfl

/-- `{κ ≤ k}` is open. -/
theorem isOpen_stratumCodim_le (hch : ∀ z : M, ∃ e F, IsStrataChart G n z e F) (k : ℕ) :
    IsOpen {y : M | stratumCodim G n y ≤ k} := by
  refine isOpen_iff_mem_nhds.2 fun z hz => ?_
  obtain ⟨e, F, h⟩ := hch z
  filter_upwards [h.eventually_le] with y hy using hy.trans hz

theorem eventually_stratumCodim_eq_zero (hch : ∀ z : M, ∃ e F, IsStrataChart G n z e F) (y : M) :
    ∀ᶠ x in 𝓝 y, stratumCodim G n y = 0 → stratumCodim G n x = 0 := by
  obtain ⟨e, F, h⟩ := hch y
  filter_upwards [h.eventually_le] with x hx h0
  omega

/-- **Colourings at a point of codimension one** differ by a constant: both take different values
on the two sides of the hypersurface. -/
theorem ColoursNear.exists_sub_eq_of_eq_one {e : EuclideanSpace ℝ (Fin n) → M}
    {F : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {y : M} (hy : IsStrataChart G n y e F)
    (h1 : stratumCodim G n y = 1) {h h' : M → ZMod 2}
    (hh : ColoursNear (stratumCodim G n) h y) (hh' : ColoursNear (stratumCodim G n) h' y) :
    ∃ c, ∀ᶠ x in 𝓝 y, stratumCodim G n x = 0 → h x - h' x = c := by
  obtain ⟨l, hl⟩ := exists_clm_mem_iff_eq_zero (F := F) (by
    have := hy.finrank_add
    rw [finrank_euclideanSpace_fin]
    omega)
  have hκ : ∀ p, stratumCodim G n (e p) = 0 ↔ l p ≠ 0 := fun p => by
    rw [← not_iff_not, not_not, ← hl]
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · by_contra hpF
      have := hy.codim_lt p hpF
      omega
    · rw [hy.stratumCodim_eq_of_mem hp, h1]
      exact one_ne_zero
  have he0 : Tendsto e (𝓝 0) (𝓝 y) := by
    have := hy.isOpenEmbedding.continuous.tendsto 0
    rwa [hy.apply_zero] at this
  obtain ⟨r, hr, hrh⟩ := Metric.eventually_nhds_iff_ball.1
    ((he0.eventually hh).and (he0.eventually hh'))
  -- constants on the half balls
  have hhalf : ∀ (f : M → ZMod 2) (s : ℝ), s ≠ 0 →
      (∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, ColoursAt (stratumCodim G n) f (e p)) →
      ∃ c, ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, 0 < s * l p → f (e p) = c := by
    intro f s hs hf
    let S : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 r ∩ {p | 0 < s * l p}
    have hS : IsPreconnected S := ((convex_ball _ _).inter
      (convex_halfSpace_gt (s • l).isLinear 0)).isPreconnected
    by_cases hne : S.Nonempty
    · obtain ⟨p₀, hp₀⟩ := hne
      refine ⟨f (e p₀), fun p hp hp0 => Cech.eq_of_eventually_eq (f := f ∘ e) hS (fun q hq => ?_)
        hp₀ ⟨hp, hp0⟩⟩
      refine mem_nhdsWithin_of_mem_nhds
        (hy.isOpenEmbedding.continuous.continuousAt.eventually ((hf q hq.1).1 ((hκ q).2 ?_)))
      exact fun h0 => by simpa [h0] using hq.2
    · exact ⟨0, fun p hp hp0 => (hne ⟨p, hp, hp0⟩).elim⟩
  have hyr : e '' Metric.ball 0 r ∈ 𝓝 y := by
    rw [← hy.apply_zero]
    exact hy.isOpenEmbedding.isOpenMap.image_mem_nhds (Metric.ball_mem_nhds _ hr)
  have hsides : ∀ f : M → ZMod 2,
      (∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, ColoursAt (stratumCodim G n) f (e p)) →
      ∃ c, (∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, 0 < l p → f (e p) = c) ∧
        ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, l p < 0 → f (e p) = c + 1 := by
    intro f hf
    obtain ⟨a, ha⟩ := hhalf f 1 one_ne_zero hf
    obtain ⟨b, hb⟩ := hhalf f (-1) (by norm_num) hf
    have hab : b = a + 1 := by
      have : a ≠ b := by
        rintro rfl
        have h0 := hf 0 (Metric.mem_ball_self hr)
        rw [hy.apply_zero] at h0
        refine h0.2 h1 ⟨a, ?_⟩
        filter_upwards [hyr]
        rintro _ ⟨p, hp, rfl⟩ hp0
        obtain h2 | h2 := lt_or_gt_of_ne ((hκ p).1 hp0)
        · exact hb p hp (by linarith)
        · exact ha p hp (by linarith)
      exact (by decide : ∀ a b : ZMod 2, a ≠ b → b = a + 1) a b this
    exact ⟨a, fun p hp h2 => ha p hp (by linarith), fun p hp h2 => hab ▸ hb p hp (by linarith)⟩
  obtain ⟨c, hc, hc'⟩ := hsides h fun p hp => (hrh p hp).1
  obtain ⟨d, hd, hd'⟩ := hsides h' fun p hp => (hrh p hp).2
  refine ⟨c - d, ?_⟩
  filter_upwards [hyr]
  rintro _ ⟨p, hp, rfl⟩ hp0
  obtain h2 | h2 := lt_or_gt_of_ne ((hκ p).1 hp0)
  · rw [hc' p hp h2, hd' p hp h2, add_sub_add_right_eq_sub]
  · rw [hc p hp h2, hd p hp h2]

/-- **Two colourings near `z` differ by a constant** on `{κ = 0}` near `z`: their difference extends
to a locally constant function on `{κ ≤ 1}`, whose complement has codimension at least two. -/
theorem ColoursNear.exists_sub_eq (hch : ∀ z : M, ∃ e F, IsStrataChart G n z e F) {z : M}
    {h h' : M → ZMod 2} (hh : ColoursNear (stratumCodim G n) h z)
    (hh' : ColoursNear (stratumCodim G n) h' z) :
    ∃ c, ∀ᶠ x in 𝓝 z, stratumCodim G n x = 0 → h x - h' x = c := by
  have hC : IsClosed {y : M | stratumCodim G n y ≤ 1}ᶜ :=
    (isOpen_stratumCodim_le hch 1).isClosed_compl
  have hcon : Cech.ConicalCharts (EuclideanSpace ℝ (Fin n)) (stratumCodim G n)
      {y : M | stratumCodim G n y ≤ 1}ᶜ 2 := by
    refine conicalCharts_of_forall_isStrataChart hch fun z hz => ?_
    rw [mem_compl_iff, mem_ofPred_eq, not_le] at hz
    refine ⟨hz, fun e F he a ha => ?_⟩
    rw [mem_compl_iff, mem_ofPred_eq, he.stratumCodim_eq_of_mem ha]
    omega
  have hN : {y | ColoursNear (stratumCodim G n) h y ∧ ColoursNear (stratumCodim G n) h' y} ∈ 𝓝 z :=
    (eventually_eventually_nhds.2 hh).and (eventually_eventually_nhds.2 hh')
  obtain ⟨V, hV, hzV, hVN, hVc⟩ := hcon.exists_isConnected hC z hN
  rw [compl_compl] at hVc
  have hloc : ∀ y, ∃ c, y ∈ V ∩ {y : M | stratumCodim G n y ≤ 1} →
      ∀ᶠ x in 𝓝 y, stratumCodim G n x = 0 → h x - h' x = c := by
    intro y
    by_cases hy : y ∈ V ∩ {y : M | stratumCodim G n y ≤ 1}
    swap
    · exact ⟨0, fun h => (hy h).elim⟩
    obtain ⟨h1, h2⟩ := hVN hy.1
    obtain h3 | h3 : stratumCodim G n y = 0 ∨ stratumCodim G n y = 1 := by
      have : stratumCodim G n y ≤ 1 := hy.2
      omega
    · refine ⟨h y - h' y, fun _ => ?_⟩
      filter_upwards [h1.self_of_nhds.1 h3, h2.self_of_nhds.1 h3] with x h4 h5 _
      rw [h4, h5]
    · obtain ⟨e, F, he⟩ := hch y
      obtain ⟨c, hc⟩ := ColoursNear.exists_sub_eq_of_eq_one he h3 h1 h2
      exact ⟨c, fun _ => hc⟩
  choose c hc using hloc
  obtain ⟨y₀, hy₀⟩ := hVc.nonempty
  refine ⟨c y₀, ?_⟩
  filter_upwards [hV.mem_nhds hzV] with x hx hx0
  have hx1 : x ∈ V ∩ {y : M | stratumCodim G n y ≤ 1} := ⟨hx, by simp [hx0]⟩
  rw [(hc x hx1).self_of_nhds hx0]
  refine Cech.eq_of_eventually_eq hVc.isPreconnected (fun y hy => ?_) hy₀ hx1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (eventually_eventually_nhds.2 (hc y hy))] with x hx hx'
  obtain ⟨w, ⟨h1, h2⟩, hw⟩ := exists_stratumCodim_eq_zero hch x (inter_mem hx' (hc x hx))
  rw [← h1 hw, ← h2 hw]

/-- **Double covers from colourings**: if colourings exist near all points of `S`, and `S` has only
trivial double covers, then there is a function that is a colouring at all points of `S`. -/
theorem exists_forall_coloursAt (hch : ∀ z : M, ∃ e F, IsStrataChart G n z e F) {S : Set M}
    (hSo : IsOpen S) (hS : Cech.TrivialDoubleCoversOn S)
    (hloc : ∀ z ∈ S, ∃ h, ColoursNear (stratumCodim G n) h z) :
    ∃ g, ∀ z ∈ S, ColoursAt (stratumCodim G n) g z := by
  have hloc' : ∀ z, ∃ h, z ∈ S → ColoursNear (stratumCodim G n) h z := fun z => by
    by_cases hz : z ∈ S
    · obtain ⟨h, hh⟩ := hloc z hz
      exact ⟨h, fun _ => hh⟩
    · exact ⟨0, fun h => (hz h).elim⟩
  choose h hh using hloc'
  -- the constant by which the colourings at `x` and `y` differ near `y`
  have hcst : ∀ x y, ∃ c, y ∈ S → ColoursNear (stratumCodim G n) (h x) y →
      ∀ᶠ w in 𝓝 y, stratumCodim G n w = 0 → h x w - h y w = c := fun x y => by
    by_cases hy : y ∈ S ∧ ColoursNear (stratumCodim G n) (h x) y
    · obtain ⟨c, hc⟩ := hy.2.exists_sub_eq hch (hh y hy.1)
      exact ⟨c, fun _ _ => hc⟩
    · exact ⟨0, fun h1 h2 => (hy ⟨h1, h2⟩).elim⟩
  choose t ht using hcst
  have hdata : Cech.IsSheetData S t := by
    intro x hx
    filter_upwards [eventually_eventually_nhds.2 (hh x hx), hSo.mem_nhds hx] with y hxy hy
    filter_upwards [eventually_eventually_nhds.2 hxy, eventually_eventually_nhds.2 (hh y hy),
      eventually_eventually_nhds.2 (ht x y hy hxy), hSo.mem_nhds hy] with w hxw hyw hc hw
    obtain ⟨v, ⟨h1, h2, h3⟩, hv⟩ := exists_stratumCodim_eq_zero hch w
      (inter_mem (ht x w hw hxw) (inter_mem (ht y w hw hyw) hc))
    obtain ⟨v', h4, hv'⟩ := exists_stratumCodim_eq_zero hch y (ht y y hy (hh y hy))
    have h5 : t y y = 0 := by rw [← h4 hv', sub_self]
    rw [h5, ← h1 hv, ← h2 hv, ← h3 hv]
    ring
  obtain ⟨m, hm⟩ := hS t hdata
  have htxx : ∀ x ∈ S, t x x = 0 := fun x hx => by
    obtain ⟨v, h4, hv⟩ := exists_stratumCodim_eq_zero hch x (ht x x hx (hh x hx))
    rw [← h4 hv, sub_self]
  refine ⟨fun y => h y y + m y, fun x hx => (hh x hx).self_of_nhds.of_eventually_eq
    (eventually_stratumCodim_eq_zero hch x) (c := m x) ?_⟩
  filter_upwards [eventually_eventually_nhds.2 (hh x hx), hSo.mem_nhds hx, hm x hx]
    with y hxy hy hmy hy0
  have h1 := (ht x y hy hxy).self_of_nhds hy0
  rw [htxx x hx, zero_add] at hmy
  linear_combination hmy - h1 - t x y * CharTwo.two_eq_zero (R := ZMod 2)

end Compare

/-! ### Colourings near points of codimension at most two -/

section Exist

variable {G M : Type*} [Group G] [TopologicalSpace M] [MulAction G M] {n : ℕ} {z : M}
  {e : EuclideanSpace ℝ (Fin n) → M} {F : Submodule ℝ (EuclideanSpace ℝ (Fin n))}

open scoped Classical in
/-- **Colouring by hyperplanes**: if the points of codimension at most one in a chart are off the
hyperplanes of a finite family or on exactly one of them, according to their codimension, then the
number of hyperplanes with `p` on the positive side defines a colouring. -/
theorem coloursNear_of_hyperplanes (h : IsStrataChart G n z e F)
    (𝓗 : Finset (Submodule ℝ (EuclideanSpace ℝ (Fin n))))
    (h𝓗 : ∀ H ∈ 𝓗, finrank ℝ H + 1 = n)
    (h0 : ∀ p, stratumCodim G n (e p) = 0 → ∀ H ∈ 𝓗, p ∉ H)
    (h1 : ∀ p, stratumCodim G n (e p) = 1 → ∃ H ∈ 𝓗, p ∈ H ∧ (∀ H' ∈ 𝓗, p ∈ H' → H' = H) ∧
      ∀ q ∉ H, ∀ᶠ t : ℝ in 𝓝[≠] 0, stratumCodim G n (e (p + t • q)) = 0) :
    ∃ g, ColoursNear (stratumCodim G n) g z := by
  have hl : ∀ H : Submodule ℝ (EuclideanSpace ℝ (Fin n)), ∃ l : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ,
      H ∈ 𝓗 → ∀ p, p ∈ H ↔ l p = 0 := fun H => by
    by_cases hH : H ∈ 𝓗
    · obtain ⟨l, hl⟩ := exists_clm_mem_iff_eq_zero (F := H) (by
        rw [finrank_euclideanSpace_fin]
        exact h𝓗 H hH)
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun h => (hH h).elim⟩
  choose l hl using hl
  let c := h.isOpenEmbedding.toOpenPartialHomeomorph e
  let s : Submodule ℝ (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) → ZMod 2 :=
    fun H p => if 0 < l H p then 1 else 0
  let f : EuclideanSpace ℝ (Fin n) → ZMod 2 := fun p => ∑ H ∈ 𝓗, s H p
  have hs : ∀ H ∈ 𝓗, ∀ p, p ∉ H → ∀ᶠ q in 𝓝 p, s H q = s H p := fun H hH p hp => by
    rw [hl H hH] at hp
    obtain h2 | h2 := lt_or_gt_of_ne hp
    · filter_upwards [(isOpen_lt (l H).continuous continuous_const).mem_nhds h2] with q hq
      have hq' : l H q < 0 := hq
      simp only [s, hq'.not_gt, h2.not_gt]
    · filter_upwards [(isOpen_lt continuous_const (l H).continuous).mem_nhds h2] with q hq
      have hq' : 0 < l H q := hq
      simp only [s, hq', h2]
  have hg : ∀ p, c.symm (e p) = p := fun p => h.isOpenEmbedding.toOpenPartialHomeomorph_left_inv
  refine ⟨fun y => f (c.symm y), ?_⟩
  refine mem_of_superset (h.isOpenEmbedding.isOpen_range.mem_nhds ⟨0, h.apply_zero⟩) ?_
  rintro _ ⟨p, rfl⟩
  have hnhds : 𝓝 (e p) = map e (𝓝 p) := (h.isOpenEmbedding.map_nhds_eq p).symm
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · rw [hnhds, eventually_map]
    filter_upwards [(Finset.eventually_all 𝓗).2 fun H hH => hs H hH p (h0 p hp H hH)] with q hq
    rw [hg, hg]
    exact Finset.sum_congr rfl hq
  · rintro ⟨a, ha⟩
    rw [hnhds, eventually_map] at ha
    obtain ⟨H, hH, hpH, huniq, hgen⟩ := h1 p hp
    have hrest : ∀ᶠ q in 𝓝 p, ∀ H' ∈ 𝓗.erase H, s H' q = s H' p :=
      (Finset.eventually_all _).2 fun H' hH' => hs H' (Finset.mem_of_mem_erase hH') p fun hp' =>
        (Finset.ne_of_mem_erase hH') (huniq H' (Finset.mem_of_mem_erase hH') hp')
    obtain ⟨q, hq⟩ : ∃ q, q ∉ H := by
      by_contra hq
      push Not at hq
      have h2 := h𝓗 H hH
      rw [(Submodule.eq_top_iff'.2 hq), finrank_top, finrank_euclideanSpace_fin] at h2
      omega
    have hlq : l H q ≠ 0 := fun h2 => hq ((hl H hH q).2 h2)
    have hlp : l H p = 0 := (hl H hH p).1 hpH
    have hcont : Tendsto (fun t : ℝ => p + t • q) (𝓝 0) (𝓝 p) := by
      have : Continuous fun t : ℝ => p + t • q := by fun_prop
      simpa using this.tendsto 0
    have hev : ∀ᶠ t : ℝ in 𝓝[≠] 0, s H (p + t • q) = a - ∑ H' ∈ 𝓗.erase H, s H' p := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hcont.eventually ha),
        mem_nhdsWithin_of_mem_nhds (hcont.eventually hrest), hgen q hq] with t h2 h3 h4
      rw [← h2 h4, hg]
      simp only [f]
      rw [← Finset.add_sum_erase _ _ hH, Finset.sum_congr rfl h3, add_sub_cancel_right]
    have hpos : ∀ᶠ t : ℝ in 𝓝[≠] 0, s H (p + (-t) • q) = a - ∑ H' ∈ 𝓗.erase H, s H' p := by
      have : Tendsto (fun t : ℝ => -t) (𝓝[≠] 0) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have := (continuous_neg (G := ℝ)).tendsto 0
          rw [neg_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht using neg_ne_zero.2 ht
      exact this.eventually hev
    obtain ⟨t, h2, h3, ht⟩ := (hev.and (hpos.and self_mem_nhdsWithin)).exists
    have ht0 : t * l H q ≠ 0 := mul_ne_zero ht hlq
    rw [← h3] at h2
    simp only [s, map_add, map_smul, hlp, zero_add, smul_eq_mul, neg_mul, Left.neg_pos_iff] at h2
    obtain h4 | h4 := lt_or_gt_of_ne ht0
    · simp [h4, h4.not_gt] at h2
    · simp [h4, h4.not_gt] at h2

/-- **The hyperplanes of codimension one near a point of codimension two**: the points of
codimension one in a chart at a point of codimension two form a finite union of hyperplanes through
the subspace of codimension two, without this subspace. -/
theorem IsStrataChart.exists_finset_hyperplanes
    (hch : ∀ z : M, ∃ e F, IsStrataChart G n z e F) (h : IsStrataChart G n z e F)
    (h2 : stratumCodim G n z = 2) :
    ∃ 𝓗 : Finset (Submodule ℝ (EuclideanSpace ℝ (Fin n))),
      (∀ H ∈ 𝓗, F ≤ H ∧ finrank ℝ H + 1 = n ∧ ∀ p ∈ H, p ∉ F → stratumCodim G n (e p) = 1) ∧
        ∀ p ∉ F, stratumCodim G n (e p) = 1 → F ⊔ Submodule.span ℝ {p} ∈ 𝓗 := by
  classical
  have hF := h.finrank_add
  rw [h2] at hF
  let H : EuclideanSpace ℝ (Fin n) → Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    fun w => F ⊔ Submodule.span ℝ {w}
  have hHF : ∀ w ∉ F, finrank ℝ (H w) + 1 = n := fun w hw => by
    rw [Submodule.finrank_sup_span_singleton hw]
    omega
  have hH1 : ∀ w ∉ F, stratumCodim G n (e w) = 1 → ∀ p ∈ H w, p ∉ F →
      stratumCodim G n (e p) = 1 := fun w hw hw1 p hp hpF => by
    obtain ⟨a, ha, t, rfl⟩ := mem_sup_span_singleton.1 hp
    have ht : t ≠ 0 := by
      rintro rfl
      exact hpF (by simpa using ha)
    rw [h.stratumCodim_eq _ ht ha, hw1]
  -- hyperplanes of codimension one near a point of the unit sphere
  have hloc : ∀ w ∉ F, ∀ᶠ p in 𝓝 w, p ∉ F ∧ (stratumCodim G n (e p) = 1 →
      stratumCodim G n (e w) = 1 ∧ p ∈ H w) := fun w hw => by
    have hFo : ∀ᶠ p in 𝓝 w, p ∉ F := F.isClosed_of_finiteDimensional.isOpen_compl.mem_nhds hw
    have hlt := h.codim_lt w hw
    obtain h0 | h1 : stratumCodim G n (e w) = 0 ∨ stratumCodim G n (e w) = 1 := by omega
    · filter_upwards [hFo, h.isOpenEmbedding.continuous.continuousAt.eventually
        (eventually_stratumCodim_eq_zero hch (e w))] with p hp hp0
      refine ⟨hp, fun h1 => ?_⟩
      rw [hp0 h0] at h1
      omega
    · have hmem : w ∈ H w := Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)
      have := eventually_mem_of_stratumCodim_eq hch h.isOpenEmbedding (H := H w) (p₀ := w) hmem
        (by rw [h1]; exact hHF w hw)
        (by filter_upwards [hFo] with p hp hpH using (hH1 w hw h1 p hpH hp).trans h1.symm)
      filter_upwards [hFo, this] with p hp hp'
      exact ⟨hp, fun h3 => ⟨h1, hp' (h3.trans h1.symm)⟩⟩
  -- compactness of the unit sphere of the orthogonal complement
  let S : Set (EuclideanSpace ℝ (Fin n)) := Metric.sphere 0 1 ∩ Fᗮ
  have hSc : IsCompact S := (isCompact_sphere _ _).inter_right
    Fᗮ.isClosed_of_finiteDimensional
  have hSF : ∀ w ∈ S, w ∉ F := fun w hw hwF => by
    have h3 : w = 0 := (Submodule.disjoint_def.1 F.isOrtho_orthogonal_right.disjoint) w hwF hw.2
    have h4 := hw.1
    rw [h3, mem_sphere_zero_iff_norm, norm_zero] at h4
    exact zero_ne_one h4
  choose! U hU using fun w (hw : w ∈ S) => eventually_nhds_iff.1 (hloc w (hSF w hw))
  obtain ⟨T, hTS, hT⟩ := hSc.elim_nhds_subcover U fun w hw =>
    (hU w hw).2.1.mem_nhds (hU w hw).2.2
  refine ⟨(T.filter fun w => stratumCodim G n (e w) = 1).image H, ?_, fun p hp hp1 => ?_⟩
  · intro K hK
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hK
    obtain ⟨hwT, hw1⟩ := Finset.mem_filter.1 hw
    exact ⟨le_sup_left, hHF w (hSF w (hTS w hwT)), hH1 w (hSF w (hTS w hwT)) hw1⟩
  · -- normalise the component of `p` in the orthogonal complement
    let a := F.starProjection p
    have ha : a ∈ F := F.starProjection_apply_mem p
    let v := p - a
    have hv : v ∈ Fᗮ := F.sub_starProjection_mem_orthogonal p
    have hv0 : v ≠ 0 := fun h3 => hp (by rw [sub_eq_zero.1 h3]; exact ha)
    have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv0
    let w := ‖v‖⁻¹ • v
    have hwS : w ∈ S := ⟨by simp [w, norm_smul, hn], Fᗮ.smul_mem _ hv⟩
    have hw : w = ‖v‖⁻¹ • p + (-(‖v‖⁻¹)) • a := by
      simp only [w, v, smul_sub, neg_smul, sub_eq_add_neg]
    have hw1 : stratumCodim G n (e w) = 1 := by
      rw [hw, h.stratumCodim_eq _ (inv_ne_zero hn) (F.smul_mem _ ha), hp1]
    obtain ⟨u, huT, hwu⟩ := mem_iUnion₂.1 (hT hwS)
    obtain ⟨-, h3⟩ := (hU u (hTS u huT)).1 w hwu
    obtain ⟨hu1, hwH⟩ := h3 hw1
    refine Finset.mem_image.2 ⟨u, Finset.mem_filter.2 ⟨huT, hu1⟩, ?_⟩
    have hpH : p ∈ H u := by
      have : p = ‖v‖ • w + a := by
        simp only [w, smul_smul, mul_inv_cancel₀ hn, one_smul, v, sub_add_cancel]
      rw [this]
      exact (H u).add_mem ((H u).smul_mem _ hwH) (Submodule.mem_sup_left ha)
    have hle : H p ≤ H u := sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).2 hpH)
    refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
    have h4 := hHF p hp
    have h5 := hHF u (hSF u (hTS u huT))
    omega

/-- **Colourings exist near points of codimension at most two.** -/
theorem exists_coloursNear (hch : ∀ z : M, ∃ e F, IsStrataChart G n z e F) (z : M)
    (hz : stratumCodim G n z ≤ 2) : ∃ g, ColoursNear (stratumCodim G n) g z := by
  classical
  obtain ⟨e, F, h⟩ := hch z
  have hF := h.finrank_add
  -- points off a hyperplane near a point of codimension one
  have hgen0 : ∀ (H : Submodule ℝ (EuclideanSpace ℝ (Fin n))) p, p ∈ H →
      stratumCodim G n (e p) = 1 → finrank ℝ H + 1 = n →
      (∀ᶠ q in 𝓝 p, q ∈ H → stratumCodim G n (e q) = 1) →
      ∀ q ∉ H, ∀ᶠ t : ℝ in 𝓝[≠] 0, stratumCodim G n (e (p + t • q)) = 0 := by
    intro H p hpH hp1 hH hev q hq
    have h3 := eventually_mem_of_stratumCodim_eq hch h.isOpenEmbedding hpH (by rwa [hp1])
      (by simpa only [hp1] using hev)
    obtain ⟨e', F', h'⟩ := hch (e p)
    have h4 := h.isOpenEmbedding.continuous.continuousAt.eventually h'.eventually_le
    have hcont : Tendsto (fun t : ℝ => p + t • q) (𝓝 0) (𝓝 p) := by
      have : Continuous fun t : ℝ => p + t • q := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hcont.eventually h3),
      mem_nhdsWithin_of_mem_nhds (hcont.eventually h4), self_mem_nhdsWithin] with t h5 h6 ht
    by_contra h7
    have h8 : p + t • q ∈ H := h5 (by omega)
    exact hq ((H.smul_mem_iff ht).1 ((H.add_mem_iff_right hpH).1 h8))
  obtain h0 | h1 | h2 : stratumCodim G n z = 0 ∨ stratumCodim G n z = 1 ∨
    stratumCodim G n z = 2 := by omega
  · refine coloursNear_of_hyperplanes h ∅ (by simp) (by simp) fun p hp => ?_
    have hpF : p ∈ F := by
      have : F = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [finrank_euclideanSpace_fin]; omega)
      rw [this]
      trivial
    rw [h.stratumCodim_eq_of_mem hpF] at hp
    omega
  · have hF1 : ∀ p, stratumCodim G n (e p) = 1 → p ∈ F := fun p hp =>
      (h.mem_iff p).2 (by rw [hp, h1])
    refine coloursNear_of_hyperplanes h {F} (by simp; omega) (fun p hp H hH hpH => ?_)
      fun p hp => ⟨F, by simp, hF1 p hp, by simp, hgen0 F p (hF1 p hp) hp (by omega)
        (Eventually.of_forall fun q hq => by rw [h.stratumCodim_eq_of_mem hq, h1])⟩
    rw [Finset.mem_singleton.1 hH] at hpH
    rw [h.stratumCodim_eq_of_mem hpH] at hp
    omega
  · obtain ⟨𝓗, h𝓗, hmem⟩ := h.exists_finset_hyperplanes hch h2
    have hnF : ∀ p, stratumCodim G n (e p) ≤ 1 → p ∉ F := fun p hp hpF => by
      rw [h.stratumCodim_eq_of_mem hpF] at hp
      omega
    refine coloursNear_of_hyperplanes h 𝓗 (fun H hH => (h𝓗 H hH).2.1) (fun p hp H hH hpH => ?_)
      fun p hp => ?_
    · have := (h𝓗 H hH).2.2 p hpH (hnF p (by omega))
      omega
    · have hpF := hnF p hp.le
      have hpH : p ∈ F ⊔ Submodule.span ℝ {p} :=
        Submodule.mem_sup_right (Submodule.mem_span_singleton_self p)
      have hH := hmem p hpF hp
      refine ⟨_, hH, hpH, fun H' hH' hp' => ?_, hgen0 _ p hpH hp (h𝓗 _ hH).2.1 ?_⟩
      · refine (Submodule.eq_of_le_of_finrank_eq (sup_le (h𝓗 H' hH').1
          ((Submodule.span_singleton_le_iff_mem _ _).2 hp')) ?_).symm
        have h4 := (h𝓗 H' hH').2.1
        have h5 := (h𝓗 _ hH).2.1
        omega
      · filter_upwards [F.isClosed_of_finiteDimensional.isOpen_compl.mem_nhds hpF] with q hq hqH
        exact (h𝓗 _ hH).2.2 q hqH hq

/-- **No strata of codimension one**: if `M` has charts adapted to the strata and only trivial
double covers, and if `{κ = 0}` is connected, then there are no points of codimension one. -/
theorem stratumCodim_ne_one (hch : ∀ z : M, ∃ e F, IsStrataChart G n z e F)
    (hT : Cech.TrivialDoubleCoversOn (univ : Set M))
    (hconn : IsPreconnected {y : M | stratumCodim G n y = 0}) (z : M) :
    stratumCodim G n z ≠ 1 := by
  have hC : IsClosed {y : M | stratumCodim G n y ≤ 2}ᶜ :=
    (isOpen_stratumCodim_le hch 2).isClosed_compl
  have hcon : Cech.ConicalCharts (EuclideanSpace ℝ (Fin n)) (stratumCodim G n)
      {y : M | stratumCodim G n y ≤ 2}ᶜ 3 := by
    refine conicalCharts_of_forall_isStrataChart hch fun z hz => ?_
    rw [mem_compl_iff, mem_ofPred_eq, not_le] at hz
    refine ⟨hz, fun e F he a ha => ?_⟩
    rw [mem_compl_iff, mem_ofPred_eq, he.stratumCodim_eq_of_mem ha]
    omega
  have hT2 := hcon.trivialDoubleCoversOn_diff hC isOpen_univ hT
  rw [univ_inter, compl_compl] at hT2
  obtain ⟨g, hg⟩ := exists_forall_coloursAt hch (isOpen_stratumCodim_le hch 2) hT2
    fun z hz => exists_coloursNear hch z hz
  intro h1
  obtain ⟨y₀, -, hy₀⟩ := exists_stratumCodim_eq_zero hch z univ_mem
  refine (hg z (by rw [mem_ofPred_eq]; omega)).2 h1 ⟨g y₀, Eventually.of_forall fun y hy => ?_⟩
  refine Cech.eq_of_eventually_eq hconn (fun x hx => mem_nhdsWithin_of_mem_nhds ?_) hy₀ hy
  have hx0 : stratumCodim G n x = 0 := hx
  exact (hg x (by rw [mem_ofPred_eq]; omega)).1 hx0

end Exist

end TopComb
