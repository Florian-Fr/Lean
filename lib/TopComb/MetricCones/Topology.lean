module

public import TopComb.MetricCones.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.MetricSpace.Sequences

/-!
# The topology of metric cones

* `KCone.continuous_mk`: the point with polar coordinates `(r, x)` depends continuously on `(r, x)`.
* `KCone.tendsto_angDist_of_tendsto`, `KCone.continuousOn_base`: outside the poles the point of the
  base depends continuously on the point of the cone. So the part of the cone outside the poles has
  the topology of the product (`KCone.isInducing_mk`, `KCone.isOpenEmbedding_mk`).
* `KCone.completeSpace_iff`: **the cone is complete if and only if the base is complete**.
* `KCone.properSpace_iff`: closed balls of the cone are compact if and only if the base is compact.
* `KCone.isQuotientMap_mk`: for a compact base the cone has the quotient topology of the product of
  the interval of radii and the base. For other spaces this is in general not true.
-/

@[expose] public section

open Real Set Filter Metric TauCeti TopComb.LengthSpaces
open scoped ENNReal NNReal Topology Uniformity

noncomputable section

namespace TopComb.MetricCones

/-- The truncated distance defines the uniform structure of the space. -/
theorem uniformity_eq_comap_angDist (X : Type*) [PseudoEMetricSpace X] :
    𝓤 X = comap (fun p : X × X => angDist p.1 p.2) (𝓝 0) := by
  refine le_antisymm (tendsto_iff_comap.1 (tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩))
    (uniformity_basis_edist.ge_iff.2 fun ε hε => ?_)
  · exact .of_forall fun p => ha.trans_le (angDist_nonneg _ _)
  · filter_upwards [edist_mem_uniformity (ENNReal.ofReal_pos.2 (lt_min ha pi_pos))] with p hp
    exact ((angDist_lt_iff (min_le_right _ _)).2 hp).trans_le (min_le_left _ _)
  · obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 < c ∧ ENNReal.ofReal c ≤ ε := by
      obtain ⟨c, -, h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
      exact ⟨c, ENNReal.ofReal_pos.1 h1, h2.le⟩
    refine ⟨Iio (min c π), Iio_mem_nhds (lt_min hc0 pi_pos), fun p hp => ?_⟩
    exact ((angDist_lt_iff (min_le_right _ _)).1 hp).trans_le
      ((ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans hc)

/-- If two sides of a triangle tend to the same length, not `0` or `π / √κ`, and the third side
tends to `0`, then the angle opposite the third side tends to `0`. -/
theorem tendsto_compAngle_zero {ι : Type*} {l : Filter ι} {κ ρ : ℝ} {a b c : ι → ℝ} (hρ : 0 < ρ)
    (hρ' : √κ * ρ < π) (ha : Tendsto a l (𝓝 ρ)) (hb : Tendsto b l (𝓝 ρ)) (hc : Tendsto c l (𝓝 0)) :
    Tendsto (fun i => compAngle κ (a i) (b i) (c i)) l (𝓝 0) := by
  have hs := (contDiff_curvatureSine κ).continuous
  have h1 : Tendsto (fun i => compHav κ (a i) (b i) (c i)) l (𝓝 0) := by
    have := (((hs.tendsto _).comp (((hc.add ha).sub hb).div_const 2)).mul
      ((hs.tendsto _).comp (((hc.sub ha).add hb).div_const 2))).div
      (((hs.tendsto _).comp ha).mul ((hs.tendsto _).comp hb))
      (mul_ne_zero (sn_pos hρ hρ').ne' (sn_pos hρ hρ').ne')
    rw [zero_add, sub_self, zero_div, curvatureSine_zero_right, zero_mul, zero_div] at this
    exact this
  have := (continuous_arccos.tendsto _).comp ((h1.const_mul 2).const_sub 1)
  rw [mul_zero, sub_zero, arccos_one] at this
  exact this

/-- There is a radius between those of the poles, at most half of the distance of the poles. -/
theorem exists_radius (κ : ℝ) : ∃ ρ : ℝ, 0 < ρ ∧ √κ * ρ ≤ π / 2 := by
  rcases (sqrt_nonneg κ).eq_or_lt with h | h
  · exact ⟨1, one_pos, by rw [← h, zero_mul]; positivity⟩
  · exact ⟨π / 2 / √κ, by positivity, by rw [mul_div_cancel₀ _ h.ne']⟩

namespace KCone

variable {κ : ℝ} {X : Type*} [PseudoEMetricSpace X] {ρ : ℝ}

/-- The point with polar coordinates `(r, x)` depends continuously on `r` and `x`. -/
theorem continuous_mk : Continuous fun p : ℝ × X => mk κ p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun p₀ => tendsto_iff_dist_tendsto_zero.2 ?_
  have h : Continuous fun p : ℝ × X => dist (mk κ p.1 p.2) (mk κ p₀.1 p₀.2) := by
    simp only [dist_mk_mk']
    have h1 : Continuous fun p : ℝ × X => angDist p.2 p₀.2 :=
      continuous_angDist.comp (continuous_snd.prodMk continuous_const)
    have h2 : Continuous fun p : ℝ × X => clampRadius κ p.1 :=
      (continuous_clampRadius κ).comp continuous_fst
    exact h2.sideDist continuous_const h1 κ
  simpa using h.tendsto p₀

variable {ι : Type*} {l : Filter ι}

/-- Outside the poles the angle of two points tends to zero with their distance. -/
theorem tendsto_angDist_of_tendsto {r s : ι → ℝ} {x y : ι → X} (hρ : 0 < ρ) (hρ' : √κ * ρ < π)
    (hr : Tendsto r l (𝓝 ρ)) (hs : Tendsto s l (𝓝 ρ))
    (h : Tendsto (fun i => dist (mk κ (r i) (x i)) (mk κ (s i) (y i))) l (𝓝 0)) :
    Tendsto (fun i => angDist (x i) (y i)) l (𝓝 0) := by
  have hc : Continuous fun t : ℝ => √κ * t := continuous_const.mul continuous_id
  refine (tendsto_compAngle_zero hρ hρ' hr hs h).congr' ?_
  filter_upwards [hr.eventually_const_lt hρ, hs.eventually_const_lt hρ,
    ((hc.tendsto ρ).comp hr).eventually_lt_const hρ',
    ((hc.tendsto ρ).comp hs).eventually_lt_const hρ'] with i h1 h2 h3 h4
  exact compAngle_mk_mk h1 h3 h2 h4 _ _

/-- Outside the poles the point of the base depends continuously on the point of the cone. -/
theorem tendsto_base {r : ι → ℝ} {x : ι → X} {x₀ : X} (hρ : 0 < ρ) (hρ' : √κ * ρ < π)
    (hr : Tendsto r l (𝓝 ρ)) (h : Tendsto (fun i => mk κ (r i) (x i)) l (𝓝 (mk κ ρ x₀))) :
    Tendsto x l (𝓝 x₀) := by
  have h1 := tendsto_angDist_of_tendsto hρ hρ' hr tendsto_const_nhds
    (tendsto_iff_dist_tendsto_zero.1 h)
  rw [nhds_eq_comap_uniformity', uniformity_eq_comap_angDist, comap_comap, tendsto_comap_iff]
  exact h1

/-- A continuous curve in the cone outside the poles has a continuous projection to the base. -/
theorem continuousOn_base {T : Type*} [TopologicalSpace T] {s : Set T} {r : T → ℝ} {x : T → X}
    (hr : ∀ t ∈ s, 0 < r t ∧ √κ * r t < π) (h : ContinuousOn (fun t => mk κ (r t) (x t)) s) :
    ContinuousOn x s := fun t ht => by
  refine tendsto_base (hr t ht).1 (hr t ht).2 ?_ (h t ht)
  have h1 : ContinuousWithinAt (fun t => radius (mk κ (r t) (x t))) s t :=
    continuous_radius.continuousAt.comp_continuousWithinAt (h t ht)
  rw [ContinuousWithinAt, radius_mk (hr t ht).1.le (hr t ht).2.le] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact radius_mk (hr u hu).1.le (hr u hu).2.le _

/-- The part of the cone outside the poles has the topology of the product of the interval of radii
and the base. -/
theorem isInducing_mk :
    Topology.IsInducing fun p : {r : ℝ // 0 < r ∧ √κ * r < π} × X => mk κ p.1 p.2 := by
  refine Topology.isInducing_iff_nhds.2 fun p => le_antisymm ?_ ?_
  · exact tendsto_iff_comap.1 ((continuous_mk.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).tendsto p)
  · obtain ⟨⟨r, hr⟩, x⟩ := p
    have h : Tendsto (fun p : {r : ℝ // 0 < r ∧ √κ * r < π} × X => mk κ p.1 p.2)
        (comap (fun p : {r : ℝ // 0 < r ∧ √κ * r < π} × X => mk κ p.1 p.2) (𝓝 (mk κ r x)))
        (𝓝 (mk κ r x)) := tendsto_comap
    have h1 : Tendsto (fun p : {r : ℝ // 0 < r ∧ √κ * r < π} × X => (p.1 : ℝ))
        (comap (fun p : {r : ℝ // 0 < r ∧ √κ * r < π} × X => mk κ p.1 p.2) (𝓝 (mk κ r x)))
        (𝓝 r) := by
      have := (continuous_radius.tendsto _).comp h
      rw [radius_mk hr.1.le hr.2.le] at this
      exact this.congr fun p => radius_mk p.1.2.1.le p.1.2.2.le _
    rw [nhds_prod_eq]
    exact (tendsto_subtype_rng.2 h1).prodMk (tendsto_base hr.1 hr.2 h1 h)

/-- If different points of the base have positive distance, then the product of the interval of
radii and the base is embedded as the complement of the poles. -/
theorem isOpenEmbedding_mk {X : Type*} [EMetricSpace X] :
    Topology.IsOpenEmbedding fun p : {r : ℝ // 0 < r ∧ √κ * r < π} × X => mk κ p.1 p.2 := by
  refine ⟨⟨isInducing_mk, fun p q h => ?_⟩, ?_⟩
  · obtain ⟨h1, h2⟩ := (mk_eq_mk_iff p.1.2.1.le p.1.2.2.le q.1.2.1.le q.1.2.2.le).1 h
    refine Prod.ext (Subtype.ext h1) ?_
    rcases h2 with h2 | h2 | h2
    exacts [absurd h2 p.1.2.1.ne', absurd h2 p.1.2.2.ne, edist_eq_zero.1 h2]
  · have : (range fun p : {r : ℝ // 0 < r ∧ √κ * r < π} × X => mk κ p.1 p.2) =
        {p | 0 < radius p ∧ √κ * radius p < π} := by
      ext p
      constructor
      · rintro ⟨q, rfl⟩
        simpa only [mem_ofPred_eq, radius_mk q.1.2.1.le q.1.2.2.le] using q.1.2
      · rintro ⟨h1, h2⟩
        rcases p.eq_apex_or_eq_coapex_or_exists with rfl | rfl | ⟨r, x, hr, hr', rfl⟩
        · simp at h1
        · rw [radius_coapex] at h1 h2
          have : √κ ≠ 0 := by rintro h; simp [h] at h1
          rw [mul_div_cancel₀ _ this] at h2
          exact absurd h2 (lt_irrefl _)
        · exact ⟨⟨⟨r, hr, hr'⟩, x⟩, rfl⟩
    rw [this]
    exact (isOpen_lt continuous_const continuous_radius).inter
      (isOpen_lt (continuous_const.mul continuous_radius) continuous_const)

/-- The points of the cone with a fixed radius, not `0` or `π / √κ`, form a copy of the base with
the same uniform structure. -/
theorem isUniformInducing_mk (hρ : 0 < ρ) (hρ' : √κ * ρ < π) :
    IsUniformInducing (mk κ ρ : X → KCone κ X) := by
  rw [_root_.isUniformInducing_iff, Metric.uniformity_eq_comap_nhds_zero,
    uniformity_eq_comap_angDist,
    comap_comap]
  refine le_antisymm (tendsto_iff_comap.1 ?_) (tendsto_iff_comap.1 ?_)
  · exact tendsto_angDist_of_tendsto (x := Prod.fst) (y := Prod.snd) hρ hρ' tendsto_const_nhds
      tendsto_const_nhds tendsto_comap
  · have h1 : Tendsto (fun θ => sideDist κ ρ ρ θ) (𝓝 0) (𝓝 0) := by
      have := ((continuous_const (y := ρ)).sideDist (continuous_const (y := ρ)) continuous_id
        κ).tendsto 0
      simpa [sideDist_of_mul_eq_zero hρ.le hρ'.le hρ.le hρ'.le] using this
    refine (h1.comp tendsto_comap).congr fun p => ?_
    exact (dist_mk_mk hρ.le hρ'.le hρ.le hρ'.le _ _).symm

private theorem range_mk (hρ : 0 < ρ) (hρ' : √κ * ρ < π) :
    range (mk κ ρ : X → KCone κ X) = {p | radius p = ρ} := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    exact radius_mk hρ.le hρ'.le x
  · rintro h
    rcases p.eq_apex_or_eq_coapex_or_exists with rfl | rfl | ⟨r, x, hr, hr', rfl⟩
    · exact absurd (radius_apex.symm.trans h) hρ.ne
    · rw [mem_ofPred_eq, radius_coapex] at h
      have : √κ ≠ 0 := by rintro h'; simp [h', hρ.ne] at h
      rw [← h, mul_div_cancel₀ _ this] at hρ'
      exact absurd hρ' (lt_irrefl _)
    · rw [mem_ofPred_eq, radius_mk hr.le hr'.le] at h
      exact ⟨x, by rw [h]⟩

private theorem isClosed_range_mk (hρ : 0 < ρ) (hρ' : √κ * ρ < π) :
    IsClosed (range (mk κ ρ : X → KCone κ X)) := by
  rw [range_mk hρ hρ']
  exact isClosed_eq continuous_radius continuous_const

/-! ### Completeness -/

/-- The cone over a complete space is complete. -/
instance [CompleteSpace X] : CompleteSpace (KCone κ X) := by
  refine Metric.complete_of_cauchySeq_tendsto fun p hp => ?_
  -- the radii converge
  have hr : CauchySeq fun n => radius (p n) := by
    refine cauchySeq_iff_tendsto_dist_atTop_0.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => ?_) (cauchySeq_iff_tendsto_dist_atTop_0.1 hp))
    exact abs_radius_sub_le _ _
  obtain ⟨ρ, hρ⟩ := cauchySeq_tendsto_of_complete hr
  have h0 : 0 ≤ ρ := ge_of_tendsto' hρ fun n => radius_nonneg _
  have h1 : √κ * ρ ≤ π := le_of_tendsto' (hρ.const_mul _) fun n => sqrt_mul_radius_le _
  rcases h0.eq_or_lt with rfl | h0
  · exact ⟨apex, tendsto_iff_dist_tendsto_zero.2 (by simpa using hρ)⟩
  rcases h1.eq_or_lt with h1 | h1
  · refine ⟨coapex, tendsto_iff_dist_tendsto_zero.2 ?_⟩
    simp only [dist_comm _ (coapex : KCone κ X), dist_coapex_left, ← eq_pi_div_sqrt h1]
    simpa using (hρ.const_sub ρ).abs
  -- the points of the base form a Cauchy sequence
  have hev : ∀ᶠ n in atTop, ∃ x : X, p n = mk κ (radius (p n)) x := by
    filter_upwards [hρ.eventually_const_lt h0, (hρ.const_mul √κ).eventually_lt_const h1]
      with n h2 h3
    have : p n ∈ range (mk κ (radius (p n))) := by rw [range_mk h2 h3]; rfl
    obtain ⟨x, hx⟩ := this
    exact ⟨x, hx.symm⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have : Nonempty X := ⟨(hN N le_rfl).choose⟩
  choose! x hx using hN
  have hx' : ∀ᶠ n in atTop, p n = mk κ (radius (p n)) (x n) := eventually_atTop.2 ⟨N, hx⟩
  have hxc : CauchySeq x := by
    rw [cauchySeq_iff_tendsto, uniformity_eq_comap_angDist, tendsto_comap_iff]
    refine tendsto_angDist_of_tendsto (r := fun m : ℕ × ℕ => radius (p m.1))
      (s := fun m : ℕ × ℕ => radius (p m.2)) h0 h1 ?_ ?_ ?_
    · rw [← prod_atTop_atTop_eq]; exact hρ.comp tendsto_fst
    · rw [← prod_atTop_atTop_eq]; exact hρ.comp tendsto_snd
    refine (cauchySeq_iff_tendsto_dist_atTop_0.1 hp).congr' ?_
    rw [← prod_atTop_atTop_eq]
    filter_upwards [hx'.prod_mk hx'] with m hm
    exact congrArg₂ dist hm.1 hm.2
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hxc
  refine ⟨mk κ ρ z, ?_⟩
  refine ((continuous_mk (κ := κ)).tendsto (ρ, z) |>.comp (hρ.prodMk_nhds hz)).congr' ?_
  filter_upwards [hx'] with n hn
  exact hn.symm

/-- **The cone is complete if and only if the base is complete.** -/
theorem completeSpace_iff : CompleteSpace (KCone κ X) ↔ CompleteSpace X := by
  refine ⟨fun h => ?_, fun h => inferInstance⟩
  obtain ⟨ρ, hρ, hρ'⟩ := exists_radius κ
  have hρ'' : √κ * ρ < π := by linarith [pi_pos]
  exact (completeSpace_iff_isComplete_range (isUniformInducing_mk hρ hρ'')).2
    (isClosed_range_mk hρ hρ'').isComplete

/-! ### Compactness -/

/-- Closed balls in the cone over a compact space are compact. -/
instance [CompactSpace X] : ProperSpace (KCone κ X) := by
  have key (R : ℝ) : IsCompact (closedBall (apex : KCone κ X) R) := by
    refine ((((isCompact_Icc (a := (0 : ℝ)) (b := R)).prod isCompact_univ).image
      (continuous_mk (κ := κ) (X := X))).union (toFinite {apex, coapex}).isCompact)
      |>.of_isClosed_subset isClosed_closedBall fun p hp => ?_
    rcases p.eq_apex_or_eq_coapex_or_exists with rfl | rfl | ⟨r, x, hr, hr', rfl⟩
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
    · rw [mem_closedBall, dist_apex_right, radius_mk hr.le hr'.le] at hp
      exact .inl ⟨(r, x), ⟨⟨hr.le, hp⟩, mem_univ x⟩, rfl⟩
  refine ⟨fun p R => (key (R + dist p apex)).of_isClosed_subset isClosed_closedBall ?_⟩
  exact closedBall_subset_closedBall' le_rfl

/-- **Closed balls in the cone are compact if and only if the base is compact.** -/
theorem properSpace_iff : ProperSpace (KCone κ X) ↔ CompactSpace X := by
  refine ⟨fun h => ?_, fun h => inferInstance⟩
  obtain ⟨ρ, hρ, hρ'⟩ := exists_radius κ
  have hρ'' : √κ * ρ < π := by linarith [pi_pos]
  rw [← isCompact_univ_iff, (isUniformInducing_mk hρ hρ'').isInducing.isCompact_iff, image_univ]
  refine (isCompact_closedBall (apex : KCone κ X) ρ).of_isClosed_subset
    (isClosed_range_mk hρ hρ'') ?_
  rintro _ ⟨x, rfl⟩
  rw [mem_closedBall, dist_apex_right, radius_mk hρ.le hρ''.le]

/-- For `0 < κ` the cone over a compact space is compact. -/
theorem compactSpace_of_pos (hκ : 0 < κ) [CompactSpace X] : CompactSpace (KCone κ X) := by
  refine ⟨(isCompact_closedBall (apex : KCone κ X) (π / √κ)).of_isClosed_subset isClosed_univ
    fun p _ => ?_⟩
  rw [mem_closedBall, dist_apex_right, ← sqrt_mul_le_iff hκ]
  exact sqrt_mul_radius_le p

/-- For a compact base the map from the product of the interval of radii and the base to the cone is
proper. -/
theorem isProperMap_mk [CompactSpace X] :
    IsProperMap fun p : {r : ℝ // 0 ≤ r ∧ √κ * r ≤ π} × X => mk κ p.1 p.2 := by
  refine isProperMap_iff_isCompact_preimage.2 ⟨continuous_mk.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd), fun K hK => ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall apex
  have hI : IsCompact {r : {r : ℝ // 0 ≤ r ∧ √κ * r ≤ π} | (r : ℝ) ≤ R} := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    have : ((↑) '' {r : {r : ℝ // 0 ≤ r ∧ √κ * r ≤ π} | (r : ℝ) ≤ R} : Set ℝ) =
        Icc 0 R ∩ {r | √κ * r ≤ π} := by
      ext r; constructor
      · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r.2.1, hr⟩, r.2.2⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨r, h1, h3⟩, h2, rfl⟩
    rw [this]
    exact isCompact_Icc.inter_right (isClosed_le (by fun_prop) continuous_const)
  refine (hI.prod isCompact_univ).of_isClosed_subset (hK.isClosed.preimage (continuous_mk.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))) fun p hp => ?_
  have := hR hp
  rw [mem_closedBall, dist_apex_right, radius_mk p.1.2.1 p.1.2.2] at this
  exact ⟨this, mem_univ _⟩

/-- **The topology of the cone over a compact space** is the quotient topology of the product of the
interval of radii and the base. -/
theorem isQuotientMap_mk [CompactSpace X] [Nonempty X] : Topology.IsQuotientMap
    fun p : {r : ℝ // 0 ≤ r ∧ √κ * r ≤ π} × X => mk κ p.1 p.2 := by
  refine isProperMap_mk.isClosedMap.isQuotientMap isProperMap_mk.continuous fun p => ?_
  obtain ⟨x, hx⟩ := p.exists_eq_mk
  exact ⟨(⟨radius p, radius_nonneg p, sqrt_mul_radius_le p⟩, x), hx.symm⟩

end KCone

end TopComb.MetricCones
