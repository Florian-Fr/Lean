module

public import TopComb.TransformationGroups.CodimensionOne
public import TopComb.Dimension.SpernerInvariance
public import TopComb.MetricCones.Topology

/-!
# Cones that are surfaces with boundary

Let `L` be a metric space and `KCone 0 L` its Euclidean cone. If `L` is compact, the cone is
homeomorphic to the topological open cone. Hence the cone over a circle is homeomorphic to the
plane, and the cone over an arc to the half-plane, with the apex on the boundary.

Conversely let a ball about the apex of the cone over `L` be homeomorphic to an open subset of a
surface with boundary. Then

* `preconnectedSpace_of_isOpenEmbedding_ball`: `L` is connected, since a point does not separate
  small discs and half-discs;
* `image_Ioo_mem_nhds_of_isOpenEmbedding_ball`: every arc in `L` is a neighbourhood of its interior
  points, by invariance of domain.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 4.2.3.
-/

@[expose] public section

open Real Set Filter Topology TopComb.MetricCones
open scoped NNReal ENNReal

namespace TopComb.CurvatureOfGluings

/-! ### Homeomorphisms -/

section Homeomorphisms

variable {B : Type*} [EMetricSpace B] [CompactSpace B] [Nonempty B]

/-- The Euclidean cone over a compact space is homeomorphic to the topological open cone. -/
theorem exists_openCone_homeomorph : ∃ Φ : OpenCone B ≃ₜ KCone 0 B,
    ∀ (b : B) (s : ℝ≥0), Φ (OpenCone.mk b s) = KCone.mk 0 s b := by
  have h0 (s : ℝ) : √(0 : ℝ) * s ≤ π := by simp [pi_pos.le]
  let F : OpenCone B → KCone 0 B := OpenCone.lift (fun b s => KCone.mk 0 s b) fun b b' => by
    simp only [NNReal.coe_zero, KCone.mk_zero]
  have hF (b : B) (s : ℝ≥0) : F (OpenCone.mk b s) = KCone.mk 0 s b := rfl
  have hc : Continuous F := OpenCone.continuous_lift _
    (KCone.continuous_mk.comp ((NNReal.continuous_coe.comp continuous_snd).prodMk continuous_fst))
  have hr (x : OpenCone B) : KCone.radius (F x) = OpenCone.radius x := by
    obtain ⟨b, s, rfl⟩ := OpenCone.exists_eq_mk x
    rw [hF, KCone.radius_mk s.coe_nonneg (h0 _), OpenCone.radius_mk]
  have hb : Function.Bijective F := by
    constructor
    · intro x y hxy
      have h1 := hr x
      rw [hxy, hr y] at h1
      obtain ⟨b, s, rfl⟩ := OpenCone.exists_eq_mk x
      obtain ⟨b', s', rfl⟩ := OpenCone.exists_eq_mk y
      rw [hF, hF, KCone.mk_eq_mk_iff s.coe_nonneg (h0 _) s'.coe_nonneg (h0 _)] at hxy
      obtain ⟨h2, h3 | h3 | h3⟩ := hxy
      · have h4 : s = 0 := NNReal.coe_eq_zero.1 h3
        have h5 : s' = 0 := NNReal.coe_eq_zero.1 (h2 ▸ h3)
        exact OpenCone.mk_eq_mk.2 (.inr ⟨h4, h5⟩)
      · simp [pi_pos.ne] at h3
      · exact OpenCone.mk_eq_mk.2 (.inl ⟨edist_eq_zero.1 h3, NNReal.coe_injective h2⟩)
    · intro p
      obtain ⟨b, hb⟩ := KCone.exists_eq_mk p
      exact ⟨OpenCone.mk b ⟨KCone.radius p, KCone.radius_nonneg p⟩, hb.symm⟩
  exact ⟨(OpenCone.isHomeomorph_of_radius hc hb KCone.continuous_radius hr).homeomorph, hF⟩

end Homeomorphisms

/-! ### Invariance of domain -/

/-- **Invariance of domain for manifolds with boundary**: the image of an open subset of `E` under
a continuous injective map into a manifold with boundary of the same dimension is a neighbourhood of
each of its points. -/
theorem image_mem_nhds_of_injOn {M E : Type*} [TopologicalSpace M] {k : ℕ}
    (hM : IsManifoldWithBoundaryOfDim M k) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = k + 1) {U : Set E} (hU : IsOpen U)
    {F : E → M} (hF : ContinuousOn F U) (hinj : InjOn F U) {u : E} (hu : u ∈ U) :
    F '' U ∈ 𝓝 (F u) := by
  obtain ⟨c, hc⟩ := isManifoldWithBoundaryOfDim_iff_forall_exists_chart.1 hM (F u)
  have hU' : IsOpen (U ∩ F ⁻¹' c.source) := hF.isOpen_inter_preimage hU c.open_source
  have hcF : ContinuousOn (fun v => (c (F v)).1) (U ∩ F ⁻¹' c.source) :=
    continuous_subtype_val.comp_continuousOn
      (c.continuousOn.comp (hF.mono inter_subset_left) fun v hv => hv.2)
  have hci : InjOn (fun v => (c (F v)).1) (U ∩ F ⁻¹' c.source) := fun v hv w hw h =>
    hinj hv.1 hw.1 (c.injOn hv.2 hw.2 (Subtype.ext h))
  have h1 := SpernerInvariance.isOpen_image (F := EuclideanSpace ℝ (Fin (k + 1)))
    (by rw [hE, finrank_euclideanSpace_fin]) hU' hcF hci
  have h2 : (fun y => (c y).1) ⁻¹' ((fun v => (c (F v)).1) '' (U ∩ F ⁻¹' c.source)) ∈ 𝓝 (F u) :=
    (continuous_subtype_val.continuousAt.comp (c.continuousAt hc)).preimage_mem_nhds
      (h1.mem_nhds ⟨u, ⟨hu, hc⟩, rfl⟩)
  filter_upwards [h2, c.open_source.mem_nhds hc] with y ⟨v, hv, hvy⟩ hy
  exact ⟨v, hv.1, c.injOn hv.2 hy (Subtype.ext hvy)⟩

/-! ### Punctured neighbourhoods -/

/-- A convex set that is not contained in a line through its point `z` is not separated by `z`. -/
theorem _root_.Convex.isPreconnected_sdiff_singleton {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {S : Set E}
    (hS : Convex ℝ S) {z : E} (h : ∀ w : E, ∃ c ∈ S, ∀ s : ℝ, c - z ≠ s • w) :
    IsPreconnected (S \ {z}) := by
  refine isPreconnected_of_forall_pair fun a ha b hb => ?_
  -- a segment that contains `z` lies on a line through `z`
  have key {a c : E} (ha : a ∈ S \ {z}) (hc : ∀ s : ℝ, c - z ≠ s • (a - z)) :
      z ∉ segment ℝ a c := by
    rintro ⟨s, t, hs, ht, hst, h1⟩
    rcases eq_or_ne t 0 with rfl | ht0
    · rw [add_zero] at hst
      rw [hst, one_smul, zero_smul, add_zero] at h1
      exact ha.2 h1
    · refine hc (-(t⁻¹ * s)) ?_
      have h2 : t • (c - z) = -(s • (a - z)) := by
        have h3 : t • c = z - s • a := by rw [← h1]; abel
        rw [smul_sub, smul_sub, h3]
        have h4 : z = s • z + t • z := by rw [← add_smul, hst, one_smul]
        nth_rewrite 1 [h4]
        abel
      rw [← inv_smul_smul₀ ht0 (c - z), h2, smul_neg, smul_smul, neg_smul]
  by_cases hz : z ∈ segment ℝ a b
  · obtain ⟨c, hcS, hc⟩ := h (a - z)
    have hcb : ∀ s : ℝ, c - z ≠ s • (b - z) := by
      intro s hs
      obtain ⟨p, q, hp, hq, hpq, h1⟩ := hz
      have hq0 : q ≠ 0 := by
        rintro rfl
        rw [add_zero] at hpq
        rw [hpq, one_smul, zero_smul, add_zero] at h1
        exact ha.2 h1
      have h2 : q • (b - z) = -(p • (a - z)) := by
        have h3 : q • b = z - p • a := by rw [← h1]; abel
        rw [smul_sub, smul_sub, h3]
        have h4 : z = p • z + q • z := by rw [← add_smul, hpq, one_smul]
        nth_rewrite 1 [h4]
        abel
      refine hc (-(s * (q⁻¹ * p))) ?_
      rw [hs, ← inv_smul_smul₀ hq0 (b - z), h2, smul_neg, smul_neg, smul_smul, smul_smul, neg_smul,
        mul_assoc]
    refine ⟨segment ℝ a c ∪ segment ℝ b c, ?_, .inl (left_mem_segment ℝ a c),
      .inr (left_mem_segment ℝ b c), ?_⟩
    · rintro y (hy | hy)
      · exact ⟨hS.segment_subset ha.1 hcS hy, fun h => key ha hc (h ▸ hy)⟩
      · exact ⟨hS.segment_subset hb.1 hcS hy, fun h => key hb hcb (h ▸ hy)⟩
    · exact (convex_segment a c).isPreconnected.union c (right_mem_segment ℝ a c)
        (right_mem_segment ℝ b c) (convex_segment b c).isPreconnected
  · exact ⟨segment ℝ a b, fun y hy => ⟨hS.segment_subset ha.1 hb.1 hy, fun h => hz (h ▸ hy)⟩,
      left_mem_segment ℝ a b, right_mem_segment ℝ a b, (convex_segment a b).isPreconnected⟩

/-- **Points do not separate surfaces locally**: every neighbourhood of a point `x` of a surface
with boundary contains a neighbourhood `W` of `x` such that `W \ {x}` is connected. -/
theorem exists_isPreconnected_sdiff_singleton {M : Type*} [TopologicalSpace M]
    (hM : IsManifoldWithBoundaryOfDim M 1) {x : M} {O : Set M} (hO : O ∈ 𝓝 x) :
    ∃ W ∈ 𝓝 x, W ⊆ O ∧ IsPreconnected (W \ {x}) := by
  obtain ⟨c, hc⟩ := isManifoldWithBoundaryOfDim_iff_forall_exists_chart.1 hM x
  have hcx := c.map_source hc
  have h1 : c.target ∩ c.symm ⁻¹' O ∈ 𝓝 (c x) := by
    refine inter_mem (c.open_target.mem_nhds hcx) ((c.symm.continuousAt hcx).preimage_mem_nhds ?_)
    rwa [c.left_inv hc]
  have hind : IsInducing (Subtype.val : EuclideanHalfSpace 2 → EuclideanSpace ℝ (Fin 2)) :=
    ⟨rfl⟩
  have h0 : 𝓝 (c x) = comap Subtype.val (𝓝 (c x).1) := hind.nhds_eq_comap (c x)
  rw [h0] at h1
  obtain ⟨u, hu, hu'⟩ := mem_comap.1 h1
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_nhds_iff.1 hu
  let T : Set (EuclideanHalfSpace 2) := Subtype.val ⁻¹' Metric.ball (c x).1 ε
  have hT : T ⊆ c.target ∩ c.symm ⁻¹' O := (preimage_mono hεu).trans hu'
  have hTn : T ∈ 𝓝 (c x) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε)
  have hpre : IsPreconnected (T \ {c x}) := by
    refine (hind.isPreconnected_image (s := T \ {c x})).1 ?_
    have h2 : Subtype.val '' (T \ {c x}) =
        (Metric.ball (c x).1 ε ∩ {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 0}) \ {(c x).1} := by
      ext v
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨⟨hw.1, w.2⟩, fun h => hw.2 (Subtype.ext h)⟩
      · rintro ⟨⟨h3, h4⟩, h5⟩
        exact ⟨⟨v, h4⟩, ⟨h3, fun h => h5 (congrArg Subtype.val h)⟩, rfl⟩
    rw [h2]
    have hconv : Convex ℝ {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 0} := by
      intro v hv w hw a b ha hb _
      have hv : 0 ≤ v 0 := hv
      have hw : 0 ≤ w 0 := hw
      change 0 ≤ (a • v + b • w) 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      positivity
    refine ((convex_ball _ _).inter hconv).isPreconnected_sdiff_singleton fun w => ?_
    -- the two coordinate directions
    have hmem (i : Fin 2) : (c x).1 + EuclideanSpace.single i (ε / 2) ∈
        Metric.ball (c x).1 ε ∩ {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 0} := by
      constructor
      · rw [Metric.mem_ball, dist_self_add_left, PiLp.norm_single,
          Real.norm_of_nonneg (by positivity)]
        linarith
      · have h3 : 0 ≤ (c x).1 0 := (c x).2
        change 0 ≤ ((c x).1 + EuclideanSpace.single i (ε / 2)) 0
        rw [PiLp.add_apply]
        fin_cases i <;> simp <;> positivity
    by_contra! hcon
    obtain ⟨s, hs⟩ := hcon _ (hmem 0)
    obtain ⟨t, ht⟩ := hcon _ (hmem 1)
    rw [add_sub_cancel_left] at hs ht
    have e1 := congrArg (fun v => v 0) hs
    have e2 := congrArg (fun v => v 1) hs
    have e3 := congrArg (fun v => v 1) ht
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply] at e1 e2 e3
    simp only [ite_true, one_ne_zero, ite_false] at e1 e2 e3
    rcases mul_eq_zero.1 e2.symm with h4 | h4
    · rw [h4, zero_mul] at e1; linarith
    · rw [h4, mul_zero] at e3; linarith
  refine ⟨c.symm '' T, ?_, ?_, ?_⟩
  · have := c.symm.image_mem_nhds hcx hTn
    rwa [c.left_inv hc] at this
  · rintro _ ⟨w, hw, rfl⟩
    exact (hT hw).2
  · have h2 : c.symm '' T \ {x} = c.symm '' (T \ {c x}) := by
      ext y
      constructor
      · rintro ⟨⟨w, hw, rfl⟩, h3⟩
        refine ⟨w, ⟨hw, fun h4 => h3 ?_⟩, rfl⟩
        have h4 : w = c x := h4
        rw [h4]
        exact c.left_inv hc
      · rintro ⟨w, ⟨hw, h3⟩, rfl⟩
        refine ⟨⟨w, hw, rfl⟩, fun h4 => h3 ?_⟩
        have h4 : c.symm w = x := h4
        rw [mem_singleton_iff, ← h4, c.right_inv (hT hw).1]
    rw [h2]
    exact hpre.image _ (c.symm.continuousOn.mono fun w hw => (hT hw.1).1)

/-! ### Cones in surfaces -/

section Cones

variable {M L : Type*} [TopologicalSpace M] [EMetricSpace L] {r : ℝ}
  {χ : Metric.ball (KCone.apex : KCone 0 L) r → M}

private theorem mk_mem_ball {s : ℝ} (hs : s ∈ Ioo 0 r) (u : L) :
    (KCone.mk 0 s u : KCone 0 L) ∈ Metric.ball KCone.apex r := by
  rw [Metric.mem_ball, KCone.dist_apex_right, KCone.radius_mk hs.1.le (by simp [pi_pos.le])]
  exact hs.2

/-- **Links are connected**: if a ball about the apex of the cone over `L` is homeomorphic to an
open subset of a surface with boundary, then `L` is connected. -/
theorem preconnectedSpace_of_isOpenEmbedding_ball (hM : IsManifoldWithBoundaryOfDim M 1)
    (hr : 0 < r) (hχ : IsOpenEmbedding χ) : PreconnectedSpace L := by
  rw [preconnectedSpace_iff_clopen]
  by_contra! hcon
  obtain ⟨U, hU, hne, hne'⟩ := hcon
  obtain ⟨u, hu⟩ := hne
  obtain ⟨v, hv⟩ := nonempty_compl.2 hne'
  have : Nonempty L := ⟨u⟩
  let o : Metric.ball (KCone.apex : KCone 0 L) r := ⟨KCone.apex, Metric.mem_ball_self hr⟩
  -- the cones over open sets, without the apex
  let V (U : Set L) : Set M := χ '' {p | ∃ s : ℝ, 0 < s ∧ ∃ u ∈ U, (p : KCone 0 L) = KCone.mk 0 s u}
  have hV {U : Set L} (hU : IsOpen U) : IsOpen (V U) := by
    refine hχ.isOpenMap _ ?_
    have h1 := (KCone.isOpenEmbedding_mk (κ := 0) (X := L)).isOpenMap _
      (hU.preimage continuous_snd)
    convert h1.preimage (continuous_subtype_val (p := (· ∈ Metric.ball KCone.apex r))) using 1
    ext p
    constructor
    · rintro ⟨s, hs, u, hu, h2⟩
      exact ⟨(⟨s, hs, by simp [pi_pos]⟩, u), hu, h2.symm⟩
    · rintro ⟨⟨s, u⟩, hu, h2⟩
      exact ⟨s, s.2.1, u, hu, h2.symm⟩
  obtain ⟨W, hW, hWO, hpre⟩ := exists_isPreconnected_sdiff_singleton hM
    (hχ.isOpen_range.mem_nhds (mem_range_self o))
  have hsub : W \ {χ o} ⊆ V U ∪ V Uᶜ := by
    rintro y ⟨hy, hyo⟩
    obtain ⟨p, rfl⟩ := hWO hy
    obtain ⟨w, hw⟩ := KCone.exists_eq_mk (p : KCone 0 L)
    have hp : 0 < KCone.radius (p : KCone 0 L) := by
      refine lt_of_le_of_ne (KCone.radius_nonneg _) fun h => hyo ?_
      exact congrArg χ (Subtype.ext (KCone.radius_eq_zero_iff.1 h.symm))
    by_cases hwU : w ∈ U
    · exact .inl ⟨p, ⟨_, hp, w, hwU, hw⟩, rfl⟩
    · exact .inr ⟨p, ⟨_, hp, w, hwU, hw⟩, rfl⟩
  have hmeet {U : Set L} {u : L} (hu : u ∈ U) : ((W \ {χ o}) ∩ V U).Nonempty := by
    have h1 : Tendsto (fun s : ℝ => (KCone.mk 0 s u : KCone 0 L)) (𝓝[>] 0) (𝓝 KCone.apex) := by
      have h2 : Continuous fun s : ℝ => (KCone.mk 0 s u : KCone 0 L) :=
        KCone.continuous_mk.comp (continuous_id.prodMk continuous_const)
      have := h2.tendsto 0
      rw [KCone.mk_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h2 : Subtype.val '' (χ ⁻¹' W) ∈ 𝓝 (KCone.apex : KCone 0 L) :=
      (Metric.isOpen_ball.isOpenEmbedding_subtypeVal).image_mem_nhds.2
        (hχ.continuous.continuousAt.preimage_mem_nhds hW : χ ⁻¹' W ∈ 𝓝 o)
    obtain ⟨s, ⟨p, hp, hps⟩, hs⟩ := ((h1.eventually h2).and self_mem_nhdsWithin).exists
    have hs : 0 < s := hs
    refine ⟨χ p, ⟨hp, fun h3 => ?_⟩, p, ⟨s, hs, u, hu, hps⟩, rfl⟩
    have h4 : (p : KCone 0 L) = KCone.apex := congrArg Subtype.val (hχ.injective h3)
    rw [hps, ← KCone.radius_eq_zero_iff, KCone.radius_mk hs.le (by simp [pi_pos.le])] at h4
    exact hs.ne' h4
  obtain ⟨y, -, ⟨p, ⟨s, hs, a, ha, h1⟩, rfl⟩, q, ⟨t, ht, b, hb, h2⟩, h3⟩ :=
    hpre _ _ (hV hU.isOpen) (hV hU.compl.isOpen) hsub (hmeet hu) (hmeet hv)
  obtain rfl := hχ.injective h3
  rw [h2, KCone.mk_eq_mk_iff ht.le (by simp [pi_pos.le]) hs.le (by simp [pi_pos.le])] at h1
  obtain ⟨-, h4 | h4 | h4⟩ := h1
  · exact ht.ne' h4
  · simp [pi_pos.ne] at h4
  · exact hb (edist_eq_zero.1 h4 ▸ ha)

/-- **Arcs are neighbourhoods**: if a ball about the apex of the cone over `L` is homeomorphic to an
open subset of a surface with boundary, then the image of an open interval under a continuous
injective map into `L` is a neighbourhood of the images of its points. -/
theorem image_Ioo_mem_nhds_of_isOpenEmbedding_ball (hM : IsManifoldWithBoundaryOfDim M 1)
    (hr : 0 < r) (hχ : IsOpenEmbedding χ) {a b : ℝ} {g : ℝ → L} (hg : ContinuousOn g (Ioo a b))
    (hinj : InjOn g (Ioo a b)) {t : ℝ} (ht : t ∈ Ioo a b) : g '' Ioo a b ∈ 𝓝 (g t) := by
  let o : Metric.ball (KCone.apex : KCone 0 L) r := ⟨KCone.apex, Metric.mem_ball_self hr⟩
  let Ψ : KCone 0 L → M := Function.extend Subtype.val χ fun _ => χ o
  have hΨ {p : KCone 0 L} (hp : p ∈ Metric.ball KCone.apex r) : Ψ p = χ ⟨p, hp⟩ :=
    Subtype.val_injective.extend_apply χ _ ⟨p, hp⟩
  have hΨc : ContinuousOn Ψ (Metric.ball KCone.apex r) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hχ.continuous.congr fun p => (hΨ p.2).symm
  let F (z : ℝ × ℝ) : M := Ψ (KCone.mk 0 z.1 (g z.2))
  have hF : ContinuousOn F (Ioo 0 r ×ˢ Ioo a b) := by
    refine hΨc.comp (t := Metric.ball KCone.apex r) ?_ fun z hz => mk_mem_ball hz.1 _
    exact KCone.continuous_mk.comp_continuousOn
      (continuousOn_fst.prodMk (hg.comp (s := Ioo 0 r ×ˢ Ioo a b) continuousOn_snd
        fun z hz => hz.2))
  have key {s s' : ℝ} (hs : s ∈ Ioo 0 r) (hs' : s' ∈ Ioo 0 r) {u u' : L}
      (h : Ψ (KCone.mk 0 s u) = Ψ (KCone.mk 0 s' u')) : s = s' ∧ u = u' := by
    rw [hΨ (mk_mem_ball hs u), hΨ (mk_mem_ball hs' u')] at h
    have h1 := congrArg Subtype.val (hχ.injective h)
    simp only at h1
    rw [KCone.mk_eq_mk_iff hs.1.le (by simp [pi_pos.le]) hs'.1.le (by simp [pi_pos.le])] at h1
    obtain ⟨h2, h4 | h4 | h4⟩ := h1
    · exact absurd h4 hs.1.ne'
    · simp [pi_pos.ne] at h4
    · exact ⟨h2, edist_eq_zero.1 h4⟩
  have hFi : InjOn F (Ioo 0 r ×ˢ Ioo a b) := by
    rintro ⟨s, c⟩ ⟨hs, hc⟩ ⟨s', c'⟩ ⟨hs', hc'⟩ h
    obtain ⟨h1, h2⟩ := key hs hs' h
    exact Prod.ext h1 (hinj hc hc' h2)
  have hr2 : r / 2 ∈ Ioo 0 r := ⟨half_pos hr, half_lt_self hr⟩
  have h1 := image_mem_nhds_of_injOn hM (by simp) (isOpen_Ioo.prod isOpen_Ioo) hF hFi
    (u := (r / 2, t)) ⟨hr2, ht⟩
  have h2 : Continuous fun u : L => Ψ (KCone.mk 0 (r / 2) u) := by
    refine hΨc.comp_continuous (KCone.continuous_mk.comp (continuous_const.prodMk continuous_id))
      fun u => mk_mem_ball hr2 u
  filter_upwards [h2.continuousAt.preimage_mem_nhds h1] with u ⟨⟨s, c⟩, ⟨hs, hc⟩, h3⟩
  exact ⟨c, hc, (key hs hr2 h3).2⟩

end Cones

end TopComb.CurvatureOfGluings
