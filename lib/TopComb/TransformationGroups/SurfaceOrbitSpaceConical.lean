module

public import TopComb.TransformationGroups.SurfaceOrbitSpaceLabels

@[expose] public section

/-!
# Labelled surfaces without separation are conical

Preparations for Theorem IV.8.5 (p. 208) of G. E. Bredon, *Introduction to Compact Transformation
Groups*.

* `TopComb.IsManifoldWithBoundaryOfDim.exists_isPreconnected_inter_manifoldBoundary`,
  `TopComb.IsManifoldWithBoundaryOfDim.exists_mem_nhds_inter_subset_connectedComponentIn`: the
  boundary of a manifold is locally connected, so its components are open in it.
* `TopComb.HasNoSeparation.false_of_halfPlane`: in a labelled surface without separation an open
  half-plane, embedded with closed boundary line, is not disjoint from the other labelled points.
  The separating line is the graph of a small function in the half-plane.
* `TopComb.HasNoSeparation.exists_isConical`: a connected noncompact labelled surface with only
  trivial double covers and without separation is the open cone on a circle or on an arc, with
  labels constant along the open rays. Without boundary it is a plane; otherwise the complement of
  all boundary components but one is a half-plane, and the preceding result shows that it is all.
-/

noncomputable section

open Set Filter Topology Function
open scoped unitInterval NNReal Manifold

namespace TopComb

variable {X α : Type*} [TopologicalSpace X] {τ : X → α} {τ₀ : α}

/-! ### The components of the boundary -/

/-- **Boundaries are locally connected.** -/
theorem IsManifoldWithBoundaryOfDim.exists_isPreconnected_inter_manifoldBoundary {k : ℕ}
    (h : IsManifoldWithBoundaryOfDim X k) (x : X) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ IsPreconnected (V ∩ manifoldBoundary X k) := by
  obtain ⟨c, hx⟩ := isManifoldWithBoundaryOfDim_iff_forall_exists_chart.1 h x
  have hind : IsInducing (Subtype.val : EuclideanHalfSpace (k + 1) → _) := ⟨rfl⟩
  have hT := c.open_target.mem_nhds (c.map_source hx)
  rw [hind.nhds_eq_comap] at hT
  obtain ⟨T, hT, hTsub⟩ := mem_comap.1 hT
  obtain ⟨r, hr, hrT⟩ := Metric.mem_nhds_iff.1 hT
  have hsub : ∀ q : EuclideanHalfSpace (k + 1), q.1 ∈ Metric.ball (c x).1 r → q ∈ c.target :=
    fun q hq => hTsub (hrT hq)
  let S : Set (EuclideanSpace ℝ (Fin (k + 1))) := Metric.ball (c x).1 r ∩ {q | q 0 = 0}
  have hS : Convex ℝ S := (convex_ball _ _).inter fun a ha b hb s t _ _ _ => by
    change s * a 0 + t * b 0 = 0
    rw [show a 0 = 0 from ha, show b 0 = 0 from hb, mul_zero, mul_zero, add_zero]
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS.isPreconnected
  let j : S → X := fun q => c.symm ⟨q, q.2.2.ge⟩
  have hj : Continuous j := c.continuousOn_symm.comp_continuous
    (continuous_subtype_val.subtype_mk _) fun q => hsub _ q.2.1
  refine ⟨_, c.isOpen_inter_preimage (Metric.isOpen_ball.preimage continuous_subtype_val),
    ⟨hx, Metric.mem_ball_self hr⟩, ?_⟩
  convert isPreconnected_range hj
  ext y
  constructor
  · rintro ⟨⟨hy, hyr⟩, hyb⟩
    exact ⟨⟨(c y).1, hyr, (mem_manifoldBoundary_iff_of_chart h c hy).1 hyb⟩, c.left_inv hy⟩
  · rintro ⟨q, rfl⟩
    have h1 := hsub ⟨q, q.2.2.ge⟩ q.2.1
    refine ⟨⟨c.map_target h1, ?_⟩, ?_⟩
    · rw [mem_preimage, c.right_inv h1]
      exact q.2.1
    · rw [mem_manifoldBoundary_iff_of_chart h c (c.map_target h1), c.right_inv h1]
      exact q.2.2

/-- **Components of the boundary are open and closed in the boundary.** -/
theorem IsManifoldWithBoundaryOfDim.exists_mem_nhds_inter_subset_connectedComponentIn {k : ℕ}
    (h : IsManifoldWithBoundaryOfDim X k) (x₀ x : X) :
    ∃ V ∈ 𝓝 x, (V ∩ manifoldBoundary X k ⊆ connectedComponentIn (manifoldBoundary X k) x₀) ∨
      Disjoint (V ∩ manifoldBoundary X k) (connectedComponentIn (manifoldBoundary X k) x₀) := by
  obtain ⟨V, hV, hxV, hVc⟩ := h.exists_isPreconnected_inter_manifoldBoundary x
  refine ⟨V, hV.mem_nhds hxV, or_iff_not_imp_right.2 fun hd => ?_⟩
  obtain ⟨y, hy, hy'⟩ := not_disjoint_iff.1 hd
  rw [connectedComponentIn_eq hy']
  exact hVc.subset_connectedComponentIn hy inter_subset_right

/-! ### Half-planes with other labelled points -/

/-- **A half-plane separates its boundary line from the other labelled points.** Let `j` embed the
half-plane as an open set with closed boundary line, and let `R` be a nonempty closed set off this
line that contains all points off the half-plane. If the points of the line and of `R` have labels
other than `τ₀` and all remaining points have the label `τ₀`, then some closed line separates. -/
theorem HasNoSeparation.false_of_halfPlane [TopologicalSpace.MetrizableSpace X]
    [PathConnectedSpace X] (hs : HasNoSeparation τ) (hopen : IsOpen {q | τ q = τ₀})
    {j : ℝ × ℝ≥0 → X} (hj : IsOpenEmbedding j) (hC : IsClosed (range fun x : ℝ => j (x, 0)))
    {R : Set X} (hR : IsClosed R) (hRne : R.Nonempty) (hRj : (range j)ᶜ ⊆ R)
    (hR0 : ∀ x : ℝ, j (x, 0) ∉ R) (hRτ : ∀ q ∈ R, τ q ≠ τ₀) (h0τ : ∀ x : ℝ, τ (j (x, 0)) ≠ τ₀)
    (hτ : ∀ p, p.2 ≠ 0 → j p ∉ R → τ (j p) = τ₀) : False := by
  let _ := TopologicalSpace.metrizableSpaceMetric X
  let δ : ℝ → ℝ := fun x => Metric.infDist (j (x, 0)) R
  have hj0 : Continuous fun x : ℝ => j (x, 0) := hj.continuous.comp (by fun_prop)
  have hδ : ∀ x, 0 < δ x := fun x => (hR.notMem_iff_infDist_pos hRne).1 (hR0 x)
  have hδc : Continuous δ := (Metric.continuous_infDist_pt R).comp hj0
  -- a positive function whose subgraph is thin
  obtain ⟨f, hf⟩ : ∃ f : C(ℝ, ℝ), ∀ x, f x ∈ {ε : ℝ | 0 < ε ∧ ∀ y : ℝ≥0, (y : ℝ) ≤ ε →
      dist (j (x, y)) (j (x, 0)) < δ x / 2} := by
    refine exists_continuous_forall_mem_convex_of_local_const (fun x => ?_) fun x => ?_
    · refine (ordConnected_iff.2 fun a ha b hb _ c hc => ?_).convex
      exact ⟨ha.1.trans_le hc.1, fun y hy => hb.2 y (hy.trans hc.2)⟩
    · have h1 : ∀ᶠ p : ℝ × ℝ≥0 in 𝓝 (x, 0), dist (j p) (j (p.1, 0)) < δ p.1 / 2 := by
        refine ContinuousAt.eventually_lt ?_ ?_ (by simpa using hδ x)
        · exact (hj.continuous.dist (hj0.comp continuous_fst)).continuousAt
        · exact ((hδc.comp continuous_fst).div_const 2).continuousAt
      rw [nhds_prod_eq] at h1
      obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 h1
      obtain ⟨ε, hε, hεQ⟩ := NNReal.nhds_zero_basis.mem_iff.1 hQ
      refine ⟨ε / 2, hP.mono fun x' hx' => ⟨half_pos hε, fun y hy => hPQ hx' (hεQ ?_)⟩⟩
      exact_mod_cast hy.trans_lt (half_lt_self (NNReal.coe_pos.2 hε))
  have hnR : ∀ (x : ℝ) (y : ℝ≥0), (y : ℝ) ≤ f x → j (x, y) ∉ R := fun x y hy hyR => by
    have h1 := (hf x).2 y hy
    have h2 : δ x ≤ dist (j (x, 0)) (j (x, y)) := Metric.infDist_le_dist_of_mem hyR
    rw [dist_comm] at h2
    linarith [hδ x]
  let U : Set X := j '' {p | (p.2 : ℝ) < f p.1}
  let F : Set X := j '' {p | (p.2 : ℝ) ≤ f p.1}
  have hU : IsOpen U := hj.isOpenMap _ (isOpen_lt (by fun_prop) (by fun_prop))
  have hFR : Disjoint F R := by
    rw [disjoint_left]
    rintro _ ⟨p, hp, rfl⟩
    exact hnR _ _ hp
  have hF : IsClosed F := by
    refine isClosed_of_closure_subset fun q hq => ?_
    by_cases hqj : q ∈ range j
    · obtain ⟨p, rfl⟩ := hqj
      by_contra hp
      have h1 : f p.1 < (p.2 : ℝ) := not_le.1 fun h => hp ⟨p, h, rfl⟩
      obtain ⟨_, ⟨p', hp', rfl⟩, p'', hp'', hpp⟩ := mem_closure_iff.1 hq
        (j '' {p | f p.1 < (p.2 : ℝ)}) (hj.isOpenMap _ (isOpen_lt (by fun_prop) (by fun_prop)))
        ⟨p, h1, rfl⟩
      rw [hj.injective hpp] at hp''
      exact absurd (show f p'.1 < (p'.2 : ℝ) from hp') (not_lt.2 hp'')
    · exfalso
      have hqC : q ∈ closure (range fun x : ℝ => j (x, 0)) := Metric.mem_closure_iff.2
        fun ε hε => by
          obtain ⟨_, ⟨p, hp, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 hq (ε / 3) (by positivity)
          refine ⟨_, ⟨p.1, rfl⟩, ?_⟩
          have h1 : dist (j p) (j (p.1, 0)) < δ p.1 / 2 := (hf p.1).2 p.2 hp
          have h2 : δ p.1 ≤ dist (j (p.1, 0)) q := Metric.infDist_le_dist_of_mem (hRj hqj)
          have h3 := dist_triangle q (j p) (j (p.1, 0))
          rw [dist_comm] at h2
          linarith
      rw [hC.closure_eq] at hqC
      obtain ⟨x, hx⟩ := hqC
      exact hqj ⟨_, hx⟩
  have hUF : U ⊆ F := image_mono fun p hp => le_of_lt (show (p.2 : ℝ) < f p.1 from hp)
  -- the labels in `F` and on its frontier
  have hFτ : ∀ q ∈ F, τ q ≠ τ₀ → q ∈ U := by
    rintro _ ⟨p, hp, rfl⟩ hpτ
    have h1 : p.2 = 0 := by_contra fun h => hpτ (hτ p h (hnR _ _ hp))
    exact ⟨p, by simpa [h1] using (hf p.1).1, rfl⟩
  have hFU : F ∩ Uᶜ = range fun x : (univ : Set ℝ) => j (x, ⟨f x, (hf x).1.le⟩) := by
    ext q
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hpU⟩
      refine ⟨⟨p.1, mem_univ _⟩, congrArg j (Prod.ext rfl (Subtype.ext ?_))⟩
      exact le_antisymm (not_lt.1 fun h => hpU ⟨p, h, rfl⟩) hp
    · rintro ⟨x, rfl⟩
      refine ⟨⟨_, le_refl (f x), rfl⟩, ?_⟩
      rintro ⟨p, hp, hpx⟩
      rw [hj.injective hpx] at hp
      exact lt_irrefl (f x) hp
  have hFUτ : ∀ x : (univ : Set ℝ), τ (j (x, ⟨f x, (hf x).1.le⟩)) = τ₀ := fun x =>
    by_contra fun h => (hFU ▸ mem_range_self x :
      j (x, ⟨f x, (hf x).1.le⟩) ∈ F ∩ Uᶜ).2 (hFτ _ ⟨_, le_refl (f x), rfl⟩ h)
  -- the last point in `F` of a path from the line to `R`
  obtain ⟨r, hr⟩ := hRne
  obtain ⟨γ⟩ := PathConnectedSpace.joined (j (0, 0)) r
  let g : C(ℝ, X) := ⟨γ.extend, γ.continuous_extend⟩
  have hg0 : g 0 = j (0, 0) := γ.extend_zero
  have hg1 : g 1 = r := γ.extend_one
  set A := Icc (0 : ℝ) 1 ∩ g ⁻¹' F
  have hA : IsCompact A := isCompact_Icc.inter_right (hF.preimage g.continuous)
  have hA0 : (0 : ℝ) ∈ A := ⟨⟨le_rfl, zero_le_one⟩, by
    change g 0 ∈ F
    rw [hg0]
    exact ⟨_, (hf 0).1.le, rfl⟩⟩
  obtain ⟨t₀, ht₀, hmax⟩ := hA.exists_isGreatest ⟨0, hA0⟩
  have hafter : ∀ t ∈ Ioc t₀ 1, g t ∉ F := fun t ht htF =>
    absurd (hmax ⟨⟨ht₀.1.1.trans ht.1.le, ht.2⟩, htF⟩) (not_le.2 ht.1)
  have ht1 : t₀ < 1 := lt_of_le_of_ne ht₀.1.2 fun h => by
    have := ht₀.2
    rw [h, mem_preimage, hg1] at this
    exact hFR.notMem_of_mem_left this hr
  have ht₀U : g t₀ ∉ U := fun h => by
    have h1 : ∀ᶠ t in 𝓝[>] t₀, g t ∈ U :=
      (g.continuous.continuousAt.eventually (hU.mem_nhds h)).filter_mono nhdsWithin_le_nhds
    obtain ⟨t, h2, h3⟩ := (h1.and (Ioc_mem_nhdsGT ht1)).exists
    exact hafter t h3 (hUF h2)
  obtain ⟨x, hx⟩ : g t₀ ∈ range fun x : (univ : Set ℝ) => j (x, ⟨f x, (hf x).1.le⟩) :=
    hFU ▸ ⟨ht₀.2, ht₀U⟩
  have hgτ : τ (g t₀) = τ₀ := by rw [← hx]; exact hFUτ x
  refine hs F Uᶜ hF hU.isClosed_compl (eq_univ_of_forall fun q => ?_) (g t₀) ?_ ?_ ?_
  · by_cases hq : q ∈ U
    · exact .inl (hUF hq)
    · exact .inr hq
  · have h := hasSidePath_of_isOpen (F := F) hopen ⟨fun t : ℝ => j (x, Real.toNNReal
      (f x * (1 - t))), hj.continuous.comp (continuous_const.prodMk
        (continuous_real_toNNReal.comp (by fun_prop)))⟩ zero_le_one
        (by
          simp only [ContinuousMap.coe_mk, sub_zero, mul_one]
          rw [Real.toNNReal_of_nonneg (hf x).1.le]
          exact hFUτ x)
        (by simpa using h0τ x) (fun t ht => ⟨_, ?_, rfl⟩) fun q hq hqτ =>
          mem_of_superset (hU.mem_nhds (hFτ q hq hqτ)) hUF
    · simp only [ContinuousMap.coe_mk, sub_zero, mul_one] at h
      rw [Real.toNNReal_of_nonneg (hf x).1.le] at h
      rwa [← hx]
    · change ((Real.toNNReal (f x * (1 - t)) : ℝ≥0) : ℝ) ≤ f x
      rw [Real.coe_toNNReal _ (mul_nonneg (hf x).1.le (sub_nonneg.2 ht.2))]
      exact mul_le_of_le_one_right (hf x).1.le (by linarith [ht.1])
  · refine hasSidePath_of_isOpen (F := Uᶜ) hopen g ht1.le hgτ (by rw [hg1]; exact hRτ r hr)
      (fun t ht => ?_) fun q hq hqτ => ?_
    · rcases eq_or_lt_of_le ht.1 with rfl | h
      · exact ht₀U
      · exact fun h' => hafter t ⟨h, ht.2⟩ (hUF h')
    · exact mem_of_superset (hF.isOpen_compl.mem_nhds fun h => hq (hFτ q h hqτ))
        (compl_subset_compl.2 hUF)
  · rw [hFU, ← hx]
    refine contractsWithLabels_of_isEmbedding convex_univ (k := fun x : (univ : Set ℝ) =>
      j (x, ⟨f x, (hf x).1.le⟩)) (hj.isEmbedding.comp (.of_leftInverse
        (f := fun p => ⟨p.1, mem_univ _⟩) (fun x => rfl) (by fun_prop) ?_)) hFUτ x
    exact continuous_subtype_val.prodMk ((f.continuous.comp continuous_subtype_val).subtype_mk _)

/-! ### The classification -/

/-- **Labelled surfaces without separation are conical.** Let `X` be a connected noncompact
surface with only trivial double covers, labelled as the orbit space of an action with orbits of
codimension two. If no two parts of `X` are separated as in `TopComb.HasNoSeparation`, then `X` is
the open cone on a circle or on an arc, with labels that are constant along the open rays. -/
theorem HasNoSeparation.exists_isConical [T2Space X] [SecondCountableTopology X]
    [ConnectedSpace X] [NoncompactSpace X] (hs : HasNoSeparation τ)
    (h : IsManifoldWithBoundaryOfDim X 1) (hT : Cech.TrivialDoubleCoversOn (univ : Set X))
    (hl : IsSurfaceLabelling τ τ₀) :
    (∃ (tB : Circle → α) (y₀ : X), IsConical τ tB y₀) ∨
      ∃ (tB : Icc (0 : ℝ) 1 → α) (y₀ : X), IsConical τ tB y₀ := by
  rcases (manifoldBoundary X 1).eq_empty_or_nonempty with hb | ⟨x₀, hx₀⟩
  · obtain ⟨e⟩ := Surface.nonempty_homeomorph_complex_of_trivialDoubleCovers h hb hT
    exact .inl (hs.exists_isConical_of_homeomorph_complex (fun q =>
      (hl.eventually_eq q).mono fun q' hq' => hq' (by simp [hb])) e)
  right
  let _ := h.chartedSpace
  have := Manifold.locallyCompact_of_finiteDimensional (M := X)
    (modelWithCornersEuclideanHalfSpace 2)
  have : RegularSpace X := inferInstance
  have : TopologicalSpace.MetrizableSpace X :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable X
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) X
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  set C := connectedComponentIn (manifoldBoundary X 1) x₀
  have hCb : C ⊆ manifoldBoundary X 1 := connectedComponentIn_subset _ _
  have hx₀C : x₀ ∈ C := mem_connectedComponentIn hx₀
  have hopen := hl.isOpen h
  -- the other boundary components and the other labelled points are closed
  have hnear : ∀ q ∈ C, ∀ᶠ q' in 𝓝 q, q' ∈ manifoldBoundary X 1 → q' ∈ C := fun q hq => by
    obtain ⟨V, hV, hVC⟩ := h.exists_mem_nhds_inter_subset_connectedComponentIn x₀ q
    have h1 := hVC.resolve_right (not_disjoint_iff.2 ⟨q, ⟨mem_of_mem_nhds hV, hCb hq⟩, hq⟩)
    filter_upwards [hV] with q' hq' hb using h1 ⟨hq', hb⟩
  have hCcl : IsClosed C := by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun q hq => ?_)
    obtain ⟨V, hV, hVC | hVC⟩ := h.exists_mem_nhds_inter_subset_connectedComponentIn x₀ q
    · by_cases hqb : q ∈ manifoldBoundary X 1
      · exact absurd (hVC ⟨mem_of_mem_nhds hV, hqb⟩) hq
      · exact mem_of_superset ((isClosed_manifoldBoundary h).isOpen_compl.mem_nhds hqb)
          (compl_subset_compl.2 hCb)
    · filter_upwards [hV] with q' hq' hq'C using
        disjoint_left.1 hVC ⟨hq', hCb hq'C⟩ hq'C
  have hKcl : IsClosed (manifoldBoundary X 1 \ C) := by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun q hq => ?_)
    by_cases hqC : q ∈ C
    · filter_upwards [hnear q hqC] with q' hq' hq'' using hq''.2 (hq' hq''.1)
    · exact mem_of_superset ((isClosed_manifoldBoundary h).isOpen_compl.mem_nhds
        fun hqb => hq ⟨hqb, hqC⟩) (compl_subset_compl.2 sdiff_subset)
  have hRcl : IsClosed ({q | τ q ≠ τ₀} \ C) := by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun q hq => ?_)
    by_cases hqC : q ∈ C
    · filter_upwards [hnear q hqC, eventually_nhdsWithin_iff.1 (hl.eventually_eq q)]
        with q' h1 h2 h3
      refine h3.1 (h2 (fun h4 => h3.2 (h4 ▸ hqC)) fun h4 => h3.2 (h1 h4))
    · exact mem_of_superset (hopen.mem_nhds (by_contra fun h' => hq ⟨h', hqC⟩))
        fun q' hq' h' => h'.1 hq'
  -- the half-plane of the component `C`
  set K := manifoldBoundary X 1 \ C
  have hKo : IsOpen Kᶜ := hKcl.isOpen_compl
  have hT' := hT.compl_of_subset_manifoldBoundary h hKcl sdiff_subset
  have hx₀K : x₀ ∈ Kᶜ := fun h' => h'.2 hx₀C
  have hconn : ConnectedSpace ↥Kᶜ := by
    refine isConnected_iff_connectedSpace.1 ⟨⟨x₀, hx₀K⟩, ?_⟩
    refine Cech.isPreconnected_of_extension isPreconnected_univ (subset_univ _) fun x _ N hN => ?_
    obtain ⟨V, h1, h2, h3, h4, -⟩ := h.exists_isConnected_inter_compl hKcl sdiff_subset x hN
    exact ⟨V, h1, h2, h3, h4⟩
  have hnc : NoncompactSpace ↥Kᶜ := by
    refine not_compactSpace_iff.1 fun hc => ?_
    have h1 : IsClopen Kᶜ := ⟨(isCompact_iff_compactSpace.2 hc).isClosed, hKo⟩
    have h2 := h1.eq_univ ⟨x₀, hx₀K⟩
    refine not_compactSpace_iff.2 (inferInstanceAs (NoncompactSpace X))
      (isCompact_univ_iff.1 (h2 ▸ isCompact_iff_compactSpace.2 hc))
  have hb' : manifoldBoundary ↥Kᶜ 1 = Subtype.val ⁻¹' C := by
    rw [manifoldBoundary_subtype hKo]
    ext q
    exact ⟨fun h' => by_contra fun h'' => q.2 ⟨h', h''⟩, fun h' => hCb h'⟩
  have hbc : IsConnected (manifoldBoundary ↥Kᶜ 1) := by
    rw [hb']
    exact (isConnected_connectedComponentIn_iff.2 hx₀).preimage_of_isOpenMap
      Subtype.val_injective hKo.isOpenMap_subtype_val fun q hq =>
        ⟨⟨q, fun h' => h'.2 hq⟩, rfl⟩
  obtain ⟨e⟩ := Surface.nonempty_homeomorph_halfPlane_of_trivialDoubleCovers (h.subtype hKo) hbc
    (.of_image hKo.isOpenEmbedding_subtypeVal (by rwa [image_univ, Subtype.range_coe]))
  let P := halfPlaneCoordinates.trans e.symm
  let j : ℝ × ℝ≥0 → X := fun p => P p
  have hj : IsOpenEmbedding j := hKo.isOpenEmbedding_subtypeVal.comp P.isOpenEmbedding
  have hjr : range j = Kᶜ := by
    rw [show j = Subtype.val ∘ P from rfl, range_comp, P.surjective.range_eq, image_univ,
      Subtype.range_coe]
  have hjC : ∀ p, j p ∈ C ↔ p.2 = 0 := fun p => by
    have h1 : P p ∈ manifoldBoundary ↥Kᶜ 1 ↔ j p ∈ C := by rw [hb']; rfl
    rw [← h1, ← preimage_manifoldBoundary_of_homeomorph e, mem_preimage,
      show e (P p) = halfPlaneCoordinates p from e.apply_symm_apply _,
      mem_manifoldBoundary_euclideanHalfSpace]
    exact NNReal.coe_eq_zero
  have hjτ : ∀ p, p.2 ≠ 0 → j p ∉ {q | τ q ≠ τ₀} \ C → τ (j p) = τ₀ := fun p hp hpR =>
    by_contra fun h' => hpR ⟨h', fun h'' => hp ((hjC p).1 h'')⟩
  rcases ({q | τ q ≠ τ₀} \ C).eq_empty_or_nonempty with hRe | hRne
  · have hKe : K = ∅ := subset_empty_iff.1 fun q hq => hRe ▸ ⟨hl.ne_of_mem q hq.1, hq.2⟩
    have hjh : IsHomeomorph j := ⟨hj.continuous, hj.isOpenMap, hj.injective,
      range_eq_univ.1 (by rw [hjr, hKe, compl_empty])⟩
    refine exists_isConical_of_homeomorph_halfPlane hs hl hjh.homeomorph (fun p => ?_)
      fun p hp => hjτ p hp (by simp [hRe])
    refine Iff.trans ⟨fun h' => ?_, fun h' => hCb h'⟩ (hjC p)
    exact by_contra fun h'' => (hKe ▸ (show j p ∈ K from ⟨h', h''⟩) :)
  · refine (hs.false_of_halfPlane hopen hj ?_ hRcl hRne ?_ (fun x hx => ?_) (fun q hq => hq.1)
      (fun x => hl.ne_of_mem _ (hCb ((hjC _).2 rfl))) hjτ).elim
    · convert hCcl
      ext q
      constructor
      · rintro ⟨x, rfl⟩
        exact (hjC _).2 rfl
      · intro hq
        obtain ⟨p, rfl⟩ : q ∈ range j := hjr ▸ fun h' => h'.2 hq
        exact ⟨p.1, congrArg j (Prod.ext rfl ((hjC p).1 hq).symm)⟩
    · rw [hjr, compl_compl]
      exact fun q hq => ⟨hl.ne_of_mem q hq.1, hq.2⟩
    · exact hx.2 ((hjC _).2 rfl)

end TopComb
