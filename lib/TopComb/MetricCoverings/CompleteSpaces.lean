module

public import TopComb.MetricCoverings.Coverings
import TopComb.LengthSpaces.HopfRinow
import TauCeti.Topology.Covering.LocalSection
import TauCeti.Topology.MetricSpace.Arclength.Basic

/-!
# Local isometries of complete spaces

Let `f : X → Y` be a local isometry and let `X` be complete.

* `exists_unique_lift_of_isLocalGeodesicOn`: geodesics of `Y` have unique lifts to geodesics of `X`;
  `isShortestOn_of_comp`: if `X` is a length space, then lifts of shortest paths are shortest paths.
* `hasCurveLifting_of_completeSpace`: all curves of finite length lift. Hence `f` is surjective if
  `Y` is connected (`HasCurveLifting.surjective`), and the distance of `Y` is determined by the one
  of `X` (`HasCurveLifting.edist_eq_infEDist`).
* `isCoveringMap_of_unique_radial_geodesics`: `f` is a covering map if `X` is a geodesic space, `Y`
  is a length space, and near each point `q` of `Y` two geodesics from `q` with the same end point
  are equal. Neither local compactness of `X` nor the existence of convex balls in `Y` is assumed.

`LengthSpaces.IsMetricLocalIsometry.isCoveringMap` is a different criterion: it does not assume that
`X` is a geodesic space, but needs convex balls in `Y`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 3.4.3.
-/

@[expose] public section

open Set Filter TauCeti Metric TopComb.LengthStructures TopComb.LengthSpaces
open scoped ENNReal NNReal Topology

namespace TopComb.MetricCoverings

/-! ### Geodesics and local isometries -/

section Geodesics

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {f : X → Y}

/-- Along a continuous curve in `X`, a local isometry preserves small distances. -/
private theorem exists_dist_comp_eq (hf : IsLocalIsometry f) {γ : ℝ → X} {s : Set ℝ}
    (hγ : ContinuousOn γ s) {t : ℝ} (ht : t ∈ s) :
    ∃ ε > 0, ∀ u ∈ s ∩ Metric.ball t ε, ∀ v ∈ s ∩ Metric.ball t ε,
      dist (f (γ u)) (f (γ v)) = dist (γ u) (γ v) := by
  obtain ⟨U, hU, -, h⟩ := hf (γ t)
  obtain ⟨ε, hε, h1⟩ := Metric.mem_nhdsWithin_iff.1 ((hγ t ht).preimage_mem_nhdsWithin hU)
  exact ⟨ε, hε, fun u hu v hv => by
    rw [dist_edist, dist_edist, h _ (h1 ⟨hu.2, hu.1⟩) _ (h1 ⟨hv.2, hv.1⟩)]⟩

/-- **Geodesics and local isometries**: a continuous curve is a geodesic if and only if its image
under a local isometry is a geodesic. -/
theorem isLocalGeodesicOn_comp_iff (hf : IsLocalIsometry f) {γ : ℝ → X} {s : Set ℝ}
    (hγ : ContinuousOn γ s) : IsLocalGeodesicOn (f ∘ γ) s ↔ IsLocalGeodesicOn γ s := by
  refine forall₂_congr fun t ht => ?_
  obtain ⟨ε, hε, h⟩ := exists_dist_comp_eq hf hγ ht
  constructor
  · rintro ⟨δ, hδ, h1⟩
    refine ⟨min ε δ, lt_min hε hδ, fun u hu v hv => ?_⟩
    rw [← h u ⟨hu.1, Metric.ball_subset_ball (min_le_left _ _) hu.2⟩ v
      ⟨hv.1, Metric.ball_subset_ball (min_le_left _ _) hv.2⟩]
    exact h1 u ⟨hu.1, Metric.ball_subset_ball (min_le_right _ _) hu.2⟩ v
      ⟨hv.1, Metric.ball_subset_ball (min_le_right _ _) hv.2⟩
  · rintro ⟨δ, hδ, h1⟩
    refine ⟨min ε δ, lt_min hε hδ, fun u hu v hv => ?_⟩
    rw [Function.comp_apply, Function.comp_apply,
      h u ⟨hu.1, Metric.ball_subset_ball (min_le_left _ _) hu.2⟩ v
        ⟨hv.1, Metric.ball_subset_ball (min_le_left _ _) hv.2⟩]
    exact h1 u ⟨hu.1, Metric.ball_subset_ball (min_le_right _ _) hu.2⟩ v
      ⟨hv.1, Metric.ball_subset_ball (min_le_right _ _) hv.2⟩

/-- The image of a geodesic under a local isometry is a geodesic. -/
theorem _root_.TopComb.LengthSpaces.IsLocalGeodesicOn.comp_isLocalIsometry {γ : ℝ → X} {s : Set ℝ}
    (hγ : IsLocalGeodesicOn γ s) (hf : IsLocalIsometry f) : IsLocalGeodesicOn (f ∘ γ) s :=
  (isLocalGeodesicOn_comp_iff hf hγ.continuousOn).2 hγ

/-- **Lifts of geodesics** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Lemma 3.4.17). Let `f` be a local isometry of a complete space `X`, and let `c` be a geodesic on
`[0, a]` with `f x = c 0`. There is a geodesic `g` of `X` with `g 0 = x` and `f ∘ g = c` on
`[0, a]`, and it is unique, also among all continuous lifts. -/
theorem exists_unique_lift_of_isLocalGeodesicOn [CompleteSpace X] (hf : IsLocalIsometry f) {a : ℝ}
    (ha : 0 ≤ a) {c : ℝ → Y} (hc : IsLocalGeodesicOn c (Icc 0 a)) {x : X} (hx : f x = c 0) :
    ∃ g : ℝ → X, (IsLocalGeodesicOn g (Icc 0 a) ∧ g 0 = x ∧ EqOn (f ∘ g) c (Icc 0 a)) ∧
      ∀ g' : ℝ → X, ContinuousOn g' (Icc 0 a) → g' 0 = x → EqOn (f ∘ g') c (Icc 0 a) →
        EqOn g' g (Icc 0 a) := by
  have hf' := isMetricLocalIsometry_iff.2 hf
  obtain ⟨g, g0, g1, g2⟩ := hf'.exists_lift ha
    (fun u hu v hv => hc.dist_le ordConnected_Icc hu hv) hx
  have hg : ContinuousOn g (Icc 0 a) := (LipschitzOnWith.of_dist_le_mul (K := 1)
    fun u hu v hv => by rw [NNReal.coe_one, one_mul, Real.dist_eq]; exact g2 u hu v hv).continuousOn
  refine ⟨g, ⟨(isLocalGeodesicOn_comp_iff hf hg).1 fun t ht => ?_, g0, g1⟩,
    fun g' h1 h2 h3 => hf'.eqOn_lift ha h1 hg
      (fun u hu => (h3 hu).trans (g1 u hu).symm) (h2.trans g0.symm)⟩
  obtain ⟨ε, hε, h⟩ := hc t ht
  refine ⟨ε, hε, fun u hu v hv => ?_⟩
  rw [Function.comp_apply, Function.comp_apply, g1 u hu.1, g1 v hv.1]
  exact h u hu v hv

/-- **Lifts of shortest paths are shortest paths**: let `f` be a local isometry of a length space
`X`. If the image of the continuous curve `g` is a shortest path, then so is `g`. -/
theorem isShortestOn_of_comp [IsLengthSpace X] (hf : IsLocalIsometry f) {g : ℝ → X} {s : Set ℝ}
    (hs : s.OrdConnected) (hg : ContinuousOn g s) (h : IsShortestOn (f ∘ g) s) :
    IsShortestOn g s := by
  intro u hu v hv
  have h1 := (isLocalGeodesicOn_comp_iff hf hg).1 h.isLocalGeodesicOn
  refine le_antisymm (h1.dist_le hs hu hv) ?_
  rw [← h u hu v hv]
  have := hf.edist_le (g u) (g v)
  rwa [edist_dist, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at this

end Geodesics

/-! ### Curves of finite length -/

section Curves

/-- **Curves of finite length lift** through local isometries of complete metric spaces. -/
theorem hasCurveLifting_of_metricSpace {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompleteSpace X] {f : X → Y} (hf : IsLocalIsometry f) : HasCurveLifting f := by
  intro x y δ hδ hfin
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hBV : BoundedVariationOn δ (Icc 0 1) := hfin
  obtain ⟨c, hc, hfactor, -⟩ := hBV.exists_arclength_factorization hδ.continuousOn zero_le_one
  set V := variationOnFromTo δ (Icc 0 1) 0 with hV
  have hVc : ContinuousOn V (Icc 0 1) := fun t ht =>
    (hBV.continuousWithinAt_variationOnFromTo_iff h01 ht).2 (hδ.continuousOn t ht)
  have hVm : MapsTo V (Icc 0 1) (Icc 0 (eVariationOn δ (Icc 0 1)).toReal) := by
    rw [← hBV.image_variationOnFromTo_Icc hδ.continuousOn zero_le_one]
    exact mapsTo_image _ _
  have hV0 : V 0 = 0 := variationOnFromTo.self _ _ _
  obtain ⟨g, g0, g1, g2⟩ := (isMetricLocalIsometry_iff.2 hf).exists_lift (c := c) (e := x)
    ENNReal.toReal_nonneg (fun u hu v hv => by
      simpa [Real.dist_eq] using hc.dist_le_mul u hu v hv)
    (by rw [← hδ.source, ← hfactor h01, Function.comp_apply, hV0])
  have hg : ContinuousOn g (Icc 0 (eVariationOn δ (Icc 0 1)).toReal) :=
    (LipschitzOnWith.of_dist_le_mul (K := 1) fun u hu v hv => by
      rw [NNReal.coe_one, one_mul, Real.dist_eq]; exact g2 u hu v hv).continuousOn
  have he : EqOn (f ∘ g ∘ V) δ (Icc 0 1) := fun t ht => (g1 _ (hVm ht)).trans (hfactor ht)
  exact ⟨g ∘ V, g (V 1), ⟨hg.comp hVc hVm, by simp [hV0, g0], rfl⟩, (he h11).trans hδ.target, he⟩

variable {X Y : Type*} [EMetricSpace X] [EMetricSpace Y] [IsLengthSpace X] {f : X → Y}

omit [IsLengthSpace X] in
/-- The restriction of a local isometry to components of finiteness is a local
isometry. -/
theorem IsLocalIsometry.finiteComponent_map (hf : IsLocalIsometry f) (x : X)
    (hm : MapsTo f (finiteComponent x) (finiteComponent (f x))) :
    IsLocalIsometry (hm.restrict f _ _) := fun a => by
  obtain ⟨r, hr, h1, h2⟩ := isLocalIsometryAt_iff_exists_eball.1 (hf a)
  refine isLocalIsometryAt_iff_exists_eball.2 ⟨r, hr, fun b hb c hc => h1 b hb c hc, ?_⟩
  ext y
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact h2.le ⟨b, hb, rfl⟩
  · intro hy
    obtain ⟨b, hb, hby⟩ := h2.ge (show (y : Y) ∈ eball (f a) r from hy)
    have hbx : b ∈ finiteComponent x := by
      rw [mem_finiteComponent]
      refine ((edist_triangle x a b).trans_lt (ENNReal.add_lt_top.2
        ⟨(mem_finiteComponent.1 a.2).lt_top, ?_⟩)).ne
      rw [edist_comm]
      exact lt_top_of_lt hb
    exact ⟨⟨b, hbx⟩, hb, Subtype.ext hby⟩

/-- **Curves of finite length lift** through local isometries of complete length spaces. -/
theorem hasCurveLifting_of_completeSpace [CompleteSpace X] (hf : IsLocalIsometry f) :
    HasCurveLifting f := by
  intro x y δ hδ hfin
  have hm : MapsTo f (finiteComponent x) (finiteComponent (f x)) := fun z hz =>
    mem_finiteComponent.2 ((hf.edist_le x z).trans_lt (mem_finiteComponent.1 hz).lt_top).ne
  have hy : y ∈ finiteComponent (f x) :=
    mem_finiteComponent.2 (hδ.edist_le.trans_lt hfin.lt_top).ne
  have : CompleteSpace (finiteComponent x) := completeSpace_iff_finiteComponent.1 ‹_› x
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨δ', h1, h2, h3⟩ := exists_isCurveJoining_subtype
    (p := ⟨f x, self_mem_finiteComponent _⟩) (q := ⟨y, hy⟩) hδ
    (hδ.source ▸ mapsTo_finiteComponent isPreconnected_Icc hδ.continuousOn h01)
  obtain ⟨γ, x', h4, h5, h6⟩ := hasCurveLifting_of_metricSpace (hf.finiteComponent_map x hm)
    ⟨x, self_mem_finiteComponent x⟩ ⟨y, hy⟩ δ' h1 (h3 ▸ hfin)
  exact ⟨fun t => γ t, x', ⟨continuous_subtype_val.comp_continuousOn h4.continuousOn,
    congrArg Subtype.val h4.source, congrArg Subtype.val h4.target⟩, congrArg Subtype.val h5,
    fun t ht => (congrArg Subtype.val (h6 ht)).trans (h2 ht)⟩

/-- A local isometry of a nonempty complete length space to a connected length space is
surjective. -/
theorem surjective_of_completeSpace [CompleteSpace X] [Nonempty X] [PreconnectedSpace Y]
    [IsLengthSpace Y] (hf : IsLocalIsometry f) : Function.Surjective f := fun y => by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨x', hx', -⟩ := (hasCurveLifting_of_completeSpace hf).exists_edist_lt
    hf.isArcwiseIsometry (x := x) (y := y) (c := ∞)
    (edist_ne_top_of_isPreconnected isPreconnected_univ (mem_univ _) (mem_univ _)).lt_top
  exact ⟨x', hx'⟩

/-- Let `f` be a surjective local isometry of a complete length space to a length space `Y`. Then
`Y` is complete. -/
theorem completeSpace_of_isLocalIsometry [CompleteSpace X] [IsLengthSpace Y]
    (hf : IsLocalIsometry f) (hs : Function.Surjective f) : CompleteSpace Y :=
  (hasCurveLifting_of_completeSpace hf).completeSpace hf.isArcwiseIsometry hs

end Curves

/-! ### Local isometries that are covering maps -/

section Covering

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompleteSpace X] [IsGeodesicSpace X]
  [IsLengthSpace Y] {f : X → Y}

/-- **Balls are mapped bijectively** if geodesics from the centre are determined by their end
points. -/
theorem bijOn_ball_of_unique_radial_geodesics (hf : IsLocalIsometry f) {r : ℝ} {p : X}
    (h : ∀ a ∈ Ico 0 r, ∀ b ∈ Ico 0 r, ∀ c₁ c₂ : ℝ → Y, IsLocalGeodesicOn c₁ (Icc 0 a) →
      IsLocalGeodesicOn c₂ (Icc 0 b) → c₁ 0 = f p → c₂ 0 = f p → c₁ a = c₂ b →
        a = b ∧ EqOn c₁ c₂ (Icc 0 a)) :
    BijOn f (Metric.ball p r) (Metric.ball (f p) r) := by
  have hf' := isMetricLocalIsometry_iff.2 hf
  have hc := hasCurveLifting_of_metricSpace hf
  have him := hc.image_eball hf.isArcwiseIsometry p (.ofReal r)
  rw [Metric.eball_ofReal, Metric.eball_ofReal] at him
  refine ⟨him ▸ mapsTo_image _ _, fun x hx x' hx' hxx' => ?_, him.ge⟩
  -- shortest paths from `p` to the points of the ball
  have key (x : X) (hx : x ∈ Metric.ball p r) : ∃ g : ℝ → X, g 0 = p ∧ g (dist p x) = x ∧
      dist p x ∈ Ico 0 r ∧ IsShortestOn g (Icc 0 (dist p x)) := by
    obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment p x
    refine ⟨_, by simp [hγ.source], ?_, ⟨dist_nonneg, Metric.mem_ball'.1 hx⟩, hγ.isShortestOn⟩
    rcases eq_or_ne p x with rfl | hne
    · simp [hγ.source]
    · rw [div_self (dist_ne_zero.2 hne), hγ.target]
  obtain ⟨g, g0, g1, ha, hg⟩ := key x hx
  obtain ⟨g', g0', g1', hb, hg'⟩ := key x' hx'
  obtain ⟨hab, he⟩ := h _ ha _ hb (f ∘ g) (f ∘ g') (hg.isLocalGeodesicOn.comp_isLocalIsometry hf)
    (hg'.isLocalGeodesicOn.comp_isLocalIsometry hf) (by simp [g0]) (by simp [g0'])
    (by simp [g1, g1', hxx'])
  rw [← hab] at hg' g1'
  rw [← g1, ← g1']
  exact hf'.eqOn_lift ha.1 hg.isLocalGeodesicOn.continuousOn hg'.isLocalGeodesicOn.continuousOn he
    (g0.trans g0'.symm) (right_mem_Icc.2 ha.1)

/-- **Local isometries of complete spaces are covering maps** (D. Burago, Y. Burago, S. Ivanov,
*A Course in Metric Geometry*, 2001, Theorem 3.4.18). Let `f` be a local isometry of a complete
geodesic space `X` to a length space `Y`. Suppose that each point `q` of `Y` has a radius `r > 0`
such that two geodesics from `q` of length less than `r` with the same end point are equal. Then `f`
is a covering map. -/
theorem isCoveringMap_of_unique_radial_geodesics (hf : IsLocalIsometry f)
    (h : ∀ q : Y, ∃ r > 0, ∀ a ∈ Ico 0 r, ∀ b ∈ Ico 0 r, ∀ c₁ c₂ : ℝ → Y,
      IsLocalGeodesicOn c₁ (Icc 0 a) → IsLocalGeodesicOn c₂ (Icc 0 b) → c₁ 0 = q → c₂ 0 = q →
        c₁ a = c₂ b → a = b ∧ EqOn c₁ c₂ (Icc 0 a)) : IsCoveringMap f := by
  have hlh := hf.isLocalHomeomorph
  have : LocallyPathConnectedSpace Y := locallyPathConnectedSpace_of_isLengthSpace
  refine .of_isLocallyInjective_of_forall_exists_section hlh.continuous hlh.isLocallyInjective
    (T2Space.isSeparatedMap f) fun q => ?_
  obtain ⟨r, hr, h⟩ := h q
  refine ⟨Metric.ball q r, Metric.ball_mem_nhds q hr, fun e he => ?_⟩
  -- a point `p` over `q` with `e ∈ ball p r`
  obtain ⟨p, rfl, hp⟩ := (hasCurveLifting_of_metricSpace hf).exists_edist_lt
    hf.isArcwiseIsometry (x := e) (y := q) (c := .ofReal r) (by
      rw [edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff hr).2 he)
  have hep : e ∈ Metric.ball p r := by
    rw [edist_dist] at hp
    exact (ENNReal.ofReal_lt_ofReal_iff hr).1 hp
  have hb := bijOn_ball_of_unique_radial_geodesics hf h
  have : Nonempty X := ⟨e⟩
  let φ : OpenPartialHomeomorph X Y := .ofContinuousOpen hb.toPartialEquiv
    hlh.continuous.continuousOn hlh.isOpenMap Metric.isOpen_ball
  have hφ : φ.target = Metric.ball (f p) r := rfl
  refine ⟨φ.symm, hφ ▸ φ.symm.continuousOn, fun y hy => φ.right_inv (hφ ▸ hy), φ.left_inv hep⟩

/-- The same for a complete locally compact length space `X` and a space `Y` in which each point has
a neighbourhood `U` such that every geodesic in `U` is the only shortest path between its end
points. -/
theorem isCoveringMap_of_isShortestOn {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompleteSpace X] [LocallyCompactSpace X] [IsLengthSpace X] [IsLengthSpace Y] {f : X → Y}
    (hf : IsLocalIsometry f)
    (h : ∀ q : Y, ∃ U ∈ 𝓝 q, ∀ a ≥ 0, ∀ c : ℝ → Y, IsLocalGeodesicOn c (Icc 0 a) →
      MapsTo c (Icc 0 a) U → IsShortestOn c (Icc 0 a) ∧ ∀ c' : ℝ → Y, IsShortestOn c' (Icc 0 a) →
        c' 0 = c 0 → c' a = c a → EqOn c' c (Icc 0 a)) : IsCoveringMap f := by
  have : IsGeodesicSpace X := isGeodesicSpace_of_completeSpace
  refine isCoveringMap_of_unique_radial_geodesics hf fun q => ?_
  obtain ⟨U, hU, h⟩ := h q
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨r, hr, fun a ha b hb c₁ c₂ h1 h2 h1' h2' hab => ?_⟩
  have key {a : ℝ} (ha : a ∈ Ico 0 r) {c : ℝ → Y} (hc : IsLocalGeodesicOn c (Icc 0 a))
      (h0 : c 0 = q) : MapsTo c (Icc 0 a) U := fun t ht => hrU <| by
    rw [Metric.mem_ball', ← h0]
    refine (hc.dist_le ordConnected_Icc (left_mem_Icc.2 ha.1) ht).trans_lt ?_
    rw [zero_sub, abs_neg, abs_of_nonneg ht.1]
    exact ht.2.trans_lt ha.2
  have hlen {a : ℝ} (ha : 0 ≤ a) {c : ℝ → Y} (hc : IsShortestOn c (Icc 0 a)) :
      dist (c 0) (c a) = a := by
    rw [hc 0 (left_mem_Icc.2 ha) a (right_mem_Icc.2 ha), zero_sub, abs_neg, abs_of_nonneg ha]
  obtain ⟨h3, -⟩ := h a ha.1 c₁ h1 (key ha h1 h1')
  obtain ⟨h5, h6⟩ := h b hb.1 c₂ h2 (key hb h2 h2')
  have hab' : a = b := by rw [← hlen ha.1 h3, ← hlen hb.1 h5, h1', h2', hab]
  subst hab'
  exact ⟨rfl, h6 c₁ h3 (h1'.trans h2'.symm) hab⟩

end Covering

end TopComb.MetricCoverings
