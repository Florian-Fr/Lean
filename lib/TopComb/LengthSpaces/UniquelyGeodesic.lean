module

public import TopComb.GromovHyperbolic.Segments
public import TopComb.LengthSpaces.Geodesics
public import TauCeti.Topology.MetricSpace.CATZero
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.ProperSpace
import TopComb.LengthSpaces.Hadamard
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Uniquely geodesic spaces

A metric space is *uniquely geodesic* if any two points `x`, `y` are joined by exactly one segment
`[xy]`, and `[xy]` depends continuously on `x` and `y` in the Hausdorff metric
(`IsUniquelyGeodesic`). A segment is the image of a shortest path (`GromovHyperbolic.IsSegment`).
The definition follows S. Ivanov, *On Helly's theorem in geodesic spaces*, arXiv:1401.6654.

* `isUniquelyGeodesic_iff`: if segments are unique, their continuous dependence in the Hausdorff
  metric is the same as the continuity of `(x, y, t) ↦ γ_{xy}(t)`, where `γ_{xy}` is the
  parametrization of `[xy]` on `[0, 1]` proportional to arc length.
* `isUniquelyGeodesic_of_properSpace`: in a proper space with unique segments the continuous
  dependence is automatic.
* `isUniquelyGeodesic_of_isCATZeroSpace`: CAT(0) spaces are uniquely geodesic.
* `isGeodConvex_iff_forall_isSegment`: a set in a geodesic space is geodesically convex if and only
  if it contains all segments with end points in it.
* `IsUniquelyGeodesic.contractibleSpace`: a nonempty convex set is contractible.
-/

@[expose] public section

open Set Filter Metric TauCeti TopComb.GromovHyperbolic
open scoped Topology unitInterval

namespace TopComb.LengthSpaces

variable {X : Type*} [MetricSpace X]

variable (X) in
/-- A metric space is **uniquely geodesic** if any two points `x`, `y` are the end points of exactly
one segment, and this segment depends continuously on `x` and `y` in the Hausdorff metric. This is
the definition of arXiv:1401.6654, which does not name the metric; by `isUniquelyGeodesic_iff` the
continuity of the parametrizations is an equivalent condition. -/
structure IsUniquelyGeodesic : Prop where
  /-- There is exactly one segment between two points. -/
  existsUnique_isSegment (x y : X) : ∃! S : Set X, IsSegment S x y
  /-- The segment depends continuously on its end points. -/
  exists_hausdorffDist_lt (x y : X) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ x' y' : X,
    dist x' x < δ → dist y' y < δ → ∀ S S' : Set X, IsSegment S x y → IsSegment S' x' y' →
      hausdorffDist S' S < ε

/-- The distance of two points of a geodesic segment is the difference of their distances from the
first end point. -/
private theorem dist_apply_apply_eq {x y : X} {γ : ℝ → X} (hγ : IsGeodesicSegment γ x y) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (γ s) (γ t) = |s * dist x y - t * dist x y| := by
  rw [hγ.dist_eq s hs t ht, ← sub_mul, abs_mul, abs_of_nonneg (dist_nonneg (x := x) (y := y))]

/-- If there is only one segment from `x` to `y`, there is only one geodesic segment from `x` to `y`
parametrized on `[0, 1]`. -/
theorem eqOn_of_existsUnique_isSegment {x y : X} (h : ∃! S : Set X, IsSegment S x y) {γ η : ℝ → X}
    (hγ : IsGeodesicSegment γ x y) (hη : IsGeodesicSegment η x y) : EqOn γ η (Icc 0 1) := by
  intro t ht
  obtain ⟨s, hs, hst⟩ : γ t ∈ η '' Icc 0 1 :=
    h.unique hγ.isSegment hη.isSegment ▸ mem_image_of_mem γ ht
  have h1 := hη.dist_source_apply hs
  rw [hst, hγ.dist_source_apply ht] at h1
  rw [← hst, ← dist_eq_zero, dist_apply_apply_eq hη hs ht, h1, sub_self, abs_zero]

theorem IsUniquelyGeodesic.isGeodesicSpace (h : IsUniquelyGeodesic X) : IsGeodesicSpace X where
  exists_isGeodesicSegment x y :=
    let ⟨_, γ, hγ, _⟩ := (h.existsUnique_isSegment x y).exists
    ⟨γ, hγ⟩

/-- Segments at small Hausdorff distance have parametrizations that are close to each other. -/
theorem dist_apply_apply_le_of_hausdorffDist_lt {x y x' y' : X} {γ η : ℝ → X}
    (hγ : IsGeodesicSegment γ x y) (hη : IsGeodesicSegment η x' y') {ε : ℝ}
    (h : hausdorffDist (η '' Icc 0 1) (γ '' Icc 0 1) < ε) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (η s) (γ t) ≤ 2 * ε + dist x' x + |s * dist x' y' - t * dist x y| := by
  obtain ⟨_, ⟨r, hr, rfl⟩, h1⟩ := exists_dist_lt_of_hausdorffDist_lt (mem_image_of_mem η hs) h
    (hausdorffEDist_ne_top_of_nonempty_of_bounded hη.isSegment.nonempty hγ.isSegment.nonempty
      hη.isSegment.isCompact.isBounded hγ.isSegment.isCompact.isBounded)
  have h2 := dist_apply_apply_eq hγ hr ht
  have h3 : |r * dist x y - s * dist x' y'| ≤ dist x' x + ε := by
    rw [← hγ.dist_source_apply hr, ← hη.dist_source_apply hs, abs_le]
    constructor
    · linarith [dist_triangle4 x' x (γ r) (η s), dist_comm (η s) (γ r)]
    · linarith [dist_triangle4 x x' (η s) (γ r), dist_comm x x']
  linarith [dist_triangle (η s) (γ r) (γ t),
    abs_sub_le (r * dist x y) (s * dist x' y') (t * dist x y)]

/-- In a uniquely geodesic space the points of the segments depend continuously on the end points
and on the parameter. -/
theorem IsUniquelyGeodesic.continuous (h : IsUniquelyGeodesic X) {G : X → X → ℝ → X}
    (hG : ∀ x y, IsGeodesicSegment (G x y) x y) :
    Continuous fun q : X × X × I => G q.1 q.2.1 q.2.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨x, y, t⟩ => Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, H⟩ := h.exists_hausdorffDist_lt x y (ε := ε / 4) (by positivity)
  have c1 : Tendsto (fun q : X × X × I => dist q.1 x) (𝓝 (x, y, t)) (𝓝 0) := by
    simpa using ((by fun_prop : Continuous fun q : X × X × I => dist q.1 x).tendsto (x, y, t))
  have c2 : Tendsto (fun q : X × X × I => dist q.2.1 y) (𝓝 (x, y, t)) (𝓝 0) := by
    simpa using ((by fun_prop : Continuous fun q : X × X × I => dist q.2.1 y).tendsto (x, y, t))
  have c3 : Tendsto (fun q : X × X × I => |(q.2.2 : ℝ) * dist q.1 q.2.1 - t * dist x y|)
      (𝓝 (x, y, t)) (𝓝 0) := by
    simpa using ((by fun_prop : Continuous fun q : X × X × I =>
      |(q.2.2 : ℝ) * dist q.1 q.2.1 - t * dist x y|).tendsto (x, y, t))
  filter_upwards [c1.eventually_lt_const hδ, c2.eventually_lt_const hδ,
    c1.eventually_lt_const (show 0 < ε / 4 by positivity),
    c3.eventually_lt_const (show 0 < ε / 4 by positivity)] with q h1 h2 h3 h4
  have := dist_apply_apply_le_of_hausdorffDist_lt (hG x y) (hG q.1 q.2.1)
    (H _ _ h1 h2 _ _ (hG x y).isSegment (hG q.1 q.2.1).isSegment) q.2.2.2 t.2
  linarith

/-- If segments are unique and their parametrizations on `[0, 1]` depend continuously on the end
points and the parameter, the space is uniquely geodesic. -/
theorem isUniquelyGeodesic_of_continuous (hu : ∀ x y : X, ∃! S : Set X, IsSegment S x y)
    {G : X → X → ℝ → X} (hG : ∀ x y, IsGeodesicSegment (G x y) x y)
    (hc : Continuous fun q : X × X × I => G q.1 q.2.1 q.2.2) : IsUniquelyGeodesic X where
  existsUnique_isSegment := hu
  exists_hausdorffDist_lt x y ε hε := by
    let Φ : C(X × X, C(I, X)) :=
      ContinuousMap.curry ⟨fun q : (X × X) × I => G q.1.1 q.1.2 q.2,
        hc.comp (by fun_prop : Continuous fun q : (X × X) × I => (q.1.1, q.1.2, q.2))⟩
    obtain ⟨δ, hδ, H⟩ := Metric.continuous_iff.1 Φ.continuous (x, y) (ε / 2) (by positivity)
    refine ⟨δ, hδ, fun x' y' hx hy S S' hS hS' => ?_⟩
    have h1 : ∀ t ∈ Icc (0 : ℝ) 1, dist (G x' y' t) (G x y t) ≤ ε / 2 := fun t ht =>
      (ContinuousMap.dist_apply_le_dist (f := Φ (x', y')) (g := Φ (x, y)) ⟨t, ht⟩).trans
        (H (x', y') (max_lt hx hy)).le
    rw [(hu x y).unique hS (hG x y).isSegment, (hu x' y').unique hS' (hG x' y').isSegment]
    refine (hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_).trans_lt (half_lt_self hε)
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨_, mem_image_of_mem _ ht, h1 t ht⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨_, mem_image_of_mem _ ht, dist_comm _ (G x' y' t) ▸ h1 t ht⟩

/-- **Two forms of the continuous dependence.** A space is uniquely geodesic if and only if segments
are unique and the points `γ_{xy}(t)` of their parametrizations on `[0, 1]`, proportional to arc
length, depend continuously on `(x, y, t)`. -/
theorem isUniquelyGeodesic_iff : IsUniquelyGeodesic X ↔
    (∀ x y : X, ∃! S : Set X, IsSegment S x y) ∧ ∃ G : X → X → ℝ → X,
      (∀ x y, IsGeodesicSegment (G x y) x y) ∧
      Continuous fun q : X × X × I => G q.1 q.2.1 q.2.2 := by
  refine ⟨fun h => ⟨h.existsUnique_isSegment, ?_⟩, fun ⟨hu, G, hG, hc⟩ =>
    isUniquelyGeodesic_of_continuous hu hG hc⟩
  choose G hG using h.isGeodesicSpace.exists_isGeodesicSegment
  exact ⟨G, hG, h.continuous hG⟩

/-- **In a proper space with unique segments the segments depend continuously on their end points**
(a remark in the introduction of arXiv:1401.6654). -/
theorem isUniquelyGeodesic_of_properSpace [ProperSpace X]
    (hu : ∀ x y : X, ∃! S : Set X, IsSegment S x y) : IsUniquelyGeodesic X := by
  have : IsGeodesicSpace X := ⟨fun x y => let ⟨_, γ, hγ, _⟩ := (hu x y).exists; ⟨γ, hγ⟩⟩
  choose G hG using IsGeodesicSpace.exists_isGeodesicSegment (X := X)
  refine isUniquelyGeodesic_of_continuous hu hG (continuous_iff_continuousAt.2 ?_)
  rintro ⟨x, y, t⟩
  refine tendsto_iff_ultrafilter _ _ _ |>.2 fun U hU => ?_
  have c1 : Tendsto (fun q : X × X × I => (q.2.2 : ℝ) * dist q.1 q.2.1) U (𝓝 (t * dist x y)) :=
    ((by fun_prop : Continuous fun q : X × X × I => (q.2.2 : ℝ) * dist q.1 q.2.1).tendsto
      (x, y, t)).mono_left hU
  have c2 : Tendsto (fun q : X × X × I => (1 - (q.2.2 : ℝ)) * dist q.1 q.2.1) U
      (𝓝 ((1 - t) * dist x y)) :=
    ((by fun_prop : Continuous fun q : X × X × I => (1 - (q.2.2 : ℝ)) * dist q.1 q.2.1).tendsto
      (x, y, t)).mono_left hU
  have c3 : Tendsto (fun q : X × X × I => q.1) U (𝓝 x) := (continuous_fst.tendsto _).mono_left hU
  have c4 : Tendsto (fun q : X × X × I => q.2.1) U (𝓝 y) :=
    ((continuous_fst.comp continuous_snd).tendsto (x, y, t)).mono_left hU
  -- the points stay in a ball, which is compact
  have hb : ∀ᶠ q : X × X × I in U, G q.1 q.2.1 q.2.2 ∈ closedBall x (t * dist x y + 2) := by
    filter_upwards [c1.eventually_lt_const (lt_add_one _), Metric.tendsto_nhds.1 c3 1 one_pos]
      with q h1 h2
    rw [mem_closedBall']
    linarith [dist_triangle x q.1 (G q.1 q.2.1 q.2.2), dist_comm x q.1,
      (hG q.1 q.2.1).dist_source_apply q.2.2.2]
  obtain ⟨m, -, hm⟩ := isCompact_iff_ultrafilter_le_nhds'.1
    (isCompact_closedBall x (t * dist x y + 2)) (U.map fun q : X × X × I => G q.1 q.2.1 q.2.2) hb
  have hm : Tendsto (fun q : X × X × I => G q.1 q.2.1 q.2.2) U (𝓝 m) := hm
  -- the limit has the distances of the point `G x y t` from `x` and `y`
  have h1 : dist x m = t * dist x y := tendsto_nhds_unique
    ((c3.dist hm).congr fun q : X × X × I => (hG q.1 q.2.1).dist_source_apply q.2.2.2) c1
  have h2 : dist m y = (1 - t) * dist x y := tendsto_nhds_unique
    ((hm.dist c4).congr fun q : X × X × I => (hG q.1 q.2.1).dist_apply_target q.2.2.2) c2
  obtain ⟨τ, hτ, s, hs, rfl⟩ := exists_isGeodesicSegment_apply_eq (x := x) (y := y) (m := m)
    (by rw [h1, h2]; ring)
  rw [hτ.dist_source_apply hs] at h1
  have h3 : τ s = G x y t := by
    rw [← eqOn_of_existsUnique_isSegment (hu x y) hτ (hG x y) t.2, ← dist_eq_zero,
      dist_apply_apply_eq hτ hs t.2, h1, sub_self, abs_zero]
  rwa [h3] at hm

/-- **CAT(0) spaces are uniquely geodesic**, also without completeness and local compactness. This
is an example in arXiv:1401.6654. -/
theorem isUniquelyGeodesic_of_isCATZeroSpace [IsCATZeroSpace X] : IsUniquelyGeodesic X where
  existsUnique_isSegment x y := by
    obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment x y
    refine ⟨_, hγ.isSegment, ?_⟩
    rintro _ ⟨η, hη, rfl⟩
    exact image_congr fun t ht => dist_le_zero.1 (by simpa using dist_apply_apply_le hη hγ ht)
  exists_hausdorffDist_lt x y ε hε := by
    refine ⟨ε / 3, by positivity, ?_⟩
    rintro x' y' hx hy _ _ ⟨γ, hγ, rfl⟩ ⟨η, hη, rfl⟩
    have h1 : ∀ t ∈ Icc (0 : ℝ) 1, dist (η t) (γ t) ≤ ε / 3 + ε / 3 := fun t ht =>
      (dist_apply_apply_le hη hγ ht).trans (add_le_add
        ((mul_le_of_le_one_left dist_nonneg (by linarith [ht.1])).trans hx.le)
        ((mul_le_of_le_one_left dist_nonneg ht.2).trans hy.le))
    refine (hausdorffDist_le_of_mem_dist (r := ε / 3 + ε / 3) (by positivity) ?_ ?_).trans_lt
      (by linarith)
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨_, mem_image_of_mem _ ht, h1 t ht⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨_, mem_image_of_mem _ ht, dist_comm _ (η t) ▸ h1 t ht⟩

/-- **Convex sets.** In a geodesic space a set is geodesically convex if and only if it contains all
segments with end points in it. -/
theorem isGeodConvex_iff_forall_isSegment [IsGeodesicSpace X] {C : Set X} :
    IsGeodConvex C ↔ ∀ x ∈ C, ∀ y ∈ C, ∀ S : Set X, IsSegment S x y → S ⊆ C := by
  refine ⟨fun h x hx y hy S hS m hm => h hx hy (hS.dist_add_dist hm), fun h x hx y hy m hm => ?_⟩
  obtain ⟨τ, hτ, t, ht, rfl⟩ := exists_isGeodesicSegment_apply_eq hm
  exact h x hx y hy _ hτ.isSegment (mem_image_of_mem _ ht)

/-- **Nonempty convex sets in a uniquely geodesic space are contractible** (arXiv:1401.6654, proof
of Theorem 1.1). -/
theorem IsUniquelyGeodesic.contractibleSpace (h : IsUniquelyGeodesic X) {C : Set X}
    (hC : IsGeodConvex C) (hne : C.Nonempty) : ContractibleSpace C := by
  obtain ⟨p, hp⟩ := hne
  choose G hG using h.isGeodesicSpace.exists_isGeodesicSegment
  let F : C(I × C, C) :=
    ⟨fun q => ⟨G p q.2 q.1, hC.apply_mem (hG p q.2) hp q.2.2 q.1.2⟩,
      ((h.continuous hG).comp (by fun_prop : Continuous fun q : I × C =>
        (p, (q.2 : X), q.1))).subtype_mk _⟩
  refine (contractible_iff_id_nullhomotopic C).2 ⟨⟨p, hp⟩, ⟨({
    toFun := F
    continuous_toFun := F.continuous
    map_zero_left := fun x => Subtype.ext (hG p x).source
    map_one_left := fun x => Subtype.ext (hG p x).target } :
      (ContinuousMap.const C ⟨p, hp⟩).Homotopy (ContinuousMap.id C)).symm⟩⟩

end TopComb.LengthSpaces
