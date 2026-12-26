module

public import TopComb.LengthStructures.FiniteDistance

/-!
# Convex subsets of metric spaces

* `IsMetricallyConvex A`: the metric of `X` restricted to `A` is strictly intrinsic and finite
  (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Definition 3.6.5).
* `isMetricallyConvex_iff`: this holds if and only if the points of `A` have finite distances and
  are joined by shortest paths of `X` that lie in `A`; `isMetricallyConvex_iff_isGeodesicSegment`.
* `isMetricallyConvex_range`: the image of a strictly intrinsic space with finite distances under a
  distance preserving map is convex (Lemma 3.6.9).
* `IsLocallyMetricallyConvex A`: near points of `A` are joined by shortest paths of `X` in `A`
  (Definition 3.6.6). The definition is stated for all metric spaces (Exercise 3.6.7), by means of
  the lengths of curves. `IsMetricallyConvex.isLocallyMetricallyConvex`,
  `isLocallyMetricallyConvex_of_isOpen`.

A set that contains all shortest paths between its points is `LengthSpaces.IsGeodConvex`.
-/

@[expose] public section

open Set Filter TauCeti TopComb.LengthStructures
open scoped ENNReal Topology

namespace TopComb.MetricCones

variable {X : Type*} [PseudoEMetricSpace X] {A : Set X}

/-- The set `A` is **convex**: the metric restricted to `A` is strictly intrinsic and finite (D.
Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Definition 3.6.5). -/
def IsMetricallyConvex (A : Set X) : Prop :=
  IsStrictlyIntrinsic A ∧ ∀ x ∈ A, ∀ y ∈ A, edist x y ≠ ∞

/-- **Convexity by shortest paths**: a set is convex if and only if each two of its points have a
finite distance and are joined by a shortest path in the set. -/
theorem isMetricallyConvex_iff :
    IsMetricallyConvex A ↔ ∀ x ∈ A, ∀ y ∈ A, edist x y ≠ ∞ ∧
      ∃ γ : ℝ → X, IsCurveJoining γ x y ∧ MapsTo γ (Icc 0 1) A ∧
        eVariationOn γ (Icc 0 1) = edist x y := by
  constructor
  · rintro ⟨h, hf⟩ x hx y hy
    obtain ⟨γ, hγ, hl⟩ := h.exists_eVariationOn_eq ⟨x, hx⟩ ⟨y, hy⟩ (hf x hx y hy)
    exact ⟨hf x hx y hy, fun t => γ t, isCurveJoining_comp continuous_subtype_val hγ,
      fun t _ => (γ t).2, hl⟩
  · refine fun h => ⟨⟨fun x y _ => ?_⟩, fun x hx y hy => (h x hx y hy).1⟩
    obtain ⟨-, γ, hγ, hm, hl⟩ := h x x.2 y y.2
    obtain ⟨δ, hδ, -, hδl⟩ := exists_isCurveJoining_subtype hγ hm
    exact ⟨δ, hδ, hδl.trans hl⟩

/-- In a metric space with finite distances a set is convex if and only if each two of its points
are joined by a geodesic segment in the set. -/
theorem isMetricallyConvex_iff_isGeodesicSegment {X : Type*} [MetricSpace X] {A : Set X} :
    IsMetricallyConvex A ↔ ∀ x ∈ A, ∀ y ∈ A,
      ∃ γ : ℝ → X, IsGeodesicSegment γ x y ∧ MapsTo γ (Icc 0 1) A := by
  constructor
  · rintro ⟨h, -⟩ x hx y hy
    have := isStrictlyIntrinsic_iff_isGeodesicSpace.1 h
    obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment (⟨x, hx⟩ : A) ⟨y, hy⟩
    exact ⟨fun t => γ t, hγ.comp_isometry isometry_subtype_coe, fun t _ => (γ t).2⟩
  · refine fun h => isMetricallyConvex_iff.2 fun x hx y hy => ⟨edist_ne_top x y, ?_⟩
    obtain ⟨γ, hγ, hm⟩ := h x hx y hy
    exact ⟨γ, hγ.isCurveJoining, hm, hγ.eVariationOn_eq⟩

/-- **The image of a distance preserving map is convex** if the source is strictly intrinsic and has
finite distances (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Lemma
3.6.9). -/
theorem isMetricallyConvex_range {Y : Type*} [PseudoEMetricSpace Y] [IsStrictlyIntrinsic Y]
    (hf : ∀ x y : Y, edist x y ≠ ∞) {f : Y → X} (h : Isometry f) :
    IsMetricallyConvex (range f) := by
  rw [isMetricallyConvex_iff]
  rintro - ⟨x, rfl⟩ - ⟨y, rfl⟩
  obtain ⟨γ, hγ, hl⟩ := IsStrictlyIntrinsic.exists_eVariationOn_eq x y (hf x y)
  exact ⟨by rw [h.edist_eq]; exact hf x y, f ∘ γ, isCurveJoining_comp h.continuous hγ,
    fun t _ => mem_range_self _, by rw [eVariationOn_comp_isometry h, hl, h.edist_eq]⟩

/-- The image of a geodesic space under a distance preserving map is convex. -/
theorem isMetricallyConvex_range_of_isGeodesicSpace {Y : Type*} [MetricSpace Y] [IsGeodesicSpace Y]
    {f : Y → X} (h : Isometry f) : IsMetricallyConvex (range f) :=
  have := isStrictlyIntrinsic_iff_isGeodesicSpace.2 ‹IsGeodesicSpace Y›
  isMetricallyConvex_range edist_ne_top h

theorem isMetricallyConvex_univ [IsStrictlyIntrinsic X] (hf : ∀ x y : X, edist x y ≠ ∞) :
    IsMetricallyConvex (univ : Set X) := by
  simpa using isMetricallyConvex_range hf isometry_id

/-- The set `A` is **locally convex**: every point of `A` has a neighbourhood `U` in `A` such that
any two points of `U` are joined in `A` by a curve whose length is their distance in `X`. If `X` is
strictly intrinsic, these are the shortest paths of `X` (D. Burago, Y. Burago, S. Ivanov, *A Course
in Metric Geometry*, 2001, Definition 3.6.6). The definition makes sense in every metric space
(Exercise 3.6.7). -/
def IsLocallyMetricallyConvex (A : Set X) : Prop :=
  ∀ x ∈ A, ∃ U ∈ 𝓝[A] x, ∀ y ∈ U ∩ A, ∀ z ∈ U ∩ A,
    ∃ γ : ℝ → X, IsCurveJoining γ y z ∧ MapsTo γ (Icc 0 1) A ∧ eVariationOn γ (Icc 0 1) = edist y z

/-- Convex sets are locally convex. -/
theorem IsMetricallyConvex.isLocallyMetricallyConvex (h : IsMetricallyConvex A) :
    IsLocallyMetricallyConvex A := fun _ _ =>
  ⟨univ, univ_mem, fun y hy z hz => (isMetricallyConvex_iff.1 h y hy.2 z hz.2).2⟩

/-- Open sets of a strictly intrinsic space are locally convex. -/
theorem isLocallyMetricallyConvex_of_isOpen [IsStrictlyIntrinsic X] (hA : IsOpen A) :
    IsLocallyMetricallyConvex A := fun x hx => by
  obtain ⟨ε, hε, hεA⟩ := EMetric.mem_nhds_iff.1 (hA.mem_nhds hx)
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ : ℝ≥0∞, 0 < δ ∧ δ + δ + δ < ε := by
    obtain ⟨δ, hδ, hδ'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
    refine ⟨δ / 3, ENNReal.div_pos hδ.ne' (by simp), ?_⟩
    rwa [ENNReal.add_thirds]
  refine ⟨Metric.eball x δ, mem_nhdsWithin_of_mem_nhds (Metric.eball_mem_nhds x hδ), ?_⟩
  rintro y ⟨hy, -⟩ z ⟨hz, -⟩
  rw [Metric.mem_eball] at hy hz
  have hyz : edist y z < δ + δ := by
    refine (edist_triangle_right y z x).trans_lt (ENNReal.add_lt_add hy hz)
  obtain ⟨γ, hγ, hl⟩ := IsStrictlyIntrinsic.exists_eVariationOn_eq y z hyz.ne_top
  refine ⟨γ, hγ, fun t ht => hεA ?_, hl⟩
  have h1 : edist (γ t) y ≤ edist y z := by
    rw [← hl, ← hγ.source]
    exact eVariationOn.edist_le γ ht (left_mem_Icc.2 zero_le_one)
  rw [Metric.mem_eball]
  calc edist (γ t) x ≤ edist (γ t) y + edist y x := edist_triangle _ _ _
    _ ≤ (δ + δ) + δ := add_le_add (h1.trans hyz.le) hy.le
    _ < ε := hδ'

/-- An isometry preserves local convexity of images: the image of a locally convex set under a
bijective isometry is locally convex. -/
theorem IsLocallyMetricallyConvex.image {Y : Type*} [PseudoEMetricSpace Y]
    (h : IsLocallyMetricallyConvex A) (e : X ≃ᵢ Y) : IsLocallyMetricallyConvex (e '' A) := by
  rintro - ⟨x, hx, rfl⟩
  obtain ⟨U, hU, hUA⟩ := h x hx
  refine ⟨e '' U, ?_, ?_⟩
  · have := image_mem_map (m := e) hU
    rwa [← e.coe_toHomeomorph, e.toHomeomorph.isEmbedding.map_nhdsWithin_eq] at this
  · rintro - ⟨⟨y, hy, rfl⟩, y', hy', h1⟩ - ⟨⟨z, hz, rfl⟩, z', hz', h2⟩
    obtain rfl := e.injective h1
    obtain rfl := e.injective h2
    obtain ⟨γ, hγ, hm, hl⟩ := hUA y' ⟨hy, hy'⟩ z' ⟨hz, hz'⟩
    exact ⟨e ∘ γ, isCurveJoining_comp e.continuous hγ, fun t ht => mem_image_of_mem e (hm ht),
      by rw [eVariationOn_comp_isometry e.isometry, hl, e.edist_eq]⟩

end TopComb.MetricCones
