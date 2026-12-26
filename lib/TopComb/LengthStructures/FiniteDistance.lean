module

public import TauCeti.Topology.MetricSpace.Length
public import TauCeti.Topology.EMetricSpace.Component
public import Mathlib.Topology.Connected.LocallyPathConnected
import TauCeti.Topology.EMetricSpace.BoundedVariation
import TauCeti.Topology.MetricSpace.Arclength.Basic
import TauCeti.Topology.MetricSpace.Length.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Length spaces with infinite distances and their components of finiteness

The points at finite distance from a point `x` of an extended metric space form an open and closed
set, the component of finiteness `finiteComponent x` of `x`, which is a metric space. This file
relates properties of an extended metric space to properties of its components of finiteness, so
that theorems on metric spaces apply to points at finite distance in an extended metric space.

An extended metric space is *strictly intrinsic* (`IsStrictlyIntrinsic`) if any two points at finite
distance are joined by a curve whose length is their distance.

## Main results

* `isLengthSpace_iff_finiteComponent`: a space is a length space if and only if its components of
  finiteness are length spaces.
* `isStrictlyIntrinsic_iff_isGeodesicSpace`: a metric space is strictly intrinsic if and only if it
  is a geodesic space.
* `isStrictlyIntrinsic_iff_finiteComponent`: an extended metric space is strictly intrinsic if and
  only if its components of finiteness are geodesic spaces.
* `IsStrictlyIntrinsic.exists_constant_speed`, `IsStrictlyIntrinsic.exists_unit_speed`,
  `exists_lipschitzOnWith`: shortest curves and nearly shortest curves with good parametrizations.
* `connectedComponent_eq_finiteComponent`, `pathComponent_eq_finiteComponent`: in a length space
  the components of finiteness are the components and the path components.
* `isPathConnected_eball`, `locallyPathConnectedSpace_of_isLengthSpace`: balls of a length space are
  path connected, and length spaces are locally path connected.
* `completeSpace_iff_finiteComponent`, `metricSpaceOfPreconnectedSpace`: completeness on components,
  and the metric of a connected extended metric space.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Sections 2.1 and 2.4.
-/

@[expose] public section

open Set Filter TauCeti
open scoped Topology ENNReal NNReal

namespace TopComb.LengthStructures

/-! ### Isometries -/

section Isometry

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {γ : ℝ → X}

/-- An isometry does not change the length of a curve. -/
theorem eVariationOn_comp_isometry {f : X → Y} (hf : Isometry f) (γ : ℝ → X) (s : Set ℝ) :
    eVariationOn (f ∘ γ) s = eVariationOn γ s := by
  simp only [eVariationOn, Function.comp_apply, hf.edist_eq]

theorem isCurveJoining_comp {f : X → Y} (hf : Continuous f) {x y : X} (hγ : IsCurveJoining γ x y) :
    IsCurveJoining (f ∘ γ) (f x) (f y) :=
  ⟨hf.comp_continuousOn hγ.continuousOn, congrArg f hγ.source, congrArg f hγ.target⟩

/-- A space isometric to a length space is a length space. -/
theorem isLengthSpace_of_isometryEquiv [IsLengthSpace Y] (e : X ≃ᵢ Y) : IsLengthSpace X := by
  refine IsLengthSpace.of_exists_eVariationOn_lt fun x y c hc => ?_
  obtain ⟨γ, hγ, h⟩ := IsLengthSpace.exists_eVariationOn_lt ((e.edist_eq x y).trans_lt hc)
  refine ⟨e.symm ∘ γ, by simpa using isCurveJoining_comp e.symm.continuous hγ, ?_⟩
  rwa [eVariationOn_comp_isometry e.symm.isometry]

end Isometry

/-! ### Components of finiteness -/

section Component

variable {X : Type*} [PseudoEMetricSpace X] {x y z : X}

/-- The **component of finiteness** of `x`: the set of points at finite distance from `x`. As a
subtype it is a (pseudo)metric space, by `TauCeti.instPseudoMetricSpaceEBallTop` and
`TauCeti.instMetricSpaceEBallTop`. -/
abbrev finiteComponent (x : X) : Set X := Metric.eball x ∞

theorem mem_finiteComponent : y ∈ finiteComponent x ↔ edist x y ≠ ∞ := by
  rw [Metric.mem_eball, edist_comm, lt_top_iff_ne_top]

theorem self_mem_finiteComponent (x : X) : x ∈ finiteComponent x := by
  simp

theorem edist_ne_top_of_mem_finiteComponent (hy : y ∈ finiteComponent x)
    (hz : z ∈ finiteComponent x) : edist y z ≠ ∞ := by
  rw [mem_finiteComponent, edist_comm] at hy
  rw [mem_finiteComponent] at hz
  exact ((edist_triangle y x z).trans_lt (ENNReal.add_lt_top.2 ⟨hy.lt_top, hz.lt_top⟩)).ne

/-- The components of finiteness of two points at finite distance are equal. -/
theorem finiteComponent_eq (h : edist x y ≠ ∞) : finiteComponent x = finiteComponent y :=
  eball_top_eq_of_edist_ne_top h

theorem isClopen_finiteComponent (x : X) : IsClopen (finiteComponent x) :=
  Metric.isClopen_eball_top

/-- The extended distance in a component of finiteness is the one of the space. -/
theorem edist_finiteComponent (p q : finiteComponent x) :
    edist p q = edist (p : X) (q : X) := rfl

/-- The distance in a component of finiteness is the real number given by the extended distance. -/
theorem dist_finiteComponent {X : Type*} [EMetricSpace X] {x : X} (p q : finiteComponent x) :
    dist p q = (edist (p : X) (q : X)).toReal := by
  rw [dist_edist]
  rfl

/-- Points of a connected set have finite distance. -/
theorem edist_ne_top_of_isPreconnected {s : Set X} (hs : IsPreconnected s) (hx : x ∈ s)
    (hy : y ∈ s) : edist x y ≠ ∞ :=
  mem_finiteComponent.1 <|
    hs.subset_isClopen (isClopen_finiteComponent x) ⟨x, hx, self_mem_finiteComponent x⟩ hy

/-- The distances of a connected extended metric space are finite, so it is a metric space with the
same extended distance and the same topology. -/
@[reducible]
noncomputable def metricSpaceOfPreconnectedSpace (X : Type*) [EMetricSpace X]
    [PreconnectedSpace X] : MetricSpace X :=
  EMetricSpace.toMetricSpace fun x y =>
    edist_ne_top_of_isPreconnected isPreconnected_univ (mem_univ x) (mem_univ y)

/-- An extended metric space is complete if and only if its components of finiteness are. -/
theorem completeSpace_iff_finiteComponent :
    CompleteSpace X ↔ ∀ x : X, CompleteSpace (finiteComponent x) := by
  refine ⟨fun _ x => inferInstance, fun h => ⟨fun {f} hf => ?_⟩⟩
  -- A Cauchy filter contains a set of finite diameter, so it lives on one component.
  obtain ⟨s, hs, hs'⟩ := (EMetric.cauchy_iff.1 hf).2 1 one_pos
  have : f.NeBot := hf.1
  obtain ⟨x, hx⟩ := Filter.nonempty_of_mem hs
  have hsub : s ⊆ finiteComponent x := fun y hy =>
    mem_finiteComponent.2 ((hs' x hx y hy).trans ENNReal.one_lt_top).ne
  have hc : IsComplete (finiteComponent x) := completeSpace_coe_iff_isComplete.1 (h x)
  obtain ⟨y, -, hy⟩ := hc f hf (le_principal_iff.2 (mem_of_superset hs hsub))
  exact ⟨y, hy⟩

end Component

/-! ### Curves in components of finiteness -/

section Curves

variable {X : Type*} [PseudoEMetricSpace X] {γ : ℝ → X} {x y z : X}

/-- The distances from a point of a curve to its two ends add up to at most the length. -/
theorem edist_add_edist_le_eVariationOn {a b t : ℝ} (ht : t ∈ Icc a b) :
    edist (γ a) (γ t) + edist (γ t) (γ b) ≤ eVariationOn γ (Icc a b) := by
  rw [← inter_self (Icc a b), ← eVariationOn.Icc_add_Icc γ ht.1 ht.2 ht]
  refine add_le_add (eVariationOn.edist_le γ ?_ ?_) (eVariationOn.edist_le γ ?_ ?_)
  · exact ⟨left_mem_Icc.2 (ht.1.trans ht.2), left_mem_Icc.2 ht.1⟩
  · exact ⟨ht, right_mem_Icc.2 ht.1⟩
  · exact ⟨ht, left_mem_Icc.2 ht.2⟩
  · exact ⟨right_mem_Icc.2 (ht.1.trans ht.2), right_mem_Icc.2 ht.2⟩

/-- A continuous curve stays in the component of finiteness of each of its points. -/
theorem mapsTo_finiteComponent {s : Set ℝ} (hs : IsPreconnected s) (hγ : ContinuousOn γ s) {t : ℝ}
    (ht : t ∈ s) : MapsTo γ s (finiteComponent (γ t)) := fun _ hu =>
  mem_finiteComponent.2 <| edist_ne_top_of_isPreconnected (hs.image γ hγ) (mem_image_of_mem γ ht)
    (mem_image_of_mem γ hu)

/-- A curve in `X` that stays in the set `A` is a curve in `A` of the same length. -/
theorem exists_isCurveJoining_subtype {A : Set X} {p q : A} (hγ : IsCurveJoining γ (p : X) (q : X))
    (h : MapsTo γ (Icc 0 1) A) :
    ∃ δ : ℝ → A, IsCurveJoining δ p q ∧ EqOn (fun t => (δ t : X)) γ (Icc 0 1) ∧
      eVariationOn δ (Icc 0 1) = eVariationOn γ (Icc 0 1) := by
  classical
  let δ : ℝ → A := fun t => if ht : t ∈ Icc (0 : ℝ) 1 then ⟨γ t, h ht⟩ else p
  have hδ : EqOn (fun t => (δ t : X)) γ (Icc 0 1) := fun t ht => by simp only [δ, dite_eq_left ht]
  refine ⟨δ, ⟨?_, ?_, ?_⟩, hδ, eVariationOn.eq_of_eqOn (f := fun t => (δ t : X)) hδ⟩
  · exact continuousOn_iff_continuous_domRestrict.2 <| Continuous.subtype_mk
      (f := fun t : Icc (0 : ℝ) 1 => γ t) hγ.continuousOn.domRestrict (fun t => h t.2) |>.congr
        fun t => Subtype.ext (hδ t.2).symm
  · exact Subtype.ext ((hδ (left_mem_Icc.2 zero_le_one)).trans hγ.source)
  · exact Subtype.ext ((hδ (right_mem_Icc.2 zero_le_one)).trans hγ.target)

/-- The curves between two points of a component of finiteness are the curves in the component, with
the same length. -/
theorem exists_isCurveJoining_finiteComponent_iff (p q : finiteComponent x)
    {P : ℝ≥0∞ → Prop} :
    (∃ γ : ℝ → finiteComponent x, IsCurveJoining γ p q ∧ P (eVariationOn γ (Icc 0 1))) ↔
      ∃ γ : ℝ → X, IsCurveJoining γ (p : X) (q : X) ∧ P (eVariationOn γ (Icc 0 1)) := by
  constructor
  · rintro ⟨γ, hγ, h⟩
    exact ⟨fun t => γ t, ⟨continuous_subtype_val.comp_continuousOn hγ.continuousOn,
      congrArg _ hγ.source, congrArg _ hγ.target⟩, h⟩
  · rintro ⟨γ, hγ, h⟩
    have hmem : MapsTo γ (Icc 0 1) (finiteComponent x) := by
      have h1 := mapsTo_finiteComponent isPreconnected_Icc hγ.continuousOn
        (left_mem_Icc.2 zero_le_one)
      rwa [hγ.source, ← finiteComponent_eq (mem_finiteComponent.1 p.2)] at h1
    obtain ⟨δ, hδ, -, hvar⟩ := exists_isCurveJoining_subtype hγ hmem
    exact ⟨δ, hδ, hvar ▸ h⟩

/-- **Length spaces and components of finiteness.** An extended metric space is a length space if
and only if each component of finiteness is a length space. -/
theorem isLengthSpace_iff_finiteComponent :
    IsLengthSpace X ↔ ∀ x : X, IsLengthSpace (finiteComponent x) := by
  constructor
  · intro _ x
    refine IsLengthSpace.of_exists_eVariationOn_lt fun p q c hc => ?_
    exact (exists_isCurveJoining_finiteComponent_iff p q (P := (· < c))).2
      (IsLengthSpace.exists_eVariationOn_lt hc)
  · intro h
    refine IsLengthSpace.of_exists_eVariationOn_lt fun x y c hc => ?_
    have hy : y ∈ finiteComponent x := mem_finiteComponent.2 (hc.trans_le le_top).ne
    have := h x
    exact (exists_isCurveJoining_finiteComponent_iff ⟨x, self_mem_finiteComponent x⟩ ⟨y, hy⟩
      (P := (· < c))).1 (IsLengthSpace.exists_eVariationOn_lt hc)

instance instIsLengthSpaceFiniteComponent [IsLengthSpace X] (x : X) :
    IsLengthSpace (finiteComponent x) :=
  isLengthSpace_iff_finiteComponent.1 ‹_› x

end Curves

/-! ### Strictly intrinsic spaces -/

section StrictlyIntrinsic

/-- An extended metric space is **strictly intrinsic** if any two points at finite distance are
joined by a shortest path, that is, by a curve whose length is their distance (D. Burago,
Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Definition 2.1.10). A metric space is
strictly intrinsic if and only if it is a geodesic space
(`isStrictlyIntrinsic_iff_isGeodesicSpace`). -/
class IsStrictlyIntrinsic (X : Type*) [PseudoEMetricSpace X] : Prop where
  /-- Points at finite distance are joined by a curve whose length is their distance. -/
  exists_eVariationOn_eq (x y : X) (h : edist x y ≠ ∞) :
    ∃ γ : ℝ → X, IsCurveJoining γ x y ∧ eVariationOn γ (Icc 0 1) = edist x y

/-- A strictly intrinsic space is a length space. -/
instance IsStrictlyIntrinsic.toIsLengthSpace {X : Type*} [PseudoEMetricSpace X]
    [IsStrictlyIntrinsic X] : IsLengthSpace X := by
  refine IsLengthSpace.of_exists_eVariationOn_lt fun x y c hc => ?_
  obtain ⟨γ, hγ, h⟩ := IsStrictlyIntrinsic.exists_eVariationOn_eq x y (hc.trans_le le_top).ne
  exact ⟨γ, hγ, h.trans_lt hc⟩

/-- A space isometric to a strictly intrinsic space is strictly intrinsic. -/
theorem isStrictlyIntrinsic_of_isometryEquiv {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] [IsStrictlyIntrinsic Y] (e : X ≃ᵢ Y) : IsStrictlyIntrinsic X := by
  refine ⟨fun x y hxy => ?_⟩
  obtain ⟨γ, hγ, h⟩ := IsStrictlyIntrinsic.exists_eVariationOn_eq (e x) (e y)
    (by rwa [e.edist_eq])
  refine ⟨e.symm ∘ γ, by simpa using isCurveJoining_comp e.symm.continuous hγ, ?_⟩
  rw [eVariationOn_comp_isometry e.symm.isometry, h, e.edist_eq]

/-- A geodesic space is strictly intrinsic. -/
instance (priority := low) isStrictlyIntrinsic_of_isGeodesicSpace {X : Type*} [PseudoMetricSpace X]
    [IsGeodesicSpace X] : IsStrictlyIntrinsic X :=
  ⟨fun x y _ => IsGeodesicSpace.exists_eVariationOn_eq x y⟩

/-- A curve in a metric space whose length is the distance of its ends has a parametrization as a
geodesic segment. -/
theorem exists_isGeodesicSegment_of_eVariationOn_eq {X : Type*} [MetricSpace X] {γ : ℝ → X}
    {x y : X} (hγ : IsCurveJoining γ x y) (h : eVariationOn γ (Icc 0 1) = edist x y) :
    ∃ δ : ℝ → X, IsGeodesicSegment δ x y := by
  have hBV : BoundedVariationOn γ (Icc 0 1) := by
    rw [BoundedVariationOn, h]
    exact edist_ne_top x y
  have hL : (eVariationOn γ (Icc 0 1)).toReal = dist x y := by rw [h, dist_edist]
  obtain ⟨g, hg, hfactor, -⟩ := hBV.exists_arclength_factorization hγ.continuousOn zero_le_one
  rw [hL] at hg
  have harg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : dist x y * t ∈ Icc 0 (dist x y) :=
    ⟨mul_nonneg dist_nonneg ht.1, mul_le_of_le_one_right dist_nonneg ht.2⟩
  refine ⟨fun t => g (dist x y * t), isGeodesicSegment_of_dist_le ?_ ?_ fun s hs t ht hst => ?_⟩
  · simpa only [Function.comp_apply, variationOnFromTo.self, hγ.source, mul_zero] using
      hfactor (left_mem_Icc.2 zero_le_one)
  · simpa only [Function.comp_apply, variationOnFromTo.eq_of_le _ _ zero_le_one, inter_self,
      hγ.target, mul_one, hL] using hfactor (right_mem_Icc.2 zero_le_one)
  · have hd := hg.dist_le_mul _ (harg hs) _ (harg ht)
    rwa [NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg dist_nonneg,
      abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst), mul_comm (dist x y) (t - s)] at hd

/-- **A metric space is strictly intrinsic if and only if it is a geodesic space.** -/
theorem isStrictlyIntrinsic_iff_isGeodesicSpace {X : Type*} [MetricSpace X] :
    IsStrictlyIntrinsic X ↔ IsGeodesicSpace X := by
  refine ⟨fun h => ⟨fun x y => ?_⟩, fun _ => inferInstance⟩
  obtain ⟨γ, hγ, hlen⟩ := h.exists_eVariationOn_eq x y (edist_ne_top x y)
  exact exists_isGeodesicSegment_of_eVariationOn_eq hγ hlen

variable {X : Type*} [EMetricSpace X] {x y : X}

/-- **Strictly intrinsic spaces and components of finiteness.** An extended metric space is strictly
intrinsic if and only if each component of finiteness is a geodesic space. -/
theorem isStrictlyIntrinsic_iff_finiteComponent :
    IsStrictlyIntrinsic X ↔ ∀ x : X, IsGeodesicSpace (finiteComponent x) := by
  constructor
  · intro _ x
    refine isStrictlyIntrinsic_iff_isGeodesicSpace.1 ⟨fun p q h => ?_⟩
    exact (exists_isCurveJoining_finiteComponent_iff p q (P := (· = edist p q))).2
      (IsStrictlyIntrinsic.exists_eVariationOn_eq (p : X) q h)
  · refine fun h => ⟨fun x y hxy => ?_⟩
    have hy : y ∈ finiteComponent x := mem_finiteComponent.2 hxy
    have := h x
    exact (exists_isCurveJoining_finiteComponent_iff ⟨x, self_mem_finiteComponent x⟩ ⟨y, hy⟩
      (P := (· = edist x y))).1 (IsGeodesicSpace.exists_eVariationOn_eq _ _)

instance instIsGeodesicSpaceFiniteComponent [IsStrictlyIntrinsic X] (x : X) :
    IsGeodesicSpace (finiteComponent x) :=
  isStrictlyIntrinsic_iff_finiteComponent.1 ‹_› x

/-- **Shortest paths with constant speed.** Two points at finite distance of a strictly intrinsic
space are joined by a curve on `[0, 1]` with `edist (γ s) (γ t) = |s - t| * edist x y`. -/
theorem IsStrictlyIntrinsic.exists_constant_speed [IsStrictlyIntrinsic X] (h : edist x y ≠ ∞) :
    ∃ γ : ℝ → X, IsCurveJoining γ x y ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      edist (γ s) (γ t) = ENNReal.ofReal |s - t| * edist x y := by
  have hy : y ∈ finiteComponent x := mem_finiteComponent.2 h
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment
    (⟨x, self_mem_finiteComponent x⟩ : finiteComponent x) ⟨y, hy⟩
  refine ⟨fun t => γ t, ⟨continuous_subtype_val.comp_continuousOn hγ.continuousOn,
    congrArg _ hγ.source, congrArg _ hγ.target⟩, fun s hs t ht => ?_⟩
  have hd := hγ.dist_eq s hs t ht
  rw [dist_finiteComponent, dist_finiteComponent] at hd
  have hst : edist (γ s : X) (γ t) ≠ ∞ := edist_ne_top_of_mem_finiteComponent (γ s).2 (γ t).2
  rw [← ENNReal.ofReal_toReal hst, hd, ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_toReal h]

/-- **Shortest paths parametrized by arc length.** Two points at finite distance `L` of a strictly
intrinsic space are joined by a curve on `[0, L]` with `edist (γ s) (γ t) = |s - t|`. -/
theorem IsStrictlyIntrinsic.exists_unit_speed [IsStrictlyIntrinsic X] (h : edist x y ≠ ∞) :
    ∃ γ : ℝ → X, γ 0 = x ∧ γ (edist x y).toReal = y ∧
      ∀ s ∈ Icc 0 (edist x y).toReal, ∀ t ∈ Icc 0 (edist x y).toReal,
        edist (γ s) (γ t) = ENNReal.ofReal |s - t| := by
  obtain ⟨γ, hγ, hd⟩ := IsStrictlyIntrinsic.exists_constant_speed h
  set L := (edist x y).toReal with hL
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  rcases hL0.eq_or_lt with h0 | h0
  · refine ⟨fun _ => x, rfl, ?_, fun s hs t ht => ?_⟩
    · exact edist_eq_zero.1 (((ENNReal.toReal_eq_zero_iff _).1 h0.symm).resolve_right h)
    · rw [← h0, Icc_self] at hs ht
      rw [mem_singleton_iff.1 hs, mem_singleton_iff.1 ht]
      simp
  · have harg {t : ℝ} (ht : t ∈ Icc 0 L) : t / L ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht.1 hL0, (div_le_one h0).2 ht.2⟩
    refine ⟨fun t => γ (t / L), by simpa using hγ.source, ?_, fun s hs t ht => ?_⟩
    · simpa [div_self h0.ne'] using hγ.target
    · rw [hd _ (harg hs) _ (harg ht), ← sub_div, abs_div, abs_of_pos h0,
        ENNReal.ofReal_div_of_pos h0, hL, ENNReal.ofReal_toReal h,
        ENNReal.div_mul_cancel (ENNReal.toReal_pos_iff.1 h0).1.ne' h]

/-- **Nearly shortest curves with constant speed.** In a length space, two points at distance less
than `r` are joined by a curve that is `r`-Lipschitz on `[0, 1]`. -/
theorem exists_lipschitzOnWith [IsLengthSpace X] {r : ℝ≥0} (h : edist x y < r) :
    ∃ γ : ℝ → X, IsCurveJoining γ x y ∧ LipschitzOnWith r γ (Icc 0 1) := by
  have hy : y ∈ finiteComponent x := mem_finiteComponent.2 (h.trans ENNReal.coe_lt_top).ne
  let p : finiteComponent x := ⟨x, self_mem_finiteComponent x⟩
  have hd : dist p ⟨y, hy⟩ < (r : ℝ) := by
    rw [dist_finiteComponent]
    exact (ENNReal.toReal_lt_toReal (mem_finiteComponent.1 hy) ENNReal.coe_ne_top).2 h
  obtain ⟨f, hf0, hf1, hf⟩ := IsLengthSpace.exists_lipschitz_path hd
  rw [Real.toNNReal_coe] at hf
  have hLip : LipschitzWith r fun t : ℝ => (f (projIcc 0 1 zero_le_one t) : X) := by
    have := (LipschitzWith.subtype_val (finiteComponent x)).comp
      (hf.comp (LipschitzWith.projIcc (zero_le_one' ℝ)))
    simpa [Function.comp_def] using this
  refine ⟨_, ⟨hLip.continuous.continuousOn, ?_, ?_⟩, hLip.lipschitzOnWith⟩
  · simp only [projIcc_left]
    exact congrArg Subtype.val hf0
  · simp only [projIcc_right]
    exact congrArg Subtype.val hf1

end StrictlyIntrinsic

/-! ### Connectedness of length spaces -/

section Connected

variable {X : Type*} [PseudoEMetricSpace X] [IsLengthSpace X]

/-- Points at finite distance in a length space are joined by a curve. -/
theorem joined_of_edist_ne_top {x y : X} (h : edist x y ≠ ∞) : Joined x y := by
  obtain ⟨γ, hγ, -⟩ := IsLengthSpace.exists_eVariationOn_lt h.lt_top
  exact hγ.joined

/-- In a length space the component of finiteness of a point is its path component. -/
theorem pathComponent_eq_finiteComponent (x : X) : pathComponent x = finiteComponent x := by
  refine subset_antisymm (fun y hy => ?_) fun y hy => joined_of_edist_ne_top
    (mem_finiteComponent.1 hy)
  exact mem_finiteComponent.2 (edist_ne_top_of_isPreconnected
    isPathConnected_pathComponent.isConnected.isPreconnected (mem_pathComponent_self x) hy)

/-- In a length space the component of finiteness of a point is its connected component. -/
theorem connectedComponent_eq_finiteComponent (x : X) :
    connectedComponent x = finiteComponent x := by
  refine subset_antisymm (fun y hy => ?_) ?_
  · exact mem_finiteComponent.2 (edist_ne_top_of_isPreconnected isPreconnected_connectedComponent
      mem_connectedComponent hy)
  · rw [← pathComponent_eq_finiteComponent]
    exact pathComponent_subset_component x

/-- The balls of a length space are path connected. -/
theorem isPathConnected_eball (x : X) {r : ℝ≥0∞} (hr : 0 < r) :
    IsPathConnected (Metric.eball x r) := by
  refine ⟨x, Metric.mem_eball_self hr, fun {y} hy => ?_⟩
  rw [Metric.mem_eball, edist_comm] at hy
  obtain ⟨γ, hγ, hlen⟩ := IsLengthSpace.exists_eVariationOn_lt hy
  refine ⟨⟨⟨(Icc (0 : ℝ) 1).domRestrict γ, hγ.continuousOn.domRestrict⟩, hγ.source, hγ.target⟩,
    fun t => ?_⟩
  have h := edist_add_edist_le_eVariationOn (γ := γ) t.2
  rw [hγ.source, edist_comm x] at h
  exact (le_self_add.trans h).trans_lt hlen

/-- **A length space is locally path connected** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Exercise 2.1.9). -/
theorem locallyPathConnectedSpace_of_isLengthSpace : LocallyPathConnectedSpace X :=
  LocallyPathConnectedSpace.of_bases (fun _ => Metric.nhds_basis_eball) fun _ _ hr =>
    isPathConnected_eball _ hr

end Connected

end TopComb.LengthStructures
