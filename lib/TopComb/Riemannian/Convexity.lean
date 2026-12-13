module

public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.UnitInterval
public import Mathlib.Basic.ENNReal.Real
public import TauCeti.Topology.MetricSpace.Length

/-!
# Geodesic convexity and the convexity radius

Definition 2.2 of arXiv:2309.16648 (H. Adams, F. Frick, S. Majhi, N. McBride), stated for an
arbitrary metric space. A *minimizing geodesic segment* from `x` to `y` is read metrically, as a
curve `γ : [0, 1] → M` with `γ 0 = x`, `γ 1 = y` and `dist (γ s) (γ t) = |s - t| · dist x y`
(`TopComb.IsMetricSegment`). On a complete Riemannian manifold these are the minimizing geodesics
parametrised proportionally to arc length (see `TopComb.Riemannian.ConvexContractible`). A set
`A` is *geodesically convex* if any two points of `A` are joined by a unique minimizing geodesic
segment of the ambient space, and that segment lies in `A` (`TopComb.GeodesicallyConvex`). The
*convexity radius* `ρ(M)` is the supremum of the `r` such that every open ball `B(p; s)` with
`0 < s < r` is geodesically convex (`TopComb.convexityRadius`); it takes values in `[0, ∞]`, and
no positivity is assumed.

This module only uses the metric, so that it can be imported without any Riemannian geometry.

## Main results

* `TopComb.IsMetricSegment`, `TopComb.GeodesicallyConvex`, `TopComb.convexityRadius`: the
  definitions.
* `TopComb.isMetricSegment_iff_isGeodesicSegment`: metric segments on `[0, 1]` are TauCeti's
  geodesic segments `TauCeti.IsGeodesicSegment`, curves on `ℝ` read on `[0, 1]`.
* `TopComb.GeodesicallyConvex.biInter`: a nonempty intersection of geodesically convex sets is
  geodesically convex.
* `TopComb.geodesicallyConvex_ball_of_lt_convexityRadius`: balls of radius `0 < s < ρ(M)` are
  geodesically convex.
-/

@[expose] public section

open Metric Set unitInterval
open scoped ENNReal

namespace TopComb

variable {M : Type*} [PseudoMetricSpace M]

/-- A *metric segment* (minimizing geodesic segment, parametrised proportionally to arc length)
from `x` to `y`: a map `γ : [0, 1] → M` with `γ 0 = x`, `γ 1 = y` and
`dist (γ s) (γ t) = |s - t| · dist x y` for all `s, t`. -/
def IsMetricSegment (γ : I → M) (x y : M) : Prop :=
  γ 0 = x ∧ γ 1 = y ∧ ∀ s t : I, dist (γ s) (γ t) = |(s : ℝ) - t| * dist x y

/-- **Geodesic convexity** (arXiv:2309.16648, Section 2): any two points of `A` are joined by a
unique minimizing geodesic segment of the ambient space, and this segment lies in `A`. -/
def GeodesicallyConvex (A : Set M) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, (∃! γ : I → M, IsMetricSegment γ x y) ∧
    ∀ γ : I → M, IsMetricSegment γ x y → ∀ t, γ t ∈ A

variable (M) in
/-- **The convexity radius** `ρ(M)` (Definition 2.2 of arXiv:2309.16648): the supremum of the
`r ∈ [0, ∞]` such that the open ball `B(p; s)` is geodesically convex for all `p` and all
`0 < s < r`. -/
noncomputable def convexityRadius : ℝ≥0∞ :=
  ⨆ (r : ℝ≥0∞) (_ : ∀ p : M, ∀ s : ℝ, 0 < s → ENNReal.ofReal s < r →
    GeodesicallyConvex (ball p s)), r

/-! ### Metric segments -/

theorem IsMetricSegment.source {γ : I → M} {x y : M} (h : IsMetricSegment γ x y) : γ 0 = x :=
  h.1

theorem IsMetricSegment.target {γ : I → M} {x y : M} (h : IsMetricSegment γ x y) : γ 1 = y :=
  h.2.1

theorem IsMetricSegment.dist_eq {γ : I → M} {x y : M} (h : IsMetricSegment γ x y) (s t : I) :
    dist (γ s) (γ t) = |(s : ℝ) - t| * dist x y :=
  h.2.2 s t

/-- A metric segment is continuous (it is Lipschitz). -/
theorem IsMetricSegment.continuous {γ : I → M} {x y : M} (h : IsMetricSegment γ x y) :
    Continuous γ := by
  refine (LipschitzWith.of_dist_le_mul (K := (dist x y).toNNReal) fun s t ↦ ?_).continuous
  rw [h.dist_eq, Real.coe_toNNReal _ dist_nonneg, Subtype.dist_eq, Real.dist_eq, mul_comm]

/-- Points of a metric segment from `x` are at distance `t · dist x y` from `x`. -/
theorem IsMetricSegment.dist_source {γ : I → M} {x y : M} (h : IsMetricSegment γ x y) (t : I) :
    dist x (γ t) = t * dist x y := by
  rw [← h.source, h.dist_eq, h.source]
  simp [abs_of_nonneg t.2.1]

/-- **Metric segments are TauCeti's geodesic segments.** A map `γ : [0, 1] → M` is a metric
segment from `x` to `y` iff its extension `Set.IccExtend` to `ℝ` is a
`TauCeti.IsGeodesicSegment` from `x` to `y`. -/
theorem isMetricSegment_iff_isGeodesicSegment {γ : I → M} {x y : M} :
    IsMetricSegment γ x y ↔ TauCeti.IsGeodesicSegment (IccExtend zero_le_one γ) x y := by
  constructor
  · rintro ⟨h0, h1, hd⟩
    refine ⟨?_, ?_, fun s hs t ht ↦ ?_⟩
    · rw [IccExtend_left]; exact h0
    · rw [IccExtend_right]; exact h1
    · rw [IccExtend_of_mem _ _ hs, IccExtend_of_mem _ _ ht]
      exact hd _ _
  · rintro ⟨h0, h1, hd⟩
    refine ⟨?_, ?_, fun s t ↦ ?_⟩
    · rw [← h0, IccExtend_left]; rfl
    · rw [← h1, IccExtend_right]; rfl
    · have := hd s s.2 t t.2
      rwa [IccExtend_val, IccExtend_val] at this

/-- A geodesic segment `γ : ℝ → M` from `x` to `y`, restricted to `[0, 1]`, is a metric
segment. -/
theorem isMetricSegment_of_isGeodesicSegment {γ : ℝ → M} {x y : M}
    (h : TauCeti.IsGeodesicSegment γ x y) : IsMetricSegment (fun t : I ↦ γ t) x y :=
  ⟨by simpa using h.source, by simpa using h.target, fun s t ↦ h.dist_eq s s.2 t t.2⟩

/-! ### Geodesic convexity -/

/-- The unique metric segment of a geodesically convex set lies in it. -/
theorem GeodesicallyConvex.mem {A : Set M} (hA : GeodesicallyConvex A) {x y : M} (hx : x ∈ A)
    (hy : y ∈ A) {γ : I → M} (hγ : IsMetricSegment γ x y) (t : I) : γ t ∈ A :=
  (hA x hx y hy).2 γ hγ t

/-- Two metric segments joining points of a geodesically convex set agree. -/
theorem GeodesicallyConvex.eq {A : Set M} (hA : GeodesicallyConvex A) {x y : M} (hx : x ∈ A)
    (hy : y ∈ A) {γ γ' : I → M} (hγ : IsMetricSegment γ x y) (hγ' : IsMetricSegment γ' x y) :
    γ = γ' :=
  (hA x hx y hy).1.unique hγ hγ'

/-- The empty set is geodesically convex. -/
theorem geodesicallyConvex_empty : GeodesicallyConvex (∅ : Set M) := fun _ h ↦ h.elim

/-- **Intersections of geodesically convex sets** (arXiv:2309.16648, proof of Corollary 2.4): the
intersection of a nonempty family of geodesically convex sets is geodesically convex. -/
theorem GeodesicallyConvex.biInter {ι : Type*} {s : Set ι} (hs : s.Nonempty) {U : ι → Set M}
    (hU : ∀ i ∈ s, GeodesicallyConvex (U i)) : GeodesicallyConvex (⋂ i ∈ s, U i) := by
  intro x hx y hy
  obtain ⟨i, hi⟩ := hs
  have hx' := mem_iInter₂.mp hx
  have hy' := mem_iInter₂.mp hy
  refine ⟨(hU i hi x (hx' i hi) y (hy' i hi)).1, fun γ hγ t ↦ mem_iInter₂.mpr fun j hj ↦ ?_⟩
  exact (hU j hj).mem (hx' j hj) (hy' j hj) hγ t

/-- The intersection of two geodesically convex sets is geodesically convex. -/
theorem GeodesicallyConvex.inter {A B : Set M} (hA : GeodesicallyConvex A)
    (hB : GeodesicallyConvex B) : GeodesicallyConvex (A ∩ B) := by
  intro x hx y hy
  refine ⟨(hA x hx.1 y hy.1).1, fun γ hγ t ↦ ⟨hA.mem hx.1 hy.1 hγ t, hB.mem hx.2 hy.2 hγ t⟩⟩

/-! ### The convexity radius -/

/-- **Balls below the convexity radius are geodesically convex**: if `0 < s` and `s < ρ(M)`, then
every open ball of radius `s` is geodesically convex. -/
theorem geodesicallyConvex_ball_of_lt_convexityRadius {s : ℝ} (hs : 0 < s)
    (h : ENNReal.ofReal s < convexityRadius M) (p : M) : GeodesicallyConvex (ball p s) := by
  obtain ⟨r, hr⟩ := lt_iSup_iff.mp h
  obtain ⟨hball, hsr⟩ := lt_iSup_iff.mp hr
  exact hball p s hs hsr

/-- A lower bound for the convexity radius: if every ball of radius `0 < s < r` is geodesically
convex, then `r ≤ ρ(M)`. -/
theorem le_convexityRadius {r : ℝ≥0∞}
    (h : ∀ p : M, ∀ s : ℝ, 0 < s → ENNReal.ofReal s < r → GeodesicallyConvex (ball p s)) :
    r ≤ convexityRadius M :=
  le_iSup₂ (f := fun r (_ : ∀ p : M, ∀ s : ℝ, 0 < s → ENNReal.ofReal s < r →
    GeodesicallyConvex (ball p s)) ↦ r) r h

/-- **Convex ball covers.** For `0 < s < ρ(M)`, every nonempty finite intersection of open balls
of radius `s` is geodesically convex. -/
theorem geodesicallyConvex_biInter_ball {ι : Type*} (c : ι → M) {s : ℝ} (hs : 0 < s)
    (h : ENNReal.ofReal s < convexityRadius M) {t : Set ι} (ht : t.Nonempty) :
    GeodesicallyConvex (⋂ i ∈ t, ball (c i) s) :=
  GeodesicallyConvex.biInter ht fun _ _ ↦ geodesicallyConvex_ball_of_lt_convexityRadius hs h _

end TopComb
