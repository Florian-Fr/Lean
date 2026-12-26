module

public import TopComb.PolyhedralSpaces.Overview

/-!
# Chapter 3, Section 6: links in polyhedral spaces

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, pp. 94–95: 3.6.20, 3.6.21 and the
remarks on links.

A polyhedral space `P` is given by an atlas `C : CellAtlas P D A` with `C.IsPolyhedral 0 H` and the
glued metric. The polyhedra of the type `t` lie in a Euclidean space `X t`. The cone `Con(G)` is
`KCone 0 G`. The link of `P` at `x` is `C.Link K x`: the space of the directions at `x` in all
polyhedra that contain `x`, with the metric glued from the angles. Here
`K t = ConeCharts.euclidean (X t)` are the polar coordinates of the Euclidean spaces.
-/

@[expose] public section

open Set TauCeti TopComb TopComb.MetricCones TopComb.MetricGraphs TopComb.PolyhedralSpaces
open TopComb.PolyhedralSpaces.CellAtlas TopComb.Discontinuity
open scoped ENNReal NNReal Topology

namespace MetricGeometry

universe u v w

variable {P : Type*} {T : Type v} {X : T → Type u} [∀ t, NormedAddCommGroup (X t)]
  [∀ t, InnerProductSpace ℝ (X t)] {D : ∀ t, Set (X t)} {H : ∀ t, Set (X t × X t)}
  {A : T → Type w} {C : CellAtlas P D A}

/-- **Proposition 3.6.20** (p. 94): let `x` be a point of a two-dimensional polyhedral space with
finitely many isometry types of faces. For all sufficiently small `r` the ball `B_r(x)` is isometric
to the `r`-ball around the origin of the cone over a graph `G`. The number of the faces may be
infinite, and there may be faces that are not contained in polygons. -/
theorem proposition_3_6_20 [∀ t, FiniteDimensional ℝ (X t)]
    (hdim : ∀ t, Module.finrank ℝ (X t) ≤ 2) [EMetricSpace P] [Finite T]
    (h : C.IsPolyhedral 0 H) (hC : C.IsGlued) (x : P) :
    ∃ (V E : Type (max u v w)) (Γ : Multigraph V E) (ℓ : E → ℝ≥0), ∃ R > 0, ∀ r ≤ R,
      Nonempty (Metric.eball x (ENNReal.ofReal r) ≃ᵢ
        Metric.ball (KCone.apex : KCone 0 (MetricGraph Γ ℓ)) r) :=
  h.exists_ballEquiv_metricGraph hC (fun t => ConeCharts.euclidean (X t))
    (fun t _ => isSphereLike_angSphere (hdim t)) x

/-- **Proposition 3.6.20** (p. 94) for a point that belongs to finitely many faces, for any number
of isometry types. -/
theorem proposition_3_6_20_of_finite [∀ t, FiniteDimensional ℝ (X t)]
    (hdim : ∀ t, Module.finrank ℝ (X t) ≤ 2) [EMetricSpace P]
    (h : C.IsPolyhedral 0 H) (hC : C.IsGlued) {x : P}
    (hx : {a : Σ t, A t | x ∈ range (C.chart a.2)}.Finite) :
    ∃ (V E : Type (max u v w)) (Γ : Multigraph V E) (ℓ : E → ℝ≥0), ∃ R > 0, ∀ r ≤ R,
      Nonempty (Metric.eball x (ENNReal.ofReal r) ≃ᵢ
        Metric.ball (KCone.apex : KCone 0 (MetricGraph Γ ℓ)) r) :=
  h.exists_ballEquiv_metricGraph_of_finite hC (fun t => ConeCharts.euclidean (X t))
    (fun t _ => isSphereLike_angSphere (hdim t)) hx

/-- **Exercise 3.6.21** (p. 94), the hint: cones commute with gluing. In each dimension a small ball
around a point of a polyhedral space with finitely many isometry types is isometric to the ball
around the origin of the cone over the link, and the link is glued from the sets of the directions
of the polyhedra, with the angles as distances. -/
theorem exercise_3_6_21 [∀ t, FiniteDimensional ℝ (X t)] [EMetricSpace P] [Finite T]
    (h : C.IsPolyhedral 0 H) (hC : C.IsGlued) (x : P) :
    (C.linkAtlas (fun t => ConeCharts.euclidean (X t)) x).IsGlued ∧
      ∃ R > 0, ∀ r ≤ R, Nonempty (Metric.eball x (ENNReal.ofReal r) ≃ᵢ
        Metric.ball (KCone.apex : KCone 0 (C.Link (fun t => ConeCharts.euclidean (X t)) x)) r) := by
  obtain ⟨ρ, hρ⟩ := h.exists_isConeRadius (fun t => ConeCharts.euclidean (X t)) x
  exact ⟨C.isGlued_linkAtlas _ x, ρ / 3, by linarith [hρ.pos], fun r hr => ⟨hρ.ballEquiv hC hr⟩⟩

/-- **The link at an interior point of a face** (p. 94) that belongs to no other face is the unit
sphere of the Euclidean space of the face with the metric of the angles; for a polygon this is the
circle of length `2π`. -/
theorem link_interior {t : T} (a : A t) {p : X t} {x : P} (hx : C.Carries a p x)
    (hp : D t ∈ 𝓝 p) (h : ∀ (b : Σ t, A t) (q : X b.1), C.Carries b.2 q x → b = ⟨t, a⟩) :
    Nonempty (C.Link (fun t => ConeCharts.euclidean (X t)) x ≃ᵢ AngSphere (X t)) := by
  let K (t : T) : ConeCharts 0 (X t) := ConeCharts.euclidean (X t)
  have h1 : linkShape D K ⟨t, p⟩ = univ := linkShape_eq_univ hp
  let F : AngSphere (X t) ≃ linkShape D K ⟨t, p⟩ :=
    { toFun := fun v => ⟨v, h1 ▸ mem_univ _⟩
      invFun := fun v => v.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hF : Isometry F := fun _ _ => rfl
  exact ⟨(linkEquivShape hx h).symm.trans (IsometryEquiv.mk F hF).symm⟩

end MetricGeometry
