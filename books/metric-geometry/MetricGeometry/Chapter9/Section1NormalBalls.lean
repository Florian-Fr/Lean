module

public import TopComb.NormalBalls.Overview

/-!
# Chapter 9, Section 1: normal balls

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Sections 9.1.1–9.1.3, pp. 308–314:
Definition 9.1.1, Example 9.1.7, Definition 9.1.15, Propositions 9.1.16 and 9.1.17, Remark 9.1.18.

A space of curvature at most `k` is a metric space with `CurvatureLE k X`, and a space of curvature
bounded above is a metric space with `CurvatureBoundedAbove X`. The conditions on a ball `ball p r`
in Definition 9.1.15 are written `IsNormalBall k p r`. The inequality `√k * d < π` stands for
`d < π / √k` if `k > 0`, and it is always true if `k ≤ 0`. The number
`cevianDist k |ab| |bc| |ad| |dc|` is the distance from the vertex `b` to the point `d` of the
opposite side in the triangle with these sides in the plane of curvature `k`.

A shortest path between two points is given by a geodesic segment `IsGeodesicSegment γ a b`, which
is parametrized on `[0, 1]` proportionally to arc length, or by a curve `γ` with
`IsShortestOn γ s`, which is parametrized by arc length on `s`. A geodesic is a curve with
`IsLocalGeodesicOn γ s`. A set `U` is convex if every point between two points of `U` is in `U`
(`IsGeodConvex U`); in the presence of shortest paths this means that `U` contains all shortest
paths between its points.
-/

@[expose] public section

open Real Set Metric TauCeti TopComb.LengthSpaces TopComb.LengthStructures TopComb.NormalBalls
open scoped ENNReal

universe u

namespace MetricGeometry

variable {X : Type u} [MetricSpace X] {k : ℝ} {p : X} {r : ℝ}

/-- **Definition 9.1.1** (p. 308): `X` is a space of curvature at most `k` if and only if it is
covered by open sets `U` such that two points of `U` are connected by a shortest path in `U`, and
the triangle condition holds for the points of `U` and the shortest paths in `U`. -/
theorem definition_9_1_1 : CurvatureLE k X ↔ ∀ p : X, ∃ U : Set X, IsOpen U ∧ p ∈ U ∧
    (∀ a ∈ U, ∀ b ∈ U, ∃ γ : ℝ → X, IsGeodesicSegment γ a b ∧ MapsTo γ (Icc 0 1) U) ∧
    ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, √k * (dist a b + dist b c + dist a c) < 2 * π →
      ∀ γ : ℝ → X, IsGeodesicSegment γ a c → MapsTo γ (Icc 0 1) U → ∀ t ∈ Icc (0 : ℝ) 1,
      dist b (γ t) ≤ cevianDist k (dist a b) (dist b c) (dist a (γ t)) (dist (γ t) c) :=
  curvatureLE_iff_exists_isOpen

/-- **Example 9.1.7** (p. 311): the complement of an open ball in `ℝ³` with its length metric is
not a space of nonpositive curvature. The space `Y` is the complement with the length metric; the
statement holds in every dimension `n ≥ 3`. -/
theorem example_9_1_7 {n : ℕ} (hn : 3 ≤ n) (c : EuclideanSpace ℝ (Fin n)) (hr : 0 < r) :
    ∃ (Y : Type) (_ : MetricSpace Y) (e : Y ≃ ((ball c r)ᶜ : Set (EuclideanSpace ℝ (Fin n)))),
      (∀ y y', edist y y' = intrinsicEDist (e y) (e y')) ∧ ¬CurvatureLE 0 Y := by
  have h : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  obtain ⟨Y, i, e, he⟩ := exists_metricSpace_ballComplement (by omega) c hr
  exact ⟨Y, i, e, he, not_curvatureLE_ballComplement (by omega) hr e he⟩

/-- **Definition 9.1.15** (p. 312): a normal ball is a ball of radius less than `π / (2 √k)` such
that two points are connected by a shortest path in the ball and the triangle condition holds. -/
theorem definition_9_1_15 : IsNormalBall k p r ↔ 0 < r ∧ √k * r < π / 2 ∧
    (∀ a ∈ ball p r, ∀ b ∈ ball p r,
      ∃ γ : ℝ → X, IsGeodesicSegment γ a b ∧ MapsTo γ (Icc 0 1) (ball p r)) ∧
    ∀ a ∈ ball p r, ∀ b ∈ ball p r, ∀ c ∈ ball p r,
      √k * (dist a b + dist b c + dist a c) < 2 * π → ∀ d, dist a d + dist d c = dist a c →
      dist b d ≤ cevianDist k (dist a b) (dist b c) (dist a d) (dist d c) := by
  constructor
  · intro h
    refine ⟨h.pos, h.lt, fun a ha b hb => ?_, fun a ha b hb c hc hp d hd => ?_⟩
    · obtain ⟨γ, hγ, hm, -⟩ := h.isNormalRegion.existsUnique_geodesicSegment ha hb
      exact ⟨γ, hγ, hm⟩
    · have := h.isCATOn.dist_le ha hc hb hd (by
        rwa [dist_comm c b, dist_comm b a, show dist a c + dist b c + dist a b =
          dist a b + dist b c + dist a c by ring])
      rwa [dist_comm b a] at this
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨h0, h1, ⟨fun ha hb _ => ?_, fun {x y z m} hx hy hz hm hp => ?_⟩⟩
    · obtain ⟨γ, hγ, -⟩ := h2 _ ha _ hb
      exact ⟨γ, hγ⟩
    · have := h3 x hx z hz y hy (by
        rwa [dist_comm x z, dist_comm z y, show dist z x + dist y z + dist x y =
          dist x y + dist y z + dist z x by ring]) m hm
      rwa [dist_comm x z] at this

/-- **Definition 9.1.15** (p. 312): the convexity radius at `p` is the supremum of the radii of the
normal balls with the centre `p`. -/
theorem definition_9_1_15_radius :
    convexityRadius k p = ⨆ (r : ℝ) (_ : IsNormalBall k p r), ENNReal.ofReal r :=
  rfl

/-- **Definition 9.1.15** (p. 312): the convexity radius of a compact set is positive. -/
theorem definition_9_1_15_compact [CurvatureLE k X] {K : Set X} (hK : IsCompact K) :
    0 < ⨅ p ∈ K, convexityRadius k p :=
  convexityRadius_pos_of_isCompact hK

/-- **Proposition 9.1.16** (p. 312): normal balls are convex. -/
theorem proposition_9_1_16 (h : IsNormalBall k p r) : IsGeodConvex (ball p r) :=
  h.isNormalRegion.isGeodConvex

/-- **Proposition 9.1.17** (p. 313), part 1: two points `a`, `b` of a normal ball are connected by a
unique shortest path, and this path is contained in the ball. -/
theorem proposition_9_1_17_1 (h : IsNormalBall k p r) {a b : X} (ha : a ∈ ball p r)
    (hb : b ∈ ball p r) : ∃ γ : ℝ → X, IsGeodesicSegment γ a b ∧ MapsTo γ (Icc 0 1) (ball p r) ∧
      ∀ σ : ℝ → X, IsGeodesicSegment σ a b → EqOn σ γ (Icc 0 1) :=
  h.isNormalRegion.existsUnique_geodesicSegment ha hb

/-- **Proposition 9.1.17** (p. 313), part 2: let `γ₁` and `γ₂` be curves in a normal ball. The
shortest path from `γ₁ t` to `γ₂ s` depends continuously on `t` and `s`. Here `G a b` is the
shortest path from `a` to `b`. -/
theorem proposition_9_1_17_2 (h : IsNormalBall k p r) {G : X → X → ℝ → X}
    (hG : ∀ a ∈ ball p r, ∀ b ∈ ball p r, IsGeodesicSegment (G a b) a b) {S T : Set ℝ}
    {γ₁ γ₂ : ℝ → X} (h₁ : ContinuousOn γ₁ S) (h₂ : ContinuousOn γ₂ T)
    (m₁ : MapsTo γ₁ S (ball p r)) (m₂ : MapsTo γ₂ T (ball p r)) :
    ContinuousOn (fun q : ℝ × ℝ × ℝ => G (γ₁ q.1) (γ₂ q.2.1) q.2.2) (S ×ˢ T ×ˢ Icc 0 1) :=
  h.isNormalRegion.continuousOn_geodesicSegment_curves hG h₁ h₂ m₁ m₂

/-- **Proposition 9.1.17** (p. 313), part 3: a ball of radius at most `π / (2 √k)` that is contained
in a normal ball is convex. -/
theorem proposition_9_1_17_3 (h : IsNormalBall k p r) {q : X} {s : ℝ} (hs : √k * s ≤ π / 2)
    (hq : ball q s ⊆ ball p r) : IsGeodConvex (ball q s) :=
  h.isNormalRegion.isGeodConvex_ball hs hq

/-- **Proposition 9.1.17** (p. 313), part 4: let `γ` and `η` be shortest paths in a normal ball that
start at the same point and form the angle `π`. Then their union is a shortest path. -/
theorem proposition_9_1_17_4 (h : IsNormalBall k p r) {γ η : ℝ → X} {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hγ : IsShortestOn γ (Icc 0 a)) (hη : IsShortestOn η (Icc 0 b)) (h0 : γ 0 = η 0)
    (hγU : MapsTo γ (Icc 0 a) (ball p r)) (hηU : MapsTo η (Icc 0 b) (ball p r))
    (hθ : upperAngle γ η = π) :
    IsShortestOn (fun t => if t ≤ 0 then γ (-t) else η t) (Icc (-a) b) :=
  h.isNormalRegion.isShortestOn_of_upperAngle_eq_pi ha hb hγ hη h0 hγU hηU hθ

/-- **Proposition 9.1.17** (p. 313), part 5: a geodesic contained in a normal ball is a shortest
path. -/
theorem proposition_9_1_17_5 (h : IsNormalBall k p r) {γ : ℝ → X} {s : Set ℝ}
    (hs : s.OrdConnected) (hγ : IsLocalGeodesicOn γ s) (hm : MapsTo γ s (ball p r)) :
    IsShortestOn γ s :=
  h.isNormalRegion.isShortestOn_of_isLocalGeodesicOn hs hγ hm

/-- **Remark 9.1.18** (p. 313): a normal ball contracts to each of its points `q` along the shortest
paths to `q`; in particular it is contractible. -/
theorem remark_9_1_18 (h : IsNormalBall k p r) {q : X} (hq : q ∈ ball p r) :
    (∃ H : ContinuousMap.Homotopy (ContinuousMap.id (ball p r))
        (ContinuousMap.const (ball p r) ⟨q, hq⟩),
      ∀ x : ball p r, ∃ γ : ℝ → X, IsGeodesicSegment γ (x : X) q ∧
        ∀ t : unitInterval, (H (t, x) : X) = γ t) ∧ ContractibleSpace (ball p r) :=
  ⟨h.isNormalRegion.exists_contraction hq, h.contractibleSpace⟩

/-- **Remark 9.1.18** (p. 314): a space of curvature bounded above is locally contractible, and if
it is path-connected, then it has a universal covering space. -/
theorem remark_9_1_18_universalCovering [CurvatureBoundedAbove X] :
    StronglyLocallyContractibleSpace X ∧ (PathConnectedSpace X →
      ∃ (E : Type u) (_ : TopologicalSpace E) (q : E → X),
        IsCoveringMap q ∧ SimplyConnectedSpace E) :=
  ⟨CurvatureBoundedAbove.stronglyLocallyContractibleSpace, fun _ =>
    CurvatureBoundedAbove.exists_isCoveringMap X⟩

end MetricGeometry
