module

public import TopComb.MetricGraphs.Overview

/-!
# Chapter 3, Section 2: metric graphs

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 3.2.2, pp. 70–73.

The combinatorial data of a graph are the two ends of each edge, `Γ : Multigraph V E`; loops and
several edges with the same ends are allowed. The lengths of the edges are `ℓ : E → ℝ≥0`. The
metric graph is `TopComb.MetricGraphs.MetricGraph Γ ℓ`: the disjoint union of the points of `V` and
of the segments `[0, ℓ e]`, glued along the ends. Its points are `MetricGraph.vertex Γ ℓ v` and
`MetricGraph.point Γ ℓ e t` for `t ∈ [0, ℓ e]`. A walk is a list of oriented edges, the end of each
being the start of the next one. Distances may be infinite.
-/

@[expose] public section

open Set TauCeti TopComb TopComb.LengthStructures TopComb.MetricGluing TopComb.MetricGraphs
open scoped Topology ENNReal NNReal

namespace MetricGeometry

variable {V E : Type*} {Γ : Multigraph V E} {ℓ : E → ℝ≥0}

/-! ### Definition -/

/-- **Definition 3.2.9** (p. 70): let `R` be a relation on the set of the points `P` and of the ends
of the segments `[0, ℓ e]`. The gluing of the disjoint union of points and segments along `R` is the
metric graph whose vertices are the classes of points and ends. -/
theorem definition_3_2_9 {P : Type*} (R : P ⊕ E × Bool → P ⊕ E × Bool → Prop) :
    Nonempty (MetricQuotient (siteRel ℓ R) ≃ᵢ MetricGraph (siteGraph R) ℓ) :=
  ⟨gluedSegmentsIsometryEquiv R⟩

/-- **Definition 3.2.9** (p. 70): a metric graph is a length space. -/
theorem definition_3_2_9_isLengthSpace : IsLengthSpace (MetricGraph Γ ℓ) := inferInstance

/-- **After Definition 3.2.9** (p. 71): the distance of the ends of an edge is at most its
length. -/
theorem definition_3_2_9_edist_le (e : E) :
    edist (MetricGraph.vertex Γ ℓ (Γ.ends e false)) (.vertex Γ ℓ (Γ.ends e true)) ≤ ℓ e := by
  rw [MetricGraph.edist_vertex_vertex]
  exact vertexEDist_ends_le e false

/-! ### Distances -/

/-- **Exercise 3.2.10** (p. 71): in a finite graph the distance of two vertices is the smallest
length of a sequence of edges from one to the other, if there is one. -/
theorem exercise_3_2_10 [Finite E] (hpos : ∀ e, 0 < ℓ e) {u v : V} (h : ∃ L, IsWalk Γ u L v) :
    ∃ L, IsWalk Γ u L v ∧
      edist (MetricGraph.vertex Γ ℓ u) (.vertex Γ ℓ v) = (walkLength ℓ L : ℝ≥0∞) ∧
      ∀ L', IsWalk Γ u L' v → walkLength ℓ L ≤ walkLength ℓ L' := by
  obtain ⟨L, hL, hL'⟩ :=
    exists_isWalk_walkLength_eq hpos (finite_range ℓ) (vertexEDist_ne_top_iff.2 h)
  refine ⟨L, hL, by rw [MetricGraph.edist_vertex_vertex, hL'], fun L' h' => ?_⟩
  exact ENNReal.coe_le_coe.1 (hL'.trans_le h'.vertexEDist_le)

/-- **Exercise 3.2.10** (p. 71), infinite graphs: the distance of two vertices is the infimum of the
lengths of the sequences of edges from one to the other. -/
theorem exercise_3_2_10_infimum (u v : V) :
    edist (MetricGraph.vertex Γ ℓ u) (.vertex Γ ℓ v) =
      ⨅ (L : List (E × Bool)) (_ : IsWalk Γ u L v), (walkLength ℓ L : ℝ≥0∞) :=
  MetricGraph.edist_vertex_vertex u v

/-- **Exercise 3.2.10** (p. 71): the infimum need not be attained. For the graph with two vertices
and with one edge of length `1 + 1 / (n + 1)` between them for each `n ∈ ℕ`, no sequence of edges
from one vertex to the other has a length equal to the distance. -/
theorem exercise_3_2_10_not_attained :
    ¬ ∃ L, IsWalk (parallelGraph ℕ) false L true ∧
      (walkLength (fun n : ℕ => 1 + 1 / ((n : ℝ≥0) + 1)) L : ℝ≥0∞) =
        edist (MetricGraph.vertex (parallelGraph ℕ) (fun n : ℕ => 1 + 1 / ((n : ℝ≥0) + 1)) false)
          (.vertex _ _ true) := by
  rw [MetricGraph.edist_vertex_vertex]
  exact not_exists_isWalk_walkLength_eq

/-- **Exercise 3.2.10** (p. 71), points of edges: a shortest way from a point of the edge `e` to a
vertex or to a point of another edge passes through one of the ends of `e`. For two points of the
same edge there is also the way along the edge. -/
theorem exercise_3_2_10_points (e : E) {s : ℝ} (hs : s ∈ Icc 0 (ℓ e : ℝ)) :
    (∀ w, edist (MetricGraph.point Γ ℓ e s) (.vertex Γ ℓ w) =
      min (ENNReal.ofReal s + edist (MetricGraph.vertex Γ ℓ (Γ.ends e false)) (.vertex Γ ℓ w))
        (ENNReal.ofReal (ℓ e - s) +
          edist (MetricGraph.vertex Γ ℓ (Γ.ends e true)) (.vertex Γ ℓ w))) ∧
    (∀ e', e ≠ e' → ∀ t, edist (MetricGraph.point Γ ℓ e s) (.point Γ ℓ e' t) =
      min (ENNReal.ofReal s + edist (MetricGraph.vertex Γ ℓ (Γ.ends e false)) (.point Γ ℓ e' t))
        (ENNReal.ofReal (ℓ e - s) +
          edist (MetricGraph.vertex Γ ℓ (Γ.ends e true)) (.point Γ ℓ e' t))) ∧
    ∀ t ∈ Icc 0 (ℓ e : ℝ), edist (MetricGraph.point Γ ℓ e s) (.point Γ ℓ e t) =
      min (ENNReal.ofReal |s - t|)
        (min (ENNReal.ofReal s + edist (MetricGraph.vertex Γ ℓ (Γ.ends e false)) (.point Γ ℓ e t))
          (ENNReal.ofReal (ℓ e - s) +
            edist (MetricGraph.vertex Γ ℓ (Γ.ends e true)) (.point Γ ℓ e t))) := by
  refine ⟨fun w => ?_, fun e' h t => MetricGraph.edist_point_point_of_ne h hs t,
    fun t ht => MetricGraph.edist_point_point e hs ht⟩
  rw [MetricGraph.edist_vertex_vertex, MetricGraph.edist_vertex_vertex]
  exact MetricGraph.edist_point_vertex e hs w

/-! ### Identifications and topology -/

/-- **Exercise 3.2.11** (p. 71): two different vertices, and edges of positive lengths, such that
the vertices are the same point of the metric graph. There is an edge of length `1 / (n + 1)` for
each `n ∈ ℕ`. -/
theorem exercise_3_2_11 : ∃ ℓ : ℕ → ℝ≥0, (∀ n, 0 < ℓ n) ∧
    MetricGraph.vertex (parallelGraph ℕ) ℓ false = .vertex (parallelGraph ℕ) ℓ true := by
  refine ⟨fun n => 1 / ((n : ℝ≥0) + 1), fun n => by positivity, vertex_parallelGraph_eq ?_⟩
  simpa using iInf_length 0

/-- **Exercise 3.2.12** (p. 71), identifications: if the graph is locally finite, or if all lengths
are at least some `ε > 0`, then the canonical map from the topological quotient of the disjoint
union of points and segments to the metric graph is bijective, and different vertices are different
points. -/
theorem exercise_3_2_12
    (h : (IsLocallyFinite Γ ∧ ∀ e, 0 < ℓ e) ∨ ∃ ε : ℝ≥0, 0 < ε ∧ ∀ e, ε ≤ ℓ e) :
    Function.Bijective (MetricQuotient.ofQuot (r := endRel Γ ℓ)) ∧
      Function.Injective (MetricGraph.vertex Γ ℓ) := by
  have h' : HasLengthsBoundedBelow Γ ℓ :=
    h.elim (fun h => h.1.hasLengthsBoundedBelow h.2) fun ⟨_, hε, h⟩ =>
      hasLengthsBoundedBelow_of_le hε h
  exact ⟨MetricGraph.bijective_ofQuot h', MetricGraph.vertex_injective h'⟩

/-- **Exercise 3.2.12** (p. 71), topology: for a locally finite graph the metric graph is
homeomorphic to the topological quotient. -/
theorem exercise_3_2_12_topology (hfin : IsLocallyFinite Γ) (hpos : ∀ e, 0 < ℓ e) :
    IsHomeomorph (MetricQuotient.ofQuot (r := endRel Γ ℓ)) :=
  MetricGraph.isHomeomorph_ofQuot hfin hpos

/-- **Exercise 3.2.12** (p. 71), the second case: if all lengths are at least some `ε > 0`, then the
canonical bijection from the topological quotient is a homeomorphism only for locally finite graphs.
-/
theorem exercise_3_2_12_topology_iff {ε : ℝ≥0} (hε : 0 < ε) (h : ∀ e, ε ≤ ℓ e) :
    IsHomeomorph (MetricQuotient.ofQuot (r := endRel Γ ℓ)) ↔ IsLocallyFinite Γ :=
  MetricGraph.isHomeomorph_ofQuot_iff (hasLengthsBoundedBelow_of_le hε h)

/-- **Exercise 3.2.13** (p. 72): points in the interiors of edges are not identified, and the
disjoint union of the interiors is embedded in the graph, as an open subset. -/
theorem exercise_3_2_13 :
    (∀ (e e' : E), ∀ s ∈ Ioo 0 (ℓ e : ℝ), ∀ t ∈ Ioo 0 (ℓ e' : ℝ),
      MetricGraph.point Γ ℓ e s = .point Γ ℓ e' t → e = e' ∧ s = t) ∧
    Topology.IsOpenEmbedding fun p : Σ e, Ioo (0 : ℝ) (ℓ e) => MetricGraph.point Γ ℓ p.1 p.2 :=
  ⟨fun _ _ _ hs _ ht h => (MetricGraph.point_eq_point_iff hs ht).1 h,
    MetricGraph.isOpenEmbedding_interiors⟩

/-- **After Exercise 3.2.13** (p. 72): the interior of an edge contains no vertex. -/
theorem exercise_3_2_13_vertex {e : E} {s : ℝ} (hs : s ∈ Ioo 0 (ℓ e : ℝ)) (v : V) :
    MetricGraph.point Γ ℓ e s ≠ .vertex Γ ℓ v :=
  MetricGraph.point_ne_vertex hs v

/-- **Exercise 3.2.14** (p. 72): the length of an edge as a curve in the graph is the length of the
segment. -/
theorem exercise_3_2_14 (e : E) :
    eVariationOn (MetricGraph.point Γ ℓ e) (Icc 0 (ℓ e)) = ℓ e :=
  MetricGraph.eVariationOn_point e

/-! ### Spaces that are metric graphs -/

/-- **Exercise 3.2.15** (p. 72): let `V` be a finite subset of a length space `X`, and let `γ i` be
finitely many curves of finite length with ends in `V` that cover `X \ V`. Suppose that their
interiors do not meet `V`, and that a point lies on at most one of the interiors, for one parameter.
Then `X` is isometric to a metric graph with the vertices `V`, whose edges correspond to the curves.
-/
theorem exercise_3_2_15 {X ι : Type*} [EMetricSpace X] [IsLengthSpace X] [Finite ι] {V : Set X}
    (hV : V.Finite) {γ : ι → ℝ → X} (hc : ∀ i, ContinuousOn (γ i) (Icc 0 1))
    (h0 : ∀ i, γ i 0 ∈ V) (h1 : ∀ i, γ i 1 ∈ V) (hlen : ∀ i, eVariationOn (γ i) (Icc 0 1) ≠ ∞)
    (hinj : ∀ i j, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, γ i s = γ j t → i = j ∧ s = t)
    (hdisj : ∀ i, ∀ s ∈ Ioo (0 : ℝ) 1, γ i s ∉ V) (hcov : Vᶜ ⊆ ⋃ i, γ i '' Icc 0 1) :
    ∃ (Γ : Multigraph V ι) (ℓ : ι → ℝ≥0) (Φ : MetricGraph Γ ℓ ≃ᵢ X),
      (∀ v, Φ (.vertex Γ ℓ v) = v) ∧
        ∀ i, (ℓ i : ℝ≥0∞) = eVariationOn (γ i) (Icc 0 1) ∧
          (fun t => Φ (.point Γ ℓ i t)) '' Icc 0 (ℓ i) = γ i '' Icc 0 1 := by
  have := hV.to_subtype
  obtain ⟨Φ, h, h'⟩ := exists_isometryEquiv_curveGraph (V := V) (locallyFinite_of_finite _)
    (locallyFinite_of_finite _) hc h0 h1 hlen hinj hdisj hcov
  exact ⟨_, _, Φ, h, fun i => ⟨ENNReal.coe_toNNReal (hlen i), h' i⟩⟩

/-- **Exercise 3.2.16** (p. 72): in the previous exercise the assumption that the family of curves
is finite is needed. There are a compact geodesic space `X` and a family of curves of finite length
from `p` to `q` that cover `X`, with disjoint interiors that do not contain `p` and `q`, but `X` is
not isometric to a metric graph. -/
theorem exercise_3_2_16 : ∃ (X : Type) (_ : MetricSpace X),
    CompactSpace X ∧ IsGeodesicSpace X ∧ ∃ (p q : X) (γ : Icc (0 : ℝ) 1 → ℝ → X),
      (∀ i, ContinuousOn (γ i) (Icc 0 1)) ∧ (∀ i, γ i 0 = p) ∧ (∀ i, γ i 1 = q) ∧
      (∀ i, eVariationOn (γ i) (Icc 0 1) ≠ ∞) ∧
      (∀ i j, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, γ i s = γ j t → i = j ∧ s = t) ∧
      (∀ i, ∀ s ∈ Ioo (0 : ℝ) 1, γ i s ≠ p ∧ γ i s ≠ q) ∧ (⋃ i, γ i '' Icc 0 1) = univ ∧
      ∀ {V E : Type*} (Γ : Multigraph V E) (ℓ : E → ℝ≥0), IsEmpty (X ≃ᵢ MetricGraph Γ ℓ) :=
  exists_curves_forall_isEmpty_isometryEquiv

/-- **Example 3.2.17** (pp. 72–73): every metric space `X` is the set of the vertices of a metric
graph, with the same distances. For each pair of different points `x`, `y` there is an edge of
length `d(x, y)` from `x` to `y`. -/
theorem example_3_2_17 {X : Type*} [MetricSpace X] :
    Isometry (MetricGraph.vertex (distGraph fun x y : X => x ≠ y) (distLength _)) ∧
      ∀ p : {p : X × X // p.1 ≠ p.2}, (distLength (fun x y : X => x ≠ y) p : ℝ) =
        dist ((distGraph fun x y : X => x ≠ y).ends p false)
          ((distGraph fun x y : X => x ≠ y).ends p true) :=
  ⟨isometry_vertex_distGraph, fun _ => rfl⟩

end MetricGeometry
