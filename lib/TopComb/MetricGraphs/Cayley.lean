module

public import TopComb.MetricGraphs.Constructions
public import TopComb.MetricGraphs.SimpleGraphs
public import TopComb.MetricGraphs.ShortestPaths
public import TopComb.MetricGraphs.Topology
public import TopComb.QuasiIsometries.OrbitMetrics

/-!
# The Cayley graph of a group as a metric space

For a set `S` of generators of a group `G` the metric Cayley graph `CayleySpace S` has the elements
of `G` as vertices and an edge of length `1` from `g` to `g * s` for all `g ∈ G`, `s ∈ S`. It is
defined for every set `S`; it is a metric space if `S` generates `G`, which is given by an instance
of `Fact (Subgroup.closure S = ⊤)`.

* `CayleySpace.dist_vertex_vertex`, `CayleySpace.isometry_vertex`: **the vertices carry the word
  metric.**
* `CayleySpace.exists_dist_vertex_le`, `CayleySpace.isQuasiIsometry_vertex`: every point has
  distance at most `1 / 2` from the group, so the group with the word metric is quasi-isometric to a
  geodesic space.
* `CayleySpace.instIsGeodesicSpace`, `CayleySpace.instCompleteSpace`, `CayleySpace.properSpace`: the
  space is geodesic and complete, and it is proper if `S` is finite.
* `CayleySpace.instMulAction`, `CayleySpace.instIsIsometricSMul`: the group acts by isometries, by
  left multiplication on the vertices.
* `vertexEDist_ofSimpleGraph_mulCayley`: the same formula for the graph `SimpleGraph.mulCayley S`,
  which has one edge for each pair `{g, g * s}` and no loops.

## Implementation notes

The edges from `g` lead to `g * s`, as for `SimpleGraph.mulCayley`, so the word metric is
`wordLength S (g⁻¹ * h)`, and the left multiplications are isometries. The generators act from the
left in the book by D. Burago, Y. Burago and S. Ivanov; the inversion of the group exchanges the two
conventions.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Examples 3.2.18,
  3.2.19 and Exercise 3.2.23.
-/

@[expose] public section

noncomputable section

open Set TauCeti Metric Group TopComb.LengthStructures TopComb.QuasiIsometries
open scoped ENNReal NNReal

namespace TopComb.MetricGraphs

variable {G : Type*} [Group G] {S : Set G}

variable (S) in
/-- The **Cayley graph** with an edge from `g` to `g * s` for each pair of `g ∈ G` and `s ∈ S`. It
has loops if `1 ∈ S`, and two edges with the same ends if `s, s⁻¹ ∈ S`. -/
def cayleyMultigraph : Multigraph G (G × S) where
  ends e b := if b then e.1 * e.2 else e.1

@[simp] theorem cayleyMultigraph_ends_false (e : G × S) :
    (cayleyMultigraph S).ends e false = e.1 := rfl

@[simp] theorem cayleyMultigraph_ends_true (e : G × S) :
    (cayleyMultigraph S).ends e true = e.1 * e.2 := rfl

@[simp] theorem toSimpleGraph_cayleyMultigraph :
    toSimpleGraph (cayleyMultigraph S) = SimpleGraph.mulCayley S := by
  ext g h
  rw [toSimpleGraph_adj, SimpleGraph.mulCayley_adj']
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨⟨a, s⟩, _ | _, rfl, rfl⟩
    · exact ⟨s, s.2, .inl rfl⟩
    · exact ⟨s, s.2, .inr rfl⟩
  · rintro ⟨s, hs, rfl | rfl⟩
    · exact ⟨(g, ⟨s, hs⟩), false, rfl, rfl⟩
    · exact ⟨(h, ⟨s, hs⟩), true, rfl, rfl⟩

private theorem coe_edist_mulCayley (hS : Subgroup.closure S = ⊤) (g h : G) :
    ((SimpleGraph.mulCayley S).edist g h : ℝ≥0∞) = wordLength S (g⁻¹ * h) := by
  rw [← dist_mulCayley hS, ← ((connected_mulCayley hS).preconnected g h).coe_dist_eq_edist,
    ENat.toENNReal_coe]

/-- **The distance of the elements in the Cayley graph is the word distance**: `g⁻¹ * h` is a
product of this number of elements of `S` and their inverses, and no shorter product. -/
theorem vertexEDist_cayleyMultigraph (hS : Subgroup.closure S = ⊤) (g h : G) :
    vertexEDist (cayleyMultigraph S) (fun _ => 1) g h = wordLength S (g⁻¹ * h) := by
  rw [vertexEDist_one, toSimpleGraph_cayleyMultigraph, coe_edist_mulCayley hS]

/-- The distance in the Cayley graph with one edge for each unordered pair `{g, g * s}` of different
elements. -/
theorem vertexEDist_ofSimpleGraph_mulCayley (hS : Subgroup.closure S = ⊤) (g h : G) :
    vertexEDist (ofSimpleGraph (SimpleGraph.mulCayley S)) (fun _ => 1) g h =
      wordLength S (g⁻¹ * h) := by
  rw [vertexEDist_ofSimpleGraph_one, coe_edist_mulCayley hS]

/-- The Cayley graph is connected if and only if `S` generates the group. -/
theorem isConnected_cayleyMultigraph_iff :
    IsConnected (cayleyMultigraph S) ↔ Subgroup.closure S = ⊤ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine eq_top_iff.2 fun g _ => ?_
    obtain ⟨L, hL⟩ := h.exists_isWalk g 1
    induction L generalizing g with
    | nil => exact (show g = 1 from hL) ▸ one_mem _
    | cons q L ih =>
      obtain ⟨⟨a, s⟩, _ | _⟩ := q
      · obtain ⟨rfl, hL⟩ := hL
        have h1 : a * s ∈ Subgroup.closure S := ih _ trivial hL
        exact (Subgroup.mul_mem_cancel_right _ (Subgroup.subset_closure s.2)).1 h1
      · obtain ⟨rfl, hL⟩ := hL
        have h1 : a ∈ Subgroup.closure S := ih _ trivial hL
        exact mul_mem h1 (Subgroup.subset_closure s.2)
  · rw [isConnected_iff_toSimpleGraph, toSimpleGraph_cayleyMultigraph]
    exact connected_mulCayley h

/-- **The degree of the vertices of the Cayley graph**: each element `g` is the end of two edges for
each generator `s`, the edge from `g` to `g * s` and the edge from `g * s⁻¹` to `g`. -/
def endsCayleyEquiv (g : G) :
    {p : (G × S) × Bool // (cayleyMultigraph S).ends p.1 p.2 = g} ≃ S × Bool where
  toFun p := (p.1.1.2, p.1.2)
  invFun q := ⟨((if q.2 then g * (q.1 : G)⁻¹ else g, q.1), q.2), by
    obtain ⟨s, _ | _⟩ := q <;> simp⟩
  left_inv p := by
    obtain ⟨⟨⟨a, s⟩, _ | _⟩, h⟩ := p <;> subst h <;> simp
  right_inv q := rfl

/-- The Cayley graph of a finite set of generators is locally finite. -/
theorem isLocallyFinite_cayleyMultigraph (hS : S.Finite) :
    IsLocallyFinite (cayleyMultigraph S) := by
  have := hS.to_subtype
  exact fun g => @Set.toFinite _ _ (Finite.of_equiv _ (endsCayleyEquiv g).symm)

variable (S) in
/-- The **Cayley graph as a metric space**: the metric graph with an edge of length `1` from `g` to
`g * s` for all `g ∈ G`, `s ∈ S`. -/
abbrev CayleySpace : Type _ := MetricGraph (cayleyMultigraph S) fun _ => 1

namespace CayleySpace

variable (S) in
/-- The element `g` of the group as a point of the Cayley graph. -/
abbrev vertex (g : G) : CayleySpace S := MetricGraph.vertex _ _ g

/-- **The group acts on the Cayley graph** by left multiplication. -/
instance instMulAction : MulAction G (CayleySpace S) where
  smul a := MetricGraph.map (a * ·) (fun e => (a * e.1, e.2)) (fun _ => false) (fun _ => rfl)
    (fun e b => by cases b <;> simp [mul_assoc])
  one_smul x := by
    change MetricGraph.map _ _ _ _ _ x = x
    induction x using MetricGraph.ind with
    | hV v => simp
    | hE e t ht => rw [MetricGraph.map_point e ht]; simp [MetricGraph.flipParam]
  mul_smul a b x := by
    change MetricGraph.map _ _ _ _ _ x = MetricGraph.map _ _ _ _ _ (MetricGraph.map _ _ _ _ _ x)
    induction x using MetricGraph.ind with
    | hV v => simp [mul_assoc]
    | hE e t ht =>
      rw [MetricGraph.map_point e ht, MetricGraph.map_point e ht,
        MetricGraph.map_point (ℓ := fun _ => 1) _ (MetricGraph.flipParam_mem (ℓ := fun _ => 1) ht)]
      simp [MetricGraph.flipParam, mul_assoc]

@[simp] theorem smul_vertex (a g : G) : a • vertex S g = vertex S (a * g) := rfl

theorem smul_point (a : G) (e : G × S) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    a • (MetricGraph.point _ _ e t : CayleySpace S) = MetricGraph.point _ _ (a * e.1, e.2) t :=
  MetricGraph.map_point (ℓ := fun _ => 1) e ht

/-- **The action on the Cayley graph is by isometries.** -/
instance instIsIsometricSMul : IsIsometricSMul G (CayleySpace S) where
  isometry_smul a := by
    have h (a : G) : LipschitzWith 1 (a • · : CayleySpace S → CayleySpace S) :=
      MetricGraph.lipschitzWith_map
    refine fun x y => le_antisymm (by simpa using h a x y) ?_
    simpa using h a⁻¹ (a • x) (a • y)

variable [hS : Fact (Subgroup.closure S = ⊤)]

/-- The Cayley graph of a set of generators is a metric space. -/
instance instMetricSpace : MetricSpace (CayleySpace S) :=
  MetricGraph.metricSpace _ _ (isConnected_cayleyMultigraph_iff.2 hS.out)

/-- **The word metric in the Cayley graph** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Exercise 3.2.23): the distance of two elements of the group in the metric Cayley
graph is the word distance. -/
theorem dist_vertex_vertex (g h : G) : dist (vertex S g) (vertex S h) = wordDist S g h := by
  rw [dist_edist, MetricGraph.edist_vertex_vertex, vertexEDist_cayleyMultigraph hS.out,
    ENNReal.toReal_natCast, wordDist_def]

/-- The group with the word metric is isometrically embedded in the Cayley graph. -/
theorem isometry_vertex : Isometry fun g : WithWordDist S => vertex S g.toGroup :=
  Isometry.of_dist_eq fun g h => dist_vertex_vertex g.toGroup h.toGroup

/-- Every point of the Cayley graph has distance at most `1 / 2` from an element of the group. -/
theorem exists_dist_vertex_le (x : CayleySpace S) : ∃ g, dist (vertex S g) x ≤ 1 / 2 := by
  obtain ⟨g, hg⟩ := MetricGraph.exists_edist_vertex_le (L := 1) (fun _ => le_rfl) x
  refine ⟨g, ?_⟩
  rw [dist_edist]
  simpa using ENNReal.toReal_mono ENNReal.coe_ne_top hg

/-- **A group with the word metric is quasi-isometric to its Cayley graph**, a geodesic space, with
the constants `1` and `1 / 2`. -/
theorem isQuasiIsometry_vertex :
    IsQuasiIsometry 1 (1 / 2) fun g : WithWordDist S => vertex S g.toGroup := by
  refine ⟨⟨le_rfl, by norm_num, fun g h => ?_⟩, fun x => ?_⟩
  · rw [dist_vertex_vertex, ← dist_withWordDist, inv_one, one_mul]
    constructor <;> linarith
  · obtain ⟨g, hg⟩ := exists_dist_vertex_le x
    exact ⟨.ofGroup g, hg⟩

/-- The Cayley graph is a geodesic space, for finite and infinite sets of generators. -/
instance instIsGeodesicSpace : IsGeodesicSpace (CayleySpace S) :=
  MetricGraph.isGeodesicSpace _ (fun _ => one_pos)
    ((finite_singleton (1 : ℝ≥0)).subset (range_subset_iff.2 fun _ => rfl))

/-- The Cayley graph is complete. -/
instance instCompleteSpace : CompleteSpace (CayleySpace S) :=
  MetricGraph.completeSpace one_pos fun _ => le_rfl

/-- **The Cayley graph of a finite set of generators is proper**: closed balls are compact. -/
theorem properSpace (hfin : S.Finite) : ProperSpace (CayleySpace S) where
  isCompact_closedBall x r := by
    rcases le_or_gt 0 r with hr | hr
    · rw [← Metric.closedEBall_ofReal hr]
      exact MetricGraph.isCompact_closedEBall (isLocallyFinite_cayleyMultigraph hfin) one_pos
        (fun _ => le_rfl) x ENNReal.ofReal_ne_top
    · rw [closedBall_eq_empty.2 hr]
      exact isCompact_empty

end CayleySpace

end TopComb.MetricGraphs
