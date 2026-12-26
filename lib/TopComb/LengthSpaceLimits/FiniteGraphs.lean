module

public import TopComb.MetricGraphs.Constructions
public import TopComb.MetricGraphs.Topology
public import TopComb.MetricConvergence.ApproxIsometry
import TopComb.LengthSpaces.HopfRinow

/-!
# Finite metric graphs, and compact length spaces as limits of finite graphs

`FiniteMetricGraph` is the type of the finite connected graphs whose edges have positive lengths.
Each of them defines a compact length space `G.Space`, the metric graph of Section 3.2 of the book
of Burago, Burago and Ivanov with its distance as a real number.

Every nonempty compact length space `X` is a Gromov–Hausdorff limit of finite metric graphs: take a
finite `δ`-net `S` in `X` and join two points of `S` with a distance less than `η` by an edge whose
length is the distance. If `δ` is small enough, then the distance of points of `S` in this graph is
at most a little larger than in `X`, because a shortest path of `X` can be replaced by a sequence of
points of `S`.

## Main results

* `FiniteMetricGraph`, `FiniteMetricGraph.Space`: finite connected metric graphs.
* `exists_finiteMetricGraph_correspondenceEGHDist_le`: for each `ε > 0` there is a finite metric
  graph with the distance at most `ε` from the compact length space `X`; its vertices are points
  of `X`, and its edges have the lengths of `X`.
* `exists_tendsto_finiteMetricGraph`: compact length spaces are limits of finite metric graphs.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Proposition 7.5.5.
-/

@[expose] public section

open Filter Metric Set Topology TauCeti TopComb.MetricConvergence TopComb.MetricGraphs
  TopComb.LengthSpaces
open scoped ENNReal NNReal

universe u

namespace TopComb.LengthSpaceLimits

section GraphSpace

variable {V E : Type*}

/-- **The metric graph of a connected graph as a metric space**: the segments `[0, ℓ e]`, glued
along their ends, with the length metric. Lengths `0` are allowed. -/
def GraphSpace (Γ : Multigraph V E) (ℓ : E → ℝ≥0) (_h : MetricGraphs.IsConnected Γ) : Type _ :=
  MetricGraph Γ ℓ

variable {Γ : Multigraph V E} {ℓ : E → ℝ≥0} {h : MetricGraphs.IsConnected Γ}

noncomputable instance : MetricSpace (GraphSpace Γ ℓ h) := MetricGraph.metricSpace Γ ℓ h

instance [Finite V] [Finite E] : CompactSpace (GraphSpace Γ ℓ h) :=
  inferInstanceAs (CompactSpace (MetricGraph Γ ℓ))

instance : IsLengthSpace (GraphSpace Γ ℓ h) := inferInstanceAs (IsLengthSpace (MetricGraph Γ ℓ))

instance : Nonempty (GraphSpace Γ ℓ h) :=
  have := h.nonempty
  inferInstanceAs (Nonempty (MetricGraph Γ ℓ))

variable (Γ ℓ h) in
/-- The metric graph as a metric space is the metric graph with its extended distance. -/
noncomputable def graphSpaceIsometryEquiv : MetricGraph Γ ℓ ≃ᵢ GraphSpace Γ ℓ h where
  toEquiv := Equiv.refl _
  isometry_toFun _ _ := rfl

end GraphSpace

/-- **Finite connected metric graphs**: a finite connected graph, with loops and multiple edges
allowed, and a positive length for each edge. -/
structure FiniteMetricGraph where
  /-- The vertices. -/
  V : Type u
  /-- The edges. -/
  E : Type u
  /-- There are finitely many vertices. -/
  finite_vertices : Finite V
  /-- There are finitely many edges. -/
  finite_edges : Finite E
  /-- The ends of the edges. -/
  graph : Multigraph V E
  /-- The lengths of the edges. -/
  length : E → ℝ≥0
  /-- The graph is connected. -/
  isConnected : MetricGraphs.IsConnected graph
  /-- The edges have positive length. -/
  length_pos : ∀ e, 0 < length e

namespace FiniteMetricGraph

variable (G : FiniteMetricGraph.{u})

instance : Finite G.V := G.finite_vertices

instance : Finite G.E := G.finite_edges

instance : Nonempty G.V := G.isConnected.nonempty

/-- The space of a finite connected metric graph: the segments `[0, ℓ e]`, glued along their ends,
with the length metric. -/
def Space : Type u := GraphSpace G.graph G.length G.isConnected

noncomputable instance : MetricSpace G.Space :=
  inferInstanceAs (MetricSpace (GraphSpace G.graph G.length G.isConnected))

instance : CompactSpace G.Space :=
  inferInstanceAs (CompactSpace (GraphSpace G.graph G.length G.isConnected))

instance : IsLengthSpace G.Space :=
  inferInstanceAs (IsLengthSpace (GraphSpace G.graph G.length G.isConnected))

instance : Nonempty G.Space :=
  inferInstanceAs (Nonempty (GraphSpace G.graph G.length G.isConnected))

instance : IsGeodesicSpace G.Space := isGeodesicSpace_of_completeSpace

/-- The point of the space that belongs to a vertex. -/
noncomputable def vertex (v : G.V) : G.Space := MetricGraph.vertex G.graph G.length v

/-- The distance of two vertices is the smallest length of a walk between them. -/
@[simp] theorem edist_vertex_vertex (v w : G.V) :
    edist (G.vertex v) (G.vertex w) = vertexEDist G.graph G.length v w :=
  MetricGraph.edist_vertex_vertex v w

/-- If all edges have length at most `L`, then every point has distance at most `L / 2` from a
vertex. -/
theorem exists_dist_vertex_le {L : ℝ≥0} (hL : ∀ e, G.length e ≤ L) (x : G.Space) :
    ∃ v, dist (G.vertex v) x ≤ L / 2 := by
  obtain ⟨v, hv⟩ := MetricGraph.exists_edist_vertex_le (Γ := G.graph) hL x
  refine ⟨v, ?_⟩
  change edist (G.vertex v) x ≤ _ at hv
  rw [edist_dist, ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top] at hv
  simpa using hv

end FiniteMetricGraph

section Approximation

variable {X : Type u} [MetricSpace X]

/-- Two different points of the set `S` are related if their distance is less than `η`. These are
the edges of the graph on `S`. -/
def netRel (S : Set X) (η : ℝ) (a b : S) : Prop := a ≠ b ∧ dist a b < η

/-- The distance in the graph on a `δ`-net `S` whose edges join the points at distance less than
`η`: it is at most the distance in the geodesic space `X` plus `2 δ n`, if `n` is so large that
shortest paths can be divided into `n` pieces shorter than `η - 2 δ`. -/
theorem vertexEDist_net_le [IsGeodesicSpace X] {S : Set X} {δ η : ℝ} (hδ : 0 ≤ δ)
    (hS : ∀ x, ∃ y ∈ S, dist y x ≤ δ) {n : ℕ} (hn : 0 < n) (x y : S)
    (hη : dist (x : X) y / n + 2 * δ < η) :
    vertexEDist (distGraph (netRel S η)) (distLength (netRel S η)) x y ≤
      ENNReal.ofReal (dist (x : X) y + 2 * δ * n) := by
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment (x : X) y
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  choose g hgS hg using hS
  -- Points of the net near the points that divide the shortest path.
  let z : ℕ → S := fun i ↦ if i = 0 then x else if i = n then y else ⟨g (γ (i / n)), hgS _⟩
  have hz (i : ℕ) (hi : i ≤ n) : dist (z i : X) (γ (i / n)) ≤ δ := by
    simp only [z]
    split_ifs with h0 h1
    · simp [h0, hγ.source, hδ]
    · simp [h1, hn'.ne', hγ.target, hδ]
    · exact hg _
  have hmem (i : ℕ) (hi : i ≤ n) : (i / n : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hn').2 (by exact_mod_cast hi)⟩
  have hstep (i : ℕ) (hi : i < n) : dist (z i) (z (i + 1)) ≤ dist (x : X) y / n + 2 * δ := by
    have h1 := hγ.dist_eq _ (hmem i hi.le) _ (hmem (i + 1) hi)
    have h2 : |(i / n : ℝ) - ((i + 1 : ℕ) : ℝ) / n| = 1 / n := by
      rw [← sub_div, abs_div, abs_of_pos hn']
      simp
    rw [h2, one_div_mul_eq_div] at h1
    have h3 := hz (i + 1) hi
    rw [dist_comm] at h3
    rw [Subtype.dist_eq]
    linarith [dist_triangle4 (z i : X) (γ (i / n)) (γ (((i + 1 : ℕ) : ℝ) / n)) (z (i + 1)),
      hz i hi.le]
  have h := vertexEDist_distGraph_le_sum (r := netRel S η) z n fun i hi ↦
    or_iff_not_imp_left.2 fun hne ↦ ⟨hne, (hstep i hi).trans_lt hη⟩
  rw [show z 0 = x from ite_eq_left rfl, show z n = y by simp [z, hn.ne']] at h
  refine h.trans ?_
  calc ∑ i ∈ Finset.range n, edist (z i) (z (i + 1))
      ≤ ∑ _i ∈ Finset.range n, ENNReal.ofReal (dist (x : X) y / n + 2 * δ) :=
        Finset.sum_le_sum fun i hi ↦ by
          rw [edist_dist]
          exact ENNReal.ofReal_le_ofReal (hstep i (Finset.mem_range.1 hi))
    _ = ENNReal.ofReal (dist (x : X) y + 2 * δ * n) := by
        rw [Finset.sum_const, Finset.card_range, ← ENNReal.ofReal_nsmul, nsmul_eq_mul, mul_add,
          mul_div_cancel₀ _ hn'.ne', mul_comm (n : ℝ) (2 * δ)]

/-- **Approximation of a compact length space by a finite graph.** For each `ε > 0` there is a
finite connected metric graph whose Gromov–Hausdorff distance from the nonempty compact length space
`X` is at most `ε`. The vertices can be identified with points of `X` such that each edge has the
length of the distance of its ends in `X`, and the distances of the vertices in the graph are
between those in `X` and those in `X` plus `ε`. -/
theorem exists_finiteMetricGraph_correspondenceEGHDist_le [CompactSpace X] [IsLengthSpace X]
    [Nonempty X] {ε : ℝ} (hε : 0 < ε) :
    ∃ (G : FiniteMetricGraph.{u}) (i : G.V → X), Function.Injective i ∧
      (∀ e, G.length e = nndist (i (G.graph.ends e false)) (i (G.graph.ends e true))) ∧
      (∀ v w, edist (i v) (i w) ≤ vertexEDist G.graph G.length v w ∧
        vertexEDist G.graph G.length v w ≤ edist (i v) (i w) + ENNReal.ofReal ε) ∧
      correspondenceEGHDist G.Space X ≤ ENNReal.ofReal ε := by
  have := isGeodesicSpace_of_completeSpace (X := X)
  -- The constants: edges shorter than `η`, shortest paths divided into `n` pieces, a `δ`-net.
  set D := diam (univ : Set X) with hD
  have hDle (x y : X) : dist x y ≤ D := dist_le_diam_of_mem isCompact_univ.isBounded trivial trivial
  have hD0 : 0 ≤ D := diam_nonneg
  set η := ε / 6 with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * D / η)
  have hn0' : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hn0 : 0 < n := by exact_mod_cast hn0'
  set δ := η / (4 * n) with hδ
  have hδ0 : 0 < δ := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have h2 : 2 * δ * n = η / 2 := by rw [hδ]; field_simp; norm_num
  have h3 : δ ≤ η / 4 := by rw [hδ]; gcongr; linarith
  obtain ⟨S, -, hSf, hS⟩ := (isCompact_univ (X := X)).finite_cover_balls hδ0
  have hS' (x : X) : ∃ y ∈ S, dist y x ≤ δ := by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hS (mem_univ x))
    exact ⟨y, hy, by rw [dist_comm]; exact (mem_ball.1 hxy).le⟩
  have hSfin : Finite S := hSf.to_subtype
  have hSne : Nonempty S := let ⟨y, hy, _⟩ := hS' (Classical.arbitrary X); ⟨⟨y, hy⟩⟩
  let r : S → S → Prop := netRel S η
  have hsmall (x y : S) : dist (x : X) y / n + 2 * δ < η := by
    have h4 : dist (x : X) y / n < η / 2 := by
      rw [div_lt_iff₀ hn0']
      rw [div_lt_iff₀ hη0] at hn
      linarith [hDle x y]
    linarith
  have hupper (x y : S) :
      vertexEDist (distGraph r) (distLength r) x y ≤ ENNReal.ofReal (dist (x : X) y + η / 2) := by
    rw [← h2]
    exact vertexEDist_net_le hδ0.le hS' hn0 x y (hsmall x y)
  let G : FiniteMetricGraph.{u} :=
    { V := S
      E := {p : S × S // r p.1 p.2}
      finite_vertices := hSfin
      finite_edges := inferInstance
      graph := distGraph r
      length := distLength r
      isConnected := ⟨hSne, fun x y ↦ vertexEDist_ne_top_iff.1
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hupper x y))⟩
      length_pos := fun p ↦ pos_iff_ne_zero.2 (mt nndist_eq_zero.1 p.2.1) }
  have hle (x y : S) : edist x y ≤ vertexEDist (distGraph r) (distLength r) x y :=
    edist_le_vertexEDist_distGraph x y
  refine ⟨G, fun v ↦ (v : S), Subtype.val_injective, fun e ↦ rfl, fun v w ↦ ⟨hle v w, ?_⟩, ?_⟩
  · refine (hupper v w).trans ?_
    rw [ENNReal.ofReal_add dist_nonneg (by positivity), ← edist_dist]
    gcongr
    linarith
  -- The net is an approximation of both spaces.
  have hG : IsApproxIsometry (η / 2) (fun v : S ↦ G.vertex v) := by
    refine ⟨fun x y ↦ ?_, fun z ↦ G.exists_dist_vertex_le (L := ⟨η, hη0.le⟩)
      (fun e ↦ show dist (e.1.1 : X) e.1.2 ≤ η from e.2.2.le) z⟩
    have h4 : edist (G.vertex x) (G.vertex y) = vertexEDist (distGraph r) (distLength r) x y :=
      G.edist_vertex_vertex x y
    have h5 := (hle x y).trans_eq h4.symm
    have h6 := h4.trans_le (hupper x y)
    rw [edist_dist, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at h5
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h6
    rw [Subtype.dist_eq] at h5 ⊢
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hX := isApproxIsometry_subtype_val hδ0.le hS'
  calc correspondenceEGHDist G.Space X ≤ correspondenceEGHDist G.Space S +
        correspondenceEGHDist S X := correspondenceEGHDist_triangle _ _ _
    _ ≤ ENNReal.ofReal (3 / 2 * (η / 2)) + ENNReal.ofReal (3 / 2 * δ) := by
        refine add_le_add ?_ hX.correspondenceEGHDist_le
        rw [correspondenceEGHDist_comm]
        exact hG.correspondenceEGHDist_le
    _ ≤ ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Compact length spaces are limits of finite graphs** (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Proposition 7.5.5): every nonempty compact length space is the
Gromov–Hausdorff limit of a sequence of finite connected metric graphs. -/
theorem exists_tendsto_finiteMetricGraph (X : Type u) [MetricSpace X] [CompactSpace X]
    [IsLengthSpace X] [Nonempty X] : ∃ G : ℕ → FiniteMetricGraph.{u},
      Tendsto (fun n ↦ correspondenceEGHDist (G n).Space X) atTop (𝓝 0) := by
  choose G i hi hℓ hd h using fun n : ℕ ↦
    exists_finiteMetricGraph_correspondenceEGHDist_le (X := X) (ε := 1 / (n + 1)) (by positivity)
  refine ⟨G, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le) h⟩
  have := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  simpa using this

end Approximation

end TopComb.LengthSpaceLimits
