module

public import TopComb.GraphDiagrams.Radial

/-!
# The metric realizations in the graph inequalities

The length metric is taken on the quotient of the edge intervals.
Vertices of degree zero, multiple edges and loops are allowed.
-/

@[expose] public section

noncomputable section

open Set TauCeti TopComb.MetricGraphs
open scoped NNReal

universe u

namespace TopComb.GraphDiagrams

/-- A connected finite multigraph with lengths on its edges. -/
structure Network where
  /-- Vertex set. -/
  V : Type u
  /-- Edge set. -/
  E : Type u
  finiteV : Finite V
  finiteE : Finite E
  /-- The ends of each edge. -/
  graph : Multigraph V E
  connected : MetricGraphs.IsConnected graph
  /-- Edge lengths in the metric quotient. -/
  length : E → ℝ≥0

namespace Network

attribute [local instance] finiteV finiteE

variable (G : Network.{u})

/-- The length-metric realization, with zero-length edges contracted. -/
def Space := MetricGraph G.graph G.length

instance : MetricSpace G.Space := MetricGraph.metricSpace _ _ G.connected

/-- Vertex in the metric realization. -/
def vertex (v : G.V) : G.Space := MetricGraph.vertex _ _ v

/-- Edge parameter in the metric realization. -/
def edge (e : G.E) (t : ℝ) : G.Space := MetricGraph.point _ _ e t

theorem cover : univ = range G.vertex ∪
    ⋃ e, G.edge e '' Icc (0 : ℝ) (G.length e) := by
  symm
  apply eq_univ_of_forall
  intro x
  apply MetricGraph.ind (Γ := G.graph) (ℓ := G.length)
    (P := fun y => y ∈ range G.vertex ∪ ⋃ e, G.edge e '' Icc (0 : ℝ) (G.length e)) _ _ x
  · exact fun v => .inl ⟨v,rfl⟩
  · exact fun e t ht => .inr (mem_iUnion.mpr ⟨e,t,ht,rfl⟩)

instance : CompactSpace G.Space := by
  constructor
  rw [G.cover]
  exact (finite_range G.vertex).isCompact.union (isCompact_iUnion fun e =>
    isCompact_Icc.image (show Continuous (G.edge e) from MetricGraph.continuous_point e))

/-- A common transition height, strictly above every basepoint function. -/
def height := Metric.diam (univ : Set G.Space) + 1

theorem bound (u v : G.Space) : dist u v ≤ G.height :=
  le_trans (Metric.dist_le_diam_of_mem (s := univ) isCompact_univ.isBounded
    (mem_univ u) (mem_univ v)) (le_add_of_nonneg_right zero_le_one)

theorem lower (u : G.Space) (r : ℝ) : FiniteCWType {x : G.Space | dist x u ≤ r} :=
  lower_cw G.connected (ℓ := G.length) u r

theorem upper (u : G.Space) (r : ℝ) :
    FiniteCWType {x : G.Space | 2 * G.height - dist x u ≤ r} :=
  upper_cw G.connected (ℓ := G.length) u _ r

theorem band (u : G.Space) (a b : ℝ) : FiniteCWType {x : G.Space | dist x u ∈ Icc a b} :=
  band_cw G.connected (ℓ := G.length) u a b

end TopComb.GraphDiagrams.Network
