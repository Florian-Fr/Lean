module

public import TopComb.LengthSpaceLimits.BoundedVertices
public import TopComb.LengthSpaceLimits.Limits
public import TopComb.LengthSpaceLimits.Spheres
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Chapter 7, Section 5: convergence of length spaces

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 7.5, pp. 265–268: limits of
length spaces are length spaces, spheres without a small ball, and limits of finite graphs.

A sequence `X n` converges to `Y` if `correspondenceEGHDist (X n) Y` tends to zero. A finite graph
is a `FiniteMetricGraph`: a connected graph with finitely many vertices and edges and with positive
lengths of the edges, where loops and several edges with the same ends are allowed; `G.Space` is its
metric space. The metric space of a connected graph `Γ`, finite or infinite, with the lengths `ℓ` is
`GraphSpace Γ ℓ hΓ`. The unit sphere with the angular metric is `AngSphere`, and `intrinsicEDist`
is the inner distance of a subset: the infimum of the lengths of the curves in the subset.
-/

@[expose] public section

open Filter Metric Set Topology TauCeti TopComb.LengthSpaceLimits TopComb.MetricConvergence
  TopComb.MetricGraphs TopComb.Discontinuity Module
open scoped ENNReal NNReal Real

universe u

namespace MetricGeometry

/-- **Theorem 7.5.1** (p. 265): if a sequence of length spaces converges to a complete metric space,
then the limit is a length space. -/
theorem theorem_7_5_1 {X : ℕ → Type*} [∀ n, MetricSpace (X n)] [∀ n, IsLengthSpace (X n)]
    {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    (h : Tendsto (fun n ↦ correspondenceEGHDist (X n) Y) atTop (𝓝 0)) : IsLengthSpace Y :=
  isLengthSpace_of_tendsto h (.of_forall fun _ ↦ inferInstance)

/-- **Theorem 7.5.1** (p. 265) for compact spaces: the length spaces form a closed subset of the
Gromov–Hausdorff space. -/
theorem theorem_7_5_1_isClosed : IsClosed {p : GromovHausdorff.GHSpace | IsLengthSpace p.Rep} :=
  isClosed_setOf_isLengthSpace

/-- The ball of radius `1 / (n + 1)` about `p` is removed from the unit sphere of `ℝᵏ`. -/
abbrev sphereWithHole {k : ℕ} (p : AngSphere (EuclideanSpace ℝ (Fin k))) (n : ℕ) : Type :=
  ((ball p (1 / ((n : ℝ) + 1)))ᶜ : Set (AngSphere (EuclideanSpace ℝ (Fin k))))

private theorem radius_le_one (n : ℕ) : 1 / ((n : ℝ) + 1) ≤ 1 :=
  (div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])

/-- The inner distance in **Exercise 7.5.2** (p. 266) is a metric. -/
theorem exercise_7_5_2_metric {k : ℕ} (hk : 2 ≤ k) (p : AngSphere (EuclideanSpace ℝ (Fin k)))
    (n : ℕ) : ∃ m : MetricSpace (sphereWithHole p n), ∀ x y, m.edist x y = intrinsicEDist x y :=
  exists_metricSpace_sphere_ballComplement (by simpa using hk) p
    ((radius_le_one n).trans (by linarith [Real.pi_gt_three]))

/-- **Exercise 7.5.2 (1)** (p. 266): the spheres `S²` without a ball of radius `1 / (n + 1)`, with
their inner metrics, converge to `S²`. The same holds for all spheres of dimension `k - 1 ≥ 2`. -/
theorem exercise_7_5_2_1 {k : ℕ} (hk : 3 ≤ k) (p : AngSphere (EuclideanSpace ℝ (Fin k)))
    (m : ∀ n, MetricSpace (sphereWithHole p n))
    (hm : ∀ n x y, (m n).edist x y = intrinsicEDist x y) :
    Tendsto (fun n ↦ @correspondenceEGHDist (sphereWithHole p n)
      (AngSphere (EuclideanSpace ℝ (Fin k))) (m n).toPseudoMetricSpace _) atTop (𝓝 0) :=
  @tendsto_sphere_ballComplement _ _ _ _ (by simpa using hk) _ _ (fun _ ↦ p)
    (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) (fun _ ↦ by positivity)
    tendsto_one_div_add_atTop_nhds_zero_nat _ m (fun _ ↦ Equiv.refl _) hm

/-- **Exercise 7.5.2 (2)** (p. 266): the circles without a ball of radius `1 / (n + 1)`, with their
inner metrics, do not converge to the circle. -/
theorem exercise_7_5_2_2 (p : AngSphere (EuclideanSpace ℝ (Fin 2)))
    (m : ∀ n, MetricSpace (sphereWithHole p n))
    (hm : ∀ n x y, (m n).edist x y = intrinsicEDist x y) :
    ¬ Tendsto (fun n ↦ @correspondenceEGHDist (sphereWithHole p n)
      (AngSphere (EuclideanSpace ℝ (Fin 2))) (m n).toPseudoMetricSpace _) atTop (𝓝 0) :=
  @not_tendsto_circle_ballComplement _ _ _ _ (by simp) _ _ _ (fun _ ↦ p)
    (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) (fun _ ↦ by positivity) radius_le_one _ m
    (fun _ ↦ Equiv.refl _) hm

/-- **Proposition 7.5.5** (p. 267): every compact length space is a Gromov–Hausdorff limit of finite
graphs. -/
theorem proposition_7_5_5 (X : Type u) [MetricSpace X] [CompactSpace X] [IsLengthSpace X]
    [Nonempty X] : ∃ G : ℕ → FiniteMetricGraph.{u},
      Tendsto (fun n ↦ correspondenceEGHDist (G n).Space X) atTop (𝓝 0) :=
  exists_tendsto_finiteMetricGraph X

/-- **Exercise 7.5.7 (1)** (p. 268): if finite graphs with at most `N` edges converge to a complete
metric space, then the limit is a finite graph; it has at most `N` edges. -/
theorem exercise_7_5_7_1 {X : Type*} [MetricSpace X] [CompleteSpace X] {N : ℕ}
    {G : ℕ → FiniteMetricGraph} (hN : ∀ n, Nat.card (G n).E ≤ N)
    (h : Tendsto (fun n ↦ correspondenceEGHDist (G n).Space X) atTop (𝓝 0)) :
    ∃ G' : FiniteMetricGraph.{0}, Nat.card G'.E ≤ N ∧ Nonempty (X ≃ᵢ G'.Space) :=
  exists_isometryEquiv_finiteMetricGraph_of_tendsto (.of_forall hN) h

/-- **Exercise 7.5.7 (2)** (p. 268): if finite graphs with at most `N` vertices converge to a
complete metric space, then the limit is a graph, which may have infinitely many edges. It has at
most `N` vertices and countably many edges of positive lengths, and for each `δ > 0` only finitely
many edges have length at least `δ`. -/
theorem exercise_7_5_7_2 {X : Type*} [MetricSpace X] [CompleteSpace X] {N : ℕ}
    {G : ℕ → FiniteMetricGraph} (hN : ∀ n, Nat.card (G n).V ≤ N)
    (h : Tendsto (fun n ↦ correspondenceEGHDist (G n).Space X) atTop (𝓝 0)) :
    ∃ (V E : Type) (_ : Finite V) (_ : Countable E) (Γ : TopComb.Multigraph V E) (ℓ : E → ℝ≥0)
      (hΓ : TopComb.MetricGraphs.IsConnected Γ), Nat.card V ≤ N ∧ (∀ e, 0 < ℓ e) ∧
        (∀ δ : ℝ≥0, 0 < δ → {e | δ ≤ ℓ e}.Finite) ∧ Nonempty (X ≃ᵢ GraphSpace Γ ℓ hΓ) :=
  exists_isometryEquiv_graphSpace_of_tendsto_of_vertices (.of_forall hN) h

end MetricGeometry
