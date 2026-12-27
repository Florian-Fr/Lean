module

public import TopComb.MetricEmbeddings.MetricCone
public import TopComb.MetricEmbeddings.OptimalWeights

/-!
# Chapter 15: The cone of squared Euclidean metrics

J. Matoušek, *Lectures on Discrete Geometry*, Section 15.5, pp. 376–379. Functions on the pairs of
points of a finite set `V` are points of a Euclidean space, with one coordinate for each pair of
different points.
-/

public section

open Matrix TopComb.MetricEmbeddings

namespace LecturesOnDiscreteGeometry

variable {V : Type*}

/-- **15.5.2 Proposition, lower bounds by weights are tight** (p. 376). Let `ρ` be a metric on a
finite set `V` with at least two points. There is a least `D` for which `(V, ρ)` has a `D`-embedding
into a Euclidean space. For this `D` there are symmetric weights `η, φ ≥ 0` on the pairs of points
such that the ratio `R(σ) = √(∑ φ(u, v) σ(u, v)² / ∑ η(u, v) σ(u, v)²)` satisfies `R(ρ) ≥ D`, and
`R(σ) ≤ 1` for the distances `σ` of the images under every map of `V` to a Euclidean space. -/
theorem proposition_15_5_2 [Fintype V] [Nontrivial V] {ρ : V → V → ℝ} (hρ : IsMetric ρ) :
    ∃ D : ℝ, IsLeast
        {D : ℝ | ∃ (k : ℕ) (f : V → EuclideanSpace ℝ (Fin k)), IsDEmbeddingOf D ρ f} D ∧
      ∃ η φ : V → V → ℝ, (∀ u v, 0 ≤ η u v ∧ η u v = η v u) ∧
        (∀ u v, 0 ≤ φ u v ∧ φ u v = φ v u) ∧
          D ≤ √((∑ u, ∑ v, φ u v * ρ u v ^ 2) / ∑ u, ∑ v, η u v * ρ u v ^ 2) ∧
            ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : V → E),
              √((∑ u, ∑ v, φ u v * dist (f u) (f v) ^ 2) /
                ∑ u, ∑ v, η u v * dist (f u) (f v) ^ 2) ≤ 1 := by
  obtain ⟨D, hD⟩ := hρ.exists_isLeast_isDEmbeddingOf
  exact ⟨D, hD, hρ.exists_weights hD⟩

/-- **The metric cone** (p. 377). The points `x` with a coordinate for each of the
`N = C(|V|, 2)` pairs of different points of a finite set `V` that satisfy `x ≥ 0` and all triangle
inequalities form a convex polyhedron with interior points. Its points with positive coordinates are
exactly the metrics on `V`. -/
theorem page_377_metric_cone [Fintype V] [DecidableEq V] :
    Fintype.card (OffDiag V) = (Fintype.card V).choose 2 ∧
      TauCeti.IsConvexPolyhedron (metricCone V) ∧ (interior (metricCone V)).Nonempty ∧
        ∀ x : OffDiag V → ℝ, (x ∈ metricCone V ∧ ∀ p, 0 < x p) ↔ ∃ ρ : V → V → ℝ, IsMetric ρ ∧
          ∀ u v (h : u ≠ v), x ⟨s(u, v), by simpa using h⟩ = ρ u v :=
  ⟨card_offDiag, isConvexPolyhedron_metricCone, interior_metricCone_nonempty,
    fun _ => exists_isMetric_iff.symm⟩

/-- **15.5.3 Observation, the cone of squared Euclidean metrics** (p. 377). The set `𝓛₂` of the
functions `‖f(u) - f(v)‖²` for the maps `f` of a finite set `V` to Euclidean spaces is a convex
cone: it contains `0`, and it is closed under sums and under products with numbers `t ≥ 0`. It is
also a closed set. -/
theorem observation_15_5_3 [Finite V] {S : Set (V → V → ℝ)}
    (hS : S = {x | ∃ (k : ℕ) (f : V → EuclideanSpace ℝ (Fin k)),
      ∀ u v, x u v = dist (f u) (f v) ^ 2}) :
    0 ∈ S ∧ (∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) ∧ (∀ t : ℝ, 0 ≤ t → ∀ x ∈ S, t • x ∈ S) ∧
      Convex ℝ S ∧ IsClosed S := by
  have h : S = squaredEuclideanCone V := hS
  subst h
  exact ⟨(squaredEuclideanCone V).zero_mem, fun x hx y hy => (squaredEuclideanCone V).add_mem hx hy,
    fun t ht x hx => (squaredEuclideanCone V).smul_mem ht hx, (squaredEuclideanCone V).convex,
    isClosed_squaredEuclideanCone⟩

/-- **The semidefinite criterion** (p. 378). A finite metric space `(V, ρ)` has a `D`-embedding into
a Euclidean space, `D ≥ 1`, if and only if there is a positive semidefinite matrix `Q` with
`ρ(u, v)² ≤ q_uu + q_vv - 2 q_uv ≤ D² ρ(u, v)²` for all `u, v`. -/
theorem page_378_semidefinite_criterion [Fintype V] {ρ : V → V → ℝ} (hρ : IsMetric ρ) {D : ℝ}
    (hD : 1 ≤ D) :
    (∃ (k : ℕ) (f : V → EuclideanSpace ℝ (Fin k)), IsDEmbeddingOf D ρ f) ↔
      ∃ Q : Matrix V V ℝ, Q.PosSemidef ∧ ∀ u v,
        ρ u v ^ 2 ≤ Q u u + Q v v - 2 * Q u v ∧
          Q u u + Q v v - 2 * Q u v ≤ D ^ 2 * ρ u v ^ 2 :=
  exists_isDEmbeddingOf_iff_posSemidef hρ.toIsPseudometric.nonneg hD

end LecturesOnDiscreteGeometry
