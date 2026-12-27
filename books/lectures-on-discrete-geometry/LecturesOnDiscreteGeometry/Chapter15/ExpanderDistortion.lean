module

public import TopComb.MetricEmbeddings.LogarithmicDistortion

/-!
# Chapter 15: Expanders are badly embeddable

J. Matoušek, *Lectures on Discrete Geometry*, Section 15.5, pp. 373–379. The vertex set of a
connected graph `G` is a metric space with the graph distance `G.dist`, and `μ₂(G)` is the second
smallest eigenvalue of the Laplace matrix.
-/

public section

open Finset Matrix TopComb.Expanders TopComb.MetricEmbeddings

namespace LecturesOnDiscreteGeometry

variable {V : Type*} [Fintype V]

/-- **15.5.1 Theorem, expanders are badly embeddable into `ℓ_2`** (p. 375). Let `G` be a graph with
`n ≥ 2` vertices, with all degrees at most `r`, and with `μ₂(G) ≥ β > 0`. Then `G` is connected, and
every `D`-embedding of the metric space of `G` into a Euclidean space satisfies `D > c log n`, where
`c = √(β / (8 r)) / log (r + 1) > 0` depends only on `r` and `β`. -/
theorem theorem_15_5_1 (hV : 2 ≤ Fintype.card V) {G : SimpleGraph V} {r : ℕ} {β : ℝ} (hβ : 0 < β)
    (hr : ∀ v, (G.neighborSet v).ncard ≤ r) (hG : β ≤ secondEigenvalue G) :
    G.Connected ∧ 0 < √(β / (8 * r)) / Real.log (r + 1) ∧
      ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : V → E) (D : ℝ),
        IsDEmbeddingOf D (fun u v => (G.dist u v : ℝ)) f →
          √(β / (8 * r)) / Real.log (r + 1) * Real.log (Fintype.card V) < D := by
  have h := (lapGap_iff_le_secondEigenvalue hV).2 hG
  have hr0 : (0 : ℝ) < r := by linarith [h.le_two_mul_degree hV hr]
  have hlog : 0 < Real.log (r + 1) := Real.log_pos (by linarith)
  exact ⟨(secondEigenvalue_pos_iff hV).1 (hβ.trans_le hG), by positivity,
    fun f D hf => h.log_lt_of_isDEmbeddingOf hβ hV hr hf⟩

/-- **Metric spaces with the distortion of order `log n`** (pp. 373, 375, and p. 379 for `ℓ_1`).
There is `c > 0` such that for every `n ≥ 2` some metric on `n` points has the following property:
every `D`-embedding into a Euclidean space, and every `D`-embedding into a space `ℓ_1`, satisfies
`D ≥ c log n`. -/
theorem page_375_all_sizes : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
    ∃ ρ : Fin n → Fin n → ℝ, IsMetric ρ ∧
      (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : Fin n → E) (D : ℝ),
        IsDEmbeddingOf D ρ f → c * Real.log n ≤ D) ∧
      ∀ {ι : Type*} (f : Fin n → lp (fun _ : ι => ℝ) 1) (D : ℝ),
        IsDEmbeddingOf D ρ f → c * Real.log n ≤ D :=
  exists_metric_log_le_distortion

/-- **The largest ratio** (p. 376). For a connected graph with `n ≥ 2` vertices let
`R(σ) = √(σ²(F) / σ²(E))`, where `E` is the set of the edges and `F` the set of all pairs of
vertices, for the distances `σ` of the images of the vertices in a Euclidean space. The largest
value of `R` is `√(n / μ₂(G))`. It is attained for a map to the line, whose values are the
coordinates of an eigenvector for `μ₂(G)`. -/
theorem page_376_maximal_ratio [DecidableEq V] (hV : 2 ≤ Fintype.card V) {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : V → E),
      √((∑ u, ∑ v, dist (f u) (f v) ^ 2) /
        ∑ u, ∑ v, if G.Adj u v then dist (f u) (f v) ^ 2 else 0) ≤
          √(Fintype.card V / secondEigenvalue G)) ∧
      ∃ x : V → ℝ, x ≠ 0 ∧ G.lapMatrix ℝ *ᵥ x = secondEigenvalue G • x ∧
        √((∑ u, ∑ v, dist (x u) (x v) ^ 2) /
          ∑ u, ∑ v, if G.Adj u v then dist (x u) (x v) ^ 2 else 0) =
            √(Fintype.card V / secondEigenvalue G) := by
  have key : ∀ σ : V → V → ℝ, √((∑ u, ∑ v, σ u v ^ 2) /
      ∑ u, ∑ v, if G.Adj u v then σ u v ^ 2 else 0) =
        distanceRatio (adjWeight G) (fun _ _ => 1) σ := fun σ => by
    simp only [distanceRatio, sqSum, adjWeight, one_mul, ite_mul, zero_mul]
  refine ⟨fun f => ?_, ?_⟩
  · rw [key fun u v => dist (f u) (f v)]
    exact distanceRatio_le_sqrt_div_secondEigenvalue hG hV f
  · obtain ⟨x, hx, hsum, hL⟩ := exists_secondEigenvalue_eigenvector G hV
    refine ⟨x, hx, hL, ?_⟩
    rw [key fun u v => dist (x u) (x v)]
    exact distanceRatio_eq_of_eigenvector hG hV hx hsum hL

/-- **Distances in `ℓ_1` and squares of Euclidean distances** (p. 379): for finitely many points of
a space `ℓ_1` there are points of a Euclidean space whose squared distances are the given
distances. -/
theorem page_379_squared_metrics {ι : Type*} (f : V → lp (fun _ : ι => ℝ) 1) :
    ∃ (k : ℕ) (g : V → EuclideanSpace ℝ (Fin k)), ∀ u v, dist (f u) (f v) = dist (g u) (g v) ^ 2 :=
  dist_mem_squaredEuclideanCone_of_lp_one f

/-- **Expanders are badly embeddable into `ℓ_1`, and they are not close to squares of Euclidean
metrics** (p. 379). Let `G` be a graph with `n ≥ 2` vertices, with all degrees at most `r`, and with
`μ₂(G) ≥ β > 0`, and let `c = β / (4 r log (r + 1))`. Every `D`-embedding of the metric space of `G`
into a space `ℓ_1` satisfies `D > c log n`. The same bound holds for `D ≥ 1` if there are points
`g(v)` of a Euclidean space with `a ρ(u, v) ≤ ‖g(u) - g(v)‖² ≤ D a ρ(u, v)` for the graph distance
`ρ` and some `a > 0`. -/
theorem page_379_l1 (hV : 2 ≤ Fintype.card V) {G : SimpleGraph V} {r : ℕ} {β : ℝ} (hβ : 0 < β)
    (hr : ∀ v, (G.neighborSet v).ncard ≤ r) (hG : β ≤ secondEigenvalue G) :
    (∀ {ι : Type*} (f : V → lp (fun _ : ι => ℝ) 1) (D : ℝ),
      IsDEmbeddingOf D (fun u v => (G.dist u v : ℝ)) f →
        β / (4 * r) / Real.log (r + 1) * Real.log (Fintype.card V) < D) ∧
      ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (g : V → E) (a D : ℝ),
        1 ≤ D → 0 < a → (∀ u v, a * G.dist u v ≤ dist (g u) (g v) ^ 2 ∧
          dist (g u) (g v) ^ 2 ≤ D * a * G.dist u v) →
            β / (4 * r) / Real.log (r + 1) * Real.log (Fintype.card V) < D := by
  have h := (lapGap_iff_le_secondEigenvalue hV).2 hG
  exact ⟨fun f D hf => h.log_lt_of_isDEmbeddingOf_lp_one hβ hV hr hf, fun g a D hD ha hg =>
    h.log_lt_of_isDEmbeddingOf_sq hβ hV hr (dist_sq_mem_squaredEuclideanCone g) hD ha hg⟩

end LecturesOnDiscreteGeometry
