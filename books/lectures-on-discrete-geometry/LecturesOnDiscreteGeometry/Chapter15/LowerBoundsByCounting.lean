module

public import TopComb.MetricEmbeddings.CountingLowerBounds

/-!
# Chapter 15: Lower bounds for the distortion by counting

J. Matoušek, *Lectures on Discrete Geometry*, Section 15.3, pp. 364–366. The number `m(ℓ, n)` is
`TopComb.Girth.maxEdges ℓ n`. A `D`-embedding has `D ≥ 1` by definition.
-/

public section

open Module Real TopComb.Girth TopComb.MetricEmbeddings

namespace LecturesOnDiscreteGeometry

/-- Metric spaces with `n` points are the same as metrics on `{0, …, n - 1}`. -/
private theorem forall_isMetric {Z : Type*} [NormedAddCommGroup Z] {D : ℝ} {n : ℕ}
    (h : ∀ (X : Type) [MetricSpace X] [Fintype X], Fintype.card X = n →
      ∃ f : X → Z, IsDEmbedding D f) (ρ : Fin n → Fin n → ℝ) (hρ : IsMetric ρ) :
    ∃ f : Fin n → Z, IsDEmbeddingOf D ρ f :=
  @h (Fin n) hρ.toMetricSpace _ (Fintype.card_fin n)

/-- **Proposition 15.3.3** (p. 364), distortion versus dimension. If every metric space with `n`
points has a `D`-embedding into the normed space `Z` of dimension `d`, and if `D < ℓ`, then
`d ≥ m(ℓ, n) / (n log₂ (16 D ℓ / (ℓ - D)))`. -/
theorem proposition_15_3_3 {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] {D : ℝ} {ℓ n : ℕ} (hD : D < ℓ)
    (h : ∀ (X : Type) [MetricSpace X] [Fintype X], Fintype.card X = n →
      ∃ f : X → Z, IsDEmbedding D f) :
    1 / logb 2 (16 * D * ℓ / (ℓ - D)) * (maxEdges ℓ n / n) ≤ finrank ℝ Z := by
  have h1 := maxEdges_le_mul_logb hD (forall_isMetric h)
  have hD1 : 1 ≤ D := by
    obtain ⟨f, hf⟩ := forall_isMetric h _ (isMetric_truncatedDist ⊥ le_rfl)
    exact hf.one_le
  have h2 : 0 < logb 2 (16 * D * ℓ / (ℓ - D)) := by
    have h3 : 0 < (ℓ : ℝ) - D := by linarith
    refine logb_pos one_lt_two ((one_lt_div h3).2 ?_)
    nlinarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [one_div_mul_eq_div, div_div, div_le_iff₀ (by positivity)]
  linarith

/-- **Corollary 15.3.4** (p. 365), the dimension for a fixed distortion. For every `D < 3` there is
`c > 0` such that for all `n ≥ 2` the following holds: if every metric space with `n` points has a
`D`-embedding into the normed space `Z` of finite dimension, then `dim Z ≥ c n`. For `D < 5` the
same holds with `c n^(1/2)`, and for `D < 7` with `c n^(1/3)`. -/
theorem corollary_15_3_4 (D : ℝ) :
    (D < 3 → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ (Z : Type*) [NormedAddCommGroup Z]
      [NormedSpace ℝ Z] [FiniteDimensional ℝ Z],
      (∀ (X : Type) [MetricSpace X] [Fintype X], Fintype.card X = n →
        ∃ f : X → Z, IsDEmbedding D f) → c * n ≤ finrank ℝ Z) ∧
    (D < 5 → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ (Z : Type*) [NormedAddCommGroup Z]
      [NormedSpace ℝ Z] [FiniteDimensional ℝ Z],
      (∀ (X : Type) [MetricSpace X] [Fintype X], Fintype.card X = n →
        ∃ f : X → Z, IsDEmbedding D f) → c * √n ≤ finrank ℝ Z) ∧
    (D < 7 → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ (Z : Type*) [NormedAddCommGroup Z]
      [NormedSpace ℝ Z] [FiniteDimensional ℝ Z],
      (∀ (X : Type) [MetricSpace X] [Fintype X], Fintype.card X = n →
        ∃ f : X → Z, IsDEmbedding D f) → c * (n : ℝ) ^ (1 / 3 : ℝ) ≤ finrank ℝ Z) := by
  refine ⟨fun hD => ?_, fun hD => ?_, fun hD => ?_⟩
  · obtain ⟨c, hc, h⟩ := exists_forall_mul_le_finrank hD
    exact ⟨c, hc, fun n hn Z _ _ _ hZ => h n hn Z (forall_isMetric hZ)⟩
  · obtain ⟨c, hc, h⟩ := exists_forall_mul_sqrt_le_finrank hD
    exact ⟨c, hc, fun n hn Z _ _ _ hZ => h n hn Z (forall_isMetric hZ)⟩
  · obtain ⟨c, hc, h⟩ := exists_forall_mul_rpow_le_finrank hD
    exact ⟨c, hc, fun n hn Z _ _ _ hZ => h n hn Z (forall_isMetric hZ)⟩

/-- **Proposition 15.3.5** (p. 366), a lower bound for Euclidean spaces of arbitrary dimension. For
every `n ≥ 3` there is a metric space with `n` points such that every embedding into a real inner
product space has a distortion of at least `ln n / (64 ln ln n)`. -/
theorem proposition_15_3_5 {n : ℕ} (hn : 3 ≤ n) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Fintype X), Fintype.card X = n ∧
      ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : X → E) (D : ℝ),
        IsDEmbedding D f → log n / (64 * log (log n)) ≤ D := by
  obtain ⟨ρ, hρ, h⟩ := exists_isMetric_forall_log_div_le hn
  exact ⟨Fin n, hρ.toMetricSpace, inferInstance, Fintype.card_fin n, h⟩

end LecturesOnDiscreteGeometry
