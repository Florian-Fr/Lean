module

public import TopComb.MetricEmbeddings.BourgainEmbedding
public import TopComb.MetricEmbeddings.RandomDistanceSets
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Chapter 15: Bourgain's embedding

J. Matoušek, *Lectures on Discrete Geometry*, Section 15.7, pp. 389–391.
-/

public section

open Finset Metric TopComb.FiniteSample TopComb.MetricEmbeddings
open scoped ENNReal

namespace LecturesOnDiscreteGeometry

/-- The bound of the distortion in terms of the natural logarithm. -/
private theorem log_two_add_one_le {n : ℕ} (hn : 2 ≤ n) :
    48 * ((Nat.log 2 n : ℝ) + 1) ≤ 140 * Real.log n := by
  have h1 : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    rw [← Real.log_pow]
    refine Real.log_le_log (by positivity) ?_
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have h2 : (1 : ℝ) ≤ Nat.log 2 n := by
    exact_mod_cast Nat.log_pos one_lt_two hn
  have h3 := Real.log_two_gt_d9
  nlinarith

/-- **Theorem 15.7.1** (p. 389), Bourgain's embedding. Every metric space with `n` points has an
embedding into a Euclidean space with distortion at most `48 (⌊log₂ n⌋ + 1)`. For `n ≥ 2` this is
at most `140 ln n`. -/
theorem theorem_15_7_1 {V : Type*} [MetricSpace V] [Fintype V] :
    ∃ (N : ℕ) (f : V → EuclideanSpace ℝ (Fin N)),
      IsDEmbedding (48 * (Nat.log 2 (Fintype.card V) + 1)) f ∧
        (2 ≤ Fintype.card V → IsDEmbedding (140 * Real.log (Fintype.card V)) f) := by
  obtain ⟨f, hf⟩ := exists_isDEmbedding_piLp (V := V) 2 (by norm_num)
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin (Finset V))
  have h := e.isometry.isDEmbedding.comp hf
  rw [one_mul] at h
  exact ⟨_, _, h, fun hn => h.mono (log_two_add_one_le hn)⟩

/-- **Lemma 15.7.2** (p. 389). Let `V` be a metric space with `n` points and let
`q = ⌊log₂ n⌋ + 1`. For all `u, v` there are real numbers `Δ_1, …, Δ_q ≥ 0` with the sum
`ρ(u, v) / 4` and with the following property for every `j`. If `A` is a random subset of `V` that
contains each point independently with probability `2^(-j)`, then `|ρ(u, A) - ρ(v, A)| ≥ Δ_j` with
probability at least `1 / 12`. The probability is a finite sum over the subsets of `V`. -/
theorem lemma_15_7_2 {V : Type*} [MetricSpace V] [Fintype V] {q : ℕ}
    (hq : q = Nat.log 2 (Fintype.card V) + 1) (u v : V) :
    ∃ Δ : ℕ → ℝ, (∀ j ∈ Icc 1 q, 0 ≤ Δ j) ∧ ∑ j ∈ Icc 1 q, Δ j = dist u v / 4 ∧
      ∀ j ∈ Icc 1 q, 1 / 12 ≤ bernoulliProb ((1 / 2) ^ j) univ fun A : Finset V =>
        Δ j ≤ |infDist u A - infDist v A| := by
  obtain ⟨Δ, h0, h1, h2⟩ := exists_sum_eq_and_le_bernoulliProb u v
  exact ⟨Δ, fun j _ => h0 j, hq ▸ h1, fun j hj => h2 j (mem_Icc.1 hj).1⟩

/-- **Lemma 15.7.3** (p. 390). Let `V` be a finite metric space, and let `ν_1, …, ν_N` be line
pseudometrics on `V`, that is `ν_i(u, v) = |φ_i(u) - φ_i(v)|` for functions `φ_i : V → ℝ`. Suppose
that `ν_i ≤ ρ` for all `i`, and that `∑ α_i ν_i ≥ ρ / D` for some `α_i ≥ 0` with the sum `1`. Then
the map with the coordinates `√α_i φ_i` is a `D`-embedding of `V` into `ℓ_2^N`. -/
theorem lemma_15_7_3 {V : Type*} [MetricSpace V] {N : ℕ} {D : ℝ} (hD : 1 ≤ D)
    {φ : Fin N → V → ℝ} (hφ : ∀ i u v, |φ i u - φ i v| ≤ dist u v) {α : Fin N → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hα1 : ∑ i, α i = 1)
    (h : ∀ u v, dist u v / D ≤ ∑ i, α i * |φ i u - φ i v|) :
    IsDEmbedding D fun v => (WithLp.toLp 2 fun i => √(α i) * φ i v : EuclideanSpace ℝ (Fin N)) := by
  have := isDEmbeddingOf_of_convexCombination (p := 2) (by norm_num) hD hα hα1 hφ h
  simp only [ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow] at this
  exact this

/-- **The other spaces `ℓ_p`** (p. 391). For `1 ≤ p < ∞` every metric space with `n` points has an
embedding into `ℓ_p^N`, for some `N`, with distortion at most `48 (⌊log₂ n⌋ + 1)`. -/
theorem page_391_other_exponents {V : Type*} [MetricSpace V] [Fintype V] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    ∃ (N : ℕ) (f : V → PiLp p fun _ : Fin N => ℝ),
      IsDEmbedding (48 * (Nat.log 2 (Fintype.card V) + 1)) f := by
  obtain ⟨f, hf⟩ := exists_isDEmbedding_piLp (V := V) p hp
  let e := LinearIsometryEquiv.piLpCongrLeft p ℝ ℝ (Fintype.equivFin (Finset V))
  have h := e.isometry.isDEmbedding.comp hf
  rw [one_mul] at h
  exact ⟨_, _, h⟩

/-- **The dimension of the embedding** (p. 391). Let `V` be a metric space with `n` points and let
`q = ⌊log₂ n⌋ + 1`. For `1 ≤ p < ∞` there is an embedding with distortion at most `144 q` into
`ℓ_p^d`, where `d = q ⌈96 ln n⌉ = O(log² n)`. For `p = 2` there is an embedding with distortion at
most `96 q` into `ℓ_2^k` for every `k ≥ 41 ln n`. -/
theorem page_391_dimension {V : Type*} [MetricSpace V] [Fintype V] {q : ℕ}
    (hq : q = Nat.log 2 (Fintype.card V) + 1) :
    (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
      ∃ f : V → PiLp p fun _ : Fin (q * ⌈96 * Real.log (Fintype.card V)⌉₊) => ℝ,
        IsDEmbedding (144 * q) f) ∧
      ∀ k : ℕ, 41 * Real.log (Fintype.card V) ≤ k →
        ∃ f : V → EuclideanSpace ℝ (Fin k), IsDEmbedding (96 * q) f := by
  subst hq
  push_cast
  exact ⟨fun p _ hp => exists_isDEmbedding_piLp_fin p hp,
    fun k hk => exists_isDEmbedding_euclideanSpace hk⟩

end LecturesOnDiscreteGeometry
