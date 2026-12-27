module

public import TopComb.MetricEmbeddings.LInftyEmbeddings
public import TopComb.MetricEmbeddings.RandomDistanceSets
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Chapter 15: Embeddings into `ℓ_∞`

J. Matoušek, *Lectures on Discrete Geometry*, Section 15.6, pp. 385–388. The space `ℓ_∞^d` is the
space of functions `Fin d → ℝ` with the maximum metric.
-/

public section

open Finset Metric TopComb.FiniteSample TopComb.MetricEmbeddings

namespace LecturesOnDiscreteGeometry

/-- **Proposition 15.6.1** (p. 385), Fréchet's embedding. Let `v_1, …, v_n` be the points of a
finite metric space `V`. The map `u ↦ (ρ(u, v_1), …, ρ(u, v_n))` is an isometric embedding of `V`
into `ℓ_∞^n`. There is also an isometric embedding into `ℓ_∞^(n-1)`. -/
theorem proposition_15_6_1 {V : Type*} [MetricSpace V] [Fintype V] :
    (∀ v : Fin (Fintype.card V) ≃ V,
      Isometry fun (u : V) (i : Fin (Fintype.card V)) => dist u (v i)) ∧
      ∃ f : V → Fin (Fintype.card V - 1) → ℝ, Isometry f := by
  refine ⟨fun v => ?_, exists_isometry_pi_card_sub_one⟩
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · exact fun u => isEmptyElim u
  · exact isometry_dist_of_forall_ne v₀ fun u _ => ⟨v.symm u, by simp⟩

/-- **Theorem 15.6.2** (p. 386). Let `D = 2 q - 1`, `q ≥ 1`, and let `V` be a metric space with `n`
points. There is a `D`-embedding of `V` into `ℓ_∞^d` for some `d ≤ 26 q n^(1/q) ln n`, namely for
`d = q ⌈24 n^(1/q) ln n⌉`. -/
theorem theorem_15_6_2 {V : Type*} [MetricSpace V] [Fintype V] {q : ℕ} (hq : 1 ≤ q) :
    ∃ d : ℕ, d = q * ⌈24 * (Fintype.card V : ℝ) ^ (1 / q : ℝ) * Real.log (Fintype.card V)⌉₊ ∧
      (d : ℝ) ≤ 26 * q * (Fintype.card V : ℝ) ^ (1 / q : ℝ) * Real.log (Fintype.card V) ∧
      ∃ f : V → Fin d → ℝ, IsDEmbedding (2 * q - 1) f := by
  refine ⟨_, rfl, ?_, exists_isDEmbedding_pi_of_card hq⟩
  push_cast
  suffices h : (⌈24 * (Fintype.card V : ℝ) ^ (1 / q : ℝ) * Real.log (Fintype.card V)⌉₊ : ℝ) ≤
      26 * ((Fintype.card V : ℝ) ^ (1 / q : ℝ) * Real.log (Fintype.card V)) by
    have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
    linarith
  rcases Nat.lt_or_ge (Fintype.card V) 2 with h2 | h2
  · have h0 : Real.log (Fintype.card V) = 0 := by interval_cases Fintype.card V <;> simp
    simp [h0]
  · have h3 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast h2
    have h4 : (1 : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 / q : ℝ) :=
      Real.one_le_rpow (by linarith) (by positivity)
    have h5 : (1 / 2 : ℝ) ≤ Real.log (Fintype.card V) := by
      have := Real.log_le_log two_pos h3
      linarith [Real.log_two_gt_d9]
    have h6 := Nat.ceil_lt_add_one (R := ℝ)
      (a := 24 * (Fintype.card V : ℝ) ^ (1 / q : ℝ) * Real.log (Fintype.card V)) (by positivity)
    nlinarith

/-- **Lemma 15.6.3** (p. 387). Let `V` be a metric space with `n` points, let `D = 2 q - 1`,
`q ≥ 1`, and `p = n^(-1/q)`. For all `u, v` there is an index `j ∈ {1, …, q}` with the following
property. If `A` is a random subset of `V` that contains each point independently with probability
`p_j = min(1/2, p^j)`, then `|ρ(u, A) - ρ(v, A)| ≥ ρ(u, v) / D` with probability at least `p / 12`.
The probability is a finite sum over the subsets of `V`. -/
theorem lemma_15_6_3 {V : Type*} [MetricSpace V] [Fintype V] {q : ℕ} (hq : 1 ≤ q) {p : ℝ}
    (hp : p = (Fintype.card V : ℝ) ^ (-(1 / q : ℝ))) (u v : V) :
    ∃ j ∈ Icc 1 q, p / 12 ≤ bernoulliProb (min (1 / 2) (p ^ j)) univ fun A : Finset V =>
      dist u v / (2 * q - 1) ≤ |infDist u A - infDist v A| :=
  exists_le_bernoulliProb_div_le hq hp u v

end LecturesOnDiscreteGeometry
