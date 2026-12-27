module

public import TopComb.MetricEmbeddings.Distortion
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalitiesPow
import TopComb.MetricEmbeddings.JohnsonLindenstrauss
import TopComb.MetricEmbeddings.RandomDistanceSets

/-!
# Bourgain's embedding

Every metric space with `n` points embeds into a Euclidean space, and into `ℓ_p` for every
`1 ≤ p < ∞`, with distortion `O(log n)`. The coordinates are multiples of the distances to subsets.
If a metric `ρ` on a finite set is approximated by a convex combination of line pseudometrics
`|φ_i u - φ_i v| ≤ ρ(u, v)`, then the functions `α_i^(1/p) φ_i` are the coordinates of an embedding
into `ℓ_p`. The distances to random subsets of the densities `1/2, 1/4, …, 2^(-q)` give such a
combination. All results hold for pseudometric spaces.

## Main results

* `isDEmbeddingOf_of_convexCombination`: from a convex combination of line pseudometrics to `ℓ_p`.
* `exists_isDEmbedding_piLp`: distortion `48 (⌊log₂ n⌋ + 1)` into `ℓ_p`, for `1 ≤ p < ∞`.
* `exists_isDEmbedding_piLp_fin`: distortion `144 (⌊log₂ n⌋ + 1)` into `ℓ_p^d` with
  `d = (⌊log₂ n⌋ + 1) ⌈96 ln n⌉`.
* `exists_isDEmbedding_euclideanSpace`: distortion `96 (⌊log₂ n⌋ + 1)` into `ℓ_2^k` for every
  `k ≥ 41 ln n`.

## References

* J. Bourgain, *On Lipschitz embedding of finite metric spaces in Hilbert space*, Israel J. Math. 52
  (1985), 46–52.
* J. Matoušek, *Lectures on Discrete Geometry* (2002), Theorem 15.7.1, Lemma 15.7.3 and the remarks
  in Section 15.7.
* N. Linial, E. London, Y. Rabinovich, *The geometry of graphs and some of its algorithmic
  applications*, Combinatorica 15 (1995), 215–245.
-/

public section

open Finset Metric TopComb.FiniteSample
open scoped ENNReal

namespace TopComb.MetricEmbeddings

/-! ### Convex combinations of line pseudometrics -/

/-- **From line pseudometrics to `ℓ_p`.** Let `ρ` be a function on the pairs of points of `V`, let
`φ_i` be finitely many functions on `V` with `|φ_i u - φ_i v| ≤ ρ(u, v)`, and let `α_i ≥ 0` be
numbers with the sum `1`. If `∑ α_i |φ_i u - φ_i v| ≥ ρ(u, v) / D` for all `u, v`, then the
functions `α_i^(1/p) φ_i` are the coordinates of a `D`-embedding into `ℓ_p`, `1 ≤ p < ∞`.
(J. Matoušek, *Lectures on Discrete Geometry*, Lemma 15.7.3 and Exercise 15.7.1.) -/
theorem isDEmbeddingOf_of_convexCombination {V ι : Type*} [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {ρ : V → V → ℝ} {D : ℝ} (hD : 1 ≤ D) {α : ι → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hα1 : ∑ i, α i = 1) {φ : ι → V → ℝ} (hφ : ∀ i u v, |φ i u - φ i v| ≤ ρ u v)
    (h : ∀ u v, ρ u v / D ≤ ∑ i, α i * |φ i u - φ i v|) :
    IsDEmbeddingOf D ρ fun v =>
      (WithLp.toLp p fun i => α i ^ (1 / p.toReal) * φ i v : PiLp p fun _ : ι => ℝ) := by
  have hp1 : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
    simpa using this
  have hp0 : 0 < p.toReal := by linarith
  have hdist : ∀ u v, dist
      (WithLp.toLp p fun i => α i ^ (1 / p.toReal) * φ i u : PiLp p fun _ : ι => ℝ)
      (WithLp.toLp p fun i => α i ^ (1 / p.toReal) * φ i v) =
      (∑ i, α i * |φ i u - φ i v| ^ p.toReal) ^ (1 / p.toReal) := fun u v => by
    rw [PiLp.dist_eq_sum hp0]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (Real.rpow_nonneg (hα i) _),
      Real.mul_rpow (Real.rpow_nonneg (hα i) _) (abs_nonneg _), ← Real.rpow_mul (hα i),
      one_div_mul_cancel hp0.ne', Real.rpow_one]
  refine .of_contracting hD fun u v => ⟨(h u v).trans ?_, ?_⟩ <;> rw [hdist]
  · exact Real.arith_mean_le_rpow_mean _ _ _ (fun i _ => hα i) hα1 (fun i _ => abs_nonneg _) hp1
  · have hρ : 0 ≤ ρ u v := by
      rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
      · simp at hα1
      · exact (abs_nonneg _).trans (hφ i u v)
    calc _ ≤ (∑ i, α i * ρ u v ^ p.toReal) ^ (1 / p.toReal) := by
          refine Real.rpow_le_rpow
            (sum_nonneg fun i _ => mul_nonneg (hα i) (Real.rpow_nonneg (abs_nonneg _) _))
            (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hα i)) (by positivity)
          exact Real.rpow_le_rpow (abs_nonneg _) (hφ i u v) hp0.le
      _ = ρ u v := by
          rw [← sum_mul, hα1, one_mul, one_div, Real.rpow_rpow_inv hρ hp0.ne']

/-! ### Distances to random subsets -/

section Embedding

variable {V : Type*} [PseudoMetricSpace V] [Fintype V]

omit [Fintype V] in
private theorem abs_infDist_sub_le (A : Set V) (u v : V) :
    |infDist u A - infDist v A| ≤ dist u v := by
  simpa [Real.dist_eq] using (lipschitz_infDist_pt A).dist_le_mul u v

private theorem sum_Icc_eq_sum_fin (q : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Icc 1 q, f j = ∑ j : Fin q, f (j + 1) := by
  rw [← Finset.sum_range fun j => f (j + 1)]
  induction q with
  | zero => simp
  | succ q ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

/-- **Bourgain's embedding into `ℓ_p`.** Every metric space `V` with `n` points has, for every
`1 ≤ p < ∞`, an embedding into the space `ℓ_p` with the subsets of `V` as coordinates whose
distortion is at most `48 (⌊log₂ n⌋ + 1)`.
(Bourgain 1985; J. Matoušek, *Lectures on Discrete Geometry*, Theorem 15.7.1.) -/
theorem exists_isDEmbedding_piLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    ∃ f : V → PiLp p fun _ : Finset V => ℝ,
      IsDEmbedding (48 * (Nat.log 2 (Fintype.card V) + 1)) f := by
  classical
  set q := Nat.log 2 (Fintype.card V) + 1 with hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  let π : ℕ → Finset V → ℝ := fun j A =>
    ((1 / 2 : ℝ) ^ j) ^ #A * (1 - (1 / 2) ^ j) ^ (#(univ : Finset V) - #A)
  have hle : ∀ j : ℕ, ((1 : ℝ) / 2) ^ j ≤ 1 := fun j => pow_le_one₀ (by norm_num) (by norm_num)
  have hπ : ∀ j A, 0 ≤ π j A := fun j A =>
    mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.2 (hle j)) _)
  have hmean : ∀ j (g : Finset V → ℝ),
      ∑ A, π j A * g A = bernoulliMean ((1 / 2) ^ j) univ g := fun j g => by
    rw [bernoulliMean, powerset_univ]
  have h := isDEmbeddingOf_of_convexCombination (V := V) (p := p) hp (ρ := dist)
    (D := 48 * (Nat.log 2 (Fintype.card V) + 1))
    (α := fun A => (∑ j ∈ Icc 1 q, π j A) / q) (φ := fun A v => infDist v A)
    (by push_cast [hq] at hq1; linarith)
    (fun A => div_nonneg (sum_nonneg fun j _ => hπ j A) (by linarith)) ?_
    (fun A u v => abs_infDist_sub_le _ u v) ?_
  · exact ⟨_, h⟩
  · rw [← sum_div, sum_comm]
    have h1 : ∀ j, ∑ A, π j A = 1 := fun j => by
      have := hmean j fun _ => 1
      simpa using this
    simp only [h1, sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one, Nat.add_sub_cancel]
    exact div_self (by linarith)
  · intro u v
    obtain ⟨Δ, hΔ0, hΔ, hprob⟩ := exists_sum_eq_and_le_bernoulliProb u v
    have h1 : ∀ j ∈ Icc 1 q, Δ j / 12 ≤ ∑ A, π j A * |infDist u A - infDist v A| := by
      intro j hj
      rw [hmean]
      calc Δ j / 12 = Δ j * (1 / 12) := by ring
        _ ≤ Δ j * bernoulliProb ((1 / 2) ^ j) univ
              (fun A : Finset V => Δ j ≤ |infDist u A - infDist v A|) :=
            mul_le_mul_of_nonneg_left (hprob j (mem_Icc.1 hj).1) (hΔ0 j)
        _ ≤ _ := by
            rw [bernoulliProb, ← bernoulliMean_const_mul]
            refine bernoulliMean_mono (by positivity) (hle j) fun A _ => ?_
            split_ifs with h2
            · simpa using h2
            · simp
    calc dist u v / (48 * (Nat.log 2 (Fintype.card V) + 1)) = (∑ j ∈ Icc 1 q, Δ j / 12) / q := by
          rw [← sum_div, hΔ, hq]
          push_cast
          field_simp
          ring
      _ ≤ (∑ j ∈ Icc 1 q, ∑ A, π j A * |infDist u A - infDist v A|) / q :=
          div_le_div_of_nonneg_right (sum_le_sum h1) (by linarith)
      _ = _ := by
          rw [sum_comm, sum_div]
          exact sum_congr rfl fun A _ => by rw [← sum_mul]; ring

/-- **The dimension `O(log² n)`.** Every metric space with `n` points has, for every `1 ≤ p < ∞`, an
embedding of distortion at most `144 (⌊log₂ n⌋ + 1)` into `ℓ_p^d`, where
`d = (⌊log₂ n⌋ + 1) ⌈96 ln n⌉`.
(J. Matoušek, *Lectures on Discrete Geometry*, Section 15.7, p. 391, and Exercise 15.7.2.) -/
theorem exists_isDEmbedding_piLp_fin (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    ∃ f : V → PiLp p fun _ : Fin ((Nat.log 2 (Fintype.card V) + 1) *
        ⌈96 * Real.log (Fintype.card V)⌉₊) => ℝ,
      IsDEmbedding (144 * (Nat.log 2 (Fintype.card V) + 1)) f := by
  classical
  set q := Nat.log 2 (Fintype.card V) + 1 with hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hqc : (Nat.log 2 (Fintype.card V) : ℝ) + 1 = q := by rw [hq]; push_cast; rfl
  rw [hqc]
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact ⟨fun _ => 0, by linarith, 1, one_pos, fun u v => by simp [Subsingleton.elim u v]⟩
  set n : ℝ := (Fintype.card V : ℝ) with hn
  set m := ⌈96 * Real.log n⌉₊ with hm
  have hn1 : 1 < n := by
    rw [hn]
    exact_mod_cast Fintype.one_lt_card (α := V)
  have hlog : 0 < Real.log n := Real.log_pos hn1
  have hmn : 96 * Real.log n ≤ m := Nat.le_ceil _
  have hm0 : (0 : ℝ) < m := by linarith
  choose Δ hΔ0 hΔ hprob using fun u v : V => exists_sum_eq_and_le_bernoulliProb u v
  let good : ℕ → V × V → Finset V → Prop := fun j e A =>
    Δ e.1 e.2 j ≤ |infDist e.1 A - infDist e.2 A|
  -- for every density `m` sets with many good ones for all pairs
  have hsets : ∀ j, ∃ A : Fin m → Finset V, 1 ≤ j → ∀ e, (m : ℝ) / 36 ≤ #{k | good j e (A k)} := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact ⟨fun _ => ∅, fun h => by omega⟩
    obtain ⟨A, hA⟩ := exists_sum_pow_card_le (V := (univ : Finset V)) (p := (1 / 2) ^ j)
      (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num) univ (good j) (fun e _ => hprob e.1 e.2 j hj) m
    refine ⟨A, fun _ e => ?_⟩
    have h1 : (#(univ : Finset (V × V)) : ℝ) = Real.exp (2 * Real.log n) := by
      rw [card_univ, Fintype.card_prod, two_mul, Real.exp_add, Real.exp_log (by linarith), hn]
      push_cast
      rfl
    have h2 : (1 - (1 - 1 / 2) * (1 / 12) : ℝ) ^ m ≤ Real.exp (-(m / 24)) := by
      calc _ ≤ Real.exp (-(1 / 24)) ^ m := pow_le_pow_left₀ (by norm_num)
            (by linarith [Real.add_one_le_exp (-(1 / 24) : ℝ)]) _
        _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
    have h3 : (1 / 2 : ℝ) ^ #{k | good j e (A k)} ≤ Real.exp (-(m / 48)) := by
      refine (single_le_sum (f := fun e => (1 / 2 : ℝ) ^ #{k | good j e (A k)})
        (fun e _ => by positivity) (mem_univ e)).trans (hA.trans ?_)
      rw [h1]
      refine (mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)).trans ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h4 := Real.log_le_log (by positivity) h3
    rw [Real.log_exp, Real.log_pow, one_div, Real.log_inv] at h4
    have h5 := Real.log_two_lt_d9
    have h6 : (0 : ℝ) ≤ #{k | good j e (A k)} := Nat.cast_nonneg _
    nlinarith
  choose A hA using hsets
  let ι := Fin (q * m)
  let φ : ι → V → ℝ := fun i v =>
    infDist v (A ((finProdFinEquiv.symm i).1 + 1) (finProdFinEquiv.symm i).2)
  refine ⟨_, isDEmbeddingOf_of_convexCombination (V := V) (p := p) hp (ρ := dist)
    (α := fun _ : ι => ((q : ℝ) * m)⁻¹) (φ := φ) (by linarith) (fun _ => by positivity) ?_
    (fun i u v => abs_infDist_sub_le _ u v) fun u v => ?_⟩
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (by positivity)
  · have h1 : ∑ i : ι, |φ i u - φ i v| = ∑ j : Fin q, ∑ k : Fin m,
        |infDist u (A (j + 1) k) - infDist v (A (j + 1) k)| := by
      rw [← Fintype.sum_prod_type', ← finProdFinEquiv.sum_comp]
      simp only [φ, Equiv.symm_apply_apply]
    have h2 : ∀ j : ℕ, 1 ≤ j → m / 36 * Δ u v j ≤
        ∑ k : Fin m, |infDist u (A j k) - infDist v (A j k)| := fun j hj => by
      calc _ ≤ (#{k | good j (u, v) (A j k)} : ℝ) * Δ u v j :=
            mul_le_mul_of_nonneg_right (hA j hj (u, v)) (hΔ0 u v j)
        _ = ∑ k with good j (u, v) (A j k), Δ u v j := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ k with good j (u, v) (A j k), |infDist u (A j k) - infDist v (A j k)| :=
            sum_le_sum fun k hk => (mem_filter.1 hk).2
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
    have h3 : m / 36 * (dist u v / 4) ≤ ∑ i : ι, |φ i u - φ i v| := by
      rw [h1, ← hΔ u v, sum_Icc_eq_sum_fin, mul_sum]
      exact sum_le_sum fun j _ => h2 _ (by omega)
    rw [← mul_sum]
    calc dist u v / (144 * q) = ((q : ℝ) * m)⁻¹ * (m / 36 * (dist u v / 4)) := by
          field_simp
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- **Dimension `O(log n)` for `p = 2`.** Every metric space with `n` points has an embedding of
distortion at most `96 (⌊log₂ n⌋ + 1)` into the Euclidean space of every dimension `k ≥ 41 ln n`.
(J. Matoušek, *Lectures on Discrete Geometry*, Section 15.7, p. 391.) -/
theorem exists_isDEmbedding_euclideanSpace {k : ℕ} (hk : 41 * Real.log (Fintype.card V) ≤ k) :
    ∃ f : V → EuclideanSpace ℝ (Fin k),
      IsDEmbedding (96 * (Nat.log 2 (Fintype.card V) + 1)) f := by
  obtain ⟨f, hf⟩ := exists_isDEmbedding_piLp (V := V) 2 (by norm_num)
  obtain ⟨T, hT1, r, hr, hT⟩ := exists_continuousLinearMap_isDEmbeddingOf (ι := Fin k)
    (E := EuclideanSpace ℝ (Finset V)) f one_pos le_rfl (by simpa using hk)
  obtain ⟨hf1, s, hs, hf⟩ := hf
  refine ⟨fun v => T (f v), by linarith, r * s, by positivity, fun u v => ⟨?_, ?_⟩⟩
  · calc r * s * dist u v = r * (s * dist u v) := by ring
      _ ≤ r * dist (f u) (f v) := mul_le_mul_of_nonneg_left (hf u v).1 hr.le
      _ ≤ _ := (hT u v).1
  · refine (hT u v).2.trans ((mul_le_mul_of_nonneg_left (hf u v).2 (by positivity)).trans_eq ?_)
    ring

end Embedding

end TopComb.MetricEmbeddings
