module

public import TopComb.MetricEmbeddings.ProjectionLengths
public import TopComb.MeasureConcentration.SphereIsoperimetry
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The length of a projection of a random unit vector: tails from the isoperimetric inequality

Let `x` be a uniformly distributed unit vector of a Euclidean space of dimension `n ≥ 2`, and let
`f(x)` be the length of its orthogonal projection on the span of `k` orthonormal vectors. The
isoperimetric inequality on the sphere gives the bound `2 exp (-t² n / 2)` for the probability of
`f ≥ m + t` and of `f ≤ m - t`, where `m` is a median of `f`. With this bound the comparison of `m`
with the second moment `E f² = k / n` shows `m ≥ √(k / n) / 2` for `k ≥ 10 log n`.

* `TopComb.MetricEmbeddings.uniformSphereMeasure_add_le_norm_rowMap_exp`,
  `TopComb.MetricEmbeddings.uniformSphereMeasure_norm_rowMap_le_sub_exp`: the tails.
* `TopComb.MetricEmbeddings.card_div_finrank_le`: the second moment and the median.
* `TopComb.MetricEmbeddings.sqrt_div_le_two_mul_of_ten_mul_log_le`: the size of the median.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Lemma 15.2.2.
-/

public section

open MeasureTheory Real Metric Module TauCeti.Probability

namespace TopComb.MetricEmbeddings

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {b : ι → E}
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The upper tail.** If `f ≤ m` with probability at least `1 / 2`, then `f ≥ m + t` with
probability at most `2 exp (-t² n / 2)`.
(J. Matoušek, *Lectures on Discrete Geometry*, Lemma 15.2.2.) -/
theorem uniformSphereMeasure_add_le_norm_rowMap_exp (hn : 2 ≤ finrank ℝ E) (hb : Orthonormal ℝ b)
    {m t : ℝ} (hm : 1 / 2 ≤ (uniformSphereMeasure E).real {x | ‖rowMap b (x : E)‖ ≤ m})
    (ht : 0 ≤ t) :
    (uniformSphereMeasure E).real {x | m + t ≤ ‖rowMap b (x : E)‖} ≤
      2 * exp (-t ^ 2 * finrank ℝ E / 2) := by
  simpa using uniformSphereMeasure_add_le_exp hn (lipschitzWith_norm_rowMap hb) one_pos hm ht

/-- **The lower tail.** If `f ≥ m` with probability at least `1 / 2`, then `f ≤ m - t` with
probability at most `2 exp (-t² n / 2)`.
(J. Matoušek, *Lectures on Discrete Geometry*, Lemma 15.2.2.) -/
theorem uniformSphereMeasure_norm_rowMap_le_sub_exp (hn : 2 ≤ finrank ℝ E) (hb : Orthonormal ℝ b)
    {m t : ℝ} (hm : 1 / 2 ≤ (uniformSphereMeasure E).real {x | m ≤ ‖rowMap b (x : E)‖})
    (ht : 0 ≤ t) :
    (uniformSphereMeasure E).real {x | ‖rowMap b (x : E)‖ ≤ m - t} ≤
      2 * exp (-t ^ 2 * finrank ℝ E / 2) := by
  simpa using uniformSphereMeasure_le_sub_exp hn (lipschitzWith_norm_rowMap hb) one_pos hm ht

/-- **The second moment and a threshold `s`.** Since `f ≤ 1`, the mean `k / n` of `f²` is at most
`s² + P (f ≥ s)`. -/
theorem card_div_finrank_le [Nontrivial E] (hb : Orthonormal ℝ b) {s : ℝ} :
    (Fintype.card ι : ℝ) / finrank ℝ E ≤
      s ^ 2 + (uniformSphereMeasure E).real {x | s ≤ ‖rowMap b (x : E)‖} := by
  set A : Set (sphere (0 : E) 1) := {x | s ≤ ‖rowMap b (x : E)‖}
  have hA : MeasurableSet A := measurableSet_le (by fun_prop) (by fun_prop)
  have hi : Integrable (A.indicator (1 : sphere (0 : E) 1 → ℝ)) (uniformSphereMeasure E) :=
    (integrable_const (1 : ℝ)).indicator hA
  calc (Fintype.card ι : ℝ) / finrank ℝ E
      = ∫ x : sphere (0 : E) 1, ‖rowMap b (x : E)‖ ^ 2 ∂uniformSphereMeasure E :=
        (integral_norm_sq_rowMap hb).symm
    _ ≤ ∫ x, (s ^ 2 + A.indicator 1 x) ∂uniformSphereMeasure E := by
        refine integral_mono ((show Continuous fun x : sphere (0 : E) 1 => ‖rowMap b (x : E)‖ ^ 2 by
          fun_prop).integrable_of_hasCompactSupport (.of_compactSpace _))
          ((integrable_const _).add hi) fun x => ?_
        by_cases hx : x ∈ A
        · have h1 : ‖rowMap b (x : E)‖ ≤ 1 := by simpa using norm_rowMap_le hb (x : E)
          have h2 : ‖rowMap b (x : E)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h1
          simp only [Set.indicator_of_mem hx, Pi.one_apply]
          nlinarith [sq_nonneg s]
        · simp only [Set.indicator_of_notMem hx, add_zero]
          exact pow_le_pow_left₀ (norm_nonneg _) (not_le.1 hx).le 2
    _ = s ^ 2 + (uniformSphereMeasure E).real A := by
        rw [integral_add (g := A.indicator 1) (integrable_const _) hi, integral_indicator_one hA]
        simp

/-- **The size of the median for `k ≥ 10 log n`.** If `n ≥ 2` and `k ≥ 10 log n`, then every median
of the length of the projection is at least `√(k / n) / 2`. The proof inserts `t ≈ √(k / (5 n))` in
`k / n ≤ (m + t)² + 2 exp (-t² n / 2)`. For `n < 8` no `k ≤ n` satisfies the condition.
(J. Matoušek, *Lectures on Discrete Geometry*, Lemma 15.2.2.) -/
theorem sqrt_div_le_two_mul_of_ten_mul_log_le (hb : Orthonormal ℝ b) (hn : 2 ≤ finrank ℝ E)
    (hk : 10 * log (finrank ℝ E) ≤ Fintype.card ι) {m : ℝ}
    (hm : 1 / 2 ≤ (uniformSphereMeasure E).real {x | ‖rowMap b (x : E)‖ ≤ m}) :
    √(Fintype.card ι / finrank ℝ E) ≤ 2 * m := by
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have h0 : 0 ≤ m := by
    by_contra! h
    have h1 : {x : sphere (0 : E) 1 | ‖rowMap b (x : E)‖ ≤ m} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx => (h.trans_le (norm_nonneg _)).not_ge hx
    rw [h1, measureReal_empty] at hm
    norm_num at hm
  have hkn : (Fintype.card ι : ℝ) ≤ finrank ℝ E := by
    exact_mod_cast hb.linearIndependent.fintype_card_le_finrank
  have hn' : (2 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < finrank ℝ E := by linarith
  set n : ℝ := (finrank ℝ E : ℝ) with hndef
  set k : ℝ := (Fintype.card ι : ℝ)
  -- the condition implies `n ≥ 8`
  have h2 := Real.log_two_gt_d9
  have hlog2 : log 2 ≤ log n := log_le_log (by norm_num) hn'
  have hlog4 : log 4 ≤ log n := log_le_log (by norm_num) (by linarith)
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num
  have h8 : log 8 = 3 * log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]
    norm_num
  have hlog8 : log 8 ≤ log n := log_le_log (by norm_num) (by linarith)
  have hk20 : 20 ≤ k := by linarith
  set s := √(k / n) with hs
  have hs2 : s ^ 2 = k / n := Real.sq_sqrt (by positivity)
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hexp : 2 * exp (-(4473 / 10000 * s) ^ 2 * n / 2) ≤ 1 / 10 * s ^ 2 := by
    have h1 : -(4473 / 10000 * s) ^ 2 * n / 2 ≤ -log n := by
      have h2 : s ^ 2 * n = k := by rw [hs2]; field_simp
      nlinarith
    calc 2 * exp (-(4473 / 10000 * s) ^ 2 * n / 2) ≤ 2 * exp (-log n) := by gcongr
      _ = 1 / 10 * (20 / n) := by rw [exp_neg, exp_log hn0]; ring
      _ ≤ 1 / 10 * s ^ 2 := by rw [hs2]; gcongr
  have h3 := (card_div_finrank_le hb (s := m + 4473 / 10000 * s)).trans
    (add_le_add_right (uniformSphereMeasure_add_le_norm_rowMap_exp hn hb hm (by positivity)) _)
  rw [← hndef] at h3
  change k / n ≤ _ at h3
  rw [← hs2] at h3
  by_contra! h4
  have h5 : m + 4473 / 10000 * s < 9473 / 10000 * s := by linarith
  have h6 := pow_le_pow_left₀ (by positivity) h5.le 2
  nlinarith [pow_pos hs0 2]

end TopComb.MetricEmbeddings
