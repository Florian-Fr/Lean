module

public import TopComb.MetricEmbeddings.RandomRows
public import TopComb.MeasureConcentration.Sphere
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments
import TopComb.MeasureConcentration.SphereFromGauss

/-!
# The length of a projection of a random unit vector

Let `x` be a uniformly distributed unit vector of a Euclidean space of dimension `n`, and let
`b_1, …, b_k` be orthonormal. The length `f(x) = √(⟪b_1, x⟫² + … + ⟪b_k, x⟫²)` of the orthogonal
projection of `x` on the span of the `b_i` is a function with Lipschitz constant `1`, and
`E f² = k / n`. So `f` is concentrated around its median, and the median is close to `√(k / n)`.

A median is described by the inequalities `1 / 2 ≤ P (f ≤ m)` and `1 / 2 ≤ P (m ≤ f)`, and each
statement assumes only those that it needs.

## Main results

* `lipschitzWith_norm_rowMap`, `integral_norm_sq_rowMap`: the Lipschitz constant and the second
  moment.
* `uniformSphereMeasure_add_le_norm_rowMap`, `uniformSphereMeasure_norm_rowMap_le_sub`: the tails
  `2 exp (-t² n / 4)`.
* `sqrt_div_le_two_mul_of_log_le`: the median is at least `√(k / n) / 2` if `k ≥ 20 log n`, `n ≥ 3`.
* `abs_sub_sqrt_div_le`: a median differs from `√(k / n)` by at most `10 / √n`, for all `k`.
* `sqrt_div_le_two_mul_of_card`: the median is at least `√(k / n) / 2` if `k ≥ 400`.

## References

* J. Matoušek, *Lectures on Discrete Geometry* (2002), Lemma 15.2.2.
* S. Dasgupta, A. Gupta, *An elementary proof of a theorem of Johnson and Lindenstrauss*, Random
  Structures Algorithms 22 (2003), 60–65.
-/

public section

open MeasureTheory ProbabilityTheory Real Metric Module TauCeti.Probability
open scoped NNReal RealInnerProductSpace

namespace TopComb.MetricEmbeddings

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {b : ι → E}

/-- The projection on orthonormal vectors does not increase lengths. -/
theorem norm_rowMap_le (hb : Orthonormal ℝ b) (x : E) : ‖rowMap b x‖ ≤ ‖x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg x)
  rw [norm_sq_rowMap]
  simpa using hb.sum_inner_products_le (x := x) (s := Finset.univ)

/-- The length of the projection is a function on the sphere with Lipschitz constant `1`. -/
theorem lipschitzWith_norm_rowMap (hb : Orthonormal ℝ b) :
    LipschitzWith 1 fun x : sphere (0 : E) 1 => ‖rowMap b (x : E)‖ :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq, dist_eq_norm]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← map_sub]
    exact norm_rowMap_le hb _

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The second moment.** The squared length of the projection has the mean `k / n`. -/
theorem integral_norm_sq_rowMap (hb : Orthonormal ℝ b) :
    ∫ x : sphere (0 : E) 1, ‖rowMap b (x : E)‖ ^ 2 ∂uniformSphereMeasure E =
      Fintype.card ι / finrank ℝ E := by
  simp only [norm_sq_rowMap]
  rw [integral_finsetSum _ fun i _ =>
    (show Continuous fun x : sphere (0 : E) 1 => ⟪b i, (x : E)⟫ ^ 2 by
      fun_prop).integrable_of_hasCompactSupport (.of_compactSpace _)]
  simp only [sq, integral_inner_mul_inner_uniformSphereMeasure, real_inner_self_eq_norm_sq,
    hb.norm_eq_one]
  simp [div_eq_mul_inv]

/-! ### Tails -/

/-- **The upper tail.** If `f ≤ m` with probability at least `1 / 2`, then `f ≥ m + t` with
probability at most `2 exp (-t² n / 4)`.
(J. Matoušek, *Lectures on Discrete Geometry*, Lemma 15.2.2.) -/
theorem uniformSphereMeasure_add_le_norm_rowMap (hb : Orthonormal ℝ b) {m t : ℝ}
    (hm : 1 / 2 ≤ (uniformSphereMeasure E).real {x | ‖rowMap b (x : E)‖ ≤ m}) (ht : 0 ≤ t) :
    (uniformSphereMeasure E).real {x | m + t ≤ ‖rowMap b (x : E)‖} ≤
      2 * exp (-t ^ 2 * finrank ℝ E / 4) := by
  simpa using uniformSphereMeasure_add_le (lipschitzWith_norm_rowMap hb) hm ht

/-- **The lower tail.** If `f ≥ m` with probability at least `1 / 2`, then `f ≤ m - t` with
probability at most `2 exp (-t² n / 4)`.
(J. Matoušek, *Lectures on Discrete Geometry*, Lemma 15.2.2.) -/
theorem uniformSphereMeasure_norm_rowMap_le_sub (hb : Orthonormal ℝ b) {m t : ℝ}
    (hm : 1 / 2 ≤ (uniformSphereMeasure E).real {x | m ≤ ‖rowMap b (x : E)‖}) (ht : 0 ≤ t) :
    (uniformSphereMeasure E).real {x | ‖rowMap b (x : E)‖ ≤ m - t} ≤
      2 * exp (-t ^ 2 * finrank ℝ E / 4) := by
  simpa using uniformSphereMeasure_le_sub (lipschitzWith_norm_rowMap hb) hm ht

/-! ### The size of the median -/

/-- The upper half of the median condition bounds the median from below by `0`. -/
private theorem nonneg_of_half_le {m : ℝ}
    (hm : 1 / 2 ≤ (uniformSphereMeasure E).real {x | ‖rowMap b (x : E)‖ ≤ m}) : 0 ≤ m := by
  by_contra! h
  have : {x : sphere (0 : E) 1 | ‖rowMap b (x : E)‖ ≤ m} = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx => (h.trans_le (norm_nonneg _)).not_ge hx
  rw [this, measureReal_empty] at hm
  norm_num at hm

/-- The second moment is at most `(m + t)² + P (f ≥ m + t)`, since `f ≤ 1`. -/
private theorem card_div_le [Nontrivial E] (hb : Orthonormal ℝ b) {m t : ℝ}
    (hm : 1 / 2 ≤ (uniformSphereMeasure E).real {x | ‖rowMap b (x : E)‖ ≤ m}) (ht : 0 ≤ t) :
    (Fintype.card ι : ℝ) / finrank ℝ E ≤ (m + t) ^ 2 + 2 * exp (-t ^ 2 * finrank ℝ E / 4) := by
  have h0 := nonneg_of_half_le hm
  let A : Set (sphere (0 : E) 1) := {x | m + t ≤ ‖rowMap b (x : E)‖}
  have hA : MeasurableSet A := measurableSet_le (by fun_prop) (by fun_prop)
  rw [← integral_norm_sq_rowMap hb]
  calc ∫ x : sphere (0 : E) 1, ‖rowMap b (x : E)‖ ^ 2 ∂uniformSphereMeasure E
      ≤ ∫ x, ((m + t) ^ 2 + A.indicator 1 x) ∂uniformSphereMeasure E := by
        refine integral_mono ((show Continuous fun x : sphere (0 : E) 1 => ‖rowMap b (x : E)‖ ^ 2 by
          fun_prop).integrable_of_hasCompactSupport (.of_compactSpace _))
          ((integrable_const _).add ((integrable_const 1).indicator hA)) fun x => ?_
        by_cases hx : x ∈ A
        · have h1 : ‖rowMap b (x : E)‖ ≤ 1 := by simpa using norm_rowMap_le hb (x : E)
          have h2 : ‖rowMap b (x : E)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h1
          simp only [Set.indicator_of_mem hx, Pi.one_apply]
          nlinarith [sq_nonneg (m + t)]
        · simp only [Set.indicator_of_notMem hx, add_zero]
          exact pow_le_pow_left₀ (norm_nonneg _) (not_le.1 hx).le 2
    _ = (m + t) ^ 2 + (uniformSphereMeasure E).real A := by
        rw [integral_add (g := A.indicator 1) (integrable_const _)
          ((integrable_const (1 : ℝ)).indicator hA), integral_indicator_one hA]
        simp
    _ ≤ _ := by
        gcongr
        exact uniformSphereMeasure_add_le_norm_rowMap hb hm ht

/-- **The size of the median for `k ≥ 20 log n`.** If `n ≥ 3` and `k ≥ 20 log n`, then every median
of the length of the projection is at least `√(k / n) / 2`. The proof inserts `t ≈ √(k / (5 n))` in
`k / n ≤ (m + t)² + 2 exp (-t² n / 4)`.
(J. Matoušek, *Lectures on Discrete Geometry*, Lemma 15.2.2.) -/
theorem sqrt_div_le_two_mul_of_log_le (hb : Orthonormal ℝ b) (hn : 3 ≤ finrank ℝ E)
    (hk : 20 * log (finrank ℝ E) ≤ Fintype.card ι) {m : ℝ}
    (hm : 1 / 2 ≤ (uniformSphereMeasure E).real {x | ‖rowMap b (x : E)‖ ≤ m}) :
    √(Fintype.card ι / finrank ℝ E) ≤ 2 * m := by
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have h0 := nonneg_of_half_le hm
  have hn' : (3 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < finrank ℝ E := by linarith
  set n : ℝ := (finrank ℝ E : ℝ)
  set k : ℝ := (Fintype.card ι : ℝ)
  have hlog : 1 ≤ log n := by
    rw [Real.le_log_iff_exp_le hn0]
    linarith [Real.exp_one_lt_d9]
  have hk20 : 20 ≤ k := by linarith
  set s := √(k / n) with hs
  have hs2 : s ^ 2 = k / n := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hexp : 2 * exp (-(4473 / 10000 * s) ^ 2 * n / 4) ≤ 1 / 10 * s ^ 2 := by
    have h1 : (-(4473 / 10000 * s) ^ 2 * n / 4) ≤ -log n := by
      have h2 : s ^ 2 * n = k := by rw [hs2]; field_simp
      nlinarith
    calc 2 * exp (-(4473 / 10000 * s) ^ 2 * n / 4) ≤ 2 * exp (-log n) := by gcongr
      _ = 1 / 10 * (20 / n) := by rw [exp_neg, exp_log hn0]; ring
      _ ≤ 1 / 10 * s ^ 2 := by rw [hs2]; gcongr
  have h3 : s ^ 2 ≤ (m + 4473 / 10000 * s) ^ 2 + 2 * exp (-(4473 / 10000 * s) ^ 2 * n / 4) := by
    rw [hs2]
    exact card_div_le hb hm (by positivity)
  by_contra! h4
  have h5 : m + 4473 / 10000 * s < 9473 / 10000 * s := by linarith
  have h6 := pow_le_pow_left₀ (by positivity) h5.le 2
  have h7 : 0 < s := by linarith
  nlinarith [pow_pos h7 2]

private theorem one_add_sq_div_two_le_cosh (x : ℝ) : 1 + x ^ 2 / 2 ≤ cosh x := by
  have h := sum_le_hasSum (Finset.range 2) (fun n _ => by
    rw [pow_mul]; positivity) (Real.hasSum_cosh x)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- The second moment of a sub-Gaussian variable is at most the variance proxy. -/
private theorem integral_sq_le_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {c : ℝ≥0} (h : HasSubgaussianMGF X c P) :
    ∫ ω, X ω ^ 2 ∂P ≤ c := by
  have hi : Integrable (fun ω => X ω ^ 2) P := (h.memLp 2).integrable_sq
  have key : ∀ s : ℝ, 0 < s → c * s ^ 2 / 2 ≤ 1 →
      ∫ ω, X ω ^ 2 ∂P ≤ c + c ^ 2 / 2 * s ^ 2 := fun s hs hs1 => by
    have h1 : 1 + s ^ 2 / 2 * ∫ ω, X ω ^ 2 ∂P ≤ exp (c * s ^ 2 / 2) := by
      calc 1 + s ^ 2 / 2 * ∫ ω, X ω ^ 2 ∂P = ∫ ω, (1 + s ^ 2 / 2 * X ω ^ 2) ∂P := by
            rw [integral_add (integrable_const _) (hi.const_mul _), integral_const_mul]
            simp
        _ ≤ ∫ ω, (exp (s * X ω) + exp (-s * X ω)) / 2 ∂P := by
            refine integral_mono ((integrable_const _).add (hi.const_mul _))
              (((h.integrable_exp_mul s).add (h.integrable_exp_mul (-s))).div_const 2) fun ω => ?_
            have h2 := one_add_sq_div_two_le_cosh (s * X ω)
            rw [cosh_eq, ← neg_mul] at h2
            calc _ = 1 + (s * X ω) ^ 2 / 2 := by ring
              _ ≤ _ := h2
        _ ≤ _ := by
            have h3 := h.mgf_le s
            have h4 := h.mgf_le (-s)
            simp only [mgf, neg_sq] at h3 h4
            rw [integral_div, integral_add (h.integrable_exp_mul s) (h.integrable_exp_mul (-s))]
            linarith
    have h5 : exp (c * s ^ 2 / 2) ≤ 1 + c * s ^ 2 / 2 + (c * s ^ 2 / 2) ^ 2 := by
      have h6 : 0 ≤ c * s ^ 2 / 2 := by positivity
      have h7 := Real.abs_exp_sub_one_sub_id_le (x := c * s ^ 2 / 2) (by rwa [abs_of_nonneg h6])
      linarith [(abs_le.1 h7).2]
    have h8 : s ^ 2 * ∫ ω, X ω ^ 2 ∂P ≤ s ^ 2 * (c + c ^ 2 / 2 * s ^ 2) := by nlinarith
    exact le_of_mul_le_mul_left h8 (by positivity)
  have hlim : Filter.Tendsto (fun s : ℝ => (c : ℝ) + c ^ 2 / 2 * s ^ 2) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (c : ℝ)) := by
    have h1 : Continuous fun s : ℝ => (c : ℝ) + c ^ 2 / 2 * s ^ 2 := by fun_prop
    simpa using (h1.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  have h2 : Continuous fun s : ℝ => (c : ℝ) * s ^ 2 / 2 := by fun_prop
  have h3 : ∀ᶠ s in nhds (0 : ℝ), (c : ℝ) * s ^ 2 / 2 < 1 :=
    (h2.tendsto 0).eventually_lt_const (by simp)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h3] with s hs hs1
  exact key s hs hs1.le

/-- **The mean.** The mean of the length of the projection is between `√(k / n) - √(6 / n)` and
`√(k / n)`. -/
theorem integral_norm_rowMap_mem_Icc [Nontrivial E] (hb : Orthonormal ℝ b) :
    ∫ x : sphere (0 : E) 1, ‖rowMap b (x : E)‖ ∂uniformSphereMeasure E ∈
      Set.Icc (√(Fintype.card ι / finrank ℝ E) - √(6 / finrank ℝ E))
        √(Fintype.card ι / finrank ℝ E) := by
  set f : sphere (0 : E) 1 → ℝ := fun x => ‖rowMap b (x : E)‖ with hf
  set a := ∫ x, f x ∂uniformSphereMeasure E with ha
  have hc : ∀ g : sphere (0 : E) 1 → ℝ, Continuous g → Integrable g (uniformSphereMeasure E) :=
    fun g hg => hg.integrable_of_hasCompactSupport (.of_compactSpace g)
  have hfc : Continuous f := by fun_prop
  have ha0 : 0 ≤ a := integral_nonneg fun x => norm_nonneg _
  have h1 : ∫ x, (f x - a) ^ 2 ∂uniformSphereMeasure E = Fintype.card ι / finrank ℝ E - a ^ 2 := by
    have h2 : ∀ x, (f x - a) ^ 2 = f x ^ 2 - 2 * a * f x + a ^ 2 := fun x => by ring
    simp only [h2]
    rw [integral_add (hc _ (by fun_prop)) (hc _ (by fun_prop)),
      integral_sub (hc _ (by fun_prop)) (hc _ (by fun_prop)), integral_const_mul,
      integral_norm_sq_rowMap hb, integral_const, probReal_univ, one_smul]
    ring
  have h3 := integral_sq_le_of_hasSubgaussianMGF
    (hasSubgaussianMGF_uniformSphereMeasure (lipschitzWith_norm_rowMap hb))
  have h4 : 0 ≤ ∫ x, (f x - a) ^ 2 ∂uniformSphereMeasure E := integral_nonneg fun x => sq_nonneg _
  have h5 : ((6 * 1 ^ 2 / finrank ℝ E : ℝ≥0) : ℝ) = 6 / finrank ℝ E := by simp
  rw [h5] at h3
  change ∫ x, (f x - a) ^ 2 ∂uniformSphereMeasure E ≤ _ at h3
  rw [h1] at h3 h4
  set s := √(Fintype.card ι / finrank ℝ E) with hs
  have hs2 : s ^ 2 = Fintype.card ι / finrank ℝ E := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  rw [← hs2] at h3 h4
  have h6 : a ≤ s := by nlinarith
  refine ⟨?_, h6⟩
  have h7 : s - a ≤ √(6 / finrank ℝ E) := Real.le_sqrt_of_sq_le (by nlinarith)
  linarith

/-- **The order of the median.** For every `k` a median of the length of the projection on `k`
orthonormal vectors in dimension `n` differs from `√(k / n)` by at most `10 / √n`.
(J. Matoušek, *Lectures on Discrete Geometry*, Section 15.2, p. 360.) -/
theorem abs_sub_sqrt_div_le [Nontrivial E] (hb : Orthonormal ℝ b) {m : ℝ}
    (hm : 1 / 2 ≤ (uniformSphereMeasure E).real {x | ‖rowMap b (x : E)‖ ≤ m})
    (hm' : 1 / 2 ≤ (uniformSphereMeasure E).real {x | m ≤ ‖rowMap b (x : E)‖}) :
    |m - √(Fintype.card ι / finrank ℝ E)| ≤ 10 / √(finrank ℝ E) := by
  have hn : (0 : ℝ) < finrank ℝ E := by exact_mod_cast finrank_pos (R := ℝ) (M := E)
  have hr : 0 < √(finrank ℝ E) := Real.sqrt_pos.2 hn
  have h1 := abs_integral_uniformSphereMeasure_sub_le (lipschitzWith_norm_rowMap hb) hm hm'
  obtain ⟨h2, h3⟩ := integral_norm_rowMap_mem_Icc hb
  have h4 : √(6 / finrank ℝ E) ≤ 5 / 2 / √(finrank ℝ E) := by
    rw [Real.sqrt_div (by norm_num)]
    gcongr
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h5 : 4 * ((1 : ℝ≥0) : ℝ) * √(π / finrank ℝ E) ≤ 15 / 2 / √(finrank ℝ E) := by
    have h6 : √π ≤ 15 / 8 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith [Real.pi_lt_d2]
    calc 4 * ((1 : ℝ≥0) : ℝ) * √(π / finrank ℝ E) = 4 * √π / √(finrank ℝ E) := by
          rw [Real.sqrt_div pi_pos.le, NNReal.coe_one]
          ring
      _ ≤ 4 * (15 / 8) / √(finrank ℝ E) := by gcongr
      _ = _ := by ring
  have h7 : 10 / √(finrank ℝ E) = 15 / 2 / √(finrank ℝ E) + 5 / 2 / √(finrank ℝ E) := by ring
  rw [h7]
  have h8 := abs_le.1 (h1.trans h5)
  have h9 : 0 ≤ 5 / 2 / √(finrank ℝ E) := by positivity
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **The size of the median for `k ≥ 400`.** If `k ≥ 400`, then every median of the length of the
projection is at least `√(k / n) / 2`, in every dimension `n`. -/
theorem sqrt_div_le_two_mul_of_card (hb : Orthonormal ℝ b) (hk : 400 ≤ Fintype.card ι) {m : ℝ}
    (hm : 1 / 2 ≤ (uniformSphereMeasure E).real {x | ‖rowMap b (x : E)‖ ≤ m})
    (hm' : 1 / 2 ≤ (uniformSphereMeasure E).real {x | m ≤ ‖rowMap b (x : E)‖}) :
    √(Fintype.card ι / finrank ℝ E) ≤ 2 * m := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have : Nontrivial E := ⟨b hne.some, 0, hb.ne_zero _⟩
  have h1 := (abs_le.1 (abs_sub_sqrt_div_le hb hm hm')).1
  have h2 : 20 / √(finrank ℝ E) ≤ √(Fintype.card ι / finrank ℝ E) := by
    rw [Real.sqrt_div (by positivity)]
    gcongr
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    norm_num
    exact_mod_cast hk
  have h3 : 20 / √(finrank ℝ E) = 2 * (10 / √(finrank ℝ E)) := by ring
  linarith

end TopComb.MetricEmbeddings
