module

public import Mathlib.Probability.Moments.Variance

/-!
# A lower bound for sums of independent Bernoulli variables

Let `X i`, `i ∈ ι`, be `n` pairwise independent random variables with the value `1` with probability
`p` and the value `0` with probability `1 - p`. If `n p ≥ 8`, then `∑ X i ≥ n p / 2` with
probability at least `1 / 2`. This follows from Chebyshev's inequality, because the variance of the
sum is at most `n p`.

* `TopComb.half_le_measureReal_sum`: this statement.
* `TopComb.half_le_measureReal_pi_card`: if `μ S ≥ p` and `s p ≥ 8`, then among `s` independent
  random points at least `s p / 2` lie in `S`, with probability at least `1 / 2`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Lemma 10.2.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace TopComb

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype ι]
  {p : ℝ}

/-- **The lower tail of the binomial distribution** (J. Matoušek, *Lectures on Discrete Geometry*,
Lemma 10.2.6). For pairwise independent random variables `X i`, `i ∈ ι`, with the values `1` and `0`
with the probabilities `p` and `1 - p`, the sum is at least `n p / 2` with probability at least
`1 / 2`, if `n p ≥ 8` for the number `n` of the variables. -/
theorem half_le_measureReal_sum {X : ι → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (h01 : ∀ i, ∀ᵐ ω ∂μ, X i ω = 0 ∨ X i ω = 1) (hp : ∀ i, μ.real {ω | X i ω = 1} = p)
    (hind : Pairwise fun i j => X i ⟂ᵢ[μ] X j) (h : 8 ≤ Fintype.card ι * p) :
    1 / 2 ≤ μ.real {ω | Fintype.card ι * p / 2 ≤ ∑ i, X i ω} := by
  classical
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hL2 (i : ι) : MemLp (X i) 2 μ := by
    refine MemLp.of_bound (hX i).aestronglyMeasurable 1 ?_
    filter_upwards [h01 i] with ω hω
    rcases hω with h1 | h1 <;> simp [h1]
  have hE (i : ι) : μ[X i] = p := by
    have h1 : X i =ᵐ[μ] {ω | X i ω = 1}.indicator 1 := by
      filter_upwards [h01 i] with ω hω
      rcases hω with h1 | h1 <;> simp [h1]
    have h2 : MeasurableSet {ω | X i ω = 1} := hX i (measurableSet_singleton 1)
    rw [integral_congr_ae h1, integral_indicator_one h2, hp]
  have hV (i : ι) : Var[X i; μ] ≤ p := by
    refine (variance_le_expectation_sq (hX i).aestronglyMeasurable).trans_eq ?_
    rw [← hE i]
    refine integral_congr_ae ?_
    filter_upwards [h01 i] with ω hω
    rcases hω with h1 | h1 <;> simp [h1]
  let Z : Ω → ℝ := ∑ i, X i
  have hZ : MemLp Z 2 μ := memLp_finsetSum' _ fun i _ => hL2 i
  have hEZ : μ[Z] = n * p := by
    have h1 : μ[Z] = ∑ i, μ[X i] := by
      rw [← integral_finsetSum _ fun i _ => (hL2 i).integrable one_le_two]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by simp [Z])
    rw [h1, Finset.sum_congr rfl fun i _ => hE i, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  have hVZ : Var[Z; μ] ≤ n * p := by
    rw [IndepFun.variance_sum (fun i _ => hL2 i) fun i _ j _ hij => hind hij]
    refine (Finset.sum_le_sum fun i _ => hV i).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : 0 < n * p / 2 := by linarith
  have hcheb : μ.real {ω | n * p / 2 ≤ |Z ω - μ[Z]|} ≤ 1 / 2 := by
    refine ENNReal.toReal_le_of_le_ofReal (by norm_num)
      ((meas_ge_le_variance_div_sq hZ hc).trans (ENNReal.ofReal_le_ofReal ?_))
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hmeas : MeasurableSet {ω | n * p / 2 ≤ ∑ i, X i ω} :=
    measurableSet_le measurable_const (Finset.measurable_fun_sum _ fun i _ => hX i)
  have hsub : {ω | n * p / 2 ≤ ∑ i, X i ω}ᶜ ⊆ {ω | n * p / 2 ≤ |Z ω - μ[Z]|} := by
    intro ω hω
    have h1 : ∑ i, X i ω < n * p / 2 := not_le.1 hω
    have h2 : Z ω = ∑ i, X i ω := by simp [Z]
    change n * p / 2 ≤ |Z ω - μ[Z]|
    rw [hEZ, abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  have h1 := (measureReal_mono hsub (measure_ne_top _ _)).trans hcheb
  rw [probReal_compl_eq_one_sub hmeas] at h1
  linarith

open scoped Classical in
/-- **Random points in a set of positive measure.** Let `S` be a set of measure at least `p` and let
`s p ≥ 8`. Among `s` independent random points with the distribution `μ` there are at least
`s p / 2` points of `S`, with probability at least `1 / 2`. -/
theorem half_le_measureReal_pi_card {S : Set Ω} (hS : MeasurableSet S) (hp : p ≤ μ.real S)
    (h : 8 ≤ Fintype.card ι * p) :
    1 / 2 ≤ (Measure.pi fun _ : ι => μ).real
      {x | Fintype.card ι * p / 2 ≤ (Finset.univ.filter fun i => x i ∈ S).card} := by
  let f : Ω → ℝ := S.indicator 1
  have hf : Measurable f := measurable_one.indicator hS
  have h1 := half_le_measureReal_sum (μ := Measure.pi fun _ : ι => μ) (p := μ.real S)
    (X := fun i x => f (x i)) (fun i => hf.comp (measurable_pi_apply i))
    (fun i => Filter.Eventually.of_forall fun x => by
      by_cases hx : x i ∈ S <;> simp [f, hx])
    (fun i => by
      have h2 : {x : ι → Ω | f (x i) = 1} = Function.eval i ⁻¹' S := by
        ext x
        by_cases hx : x i ∈ S <;> simp [f, hx]
      rw [h2, measureReal_def, (measurePreserving_eval (fun _ : ι => μ) i).measure_preimage
        hS.nullMeasurableSet, ← measureReal_def])
    (fun i j hij => (iIndepFun_pi (X := fun _ : ι => f) fun _ => hf.aemeasurable).indepFun hij)
    (h.trans (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)))
  refine h1.trans (measureReal_mono (fun x hx => ?_) (measure_ne_top _ _))
  have h3 : ∑ i, f (x i) = ((Finset.univ.filter fun i => x i ∈ S).card : ℝ) := by
    simp [f, Set.indicator_apply]
  refine le_trans ?_ ((show _ ≤ _ from hx).trans_eq h3)
  have := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
  linarith

end TopComb
