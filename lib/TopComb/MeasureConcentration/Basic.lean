module

public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Topology.MetricSpace.Thickening
public import PaperLib.Probability.Concentration.TalagrandCorollaries

/-!
# Concentration of measure in metric spaces

A probability measure `P` on a metric space has concentration with the bound `α` if `P B ≤ α t` for
all measurable sets `A` and `B` with `P A ≥ 1 / 2` whose points have distance at least `t`. This is
the same as a bound for the measure of the points outside the `t`-neighbourhood of `A`, and it is
equivalent to a bound for the deviation of Lipschitz functions from their medians.

* `TopComb.HasConcentration`: the definition.
* `TopComb.HasConcentration.measureReal_compl_cthickening_le`: the form with neighbourhoods.
* `TopComb.HasConcentration.measureReal_add_mul_le`,
  `TopComb.HasConcentration.measureReal_le_sub_mul`: a function with Lipschitz constant `K` that is
  at most `M` with probability at least `1 / 2` is at least `M + K t` with probability at most
  `α t`; the same for the other side.
* `TopComb.HasConcentration.abs_integral_sub_le`: the distance of a median and the mean.
* `TopComb.measureReal_pos_le_of_hasSubgaussianMGF`: if the deviation of `f` from its mean is
  sub-Gaussian with the constant `c` and `f ≤ 0` with probability at least `1 / 2`, then `f > t`
  with probability at most `exp (-t² / (8 c))`.
* `TopComb.hasConcentration_of_hasSubgaussianMGF`: concentration of Lipschitz functions around the
  mean implies concentration for sets.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Sections 14.1 and 14.3.
-/

@[expose] public section

open MeasureTheory Metric ProbabilityTheory

open scoped NNReal

namespace TopComb

section Metric

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The measure `P` has concentration with the bound `α`: if `A` and `B` are measurable sets,
`P A ≥ 1 / 2`, and every point of `A` has distance at least `t ≥ 0` from every point of `B`, then
`P B ≤ α t`. -/
def HasConcentration (P : Measure X) (α : ℝ → ℝ) : Prop :=
  ∀ ⦃A B : Set X⦄, MeasurableSet A → MeasurableSet B → 1 / 2 ≤ P.real A → ∀ ⦃t : ℝ⦄, 0 ≤ t →
    (∀ a ∈ A, ∀ b ∈ B, t ≤ dist a b) → P.real B ≤ α t

variable {P : Measure X} {α β : ℝ → ℝ}

/-- A larger bound is also a bound. -/
theorem HasConcentration.mono (h : HasConcentration P α) (hαβ : ∀ t, 0 ≤ t → α t ≤ β t) :
    HasConcentration P β :=
  fun _ _ hA hB hA2 t ht hd => (h hA hB hA2 ht hd).trans (hαβ t ht)

variable [OpensMeasurableSpace X]

/-- **Concentration for neighbourhoods.** If `P A ≥ 1 / 2`, then the points at distance more than
`t` from `A` have measure at most `α t`. -/
theorem HasConcentration.measureReal_compl_cthickening_le (h : HasConcentration P α) {A : Set X}
    (hA : MeasurableSet A) (hA2 : 1 / 2 ≤ P.real A) {t : ℝ} (ht : 0 ≤ t) :
    P.real (cthickening t A)ᶜ ≤ α t := by
  refine h hA isClosed_cthickening.measurableSet.compl hA2 ht fun a ha b hb => ?_
  by_contra! hlt
  exact hb (mem_cthickening_of_dist_le b a t A ha (by rw [dist_comm]; exact hlt.le))

/-- **Concentration of Lipschitz functions**, upper tail. If `f` has the Lipschitz constant `K` and
`f ≤ M` with probability at least `1 / 2`, then `f ≥ M + K t` with probability at most `α t`. -/
theorem HasConcentration.measureReal_add_mul_le (h : HasConcentration P α) {f : X → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hK : 0 < K) {M : ℝ} (hM : 1 / 2 ≤ P.real {x | f x ≤ M}) {t : ℝ}
    (ht : 0 ≤ t) : P.real {x | M + K * t ≤ f x} ≤ α t := by
  refine h (measurableSet_le hf.continuous.measurable measurable_const)
    (measurableSet_le measurable_const hf.continuous.measurable) hM ht fun a ha b hb => ?_
  have h1 : f a ≤ M := ha
  have h2 : M + K * t ≤ f b := hb
  have h3 := hf.dist_le_mul b a
  rw [Real.dist_eq, dist_comm] at h3
  have h4 : (K : ℝ) * t ≤ K * dist a b := by linarith [le_abs_self (f b - f a)]
  exact le_of_mul_le_mul_left h4 (by exact_mod_cast hK)

/-- **Concentration of Lipschitz functions**, lower tail. If `f` has the Lipschitz constant `K` and
`f ≥ M` with probability at least `1 / 2`, then `f ≤ M - K t` with probability at most `α t`. -/
theorem HasConcentration.measureReal_le_sub_mul (h : HasConcentration P α) {f : X → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hK : 0 < K) {M : ℝ} (hM : 1 / 2 ≤ P.real {x | M ≤ f x}) {t : ℝ}
    (ht : 0 ≤ t) : P.real {x | f x ≤ M - K * t} ≤ α t := by
  have h1 := h.measureReal_add_mul_le hf.neg hK (M := -M) (by simpa using hM) ht
  refine le_of_eq_of_le (congrArg _ (Set.ext fun x => ?_)) h1
  simp only [Set.mem_ofPred_eq, Pi.neg_apply]
  constructor <;> intro h <;> linarith

/-- The two tails together: `|f - M| ≥ K t` with probability at most `2 α t`, for a median `M`. -/
theorem HasConcentration.measureReal_mul_le_abs_sub [IsFiniteMeasure P] (h : HasConcentration P α)
    {f : X → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) (hK : 0 < K) {M : ℝ}
    (hM : 1 / 2 ≤ P.real {x | f x ≤ M}) (hM' : 1 / 2 ≤ P.real {x | M ≤ f x}) {t : ℝ} (ht : 0 ≤ t) :
    P.real {x | K * t ≤ |f x - M|} ≤ 2 * α t := by
  have h1 : {x | K * t ≤ |f x - M|} ⊆ {x | M + K * t ≤ f x} ∪ {x | f x ≤ M - K * t} := by
    intro x hx
    rcases le_abs.1 (show K * t ≤ |f x - M| from hx) with h | h
    · exact .inl (by simp only [Set.mem_ofPred_eq]; linarith)
    · exact .inr (by simp only [Set.mem_ofPred_eq]; linarith)
  refine (measureReal_mono h1).trans ((measureReal_union_le _ _).trans ?_)
  linarith [h.measureReal_add_mul_le hf hK hM ht, h.measureReal_le_sub_mul hf hK hM' ht]

/-- **Median and mean.** If `P` has concentration with the bound `C exp (-t² / v)`, then the mean of
a function with Lipschitz constant `K` has distance at most `K C √(π v)` from every median. -/
theorem HasConcentration.abs_integral_sub_le [IsProbabilityMeasure P] {C v : ℝ} (hC : 0 < C)
    (hv : 0 < v) (h : HasConcentration P fun t => C * Real.exp (-t ^ 2 / v)) {f : X → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hK : 0 < K) {M : ℝ} (hM : 1 / 2 ≤ P.real {x | f x ≤ M})
    (hM' : 1 / 2 ≤ P.real {x | M ≤ f x}) :
    Integrable f P ∧ |∫ x, f x ∂P - M| ≤ K * C * √(Real.pi * v) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have htail : ∀ s ≥ 0, P.real {x | s ≤ |f x - M|} ≤
      2 * C * Real.exp (-(s ^ 2) / (K ^ 2 * v)) := fun s hs => by
    have h1 := h.measureReal_mul_le_abs_sub hf hK hM hM' (t := s / K) (by positivity)
    rw [mul_div_cancel₀ _ hK'.ne'] at h1
    refine h1.trans (le_of_eq ?_)
    rw [mul_assoc]
    congr 3
    field_simp
  have hm : Measurable f := hf.continuous.measurable
  refine ⟨integrable_of_gaussian_median_tail hm (by positivity) (by positivity) htail, ?_⟩
  refine (abs_integral_sub_le_of_gaussian_median_tail hm (by positivity) (by positivity)
    htail).trans (le_of_eq ?_)
  rw [show Real.pi * (K ^ 2 * v) = (K : ℝ) ^ 2 * (Real.pi * v) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hK'.le]
  ring

end Metric

section Mean

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **From the mean to a set.** Suppose that the deviation of `f` from its mean is sub-Gaussian with
the constant `c`, and `f ≤ 0` with probability at least `1 / 2`. Then `f > t` with probability at
most `exp (-t² / (8 c))`, for all `t ≥ 0`. -/
theorem measureReal_pos_le_of_hasSubgaussianMGF {f : Ω → ℝ} {m : ℝ} {c : ℝ≥0}
    (hf : HasSubgaussianMGF (fun x => f x - m) c P) (h : 1 / 2 ≤ P.real {x | f x ≤ 0}) {t : ℝ}
    (ht : 0 ≤ t) : P.real {x | t < f x} ≤ Real.exp (-t ^ 2 / (8 * c)) := by
  rcases c.2.eq_or_lt with hc | hc
  · have hc' : c = 0 := NNReal.eq hc.symm
    simp [hc', measureReal_le_one]
  change 0 < (c : ℝ) at hc
  rcases le_or_gt (2 * m) t with hm | hm
  · have h1 : P.real {x | t < f x} ≤ P.real {x | t / 2 ≤ f x - m} :=
      measureReal_mono fun x hx => by
        have : t < f x := hx
        simp only [Set.mem_ofPred_eq]
        linarith
    refine h1.trans ((hf.measure_ge_le (by positivity)).trans (le_of_eq (congrArg _ ?_)))
    field_simp
    norm_num
  · have hm0 : 0 < m := by linarith
    have h1 := hf.neg.measure_ge_le hm0.le
    have h2 : P.real {x | f x ≤ 0} ≤ P.real {x | m ≤ (-fun x => f x - m) x} :=
      measureReal_mono fun x hx => by
        have : f x ≤ 0 := hx
        simp only [Set.mem_ofPred_eq, Pi.neg_apply]
        linarith
    have h3 : Real.exp (-m ^ 2 / (2 * c)) ≤ Real.exp (-t ^ 2 / (8 * c)) := by
      refine Real.exp_le_exp.2 ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hc (mul_pos (by linarith : 0 < 2 * m - t) (by linarith : 0 < 2 * m + t))]
    have h4 : P.real {x | t < f x} + P.real {x | f x ≤ 0} ≤ 1 := by
      have hms : NullMeasurableSet {x | f x ≤ 0} P := by
        have := hf.aemeasurable.add_const m
        simp only [sub_add_cancel] at this
        exact nullMeasurableSet_le this aemeasurable_const
      rw [← measureReal_union₀ hms (Disjoint.aedisjoint (Set.disjoint_left.2 fun x hx hx' => by
        have h5 : t < f x := hx
        have h6 : f x ≤ 0 := hx'
        linarith))]
      exact measureReal_le_one
    linarith

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- **From functions to sets.** If the deviation of every function with Lipschitz constant `1` from
its mean is sub-Gaussian with the constant `c`, then `P` has concentration with the bound
`exp (-t² / (8 c))`. -/
theorem hasConcentration_of_hasSubgaussianMGF {P : Measure X} [IsProbabilityMeasure P] {c : ℝ≥0}
    (h : ∀ f : X → ℝ, LipschitzWith 1 f → HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂P) c P) :
    HasConcentration P fun t => Real.exp (-t ^ 2 / (8 * c)) := by
  intro A B hA hB hA2 t ht hd
  have hne : A.Nonempty := by
    by_contra! h0
    norm_num [h0] at hA2
  have hA0 : 1 / 2 ≤ P.real {x | infDist x A ≤ 0} :=
    hA2.trans (measureReal_mono fun x hx => (infDist_zero_of_mem hx).le)
  have h1 := fun s hs => measureReal_pos_le_of_hasSubgaussianMGF (t := s)
    (h _ (lipschitz_infDist_pt A)) hA0 hs
  rcases ht.eq_or_lt with rfl | ht0
  · simp [measureReal_le_one]
  have h2 : ∀ᶠ s in nhdsWithin t (Set.Iio t), P.real B ≤ Real.exp (-s ^ 2 / (8 * c)) := by
    filter_upwards [Ioo_mem_nhdsLT ht0] with s hs
    refine (measureReal_mono fun x hx => ?_).trans (h1 s hs.1.le)
    exact hs.2.trans_le ((le_infDist hne).2 fun a ha => by rw [dist_comm]; exact hd a ha x hx)
  refine ge_of_tendsto ?_ h2
  exact (Continuous.tendsto (by fun_prop) t).mono_left nhdsWithin_le_nhds

end Mean

end TopComb
