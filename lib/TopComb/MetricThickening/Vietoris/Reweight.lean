module

public import TopComb.MetricThickening.Vietoris.Integral

@[expose] public section

/-!
# Reweighting and convex combinations of finitely supported probability measures

Let `ν` be a finitely supported probability measure on a metric space `X`.

* For a nonnegative function `w` with `∫ w dν > 0` the measure `ν^w = w ν / ∫ w dν`
  (`TopComb.FiniteProbability.withWeight`) is supported at the points of the support of `ν` where
  `w` is positive (`support_withWeight`). It depends continuously on `ν` and `w`
  (`continuous_withWeight`).
* If `∫ (1 - w) g dν < ε ≤ 1/2` for the weight `g(x) = 1 + d(x, x₀)`, then the distance of `ν^w` and
  `ν` is at most `3 ε ∫ g dν` (`dist_withWeight_le`).
* Finite convex combinations `∑ cᵢ νᵢ` (`TopComb.FiniteProbability.convexSum`) and the convexity of
  the distance (`dist_convexSum_le`, `dist_mix_left_le`).

Source: new; see `new-results/metric-thickenings`.
-/

noncomputable section

open Finsupp Topology Filter unitInterval
open scoped BoundedContinuousFunction

namespace TopComb.FiniteProbability

variable {X Z ι : Type*}

/-! ### Reweighting -/

/-- The probability measure `w ν / ∫ w dν`, for a nonnegative function `w` with positive
integral. -/
def withWeight (ν : FiniteProbability X) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hpos : 0 < linearExt w ν) : FiniteProbability X where
  toStdSimplex :=
    { weights := Finsupp.onFinset ν.weights.support
        (fun x => (linearExt w ν)⁻¹ * (ν.weights x * w x)) fun x hx => by
          rw [Finsupp.mem_support_iff]
          rintro h
          simp [h] at hx
      nonneg x := mul_nonneg (inv_nonneg.2 hpos.le) (mul_nonneg (ν.nonneg x) (hw x))
      total := by
        rw [Finsupp.sum_onFinset _ _ _ _ (by simp), ← Finset.mul_sum]
        exact inv_mul_cancel₀ hpos.ne' }

theorem weights_withWeight (ν : FiniteProbability X) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hpos : 0 < linearExt w ν) (x : X) :
    (withWeight ν w hw hpos).weights x = (linearExt w ν)⁻¹ * (ν.weights x * w x) := rfl

theorem linearExt_withWeight (ν : FiniteProbability X) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hpos : 0 < linearExt w ν) (f : X → ℝ) :
    linearExt f (withWeight ν w hw hpos) =
      (linearExt w ν)⁻¹ * linearExt (fun x => w x * f x) ν := by
  rw [linearExt, Finsupp.sum_of_support_subset _ (s := ν.weights.support) (fun x hx => ?_) _
    (by simp), show linearExt (fun x => w x * f x) ν = ∑ x ∈ ν.weights.support, _ from rfl,
    Finset.mul_sum]
  · exact Finset.sum_congr rfl fun x _ => by rw [weights_withWeight]; ring
  · rw [Finsupp.mem_support_iff, weights_withWeight] at hx
    exact Finsupp.mem_support_iff.2 (left_ne_zero_of_mul (right_ne_zero_of_mul hx))

/-- The support of `ν^w` consists of the points of the support of `ν` at which `w` is positive. -/
theorem mem_support_withWeight {ν : FiniteProbability X} {w : X → ℝ} {hw : ∀ x, 0 ≤ w x}
    {hpos : 0 < linearExt w ν} {x : X} :
    x ∈ (withWeight ν w hw hpos).weights.support ↔ x ∈ ν.weights.support ∧ 0 < w x := by
  rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, weights_withWeight, mul_ne_zero_iff,
    mul_ne_zero_iff, (hw x).lt_iff_ne']
  exact and_iff_right (inv_ne_zero hpos.ne')

theorem support_withWeight_subset (ν : FiniteProbability X) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hpos : 0 < linearExt w ν) :
    (withWeight ν w hw hpos).weights.support ⊆ ν.weights.support :=
  fun _ hx => (mem_support_withWeight.1 hx).1

theorem withWeight_eq_self {ν : FiniteProbability X} {w : X → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hpos : 0 < linearExt w ν) (h : ∀ x ∈ ν.weights.support, w x = 1) :
    withWeight ν w hw hpos = ν := by
  have h1 : linearExt w ν = 1 := by
    rw [linearExt_congr (g := fun _ => 1) ν h, linearExt_const]
  refine ext (Finsupp.ext fun x => ?_)
  rw [weights_withWeight, h1, inv_one, one_mul]
  by_cases hx : x ∈ ν.weights.support
  · rw [h x hx, mul_one]
  · rw [Finsupp.notMem_support_iff.1 hx, zero_mul]

variable [MetricSpace X]

/-- **Continuity of reweighting.** If the measures `ν z` depend continuously on `z` and the function
`w : Z → X → [0, 1]` is jointly continuous with `∫ w z dν_z > 0`, then `z ↦ (ν z)^(w z)` is
continuous. -/
theorem continuous_withWeight [TopologicalSpace Z] {ν : Z → FiniteProbability X} (hν : Continuous ν)
    {w : Z → X → ℝ} (hwc : Continuous fun p : Z × X => w p.1 p.2) (hw : ∀ z x, 0 ≤ w z x)
    (hw1 : ∀ z x, w z x ≤ 1) (hpos : ∀ z, 0 < linearExt (w z) (ν z)) :
    Continuous fun z => withWeight (ν z) (w z) (hw z) (hpos z) := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · have : Subsingleton (FiniteProbability X) :=
      ⟨fun μ _ => (hX.false μ.support_nonempty.choose).elim⟩
    exact continuous_of_const fun _ _ => Subsingleton.elim _ _
  rw [(isometry_dualEmbedding x₀).isEmbedding.continuous_iff]
  have h1 : Continuous fun z => linearExtVec (fun x => evalBounded x₀ (w z x) x) (ν z) := by
    refine continuous_linearExtVec_of_norm_le (x₀ := x₀) hν
      ((continuous_evalBounded x₀).comp (hwc.prodMk continuous_snd)) fun z x => ?_
    refine (norm_evalBounded_le x₀ _ x).trans
      (mul_le_of_le_one_left (radialWeight_nonneg x₀ x) ?_)
    rw [abs_of_nonneg (hw z x)]
    exact hw1 z x
  have h2 : Continuous fun z => linearExt (w z) (ν z) := by
    refine continuous_linearExt_of_abs_le (x₀ := x₀) hν hwc fun z x => ?_
    rw [abs_of_nonneg (hw z x)]
    exact (hw1 z x).trans (one_le_radialWeight x₀ x)
  refine ((h2.inv₀ fun z => (hpos z).ne').smul h1).congr fun z => ?_
  ext f
  rw [Function.comp_apply, dualEmbedding_apply, linearExt_withWeight]
  exact congrArg ((linearExt (w z) (ν z))⁻¹ * ·) (linearExtVec_boundedContinuousFunction_apply
    (fun x => evalBounded x₀ (w z x) x) (ν z) f)

/-- **The effect of reweighting.** Let `w` have values in `[0, 1]`. If
`∫ (1 - w(x)) (1 + d(x, x₀)) dν(x) < ε ≤ 1/2`, then the distance of `ν^w` and `ν` is at most
`3 ε ∫ (1 + d(x, x₀)) dν(x)`. -/
theorem dist_withWeight_le (x₀ : X) {ν : FiniteProbability X} {w : X → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hw1 : ∀ x, w x ≤ 1) (hpos : 0 < linearExt w ν) {ε : ℝ} (hε : ε ≤ 1 / 2)
    (h : linearExt (fun x => (1 - w x) * radialWeight x₀ x) ν < ε) :
    dist (withWeight ν w hw hpos) ν ≤ 3 * ε * linearExt (radialWeight x₀) ν := by
  set e := linearExt (radialWeight x₀) ν
  have he : 1 ≤ e := one_le_linearExt_radialWeight x₀ ν
  set m := linearExt w ν
  -- the lost mass
  have hm : 1 - m < ε := by
    refine lt_of_le_of_lt ?_ h
    have h1 : 1 - m = linearExt (fun x => 1 - w x) ν := by
      rw [linearExt_sub, linearExt_const]
    rw [h1]
    exact linearExt_mono _ fun x _ =>
      le_mul_of_one_le_right (sub_nonneg.2 (hw1 x)) (one_le_radialWeight x₀ x)
  have hm1 : m ≤ 1 := by
    simpa using linearExt_mono (g := fun _ => (1 : ℝ)) ν fun x _ => hw1 x
  refine dist_le_of_forall_linearExt_sub_le x₀ fun f hf h0 => ?_
  have hfg := hf.abs_le_radialWeight h0
  have hI : |linearExt (fun x => w x * f x) ν| ≤ e := abs_linearExt_le ν fun x => by
    rw [abs_mul, abs_of_nonneg (hw x)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hw1 x)).trans (hfg x)
  have hII : |linearExt (fun x => (1 - w x) * f x) ν| < ε :=
    (abs_linearExt_le ν fun x => by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (hw1 x))]
      exact mul_le_mul_of_nonneg_left (hfg x) (sub_nonneg.2 (hw1 x))).trans_lt h
  have hsplit : linearExt f ν =
      linearExt (fun x => w x * f x) ν + linearExt (fun x => (1 - w x) * f x) ν := by
    rw [← linearExt_add]
    exact congrArg (fun φ => linearExt φ ν) (funext fun x => by ring)
  rw [linearExt_withWeight, hsplit]
  set a := linearExt (fun x => w x * f x) ν
  set b := linearExt (fun x => (1 - w x) * f x) ν
  have hinv : m⁻¹ - 1 ≤ 2 * ε := by
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hpos]
    nlinarith
  have hinv0 : 0 ≤ m⁻¹ - 1 := sub_nonneg.2 ((one_le_inv₀ hpos).2 hm1)
  have h1 : (m⁻¹ - 1) * a ≤ 2 * ε * e :=
    (mul_le_mul_of_nonneg_left ((le_abs_self a).trans hI) hinv0).trans
      (mul_le_mul_of_nonneg_right hinv (zero_le_one.trans he))
  have h2 : -b ≤ ε := (neg_le_abs b).trans hII.le
  have hε0 : 0 < ε := (abs_nonneg _).trans_lt hII
  calc m⁻¹ * a - (a + b) = (m⁻¹ - 1) * a + -b := by ring
    _ ≤ 2 * ε * e + ε * e := add_le_add h1 (h2.trans (le_mul_of_one_le_right hε0.le he))
    _ = 3 * ε * e := by ring

/-! ### Finite convex combinations -/

omit [MetricSpace X] in
/-- The finite convex combination `∑ i ∈ s, c i • ν i` of finitely supported probability
measures. -/
def convexSum (s : Finset ι) (c : ι → ℝ) (ν : ι → FiniteProbability X) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hc1 : ∑ i ∈ s, c i = 1) : FiniteProbability X where
  toStdSimplex :=
    { weights := ∑ i ∈ s, c i • (ν i).weights
      nonneg x := by
        simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply]
        exact Finset.sum_nonneg fun i hi => mul_nonneg (hc i hi) ((ν i).nonneg x)
      total := by
        classical
        rw [← Finsupp.sum_finsetSum_index (by simp) (by simp)]
        refine (Finset.sum_congr rfl fun i _ => ?_).trans hc1
        rw [Finsupp.sum_smul_index (by simp)]
        simp only [← Finsupp.mul_sum, total, mul_one] }

section ConvexSum

variable {s : Finset ι} {c : ι → ℝ} {ν : ι → FiniteProbability X} {hc : ∀ i ∈ s, 0 ≤ c i}
  {hc1 : ∑ i ∈ s, c i = 1}

omit [MetricSpace X] in
theorem weights_convexSum : (convexSum s c ν hc hc1).weights = ∑ i ∈ s, c i • (ν i).weights := rfl

omit [MetricSpace X] in
theorem weights_convexSum_apply (x : X) :
    (convexSum s c ν hc hc1).weights x = ∑ i ∈ s, c i * (ν i).weights x := by
  simp [weights_convexSum]

omit [MetricSpace X] in
theorem linearExt_convexSum (f : X → ℝ) :
    linearExt f (convexSum s c ν hc hc1) = ∑ i ∈ s, c i * linearExt f (ν i) := by
  classical
  rw [linearExt, weights_convexSum, ← Finsupp.sum_finsetSum_index (by simp) (by simp [add_mul])]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.sum_smul_index (by simp), linearExt, Finsupp.mul_sum]
  exact Finset.sum_congr rfl fun x _ => mul_assoc _ _ _

omit [MetricSpace X] in
/-- A point of the support of a convex combination lies in the support of one of the measures with
positive coefficient. -/
theorem exists_mem_support_of_mem_support_convexSum {x : X}
    (hx : x ∈ (convexSum s c ν hc hc1).weights.support) :
    ∃ i ∈ s, 0 < c i ∧ x ∈ (ν i).weights.support := by
  rw [Finsupp.mem_support_iff, weights_convexSum_apply] at hx
  obtain ⟨i, hi, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  exact ⟨i, hi, lt_of_le_of_ne (hc i hi) (left_ne_zero_of_mul h).symm,
    Finsupp.mem_support_iff.2 (right_ne_zero_of_mul h)⟩

/-- The distance to a fixed measure is convex: `W(∑ cᵢ νᵢ, μ) ≤ ∑ cᵢ W(νᵢ, μ)`. -/
theorem dist_convexSum_le (μ : FiniteProbability X) :
    dist (convexSum s c ν hc hc1) μ ≤ ∑ i ∈ s, c i * dist (ν i) μ := by
  obtain ⟨x₀, -⟩ := μ.support_nonempty
  refine dist_le_of_forall_linearExt_sub_le x₀ fun f hf _ => ?_
  calc linearExt f (convexSum s c ν hc hc1) - linearExt f μ
      = ∑ i ∈ s, c i * (linearExt f (ν i) - linearExt f μ) := by
        simp only [linearExt_convexSum, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hc1,
          one_mul]
    _ ≤ ∑ i ∈ s, c i * dist (ν i) μ := Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (linearExt_sub_le_dist hf _ _) (hc i hi)

/-- Balls are convex: if every measure with positive coefficient has distance at most `C` from `μ`,
then so has the convex combination. -/
theorem dist_convexSum_le_of_forall_le {μ : FiniteProbability X} {C : ℝ}
    (h : ∀ i ∈ s, 0 < c i → dist (ν i) μ ≤ C) : dist (convexSum s c ν hc hc1) μ ≤ C := by
  refine (dist_convexSum_le μ).trans ?_
  calc ∑ i ∈ s, c i * dist (ν i) μ ≤ ∑ i ∈ s, c i * C := Finset.sum_le_sum fun i hi => by
        rcases (hc i hi).eq_or_lt with h0 | h0
        · simp [← h0]
        · exact mul_le_mul_of_nonneg_left (h i hi h0) h0.le
    _ = C := by rw [← Finset.sum_mul, hc1, one_mul]

end ConvexSum

/-- Balls are convex: a point of the segment between two measures of distance at most `C` from `μ`
has distance at most `C` from `μ`. -/
theorem dist_mix_left_le {μ ν ν' : FiniteProbability X} {C : ℝ} (t : I) (h : dist ν μ ≤ C)
    (h' : dist ν' μ ≤ C) : dist (mix t ν ν') μ ≤ C := by
  have h1 := dist_mix_mix_le t ν μ ν' μ
  have h2 : mix t μ μ = μ := ext (Finsupp.ext fun x => by simp; ring)
  rw [h2] at h1
  nlinarith [t.2.1, t.2.2]

end TopComb.FiniteProbability
