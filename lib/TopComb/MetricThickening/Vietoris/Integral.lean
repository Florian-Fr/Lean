module

public import TopComb.MetricThickening.Complex
public import TopComb.MetricThickening.LipschitzBarycenter
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import TopComb.MetricThickening.WassersteinMeasure
import TopComb.Probability.KantorovichRubinsteinTight

@[expose] public section

/-!
# Duality and integrals for finitely supported probability measures

Let `X` be a metric space with a base point `x₀`, and let `g(x) = 1 + d(x, x₀)`
(`TopComb.FiniteProbability.radialWeight`). For finitely supported probability measures `μ` and `ν`
on `X` the first Wasserstein distance is the maximum of `∫ f dμ - ∫ f dν` over the 1-Lipschitz
functions `f` (`exists_lipschitzWith_dist_eq`, Kantorovich–Rubinstein duality).

* `dist_le_of_forall_linearExt_sub_le`: a bound for these differences, for the functions `f` with
  `f x₀ = 0`, bounds the distance.
* `continuous_linearExtVec_of_norm_le`: if `z ↦ ν z` is continuous and `Λ : Z → X → E` is jointly
  continuous with `‖Λ z x‖ ≤ g x`, then `z ↦ ∫ Λ z x dν_z(x)` is continuous. The supports of the
  measures need not be uniformly bounded.
* `isometry_dualEmbedding`: integration of the 1-Lipschitz functions that vanish at `x₀` embeds the
  finitely supported probability measures isometrically into a space of bounded functions.

Source: new; see `new-results/metric-thickenings`.
-/

noncomputable section

open Finsupp Topology Filter MeasureTheory
open scoped BoundedContinuousFunction ENNReal

namespace TopComb.FiniteProbability

variable {X Z E : Type*}

/-! ### Rules for integrals -/

theorem linearExt_nonneg {f : X → ℝ} (μ : FiniteProbability X)
    (h : ∀ x ∈ μ.weights.support, 0 ≤ f x) : 0 ≤ linearExt f μ :=
  Finset.sum_nonneg fun x hx => mul_nonneg (μ.nonneg x) (h x hx)

theorem linearExt_const_mul (c : ℝ) (f : X → ℝ) (μ : FiniteProbability X) :
    linearExt (fun x => c * f x) μ = c * linearExt f μ := by
  simp only [linearExt, Finsupp.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem linearExt_finsetSum {ι : Type*} (s : Finset ι) (f : ι → X → ℝ) (μ : FiniteProbability X) :
    linearExt (fun x => ∑ i ∈ s, f i x) μ = ∑ i ∈ s, linearExt (f i) μ := by
  simp only [linearExt, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_comm

theorem linearExt_congr {f g : X → ℝ} (μ : FiniteProbability X)
    (h : ∀ x ∈ μ.weights.support, f x = g x) : linearExt f μ = linearExt g μ :=
  Finset.sum_congr rfl fun x hx => by simp only [h x hx]

/-- The integral of a nonnegative function is positive exactly if the function is positive at a
point of the support. -/
theorem linearExt_pos_iff {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) (μ : FiniteProbability X) :
    0 < linearExt f μ ↔ ∃ x ∈ μ.weights.support, 0 < f x := by
  rw [linearExt, Finsupp.sum,
    Finset.sum_pos_iff_of_nonneg fun x _ => mul_nonneg (μ.nonneg x) (hf x)]
  refine exists_congr fun x => and_congr_right fun hx => ?_
  exact mul_pos_iff_of_pos_left (lt_of_le_of_ne (μ.nonneg x) (Finsupp.mem_support_iff.1 hx).symm)

theorem abs_linearExt_le {f g : X → ℝ} (μ : FiniteProbability X) (h : ∀ x, |f x| ≤ g x) :
    |linearExt f μ| ≤ linearExt g μ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  simp only [abs_mul, abs_of_nonneg (μ.nonneg x)]
  exact mul_le_mul_of_nonneg_left (h x) (μ.nonneg x)

theorem linearExtVec_eq_linearExt (f : X → ℝ) (μ : FiniteProbability X) :
    linearExtVec f μ = linearExt f μ := rfl

/-- The integral with values in a space of bounded functions is computed pointwise. -/
theorem linearExtVec_boundedContinuousFunction_apply {A : Type*} [TopologicalSpace A]
    (Λ : X → A →ᵇ ℝ) (μ : FiniteProbability X) (a : A) :
    linearExtVec Λ μ a = linearExt (fun x => Λ x a) μ := by
  simp [linearExtVec, linearExt, Finsupp.sum]

/-! ### Duality -/

variable [MetricSpace X]

/-- **Kantorovich–Rubinstein duality** for finitely supported probability measures on a metric
space: the distance of `μ` and `ν` is `∫ f dμ - ∫ f dν` for a 1-Lipschitz function `f`. -/
theorem exists_lipschitzWith_dist_eq (μ ν : FiniteProbability X) :
    ∃ f : X → ℝ, LipschitzWith 1 f ∧ dist μ ν = linearExt f μ - linearExt f ν := by
  obtain ⟨x₀, -⟩ := μ.support_nonempty
  borelize X
  have hint (μ : FiniteProbability X) (f : X → ℝ) : ∫ x, f x ∂μ.toMeasure = linearExt f μ := by
    rw [toMeasure, Finsupp.sum, integral_finsetSum_measure]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (μ.nonneg x), smul_eq_mul]
    · exact fun x _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have htight (μ : FiniteProbability X) : IsTightMeasureSet {μ.toMeasure} := by
    refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε _ =>
      ⟨μ.weights.support, μ.weights.support.finite_toSet.isCompact, fun ρ hρ => ?_⟩
    rw [Set.mem_singleton_iff.1 hρ]
    have h : μ.toMeasure (μ.weights.support : Set X)ᶜ = 0 := mem_ae_iff.1 μ.ae_mem_support
    simp [h]
  have hmom (μ : FiniteProbability X) : TauCeti.HasFiniteMoment 1 μ.toMeasure :=
    TauCeti.hasFiniteMoment_of_ae_mem_finset x₀ μ.ae_mem_support
  obtain ⟨f, hf, h⟩ := TopComb.exists_lipschitzWith_wassersteinEDist_one_eq (htight μ) (htight ν)
    (hmom μ) (hmom ν)
  rw [hint, hint] at h
  rcases le_total 0 (linearExt f μ - linearExt f ν) with h0 | h0
  · exact ⟨f, hf, by rw [dist_eq_wassersteinEDist, h, ENNReal.toReal_ofReal h0]⟩
  · refine ⟨fun _ => 0, LipschitzWith.const' 0, ?_⟩
    rw [dist_eq_wassersteinEDist, h, ENNReal.ofReal_of_nonpos h0]
    simp

/-- A bound for the differences of the integrals of all 1-Lipschitz functions that vanish at the
base point bounds the Wasserstein distance. -/
theorem dist_le_of_forall_linearExt_sub_le (x₀ : X) {μ ν : FiniteProbability X} {C : ℝ}
    (h : ∀ f : X → ℝ, LipschitzWith 1 f → f x₀ = 0 → linearExt f μ - linearExt f ν ≤ C) :
    dist μ ν ≤ C := by
  obtain ⟨f, hf, hd⟩ := exists_lipschitzWith_dist_eq μ ν
  have := h (fun x => f x - f x₀)
    (LipschitzWith.mk_one fun x y => by simpa using hf.dist_le_mul x y) (sub_self _)
  rw [linearExt_sub, linearExt_sub, linearExt_const, linearExt_const] at this
  linarith

/-! ### Continuity of integrals -/

/-- The weight `g(x) = 1 + d(x, x₀)`. -/
def radialWeight (x₀ x : X) : ℝ := 1 + dist x x₀

theorem one_le_radialWeight (x₀ x : X) : 1 ≤ radialWeight x₀ x :=
  le_add_of_nonneg_right dist_nonneg

theorem radialWeight_pos (x₀ x : X) : 0 < radialWeight x₀ x :=
  one_pos.trans_le (one_le_radialWeight x₀ x)

theorem radialWeight_nonneg (x₀ x : X) : 0 ≤ radialWeight x₀ x := (radialWeight_pos x₀ x).le

theorem lipschitzWith_radialWeight (x₀ : X) : LipschitzWith 1 (radialWeight x₀) :=
  LipschitzWith.mk_one fun x y => by
    simpa [radialWeight] using (LipschitzWith.dist_left x₀).dist_le_mul x y

theorem continuous_radialWeight (x₀ : X) : Continuous (radialWeight x₀) :=
  (lipschitzWith_radialWeight x₀).continuous

theorem radialWeight_le_add_dist (x₀ x y : X) :
    radialWeight x₀ x ≤ radialWeight x₀ y + dist x y := by
  unfold radialWeight
  linarith [dist_triangle x y x₀]

/-- A 1-Lipschitz function that vanishes at the base point is bounded by the distance to it. -/
theorem _root_.LipschitzWith.abs_le_dist_of_eq_zero {x₀ : X} {f : X → ℝ} (hf : LipschitzWith 1 f)
    (h0 : f x₀ = 0) (x : X) : |f x| ≤ dist x x₀ := by
  simpa [Real.dist_eq, h0] using hf.dist_le_mul x x₀

theorem _root_.LipschitzWith.abs_le_radialWeight {x₀ : X} {f : X → ℝ} (hf : LipschitzWith 1 f)
    (h0 : f x₀ = 0) (x : X) : |f x| ≤ radialWeight x₀ x :=
  (hf.abs_le_dist_of_eq_zero h0 x).trans (le_add_of_nonneg_left zero_le_one)

/-- The integral `∫ g dν` of the weight is at least one. -/
theorem one_le_linearExt_radialWeight (x₀ : X) (ν : FiniteProbability X) :
    1 ≤ linearExt (radialWeight x₀) ν := by
  simpa using linearExt_mono (f := fun _ => (1 : ℝ)) ν fun x _ => one_le_radialWeight x₀ x

/-- The integral `∫ g dν` of the weight is a 1-Lipschitz function of `ν`. -/
theorem linearExt_radialWeight_le_add_dist (x₀ : X) (μ ν : FiniteProbability X) :
    linearExt (radialWeight x₀) μ ≤ linearExt (radialWeight x₀) ν + dist μ ν := by
  linarith [linearExt_sub_le_dist (lipschitzWith_radialWeight x₀) μ ν]

section Continuity

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A bound for the difference of two integrals from a bound on the pairs of points that a coupling
relates. -/
theorem Coupling.norm_linearExtVec_sub_le {μ ν : FiniteProbability X} (π : Coupling μ ν)
    {f h : X → E} {a K : ℝ} (hK : ∀ x, ∀ y ∈ ν.weights.support, ‖f x - h y‖ ≤ a + K * dist x y) :
    ‖linearExtVec f μ - linearExtVec h ν‖ ≤ a + K * π.cost := by
  classical
  have hμ : linearExtVec f μ = ∑ p ∈ π.weights.support, π.weights p • f p.1 := by
    rw [linearExtVec, ← π.fst_eq]
    rw [Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])]
    rfl
  have hν : linearExtVec h ν = ∑ p ∈ π.weights.support, π.weights p • h p.2 := by
    rw [linearExtVec, ← π.snd_eq]
    rw [Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])]
    rfl
  have hsum : ∑ p ∈ π.weights.support, π.weights p = 1 := by
    have h1 := μ.total
    rw [← π.fst_eq, Finsupp.sum_mapDomain_index (by simp) (by simp)] at h1
    exact h1
  have hmem {p : X × X} (hp : p ∈ π.weights.support) : p.2 ∈ ν.weights.support := by
    have hle : π.weights p ≤ ν.weights p.2 := by
      rw [← π.snd_eq, Finsupp.mapDomain, Finsupp.sum_apply]
      have h1 := Finset.single_le_sum
        (f := fun q => (Finsupp.single q.2 (π.weights q) : X →₀ ℝ) p.2)
        (fun q _ => by
          simp only [Finsupp.single_apply]
          split_ifs
          · exact π.nonneg q
          · exact le_rfl) hp
      simpa [Finsupp.sum] using h1
    have hpos : 0 < π.weights p :=
      lt_of_le_of_ne (π.nonneg p) (Finsupp.mem_support_iff.1 hp).symm
    exact Finsupp.mem_support_iff.2 (hpos.trans_le hle).ne'
  rw [hμ, hν, ← Finset.sum_sub_distrib]
  calc ‖∑ p ∈ π.weights.support, (π.weights p • f p.1 - π.weights p • h p.2)‖
      ≤ ∑ p ∈ π.weights.support, π.weights p * (a + K * dist p.1 p.2) := by
        refine norm_sum_le_of_le _ fun p hp => ?_
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (π.nonneg p)]
        exact mul_le_mul_of_nonneg_left (hK _ _ (hmem hp)) (π.nonneg p)
    _ = a + K * π.cost := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]
        rw [Coupling.cost, Finsupp.mul_sum]
        exact congrArg _ (Finset.sum_congr rfl fun p _ => by ring)

variable [TopologicalSpace Z]

/-- **Continuity of integrals with a parameter.** Let `z ↦ ν z` be a continuous family of finitely
supported probability measures on `X`, and let `Λ : Z → X → E` be jointly continuous with values in
a normed space and `‖Λ z x‖ ≤ 1 + d(x, x₀)`. Then `z ↦ ∫ Λ z x dν_z(x)` is continuous. -/
theorem continuous_linearExtVec_of_norm_le {x₀ : X} {ν : Z → FiniteProbability X}
    (hν : Continuous ν) {Λ : Z → X → E} (hΛ : Continuous fun p : Z × X => Λ p.1 p.2)
    (hb : ∀ z x, ‖Λ z x‖ ≤ radialWeight x₀ x) :
    Continuous fun z => linearExtVec (Λ z) (ν z) := by
  classical
  refine continuous_iff_continuousAt.2 fun z₀ => Metric.tendsto_nhds.2 fun ε hε => ?_
  set s := (ν z₀).weights.support
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ y ∈ s, radialWeight x₀ y ≤ R :=
    ⟨∑ y ∈ s, radialWeight x₀ y, Finset.sum_nonneg fun y _ => radialWeight_nonneg x₀ y,
      fun y hy => Finset.single_le_sum (f := radialWeight x₀)
        (fun y _ => radialWeight_nonneg x₀ y) hy⟩
  -- near `z₀` and near the points of the support, `Λ` changes by at most `ε / 2`
  have hloc : ∀ y ∈ s, ∃ ρ > 0, ∀ᶠ z in 𝓝 z₀, ∀ x, dist x y < ρ → ‖Λ z x - Λ z₀ y‖ < ε / 2 := by
    intro y _
    have h1 := Metric.tendsto_nhds.1 (hΛ.tendsto (z₀, y)) (ε / 2) (half_pos hε)
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at h1
    obtain ⟨p, hp, q, hq, hpq⟩ := h1
    obtain ⟨ρ, hρ, hq'⟩ := Metric.eventually_nhds_iff.1 hq
    exact ⟨ρ, hρ, hp.mono fun z hz x hx => by simpa [dist_eq_norm] using hpq hz (hq' hx)⟩
  choose! ρ hρ hloc using hloc
  obtain ⟨r, hr, hrs⟩ : ∃ r > 0, ∀ y ∈ s, r ≤ ρ y := by
    refine ⟨s.inf' (ν z₀).support_nonempty ρ, ?_, fun y hy => Finset.inf'_le _ hy⟩
    exact (Finset.lt_inf'_iff _).2 hρ
  have hev : ∀ᶠ z in 𝓝 z₀, ∀ y ∈ s, ∀ x, dist x y < ρ y → ‖Λ z x - Λ z₀ y‖ < ε / 2 :=
    (Filter.eventually_all_finset s).2 hloc
  set K := 2 * R / r + 1
  have hK : 0 < K := by positivity
  have hdist : ∀ᶠ z in 𝓝 z₀, dist (ν z) (ν z₀) < ε / (2 * K) :=
    Metric.tendsto_nhds.1 (hν.tendsto z₀) _ (by positivity)
  filter_upwards [hev, hdist] with z hz hd
  obtain ⟨π, hπ⟩ := exists_cost_lt hd
  rw [dist_eq_norm]
  refine (π.norm_linearExtVec_sub_le (a := ε / 2) (K := K) fun x y hy => ?_).trans_lt ?_
  · by_cases hxy : dist x y < ρ y
    · exact (hz y hy x hxy).le.trans (le_add_of_nonneg_right (by positivity))
    · have h1 : r ≤ dist x y := (hrs y hy).trans (not_lt.1 hxy)
      have h2 : ‖Λ z x - Λ z₀ y‖ ≤ 2 * R + dist x y := by
        refine (norm_sub_le _ _).trans ((add_le_add (hb z x) (hb z₀ y)).trans ?_)
        linarith [radialWeight_le_add_dist x₀ x y, hR y hy]
      have h3 : 2 * R ≤ 2 * R / r * dist x y := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hr]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      calc ‖Λ z x - Λ z₀ y‖ ≤ 2 * R + dist x y := h2
        _ ≤ K * dist x y := by rw [show K = 2 * R / r + 1 from rfl, add_mul, one_mul]; linarith
        _ ≤ ε / 2 + K * dist x y := le_add_of_nonneg_left (half_pos hε).le
  · have h4 : K * π.cost < K * (ε / (2 * K)) := mul_lt_mul_of_pos_left hπ hK
    have h5 : K * (ε / (2 * K)) = ε / 2 := by field_simp
    linarith

/-- The real case of `continuous_linearExtVec_of_norm_le`. -/
theorem continuous_linearExt_of_abs_le {x₀ : X} {ν : Z → FiniteProbability X} (hν : Continuous ν)
    {Λ : Z → X → ℝ} (hΛ : Continuous fun p : Z × X => Λ p.1 p.2)
    (hb : ∀ z x, |Λ z x| ≤ radialWeight x₀ x) : Continuous fun z => linearExt (Λ z) (ν z) :=
  continuous_linearExtVec_of_norm_le (E := ℝ) hν hΛ hb

/-- The integral `∫ g dν` of the weight is continuous in `ν`. -/
theorem continuous_linearExt_radialWeight (x₀ : X) :
    Continuous (linearExt (radialWeight x₀) : FiniteProbability X → ℝ) :=
  continuous_linearExt_of_abs_le (x₀ := x₀) continuous_id
    ((continuous_radialWeight x₀).comp continuous_snd)
    fun _ x => (abs_of_nonneg (radialWeight_nonneg x₀ x)).le

end Continuity

/-! ### The dual embedding -/

/-- The 1-Lipschitz functions on `X` that vanish at the base point `x₀`, with the discrete
topology. -/
structure BasedLipschitz (x₀ : X) where
  /-- The underlying function. -/
  toFun : X → ℝ
  lipschitzWith : LipschitzWith 1 toFun
  eq_zero : toFun x₀ = 0

instance (x₀ : X) : TopologicalSpace (BasedLipschitz x₀) := ⊥

instance (x₀ : X) : DiscreteTopology (BasedLipschitz x₀) := ⟨rfl⟩

instance (x₀ : X) : Nonempty (BasedLipschitz x₀) := ⟨⟨fun _ => 0, LipschitzWith.const' 0, rfl⟩⟩

/-- The bounded function `f ↦ c f(x)` on the based 1-Lipschitz functions. -/
def evalBounded (x₀ : X) (c : ℝ) (x : X) : BasedLipschitz x₀ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun f => c * f.toFun x)
    (|c| * radialWeight x₀ x) fun f => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (f.lipschitzWith.abs_le_radialWeight f.eq_zero x)
        (abs_nonneg c)

@[simp] theorem evalBounded_apply (x₀ : X) (c : ℝ) (x : X) (f : BasedLipschitz x₀) :
    evalBounded x₀ c x f = c * f.toFun x := rfl

theorem norm_evalBounded_le (x₀ : X) (c : ℝ) (x : X) :
    ‖evalBounded x₀ c x‖ ≤ |c| * radialWeight x₀ x :=
  (BoundedContinuousFunction.norm_le (mul_nonneg (abs_nonneg c) (radialWeight_nonneg x₀ x))).2
    fun f => by
      rw [evalBounded_apply, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (f.lipschitzWith.abs_le_radialWeight f.eq_zero x)
        (abs_nonneg c)

theorem dist_evalBounded_le (x₀ : X) (c c' : ℝ) (x x' : X) :
    dist (evalBounded x₀ c x) (evalBounded x₀ c' x') ≤
      |c - c'| * radialWeight x₀ x + |c'| * dist x x' := by
  refine (BoundedContinuousFunction.dist_le (add_nonneg (mul_nonneg (abs_nonneg _)
    (radialWeight_nonneg x₀ x)) (mul_nonneg (abs_nonneg _) dist_nonneg))).2 fun f => ?_
  rw [Real.dist_eq, evalBounded_apply, evalBounded_apply,
    show c * f.toFun x - c' * f.toFun x' =
      (c - c') * f.toFun x + c' * (f.toFun x - f.toFun x') by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (f.lipschitzWith.abs_le_radialWeight f.eq_zero x)
        (abs_nonneg _)
  · rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    simpa [Real.dist_eq] using f.lipschitzWith.dist_le_mul x x'

theorem continuous_evalBounded (x₀ : X) :
    Continuous fun p : ℝ × X => evalBounded x₀ p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
  have h : Continuous fun q : ℝ × X =>
      |q.1 - p.1| * radialWeight x₀ q.2 + |p.1| * dist q.2 p.2 :=
    ((continuous_fst.sub continuous_const).abs.mul
      ((continuous_radialWeight x₀).comp continuous_snd)).add
      (continuous_const.mul (continuous_snd.dist continuous_const))
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => dist_evalBounded_le x₀ q.1 p.1 q.2 p.2) ?_
  simpa using h.tendsto p

/-- The map that sends `ν` to the bounded function `f ↦ ∫ f dν` on the 1-Lipschitz functions that
vanish at the base point. -/
def dualEmbedding (x₀ : X) (ν : FiniteProbability X) : BasedLipschitz x₀ →ᵇ ℝ :=
  linearExtVec (evalBounded x₀ 1) ν

@[simp] theorem dualEmbedding_apply (x₀ : X) (ν : FiniteProbability X) (f : BasedLipschitz x₀) :
    dualEmbedding x₀ ν f = linearExt f.toFun ν := by
  simp [dualEmbedding, linearExtVec_boundedContinuousFunction_apply]

/-- Integration of the based 1-Lipschitz functions is an isometric embedding of the finitely
supported probability measures into a normed space. -/
theorem isometry_dualEmbedding (x₀ : X) : Isometry (dualEmbedding x₀) := by
  refine Isometry.of_dist_eq fun μ ν => le_antisymm ?_ ?_
  · refine (BoundedContinuousFunction.dist_le dist_nonneg).2 fun f => ?_
    rw [dualEmbedding_apply, dualEmbedding_apply, Real.dist_eq, abs_le]
    exact ⟨by linarith [linearExt_sub_le_dist f.lipschitzWith ν μ, dist_comm μ ν],
      linearExt_sub_le_dist f.lipschitzWith μ ν⟩
  · refine dist_le_of_forall_linearExt_sub_le x₀ fun f hf h0 => ?_
    let f' : BasedLipschitz x₀ := ⟨f, hf, h0⟩
    have h := (dualEmbedding x₀ μ).dist_coe_le_dist (g := dualEmbedding x₀ ν) f'
    rw [dualEmbedding_apply, dualEmbedding_apply, Real.dist_eq] at h
    exact (le_abs_self _).trans h

end TopComb.FiniteProbability
