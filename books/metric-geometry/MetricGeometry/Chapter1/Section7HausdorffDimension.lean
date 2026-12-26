module

public import MetricGeometry.Chapter1.Section7HausdorffMeasure
public import TopComb.HausdorffDimension.CantorSet
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Topology.MetricSpace.PiNat

/-!
# Chapter 1, Section 7: Hausdorff dimension

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 1.7.4, pp. 22–23.

The Hausdorff dimension is `dimH` of Mathlib. The results on self-similar spaces (Exercise 1.7.21)
are in `TopComb.HausdorffDimension`. The examples of Exercise 1.7.22 are spaces of sequences of two
digits (`DigitSpace`), where the distance of two sequences depends on the first place where they
differ.
-/

@[expose] public section

open Set Filter MeasureTheory Measure
open scoped ENNReal NNReal Topology

namespace MetricGeometry

section Dimension

variable {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]

/-- **Theorem 1.7.16** (p. 22): there is a unique `d₀ ∈ [0, ∞]` such that `μ_d(X) = 0` for `d > d₀`
and `μ_d(X) = ∞` for `d < d₀`. -/
theorem theorem_1_7_16 [MeasurableSpace X] [BorelSpace X] : ∃! d₀ : ℝ≥0∞, ∀ d : ℝ≥0,
    (d₀ < d → μH[d] (univ : Set X) = 0) ∧ (d < d₀ → μH[d] (univ : Set X) = ∞) := by
  refine ⟨dimH (univ : Set X), fun d => ⟨hausdorffMeasure_of_dimH_lt, hausdorffMeasure_of_lt_dimH⟩,
    fun d₀ h => ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨d, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlt
    exact ENNReal.zero_ne_top (((h d).1 h1).symm.trans (hausdorffMeasure_of_lt_dimH h2))
  · obtain ⟨d, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlt
    exact ENNReal.zero_ne_top ((hausdorffMeasure_of_dimH_lt h1).symm.trans ((h d).2 h2))

/-- **Definition 1.7.17** (p. 22): the Hausdorff dimension is the infimum of the numbers `d ≥ 0` for
which `μ_d(X)` is finite. -/
theorem definition_1_7_17 [MeasurableSpace X] [BorelSpace X] : dimH (univ : Set X) =
    ⨅ (d : ℝ≥0) (_ : μH[d] (univ : Set X) ≠ ∞), (d : ℝ≥0∞) := by
  refine le_antisymm (le_iInf₂ fun d hd => dimH_le_of_hausdorffMeasure_ne_top hd) ?_
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  obtain ⟨d, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ha
  exact (iInf₂_le d (by rw [hausdorffMeasure_of_dimH_lt h1]; exact ENNReal.zero_ne_top)).trans h2.le

/-- **Remark 1.7.18** (p. 22): the Hausdorff dimension is not necessarily an integer. -/
theorem remark_1_7_18 : ∀ n : ℕ, dimH cantorSet ≠ n := by
  intro n h
  rw [TopComb.HausdorffDimension.dimH_cantorSet] at h
  have h0 : 0 < Real.logb 3 2 := Real.logb_pos (by norm_num) (by norm_num)
  have h1 : Real.logb 3 2 < 1 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
    norm_num
  have h2 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal h0.le, ENNReal.toReal_natCast] at h2
  rw [h2] at h0 h1
  norm_cast at h0 h1
  omega

/-- **Proposition 1.7.19** (1) (p. 23). -/
theorem proposition_1_7_19_1 (A : Set X) : dimH (univ : Set A) ≤ dimH (univ : Set X) := by
  rw [TopComb.HausdorffDimension.dimH_univ_coe]
  exact dimH_mono (subset_univ A)

/-- **Proposition 1.7.19** (2) (p. 23). -/
theorem proposition_1_7_19_2 {ι : Type*} [Countable ι] {A : ι → Set X} (hA : ⋃ i, A i = univ) :
    dimH (univ : Set X) = ⨆ i, dimH (A i) := by
  rw [← hA, dimH_iUnion]

/-- **Proposition 1.7.19** (3) (p. 23): Lipschitz maps do not increase the dimension. -/
theorem proposition_1_7_19_3 {f : X → Y} {C : ℝ≥0} (hf : LipschitzWith C f) :
    dimH (range f) ≤ dimH (univ : Set X) :=
  hf.dimH_range_le

/-- **Proposition 1.7.19** (3) (p. 23): bi-Lipschitz equivalent spaces have the same dimension. -/
theorem proposition_1_7_19_3_biLipschitz {f : X → Y} {K₁ K₂ : ℝ≥0} (hf : BiLipschitzWith K₁ K₂ f)
    (hs : Function.Surjective f) : dimH (univ : Set X) = dimH (univ : Set Y) := by
  rw [← hs.range_eq]
  refine le_antisymm ?_ hf.2.dimH_range_le
  rw [← image_univ]
  exact hf.1.le_dimH_image univ

/-- **Proposition 1.7.19** (4) (p. 23): the dimension of `ℝⁿ` and of the unit cube is `n`. -/
theorem proposition_1_7_19_4 (n : ℕ) : dimH (univ : Set (EuclideanSpace ℝ (Fin n))) = n ∧
    dimH (unitCube n) = n := by
  rw [Real.dimH_of_nonempty_interior (interior_unitCube_nonempty n), Real.dimH_univ_eq_finrank,
    finrank_euclideanSpace_fin]
  exact ⟨rfl, rfl⟩

/-- **Exercise 1.7.20** (p. 23): the dimension of the image under a map with
`|f(x₁)f(x₂)| ≤ C |x₁x₂| ^ α`. -/
theorem exercise_1_7_20 {f : X → Y} {C α : ℝ≥0} (hα : 0 < α)
    (hf : ∀ x₁ x₂, edist (f x₁) (f x₂) ≤ C * edist x₁ x₂ ^ (α : ℝ)) :
    dimH (range f) ≤ dimH (univ : Set X) / α :=
  HolderWith.dimH_range_le hf hα

/-- **Exercise 1.7.21** (p. 23): the dimension of the standard Cantor set is `log₃ 2`. -/
theorem exercise_1_7_21_cantorSet : dimH cantorSet = ENNReal.ofReal (Real.logb 3 2) :=
  TopComb.HausdorffDimension.dimH_cantorSet

/-- **Exercise 1.7.21** (p. 23): let a nonempty compact space `X` be split into disjoint subsets
`X₁, …, Xₙ` that are obtained from `X` by dilations with coefficients `c₁, …, cₙ`. Then the
dimension `d` of `X` satisfies `∑ cᵢ ^ d = 1`. If `n ≥ 2`, then the dimension is finite, and the
measure of `X` in this dimension is positive and finite. -/
theorem exercise_1_7_21 [CompactSpace X] [Nonempty X] {n : ℕ} {A : Fin n → Set X} {c : Fin n → ℝ≥0}
    (hdisj : Pairwise fun i j => Disjoint (A i) (A j)) (hA : ⋃ i, A i = univ) (hc : ∀ i, 0 < c i)
    (h : ∀ i, ∃ f : X → X, range f = A i ∧ ∀ x y, edist (f x) (f y) = c i * edist x y) :
    ∑ i, (c i : ℝ) ^ (dimH (univ : Set X)).toReal = 1 ∧
      (2 ≤ n → ∃ d : ℝ≥0, dimH (univ : Set X) = d ∧
        ∀ [MeasurableSpace X] [BorelSpace X], 0 < μH[d] (univ : Set X) ∧
          μH[d] (univ : Set X) < ∞) := by
  choose f hfr hf using h
  have hs : TopComb.HausdorffDimension.IsSplitting f c :=
    ⟨hc, hf, fun i j hij => by simpa only [hfr] using hdisj hij, by simpa only [hfr] using hA⟩
  refine ⟨hs.sum_rpow_dimH, fun hn => ?_⟩
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  refine ⟨(dimH (univ : Set X)).toNNReal, (ENNReal.coe_toNNReal hs.dimH_lt_top.ne).symm, ?_⟩
  intro _ _
  obtain ⟨d, hd, -, h⟩ := hs.hausdorffMeasure_dimH
  rwa [hd, ENNReal.toNNReal_coe]

/-- **Exercise 1.7.21** (p. 23), the warning: compactness is essential. The set of the rational
points of the Cantor set is split into two subsets by dilations with coefficient `1 / 3`; its
dimension `d` is `0`, and `2 · (1 / 3) ^ d = 2`. -/
theorem exercise_1_7_21_warning : ∃ S : Set ℝ, S.Nonempty ∧ dimH S = 0 ∧
    ∃ φ : Bool → S → S, TopComb.HausdorffDimension.IsSplitting φ fun _ => 1 / 3 :=
  TopComb.HausdorffDimension.exists_isSplitting_dimH_eq_zero

end Dimension

/-! ### Examples -/

/-- The sequences of two digits. For a sequence `a₀ ≥ a₁ ≥ …` of positive numbers, two sequences of
digits have distance `aₙ` if they differ at the place `n` and coincide before, see
`DigitSpace.exists_eMetricSpace_digits`. -/
structure DigitSpace (a : ℕ → ℝ≥0) where
  /-- The sequence of digits. -/
  digits : ℕ → Fin 2

namespace DigitSpace

variable {a : ℕ → ℝ≥0}

theorem ext_digits {x y : DigitSpace a} (h : x.digits = y.digits) : x = y := by
  cases x
  cases y
  exact congrArg _ h

theorem uncountable : Uncountable (DigitSpace a) := by
  have : Uncountable (ℕ → Fin 2) := Cardinal.aleph0_lt_mk_iff.1 (by
    simpa using Cardinal.cantor Cardinal.aleph0)
  exact Function.Injective.uncountable (f := fun s : ℕ → Fin 2 => (⟨s⟩ : DigitSpace a)) fun _ _ h =>
    congrArg digits h

/-- The metric of the space of digits for a nonincreasing sequence `a` of positive numbers. -/
theorem exists_eMetricSpace_digits (h0 : ∀ n, 0 < a n) (ha : Antitone a) :
    ∃ m : EMetricSpace (DigitSpace a), (∀ x y : DigitSpace a, x ≠ y → ∃ n, x.digits n ≠ y.digits n ∧
      (∀ i < n, x.digits i = y.digits i) ∧ m.edist x y = a n) := by
  classical
  obtain ⟨m, hm⟩ := exists_eMetricSpace (fun x y : DigitSpace a => if x = y then 0 else
      (a (PiNat.firstDiff x.digits y.digits) : ℝ≥0∞))
    (fun x y => by
      by_cases h : x = y <;> simp [h, (h0 _).ne'])
    (fun x y => by simp only [eq_comm, PiNat.firstDiff_comm]) fun x y z => by
      by_cases hxy : x = y
      · simp [hxy]
      by_cases hyz : y = z
      · simp [hyz]
      by_cases hxz : x = z
      · simp [hxz]
      simp only [hxy, hyz, hxz, ite_false]
      have h1 := PiNat.min_firstDiff_le x.digits y.digits z.digits fun h => hxz (ext_digits h)
      rcases min_le_iff.1 h1 with h1 | h1
      · exact (ENNReal.coe_le_coe.2 (ha h1)).trans le_self_add
      · exact (ENNReal.coe_le_coe.2 (ha h1)).trans le_add_self
  refine ⟨m, fun x y hxy => ⟨PiNat.firstDiff x.digits y.digits,
    PiNat.apply_firstDiff_ne fun h => hxy (ext_digits h), fun i hi =>
      PiNat.apply_eq_of_lt_firstDiff hi, ?_⟩⟩
  rw [hm, ite_eq_right hxy]

variable [EMetricSpace (DigitSpace a)]

/-- If `2ⁿ aₙ ^ d` tends to `0`, then the `d`-dimensional measure of the space of digits is `0`. -/
theorem hausdorffMeasure_eq_zero [MeasurableSpace (DigitSpace a)] [BorelSpace (DigitSpace a)]
    (ha : Antitone a) (hlim : Tendsto a atTop (𝓝 0)) (hdist : ∀ x y : DigitSpace a, x ≠ y →
      ∃ n, x.digits n ≠ y.digits n ∧ (∀ i < n, x.digits i = y.digits i) ∧ edist x y = a n)
    {d : ℝ} (hd : 0 ≤ d) (h : Tendsto (fun n => (2 : ℝ) ^ n * (a n : ℝ) ^ d) atTop (𝓝 0)) :
    μH[d] (univ : Set (DigitSpace a)) = 0 := by
  have hdiam (n : ℕ) (w : Fin n → Fin 2) :
      Metric.ediam {x : DigitSpace a | ∀ i : Fin n, x.digits i = w i} ≤ a n := by
    refine Metric.ediam_le fun x hx y hy => ?_
    rcases eq_or_ne x y with rfl | hxy
    · simp
    obtain ⟨m, hm, -, hxy⟩ := hdist x y hxy
    rw [hxy]
    refine ENNReal.coe_le_coe.2 (ha ?_)
    by_contra! hlt
    exact hm ((hx ⟨m, hlt⟩).trans (hy ⟨m, hlt⟩).symm)
  have h1 : Tendsto (fun n => ((2 : ℝ≥0∞) ^ n * (a n : ℝ≥0∞) ^ d)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n => 2 ^ n * a n ^ d) atTop (𝓝 0) :=
      NNReal.tendsto_coe.1 (by push_cast; exact h)
    have h3 := ENNReal.tendsto_coe.2 h2
    refine h3.congr fun n => ?_
    rw [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_rpow_of_nonneg _ hd, ENNReal.coe_ofNat]
  refine le_antisymm ((hausdorffMeasure_le_liminf_sum d univ (fun n => (a n : ℝ≥0∞))
    (ENNReal.tendsto_coe.2 hlim) (fun n (w : Fin n → Fin 2) => {x | ∀ i : Fin n, x.digits i = w i})
    (.of_forall hdiam)
    (.of_forall fun n x _ => mem_iUnion.2 ⟨fun i => x.digits i, fun _ => rfl⟩)).trans
    ?_) zero_le
  refine (liminf_le_liminf (.of_forall fun n => ?_)).trans h1.liminf_eq.le
  calc ∑ w : Fin n → Fin 2, Metric.ediam {x : DigitSpace a | ∀ i : Fin n, x.digits i = w i} ^ d
      ≤ ∑ _w : Fin n → Fin 2, (a n : ℝ≥0∞) ^ d := by
        gcongr with w
        exact hdiam n w
    _ = _ := by simp

/-- If `2⁻ⁿ ≤ C aₙ ^ d` for all `n`, then the dimension of the space of digits is at least `d`: the
number with the binary digits `x` is a Hölder function of `x`. -/
theorem le_dimH (hdist : ∀ x y : DigitSpace a, x ≠ y →
      ∃ n, x.digits n ≠ y.digits n ∧ (∀ i < n, x.digits i = y.digits i) ∧ edist x y = a n)
    {d C : ℝ≥0} (hd : 0 < d) (h : ∀ n, ((2 : ℝ) ^ n)⁻¹ ≤ C * (a n : ℝ) ^ (d : ℝ)) :
    d ≤ dimH (univ : Set (DigitSpace a)) := by
  let F : DigitSpace a → ℝ := fun x => Real.ofDigits x.digits
  have hF : HolderWith C d F := fun x y => by
    rcases eq_or_ne x y with rfl | hxy
    · simp
    obtain ⟨n, -, hn, hxy⟩ := hdist x y hxy
    have h1 : dist (F x) (F y) ≤ C * (a n : ℝ) ^ (d : ℝ) :=
      (Real.abs_ofDigits_sub_ofDigits_le hn).trans (by simpa using h n)
    have h2 : nndist (F x) (F y) ≤ C * a n ^ (d : ℝ) := by
      rw [← NNReal.coe_le_coe]
      exact_mod_cast h1
    have h3 := ENNReal.coe_le_coe.2 h2
    rwa [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ (NNReal.coe_nonneg d), ← edist_nndist,
      ← hxy] at h3
  have hr : Icc (0 : ℝ) 1 ⊆ range F := fun t ht => by
    obtain ⟨s, -, hs⟩ := Real.ofDigits_SurjOn (b := 2) one_lt_two ht
    exact ⟨⟨s⟩, hs⟩
  have h1 : (1 : ℝ≥0∞) ≤ dimH (univ : Set (DigitSpace a)) / d := by
    refine le_trans (le_of_eq ?_) ((dimH_mono hr).trans (hF.dimH_range_le hd))
    rw [Real.dimH_of_nonempty_interior (by simp [interior_Icc])]
    simp
  rwa [ENNReal.le_div_iff_mul_le (.inl (by exact_mod_cast hd.ne')) (.inl ENNReal.coe_ne_top),
    one_mul] at h1

end DigitSpace

/-- **Exercise 1.7.22** (a) (p. 23): an uncountable space of dimension `0`, the space of digits for
`aₙ = 2 ^ (-n²)`. -/
theorem exercise_1_7_22_a :
    ∃ (X : Type) (_ : EMetricSpace X), Uncountable X ∧ dimH (univ : Set X) = 0 := by
  let a : ℕ → ℝ≥0 := fun n => (2 ^ n ^ 2)⁻¹
  have ha0 (n : ℕ) : 0 < a n := by positivity
  have ha : Antitone a := fun m n hmn => by
    refine inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two ?_)
    gcongr
  have hle (n : ℕ) : a n ≤ (1 / 2) ^ n := by
    rw [one_div, inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two (Nat.le_self_pow two_ne_zero n))
  have hhalf : Tendsto (fun n : ℕ => ((1 / 2 : ℝ≥0)) ^ n) atTop (𝓝 0) :=
    NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by
      rw [← NNReal.coe_lt_coe]; norm_num)
  have hlim : Tendsto a atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhalf (fun _ => zero_le) hle
  obtain ⟨m, hm⟩ := DigitSpace.exists_eMetricSpace_digits ha0 ha
  refine ⟨DigitSpace a, m, DigitSpace.uncountable, le_antisymm ?_ zero_le⟩
  refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
  obtain ⟨d, hd0, hd⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hb
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd0
  refine le_trans ?_ hd.le
  borelize (DigitSpace a)
  refine dimH_le_of_hausdorffMeasure_ne_top ?_
  rw [DigitSpace.hausdorffMeasure_eq_zero ha hlim hm hd0.le ?_]
  · exact ENNReal.zero_ne_top
  refine squeeze_zero' (.of_forall fun n => by positivity) ?_ (NNReal.tendsto_coe.2 hhalf)
  obtain ⟨N, hN⟩ := exists_nat_ge (2 / (d : ℝ))
  filter_upwards [eventually_ge_atTop N] with n hn
  have h1 : 2 ≤ n * (d : ℝ) := by
    have : 2 / (d : ℝ) ≤ n := hN.trans (by exact_mod_cast hn)
    rwa [div_le_iff₀ hd0] at this
  have h2 : ((a n : ℝ≥0) : ℝ) ^ (d : ℝ) = (2 : ℝ) ^ (-((n : ℝ) ^ 2 * d)) := by
    rw [NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat, Real.inv_rpow (by positivity),
      Real.rpow_neg (by norm_num), Real.rpow_mul (by norm_num)]
    norm_cast
  rw [h2, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
  calc (2 : ℝ) ^ ((n : ℝ) + -((n : ℝ) ^ 2 * d)) ≤ (2 : ℝ) ^ (-(n : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    _ = ((1 / 2 : ℝ≥0) ^ n : ℝ≥0) := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
        push_cast
        rw [one_div, inv_pow]

/-- **Exercise 1.7.22** (b) (p. 23): a space of dimension `1` with `μ₁(X) = 0`, the space of digits
for `aₙ = 2⁻ⁿ / (n + 1)`. -/
theorem exercise_1_7_22_b : ∃ (X : Type) (_ : EMetricSpace X) (_ : MeasurableSpace X)
    (_ : BorelSpace X), dimH (univ : Set X) = 1 ∧ μH[1] (univ : Set X) = 0 := by
  let a : ℕ → ℝ≥0 := fun n => (2 ^ n * (n + 1))⁻¹
  have ha0 (n : ℕ) : 0 < a n := by positivity
  have ha : Antitone a := fun m n hmn => by
    refine inv_anti₀ (by positivity) ?_
    have : (m : ℝ≥0) ≤ n := by exact_mod_cast hmn
    gcongr
    exact one_le_two
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ≥0) + 1)⁻¹) atTop (𝓝 0) := by
    simpa using NNReal.tendsto_coe.1
      (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlim : Tendsto a atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv (fun _ => zero_le) fun n =>
      inv_anti₀ (by positivity) (le_mul_of_one_le_left' (one_le_pow₀ one_le_two))
  obtain ⟨m, hm⟩ := DigitSpace.exists_eMetricSpace_digits ha0 ha
  borelize (DigitSpace a)
  have h1 : μH[1] (univ : Set (DigitSpace a)) = 0 := by
    refine DigitSpace.hausdorffMeasure_eq_zero ha hlim hm zero_le_one ?_
    refine (NNReal.tendsto_coe.2 hinv).congr fun n => ?_
    simp only [a]
    push_cast
    rw [Real.rpow_one, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  refine ⟨DigitSpace a, m, inferInstance, inferInstance, le_antisymm ?_ ?_, h1⟩
  · refine dimH_le_of_hausdorffMeasure_ne_top (d := 1) ?_
    rw [NNReal.coe_one, h1]
    exact ENNReal.zero_ne_top
  refine le_of_forall_lt_imp_le_of_dense fun b hb => ?_
  obtain ⟨d, hbd, hd1⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hb
  refine hbd.le.trans ?_
  rcases eq_or_ne d 0 with rfl | hd0
  · simp
  have hd0 : 0 < d := pos_iff_ne_zero.2 hd0
  have hd1 : (d : ℝ) < 1 := by exact_mod_cast hd1
  -- a constant `C` with `n + 1 ≤ C 2 ^ (n (1 - d))`
  let q : ℝ := 2 ^ (1 - (d : ℝ)) - 1
  have hq : 0 < q := sub_pos.2 (Real.one_lt_rpow (by norm_num) (by linarith))
  refine DigitSpace.le_dimH (C := ⟨1 + 1 / q, by positivity⟩) hm hd0 fun n => ?_
  have h2 : (n + 1 : ℝ) ≤ (1 + 1 / q) * ((2 : ℝ) ^ (1 - (d : ℝ))) ^ n := by
    have h3 := one_add_mul_sub_le_pow (a := (2 : ℝ) ^ (1 - (d : ℝ)))
      (by linarith [show (2 : ℝ) ^ (1 - (d : ℝ)) = q + 1 by simp [q]]) n
    calc (n + 1 : ℝ) ≤ (1 + 1 / q) * (1 + n * q) := by
          have : (1 + 1 / q) * (1 + n * q) = n + 1 + (n * q + 1 / q) := by
            field_simp
            ring
          rw [this]
          have : 0 ≤ n * q + 1 / q := by positivity
          linarith
      _ ≤ _ := by gcongr
  have h3 : (n + 1 : ℝ) ^ (d : ℝ) ≤ n + 1 :=
    Real.rpow_le_self_of_one_le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hd1.le
  have h4 : ((a n : ℝ≥0) : ℝ) ^ (d : ℝ) =
      (((2 : ℝ) ^ n) ^ (d : ℝ))⁻¹ * ((n + 1 : ℝ) ^ (d : ℝ))⁻¹ := by
    simp only [a]
    push_cast
    rw [Real.inv_rpow (by positivity), Real.mul_rpow (by positivity) (by positivity), mul_inv]
  have h5 : (2 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ (d : ℝ) * ((2 : ℝ) ^ (1 - (d : ℝ))) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1
    ring
  rw [h4]
  change ((2 : ℝ) ^ n)⁻¹ ≤ (1 + 1 / q) * _
  rw [← mul_inv, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul]
  calc ((2 : ℝ) ^ n) ^ (d : ℝ) * (n + 1 : ℝ) ^ (d : ℝ)
      ≤ ((2 : ℝ) ^ n) ^ (d : ℝ) * ((1 + 1 / q) * ((2 : ℝ) ^ (1 - (d : ℝ))) ^ n) := by
        gcongr
        exact h3.trans h2
    _ = (1 + 1 / q) * 2 ^ n := by
        rw [mul_left_comm, ← h5]

/-- **Exercise 1.7.22** (c) (p. 23): a space of dimension `1` with `μ₁(X) = ∞`, the real line. -/
theorem exercise_1_7_22_c : dimH (univ : Set ℝ) = 1 ∧ μH[1] (univ : Set ℝ) = ∞ := by
  rw [hausdorffMeasure_real]
  exact ⟨Real.dimH_univ, Real.volume_univ⟩

end MetricGeometry
