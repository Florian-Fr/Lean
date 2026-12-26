module

public import TopComb.LengthStructures.Basic
public import TauCeti.MeasureTheory.Function.MetricDerivative.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.MetricSpace.Isometry
import TauCeti.MeasureTheory.Function.MetricDerivative.Reparameterization
import TauCeti.MeasureTheory.Function.MetricDerivative.Variation
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Affine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Warped products of metric spaces

Let `X` and `Y` be metric spaces and `f : X → ℝ` a continuous function. The length of a Lipschitz
path `γ = (γ₁, γ₂)` in `X × Y` on `[a, b]` is `∫ √(|γ₁'|² + f(γ₁)² |γ₂'|²) dt`, where `|γ₁'|` and
`|γ₂'|` are the speeds of the components (`TauCeti.metricDerivative`), which exist almost
everywhere. This is a length structure on `X × Y` (`warpedStructure f Y`). Its distance
`warpedEDist f` is a semi-metric. The **warped product** `WarpedProduct f Y`, written `X ×_f Y`, is
the metric space that arises when points at distance zero are identified; `WarpedProduct.mk f x y`
is the point given by `(x, y)`. The function `f` may have zeros and may be negative; only `f ^ 2`
matters.

## Main definitions

* `combine m u v = √(u² + (m v)²)`, the speed in the warped product.
* `warpedSpeed`, `warpedLength`, `warpedStructure`, `warpedEDist`, `WarpedProduct`.

## Main results

* `eVariationOn_eq_lintegral_metricDerivative`, `le_lintegral_metricDerivative`: length and distance
  for Lipschitz paths as integrals of the speed.
* `WarpedProduct.congr`: isometries of the factors that respect the functions induce an isometry.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Subsection 3.6.4.
-/

@[expose] public section

open Set Filter MeasureTheory TauCeti TopComb.LengthStructures
open scoped Topology ENNReal NNReal Interval

noncomputable section

namespace TopComb.WarpedProducts

/-! ### The Pythagorean sum with a weight -/

/-- `combine m u v = √(u² + (m v)²)`. -/
def combine (m u v : ℝ≥0∞) : ℝ≥0∞ := (u ^ 2 + (m * v) ^ 2) ^ (1 / 2 : ℝ)

variable {m m' u u' v v' c : ℝ≥0∞}

theorem sq_rpow_half (u : ℝ≥0∞) : (u ^ 2) ^ (1 / 2 : ℝ) = u := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

theorem rpow_half_sq (u : ℝ≥0∞) : (u ^ (1 / 2 : ℝ)) ^ 2 = u := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

theorem combine_sq (m u v : ℝ≥0∞) : combine m u v ^ 2 = u ^ 2 + (m * v) ^ 2 := rpow_half_sq _

@[gcongr]
theorem combine_mono (hm : m ≤ m') (hu : u ≤ u') (hv : v ≤ v') :
    combine m u v ≤ combine m' u' v' := by
  unfold combine
  gcongr

theorem combine_mul (c m u v : ℝ≥0∞) : combine m (c * u) (c * v) = c * combine m u v := by
  rw [combine, combine, mul_left_comm, mul_pow, mul_pow, ← mul_add,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), sq_rpow_half]

theorem le_combine (m u v : ℝ≥0∞) : u ≤ combine m u v := by
  conv_lhs => rw [← sq_rpow_half u]
  unfold combine
  gcongr
  exact le_self_add

theorem mul_le_combine (m u v : ℝ≥0∞) : m * v ≤ combine m u v := by
  conv_lhs => rw [← sq_rpow_half (m * v)]
  unfold combine
  gcongr
  exact le_add_self

theorem combine_le_add (m u v : ℝ≥0∞) : combine m u v ≤ u + m * v := by
  conv_rhs => rw [← sq_rpow_half (u + m * v)]
  unfold combine
  gcongr
  rw [add_sq]
  gcongr
  exact le_self_add

theorem combine_zero (m : ℝ≥0∞) : combine m 0 0 = 0 := by simp [combine]

@[simp]
theorem combine_zero_left (u v : ℝ≥0∞) : combine 0 u v = u := by
  simpa [combine] using sq_rpow_half u

@[simp]
theorem combine_zero_right (m u : ℝ≥0∞) : combine m u 0 = u := by
  simpa [combine] using sq_rpow_half u

/-- A larger last argument changes `combine` by a small amount only. -/
theorem combine_add_le (m u v e : ℝ≥0∞) : combine m u (v + e) ≤ combine m u v + m * e := by
  have h1 : combine m u (v + e) ^ 2 ≤ (combine m u v + m * e) ^ 2 := by
    rw [combine_sq, add_sq, combine_sq, mul_add, add_sq, ← add_assoc, ← add_assoc]
    gcongr
    exact mul_le_combine m u v
  simpa only [sq_rpow_half] using ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)

theorem continuous_combine : Continuous fun p : ℝ≥0∞ × ℝ≥0∞ => combine 1 p.1 p.2 := by
  unfold combine
  simp only [one_mul]
  exact ENNReal.continuous_rpow_const.comp
    (((ENNReal.continuous_pow 2).comp continuous_fst).add
      ((ENNReal.continuous_pow 2).comp continuous_snd))

theorem combine_eq_one (m u v : ℝ≥0∞) : combine m u v = combine 1 u (m * v) := by
  simp [combine]

/-! ### Lipschitz paths -/

section Speed

variable {Z : Type*} [PseudoMetricSpace Z] {γ δ : ℝ → Z} {a b : ℝ} {K : ℝ≥0}

/-- The metric derivative inside an interval depends only on the values of the path there. -/
theorem metricDerivative_congr (h : EqOn γ δ (Icc a b)) {t : ℝ} (ht : t ∈ Ioo a b) :
    metricDerivative γ t = metricDerivative δ t := by
  rw [metricDerivative_def, metricDerivative_def]
  refine limsup_congr ?_
  filter_upwards [nhdsWithin_le_nhds (Icc_mem_nhds ht.1 ht.2)] with s hs
  rw [h hs, h (Ioo_subset_Icc_self ht)]

/-- Almost all points of `(a, b]` are interior. -/
theorem ae_mem_Ioo (a b : ℝ) : ∀ᵐ t ∂volume.restrict (Ioc a b), t ∈ Ioo a b := by
  refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
  filter_upwards [volume.ae_ne b] with t ht h
  exact ⟨h.1, h.2.lt_of_ne ht⟩

theorem ae_metricDerivative_le_of_lipschitzOnWith (h : LipschitzOnWith K γ (Icc a b)) :
    ∀ᵐ t ∂volume.restrict (Ioc a b), metricDerivative γ t ≤ K := by
  filter_upwards [ae_mem_Ioo a b] with t ht
  exact h.metricDerivative_le (Icc_mem_nhds ht.1 ht.2)

theorem aemeasurable_metricDerivative (hab : a ≤ b) (h : LipschitzOnWith K γ (Icc a b)) :
    AEMeasurable (metricDerivative γ) (volume.restrict (Ioc a b)) := by
  rw [← uIcc_of_le hab] at h
  rw [← uIoc_of_le hab]
  exact h.absolutelyContinuousOnInterval.aemeasurable_metricDerivative

/-- **The length of a Lipschitz path is the integral of its speed.** -/
theorem eVariationOn_eq_lintegral_metricDerivative (hab : a ≤ b)
    (h : LipschitzOnWith K γ (Icc a b)) :
    eVariationOn γ (Icc a b) = ∫⁻ t in Ioc a b, metricDerivative γ t := by
  rw [← uIcc_of_le hab] at h ⊢
  rw [← uIoc_of_le hab]
  exact h.absolutelyContinuousOnInterval.eVariationOn_eq_lintegral_metricDerivative

/-- The distance of the ends of a Lipschitz path is at most the integral of its speed. -/
theorem le_lintegral_metricDerivative (hab : a ≤ b) (h : LipschitzOnWith K γ (Icc a b)) :
    edist (γ a) (γ b) ≤ ∫⁻ t in Ioc a b, metricDerivative γ t := by
  rw [← eVariationOn_eq_lintegral_metricDerivative hab h]
  exact eVariationOn.edist_le _ (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)

/-- For almost all `t` the difference quotients of a Lipschitz path converge. -/
theorem ae_tendsto_metricDerivative (hab : a ≤ b) (h : LipschitzOnWith K γ (Icc a b)) :
    ∀ᵐ t ∂volume.restrict (Ioc a b),
      Tendsto (fun s => edist (γ s) (γ t) / edist s t) (𝓝[≠] t) (𝓝 (metricDerivative γ t)) := by
  rw [← uIcc_of_le hab] at h
  refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
  filter_upwards [h.absolutelyContinuousOnInterval.ae_tendsto_metricDerivative] with t ht htI
  exact ht (uIcc_of_le hab ▸ Ioc_subset_Icc_self htI)

theorem lipschitzOnWith_union {K' : ℝ≥0} {c : ℝ} (h : LipschitzOnWith K γ (Icc a b))
    (h' : LipschitzOnWith K' γ (Icc b c)) : LipschitzOnWith (max K K') γ (Icc a c) := by
  have key (s t : ℝ) (hs : s ∈ Icc a c) (ht : t ∈ Icc a c) (hst : s ≤ t) :
      dist (γ s) (γ t) ≤ (max K K' : ℝ≥0) * (t - s) := by
    have e1 : (K : ℝ) ≤ (max K K' : ℝ≥0) := NNReal.coe_le_coe.2 (le_max_left _ _)
    have e2 : (K' : ℝ) ≤ (max K K' : ℝ≥0) := NNReal.coe_le_coe.2 (le_max_right _ _)
    rcases le_total t b with htb | hbt
    · have h1 := h.dist_le_mul s ⟨hs.1, hst.trans htb⟩ t ⟨ht.1, htb⟩
      rw [dist_comm s t, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hst)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right e1 (sub_nonneg.2 hst))
    · rcases le_total s b with hsb | hbs
      · have h1 := h.dist_le_mul s ⟨hs.1, hsb⟩ b ⟨hs.1.trans hsb, le_rfl⟩
        have h2 := h'.dist_le_mul b ⟨le_rfl, hbt.trans ht.2⟩ t ⟨hbt, ht.2⟩
        rw [dist_comm s b, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hsb)] at h1
        rw [dist_comm b t, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hbt)] at h2
        have h3 := mul_le_mul_of_nonneg_right e1 (sub_nonneg.2 hsb)
        have h4 := mul_le_mul_of_nonneg_right e2 (sub_nonneg.2 hbt)
        have h5 := dist_triangle (γ s) (γ b) (γ t)
        linarith
      · have h1 := h'.dist_le_mul s ⟨hbs, hs.2⟩ t ⟨hbt, ht.2⟩
        rw [dist_comm s t, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hst)] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right e2 (sub_nonneg.2 hst))
  refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
  rcases le_total s t with hst | hst
  · rw [dist_comm s t, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hst)]
    exact key s t hs ht hst
  · rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hst)]
    exact key t s ht hs hst

end Speed

/-! ### Speed and length in the warped product -/

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : C(X, ℝ)}
  {γ δ : ℝ → X × Y} {a b : ℝ} {K : ℝ≥0}

/-- The speed `√(|γ₁'|² + f(γ₁)² |γ₂'|²)` of a path in the warped product. -/
def warpedSpeed (f : C(X, ℝ)) (γ : ℝ → X × Y) (t : ℝ) : ℝ≥0∞ :=
  combine ‖f (γ t).1‖ₑ (metricDerivative (fun s => (γ s).1) t)
    (metricDerivative (fun s => (γ s).2) t)

/-- The length of a path in the warped product, the integral of its speed. -/
def warpedLength (f : C(X, ℝ)) (γ : ℝ → X × Y) (a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioc a b, warpedSpeed f γ t

theorem lipschitzOnWith_fst (h : LipschitzOnWith K γ (Icc a b)) :
    LipschitzOnWith K (fun s => (γ s).1) (Icc a b) := by
  simpa [Function.comp_def] using LipschitzWith.prod_fst.comp_lipschitzOnWith h

theorem lipschitzOnWith_snd (h : LipschitzOnWith K γ (Icc a b)) :
    LipschitzOnWith K (fun s => (γ s).2) (Icc a b) := by
  simpa [Function.comp_def] using LipschitzWith.prod_snd.comp_lipschitzOnWith h

/-- The function `f` is bounded along a path. -/
theorem exists_enorm_le (f : C(X, ℝ)) (h : ContinuousOn γ (Icc a b)) :
    ∃ M : ℝ≥0, ∀ t ∈ Icc a b, ‖f (γ t).1‖ₑ ≤ M := by
  have h1 : ContinuousOn (fun t => f (γ t).1) (Icc a b) :=
    f.continuous.comp_continuousOn (continuous_fst.comp_continuousOn h)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h1
  refine ⟨C.toNNReal, fun t ht => ?_⟩
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hC t ht)

theorem exists_ae_warpedSpeed_le (f : C(X, ℝ)) (h : LipschitzOnWith K γ (Icc a b)) :
    ∃ C : ℝ≥0, ∀ᵐ t ∂volume.restrict (Ioc a b), warpedSpeed f γ t ≤ C := by
  obtain ⟨M, hM⟩ := exists_enorm_le f h.continuousOn
  refine ⟨K + M * K, ?_⟩
  filter_upwards [ae_metricDerivative_le_of_lipschitzOnWith (lipschitzOnWith_fst h),
    ae_metricDerivative_le_of_lipschitzOnWith (lipschitzOnWith_snd h), ae_mem_Ioo a b]
    with t h1 h2 h3
  refine (combine_le_add _ _ _).trans ?_
  push_cast
  gcongr
  exact hM t (Ioo_subset_Icc_self h3)

theorem aemeasurable_warpedSpeed (f : C(X, ℝ)) (hab : a ≤ b) (h : LipschitzOnWith K γ (Icc a b)) :
    AEMeasurable (warpedSpeed f γ) (volume.restrict (Ioc a b)) := by
  have h1 : AEMeasurable (fun t => ‖f (γ t).1‖ₑ) (volume.restrict (Ioc a b)) := by
    have h2 : ContinuousOn (fun t => f (γ t).1) (Ioc a b) :=
      (f.continuous.comp_continuousOn (continuous_fst.comp_continuousOn h.continuousOn)).mono
        Ioc_subset_Icc_self
    exact (h2.aemeasurable measurableSet_Ioc).eNorm
  exact ((((aemeasurable_metricDerivative hab (lipschitzOnWith_fst h)).pow_const 2).add
    ((h1.mul (aemeasurable_metricDerivative hab (lipschitzOnWith_snd h))).pow_const 2)).pow_const
      (1 / 2 : ℝ))

/-- Lipschitz paths have finite length. -/
theorem warpedLength_ne_top (f : C(X, ℝ)) (h : LipschitzOnWith K γ (Icc a b)) :
    warpedLength f γ a b ≠ ∞ := by
  obtain ⟨C, hC⟩ := exists_ae_warpedSpeed_le f h
  refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae hC)
  simp [ENNReal.mul_eq_top]

theorem warpedLength_congr (h : EqOn γ δ (Icc a b)) :
    warpedLength f γ a b = warpedLength f δ a b := by
  refine lintegral_congr_ae ?_
  filter_upwards [ae_mem_Ioo a b] with t ht
  rw [warpedSpeed, warpedSpeed, h (Ioo_subset_Icc_self ht),
    metricDerivative_congr (fun s hs => congrArg Prod.fst (h hs)) ht,
    metricDerivative_congr (fun s hs => congrArg Prod.snd (h hs)) ht]

theorem warpedLength_add {c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    warpedLength f γ a b + warpedLength f γ b c = warpedLength f γ a c := by
  rw [warpedLength, warpedLength, warpedLength, ← Ioc_union_Ioc_eq_Ioc hab hbc,
    lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]

theorem warpedSpeed_comp_mul_add (α β t : ℝ) :
    warpedSpeed f (fun s => γ (α * s + β)) t =
      ENNReal.ofReal |α| * warpedSpeed f γ (α * t + β) := by
  rw [warpedSpeed, warpedSpeed, ← combine_mul]
  congr 1
  · exact metricDerivative_comp_mul_add (fun s => (γ s).1) α β t
  · exact metricDerivative_comp_mul_add (fun s => (γ s).2) α β t

theorem lintegral_warpedSpeed_comp {α : ℝ} (hα : α ≠ 0) (β : ℝ) :
    ∫⁻ t in Ι a b, warpedSpeed f (fun s => γ (α * s + β)) t =
      ∫⁻ t in Ι (α * a + β) (α * b + β), warpedSpeed f γ t := by
  simp_rw [warpedSpeed_comp_mul_add]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    setLIntegral_comp_mul_add_uIoc (warpedSpeed f γ) hα β a b, ← mul_assoc,
    ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, mul_inv_cancel₀ hα]
  simp

/-- **The length structure of the warped product**: the admissible paths are the Lipschitz paths in
`X × Y`, with the length `∫ √(|γ₁'|² + f(γ₁)² |γ₂'|²) dt`. -/
def warpedStructure (f : C(X, ℝ)) (Y : Type*) [PseudoMetricSpace Y] :
    LengthStructure (X × Y) where
  Adm γ a b := a ≤ b ∧ ∃ K : ℝ≥0, LipschitzOnWith K γ (Icc a b)
  len γ a b := warpedLength f γ a b
  le_of_adm h := h.1
  continuousOn_of_adm h := h.2.choose_spec.continuousOn
  adm_congr h h' := ⟨h.1, h.2.imp fun _ hK s hs t ht => by rw [← h' hs, ← h' ht]; exact hK hs ht⟩
  len_congr _ h := warpedLength_congr h
  adm_const _ _ _ h := ⟨h, 0, (LipschitzWith.const _).lipschitzOnWith⟩
  len_const x a b _ := by
    have h (t : ℝ) : warpedSpeed f (fun _ => x) t = 0 := by
      have h1 : metricDerivative (fun _ : ℝ => x.1) t ≤ 0 := by
        simpa using (LipschitzWith.const x.1).metricDerivative_le t
      have h2 : metricDerivative (fun _ : ℝ => x.2) t ≤ 0 := by
        simpa using (LipschitzWith.const x.2).metricDerivative_le t
      rw [warpedSpeed, nonpos_iff_eq_zero.1 h1, nonpos_iff_eq_zero.1 h2, combine_zero]
    simp [warpedLength, h]
  adm_mono h h1 h2 h3 := ⟨h2, h.2.imp fun _ hK => hK.mono (Icc_subset_Icc h1 h3)⟩
  adm_trans h h' := by
    obtain ⟨h1, K, hK⟩ := h
    obtain ⟨h2, K', hK'⟩ := h'
    exact ⟨h1.trans h2, _, lipschitzOnWith_union hK hK'⟩
  adm_comp_affine {γ α β c d} hα h := by
    obtain ⟨h1, K, hK⟩ := h
    have hcd : c ≤ d := by
      have : α * c ≤ α * d := by linarith
      exact le_of_mul_le_mul_left this hα
    have h2 : LipschitzWith α.toNNReal fun t : ℝ => α * t + β :=
      LipschitzWith.of_dist_le_mul fun s t => by
        rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hα.le,
          show α * s + β - (α * t + β) = α * (s - t) by ring, abs_mul, abs_of_pos hα]
    refine ⟨hcd, _, hK.comp h2.lipschitzOnWith fun t ht => ⟨?_, ?_⟩⟩
    · linarith [mul_le_mul_of_nonneg_left ht.1 hα.le]
    · linarith [mul_le_mul_of_nonneg_left ht.2 hα.le]
  adm_comp_neg {γ c d} h := by
    obtain ⟨h1, K, hK⟩ := h
    refine ⟨by linarith, _, hK.comp (LipschitzWith.id.neg).lipschitzOnWith fun t ht => ?_⟩
    exact ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩
  len_add_len _ h1 h2 := warpedLength_add h1 h2
  continuousOn_len {γ a b} h _ := by
    obtain ⟨h1, K, hK⟩ := h
    obtain ⟨C, hC⟩ := exists_ae_warpedSpeed_le f hK
    have key (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
        warpedLength f γ a t ≤ warpedLength f γ a s + C * ENNReal.ofReal (t - s) := by
      rw [← warpedLength_add hs.1 hst]
      gcongr
      refine (lintegral_mono_ae (ae_mono (Measure.restrict_mono
        (Ioc_subset_Ioc hs.1 ht.2) le_rfl) hC)).trans_eq ?_
      simp
    have hmono (s t : ℝ) (hs : s ∈ Icc a b) (hst : s ≤ t) :
        warpedLength f γ a s ≤ warpedLength f γ a t := by
      rw [← warpedLength_add hs.1 hst]
      exact le_self_add
    have hfin (t : ℝ) (ht : t ∈ Icc a b) : warpedLength f γ a t ≠ ∞ :=
      warpedLength_ne_top f (hK.mono (Icc_subset_Icc le_rfl ht.2))
    have hL : LipschitzOnWith C (fun t => (warpedLength f γ a t).toReal) (Icc a b) := by
      have key' (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
          |(warpedLength f γ a s).toReal - (warpedLength f γ a t).toReal| ≤ C * |s - t| := by
        have e1 := ENNReal.toReal_mono (hfin t ht) (hmono s t hs hst)
        have e2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin s hs,
          ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩) (key s t hs ht hst)
        rw [ENNReal.toReal_add (hfin s hs) (ENNReal.mul_ne_top ENNReal.coe_ne_top
          ENNReal.ofReal_ne_top), ENNReal.toReal_mul, ENNReal.coe_toReal,
          ENNReal.toReal_ofReal (sub_nonneg.2 hst)] at e2
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 e1), abs_sub_comm,
          abs_of_nonneg (sub_nonneg.2 hst)]
        linarith
      refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
      rw [Real.dist_eq, Real.dist_eq]
      rcases le_total s t with hst | hst
      · exact key' s t hs ht hst
      · rw [abs_sub_comm, abs_sub_comm s t]
        exact key' t s ht hs hst
    refine (ENNReal.continuous_ofReal.comp_continuousOn hL.continuousOn).congr fun t ht => ?_
    exact (ENNReal.ofReal_toReal (hfin t ht)).symm
  len_comp_affine {γ α β c d} hα h := by
    have hcd : c ≤ d := by
      have : α * c ≤ α * d := by linarith [h.1]
      exact le_of_mul_le_mul_left this hα
    have h1 := lintegral_warpedSpeed_comp (f := f) (γ := γ) (a := c) (b := d) hα.ne' β
    rwa [uIoc_of_le hcd, uIoc_of_le h.1] at h1
  len_comp_neg {γ c d} h := by
    have hcd : c ≤ d := by linarith [h.1]
    have h1 := lintegral_warpedSpeed_comp (f := f) (γ := γ) (a := c) (b := d)
      (neg_ne_zero.2 one_ne_zero) 0
    simp only [neg_mul, one_mul, add_zero] at h1
    rwa [uIoc_of_le hcd, uIoc_comm, uIoc_of_le h.1] at h1

theorem adm_iff : (warpedStructure f Y).Adm γ a b ↔
    a ≤ b ∧ ∃ K : ℝ≥0, LipschitzOnWith K γ (Icc a b) := Iff.rfl

theorem len_eq (f : C(X, ℝ)) (γ : ℝ → X × Y) (a b : ℝ) :
    (warpedStructure f Y).len γ a b = warpedLength f γ a b := rfl

/-! ### The warped product -/

/-- **The semi-metric of the warped product**: the infimum of the lengths of the Lipschitz paths
that join two points of `X × Y`. -/
def warpedEDist (f : C(X, ℝ)) (p q : X × Y) : ℝ≥0∞ := (warpedStructure f Y).pathEDist p q

theorem warpedEDist_le (hab : a ≤ b) (h : LipschitzOnWith K γ (Icc a b)) :
    warpedEDist f (γ a) (γ b) ≤ warpedLength f γ a b :=
  LengthStructure.pathEDist_le_len (L := warpedStructure f Y) ⟨hab, K, h⟩

theorem le_warpedEDist_iff {p q : X × Y} {r : ℝ≥0∞} : r ≤ warpedEDist f p q ↔
    ∀ (γ : ℝ → X × Y) (a b : ℝ) (K : ℝ≥0), a ≤ b → LipschitzOnWith K γ (Icc a b) → γ a = p →
      γ b = q → r ≤ warpedLength f γ a b := by
  refine LengthStructure.le_pathEDist_iff.trans ⟨fun h γ a b K hab hK => h γ a b ⟨hab, K, hK⟩,
    fun h γ a b hγ => ?_⟩
  obtain ⟨hab, K, hK⟩ := hγ
  exact h γ a b K hab hK

/-- Points at distance less than `r` are joined by a Lipschitz path of length less than `r` on
`[0, 1]`. -/
theorem exists_path_of_warpedEDist_lt {p q : X × Y} {r : ℝ≥0∞} (h : warpedEDist f p q < r) :
    ∃ (γ : ℝ → X × Y) (K : ℝ≥0), LipschitzOnWith K γ (Icc 0 1) ∧ γ 0 = p ∧ γ 1 = q ∧
      warpedLength f γ 0 1 < r := by
  obtain ⟨γ, ⟨-, K, hK⟩, h0, h1, hl⟩ :=
    LengthStructure.exists_adm_of_pathEDist_lt h (zero_lt_one' ℝ)
  exact ⟨γ, K, hK, h0, h1, hl⟩

theorem warpedEDist_self (p : X × Y) : warpedEDist f p p = 0 := LengthStructure.pathEDist_self _ _

theorem warpedEDist_comm (p q : X × Y) : warpedEDist f p q = warpedEDist f q p :=
  LengthStructure.pathEDist_comm _ _ _

theorem warpedEDist_triangle (p q r : X × Y) :
    warpedEDist f p r ≤ warpedEDist f p q + warpedEDist f q r :=
  LengthStructure.pathEDist_triangle _ _ _ _

/-- **The warped product `X ×_f Y`** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Subsection 3.6.4): the product `X × Y` with the distance of the length structure
`warpedStructure f Y`, where points at distance zero are identified. If `f` has no zeros and `X`,
`Y` are metric spaces, no points are identified. -/
def WarpedProduct (f : C(X, ℝ)) (Y : Type*) [PseudoMetricSpace Y] : Type _ :=
  SeparationQuotient (warpedStructure f Y).Space

namespace WarpedProduct

instance : EMetricSpace (WarpedProduct f Y) :=
  inferInstanceAs (EMetricSpace (SeparationQuotient (warpedStructure f Y).Space))

variable (f) in
/-- The point of the warped product given by `x : X` and `y : Y`. -/
def mk (x : X) (y : Y) : WarpedProduct f Y :=
  SeparationQuotient.mk ((warpedStructure f Y).toSpace (x, y))

theorem edist_mk (x x' : X) (y y' : Y) :
    edist (mk f x y) (mk f x' y') = warpedEDist f (x, y) (x', y') := rfl

theorem exists_eq_mk (p : WarpedProduct f Y) : ∃ x y, p = mk f x y := by
  obtain ⟨q, rfl⟩ := SeparationQuotient.surjective_mk p
  exact ⟨q.1, q.2, rfl⟩

theorem mk_eq_mk_iff {x x' : X} {y y' : Y} :
    mk f x y = mk f x' y' ↔ warpedEDist f (x, y) (x', y') = 0 := by
  rw [← edist_eq_zero, edist_mk]

/-- **The warped product is a length space.** -/
instance : IsLengthSpace (WarpedProduct f Y) := by
  refine IsLengthSpace.of_exists_eVariationOn_lt fun p q c hc => ?_
  obtain ⟨p', rfl⟩ := SeparationQuotient.surjective_mk p
  obtain ⟨q', rfl⟩ := SeparationQuotient.surjective_mk q
  obtain ⟨γ, hγ, hl⟩ := IsLengthSpace.exists_eVariationOn_lt (x := p') (y := q') hc
  refine ⟨SeparationQuotient.mk ∘ γ, ?_, ?_⟩
  · exact isCurveJoining_comp SeparationQuotient.continuous_mk hγ
  · exact (eVariationOn_comp_isometry (fun _ _ => SeparationQuotient.edist_mk _ _) γ _).trans_lt hl

/-- **Recognition of a warped product**: a surjective map from `X × Y` to an extended metric space
that respects distances induces an isometry of the warped product. -/
def isometryEquivOfMap {Z : Type*} [EMetricSpace Z] (F : X × Y → Z) (hF : Function.Surjective F)
    (h : ∀ p q, edist (F p) (F q) = warpedEDist f p q) : WarpedProduct f Y ≃ᵢ Z :=
  let G : WarpedProduct f Y → Z := SeparationQuotient.lift (F ∘ (warpedStructure f Y).toSpace.symm)
    fun p q hpq => by
      rw [← edist_eq_zero]
      exact (h _ _).trans (EMetric.inseparable_iff.1 hpq)
  have hG : Isometry G := fun p q => by
    obtain ⟨p, rfl⟩ := SeparationQuotient.surjective_mk p
    obtain ⟨q, rfl⟩ := SeparationQuotient.surjective_mk q
    exact h _ _
  IsometryEquiv.mk' G (Function.surjInv (f := G) fun z => by
    obtain ⟨p, hp⟩ := hF z
    exact ⟨mk f p.1 p.2, hp⟩) (Function.surjInv_eq _) hG

@[simp]
theorem isometryEquivOfMap_mk {Z : Type*} [EMetricSpace Z] (F : X × Y → Z)
    (hF : Function.Surjective F) (h : ∀ p q, edist (F p) (F q) = warpedEDist f p q) (x : X)
    (y : Y) : isometryEquivOfMap F hF h (mk f x y) = F (x, y) := rfl

end WarpedProduct

/-! ### Isometries of the factors -/

section Congr

variable {X' Y' : Type*} [PseudoMetricSpace X'] [PseudoMetricSpace Y'] {f' : C(X', ℝ)}

theorem warpedLength_map {i : X → X'} {j : Y → Y'} (hi : Isometry i) (hj : Isometry j)
    (hf : ∀ x, ‖f' (i x)‖ₑ = ‖f x‖ₑ) (γ : ℝ → X × Y) (a b : ℝ) :
    warpedLength f' (fun t => (i (γ t).1, j (γ t).2)) a b = warpedLength f γ a b := by
  refine lintegral_congr fun t => ?_
  rw [warpedSpeed, warpedSpeed, hf]
  congr 1
  · exact hi.metricDerivative_comp (fun s => (γ s).1) t
  · exact hj.metricDerivative_comp (fun s => (γ s).2) t

/-- Isometric maps of the factors do not increase distances. -/
theorem warpedEDist_map_le {i : X → X'} {j : Y → Y'} (hi : Isometry i) (hj : Isometry j)
    (hf : ∀ x, ‖f' (i x)‖ₑ = ‖f x‖ₑ) (p q : X × Y) :
    warpedEDist f' (i p.1, j p.2) (i q.1, j q.2) ≤ warpedEDist f p q := by
  refine le_warpedEDist_iff.2 fun γ a b K hab hK h0 h1 => ?_
  rw [← warpedLength_map hi hj hf, ← h0, ← h1]
  refine warpedEDist_le (γ := fun t => (i (γ t).1, j (γ t).2)) (K := K) hab ?_
  simpa [Function.comp_def] using ((hi.lipschitzWith.comp LipschitzWith.prod_fst).prodMk
    (hj.lipschitzWith.comp LipschitzWith.prod_snd)).comp_lipschitzOnWith hK

theorem warpedEDist_map (i : X ≃ᵢ X') (j : Y ≃ᵢ Y') (hf : ∀ x, ‖f' (i x)‖ₑ = ‖f x‖ₑ)
    (p q : X × Y) :
    warpedEDist f' (i p.1, j p.2) (i q.1, j q.2) = warpedEDist f p q := by
  refine le_antisymm (warpedEDist_map_le i.isometry j.isometry hf p q) ?_
  have h := warpedEDist_map_le (f := f') (f' := f) i.symm.isometry j.symm.isometry
    (fun x => by rw [← hf, i.apply_symm_apply]) (i p.1, j p.2) (i q.1, j q.2)
  simpa using h

/-- **Isometries of the factors** that respect the absolute values of the functions induce an
isometry of the warped products. -/
def WarpedProduct.congr (i : X ≃ᵢ X') (j : Y ≃ᵢ Y') (hf : ∀ x, ‖f' (i x)‖ₑ = ‖f x‖ₑ) :
    WarpedProduct f Y ≃ᵢ WarpedProduct f' Y' :=
  WarpedProduct.isometryEquivOfMap (fun p => WarpedProduct.mk f' (i p.1) (j p.2))
    (fun p => by
      obtain ⟨x, y, rfl⟩ := p.exists_eq_mk
      exact ⟨(i.symm x, j.symm y), by simp⟩)
    fun p q => by rw [WarpedProduct.edist_mk, warpedEDist_map i j hf]

@[simp]
theorem WarpedProduct.congr_mk (i : X ≃ᵢ X') (j : Y ≃ᵢ Y') (hf : ∀ x, ‖f' (i x)‖ₑ = ‖f x‖ₑ)
    (x : X) (y : Y) :
    WarpedProduct.congr i j hf (WarpedProduct.mk f x y) = WarpedProduct.mk f' (i x) (j y) := rfl

end Congr

end TopComb.WarpedProducts
