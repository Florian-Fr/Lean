module

public import TopComb.LengthSpaces.Hadamard
public import TauCeti.MeasureTheory.Measure.FrechetMean.CATZero
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Barycenters in Hadamard spaces

Let `X` be a complete CAT(0) space. The barycenter of a probability measure `μ` with finite second
moment is the point where `z ↦ ∫ d(z, w)² dμ(w)` is minimal; TauCeti calls it a quadratic Fréchet
barycenter, `IsFrechetBarycenter 2 μ`, and proves that it is unique.

* `existsUnique_isFrechetBarycenter_two`: the barycenter exists.
* `TauCeti.IsFrechetBarycenter.frechetPower_add_edist_sq_le`: the variance inequality
  `∫ d(b, w)² dμ(w) + d(b, z)² ≤ ∫ d(z, w)² dμ(w)`.
* `TauCeti.IsFrechetBarycenter.mem_of_isGeodConvex`: the barycenter lies in every complete
  geodesically convex set of full measure.
* `edist_barycenters_le_lintegral`, `edist_barycenters_le_wassersteinEDist`: the barycenter is a
  contraction, `d(b(μ), b(ν)) ≤ W₁(μ, ν)`.
* `existsUnique_forall_sum_dist_sq_le`, `sum_dist_sq_add_dist_sq_le`: the same for finitely many
  points with weights, without measures.

The barycenter, the variance inequality and the contraction property are in K.-T. Sturm,
*Probability measures on metric spaces of nonpositive curvature* (2003).
-/

@[expose] public section

open Set Filter Metric TauCeti MeasureTheory
open scoped Topology ENNReal

namespace TopComb.LengthSpaces

variable {X : Type*} [MetricSpace X] [IsCATZeroSpace X]

/-! ### Finitely many points with weights -/

section Finite

variable {ι : Type*} {s : Finset ι} {w : ι → ℝ} {p : ι → X}

/-- Strong convexity of the weighted sum of squared distances. -/
theorem sum_dist_sq_apply_le (hw : ∀ i ∈ s, 0 ≤ w i) {x y : X} {γ : ℝ → X}
    (hγ : IsGeodesicSegment γ x y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∑ i ∈ s, w i * dist (γ t) (p i) ^ 2 ≤ (1 - t) * ∑ i ∈ s, w i * dist x (p i) ^ 2 +
      t * ∑ i ∈ s, w i * dist y (p i) ^ 2 - t * (1 - t) * ((∑ i ∈ s, w i) * dist x y ^ 2) := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have h := mul_le_mul_of_nonneg_left (hγ.dist_sq_le (p i) ht) (hw i hi)
  rw [dist_comm (p i), dist_comm (p i), dist_comm (p i)] at h
  linarith

/-- **The variance inequality for finitely many points** with weights `w i ≥ 0`. -/
theorem sum_dist_sq_add_dist_sq_le (hw : ∀ i ∈ s, 0 ≤ w i) {b : X}
    (hb : ∀ z, ∑ i ∈ s, w i * dist b (p i) ^ 2 ≤ ∑ i ∈ s, w i * dist z (p i) ^ 2) (z : X) :
    ∑ i ∈ s, w i * dist b (p i) ^ 2 + (∑ i ∈ s, w i) * dist b z ^ 2 ≤
      ∑ i ∈ s, w i * dist z (p i) ^ 2 := by
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment b z
  exact add_le_of_forall_convex fun t ht =>
    (hb (γ t)).trans (sum_dist_sq_apply_le hw hγ (Ioo_subset_Icc_self ht))

/-- **Barycenters of finitely many points** with weights `w i ≥ 0`, not all zero, in a complete
CAT(0) space. -/
theorem existsUnique_forall_sum_dist_sq_le [CompleteSpace X] (hw : ∀ i ∈ s, 0 ≤ w i)
    (hpos : 0 < ∑ i ∈ s, w i) (p : ι → X) :
    ∃! b, ∀ z, ∑ i ∈ s, w i * dist b (p i) ^ 2 ≤ ∑ i ∈ s, w i * dist z (p i) ^ 2 := by
  obtain ⟨i₀, hi₀⟩ : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at hpos
  have h := existsUnique_isMinOn_of_midpoint (f := fun z => ∑ i ∈ s, w i * dist z (p i) ^ 2)
    (c := (∑ i ∈ s, w i) / 4) (by positivity) isComplete_univ ⟨p i₀, mem_univ _⟩
    ((by fun_prop : Continuous fun z => ∑ i ∈ s, w i * dist z (p i) ^ 2).lowerSemicontinuous
      |>.lowerSemicontinuousOn _)
    ⟨0, by rintro _ ⟨z, -, rfl⟩; exact Finset.sum_nonneg fun i hi =>
    mul_nonneg (hw i hi) (sq_nonneg _)⟩
    fun x _ y _ => by
      obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment x y
      refine ⟨γ 2⁻¹, mem_univ _, ?_⟩
      have := sum_dist_sq_apply_le (p := p) hw hγ (t := 2⁻¹) (by constructor <;> norm_num)
      linarith
  simpa only [mem_univ, true_and, isMinOn_univ_iff] using h

end Finite

/-! ### Barycenters of probability measures -/

variable [MeasurableSpace X] [OpensMeasurableSpace X] {μ ν : Measure X}

omit [IsCATZeroSpace X] in
private theorem measurable_edist_sq (z : X) : Measurable fun w => edist z w ^ 2 :=
  (continuous_const.edist continuous_id).measurable.pow_const 2

omit [IsCATZeroSpace X] [OpensMeasurableSpace X] in
private theorem frechetPower_two (μ : Measure X) (z : X) :
    frechetPower 2 μ z = ∫⁻ w, edist z w ^ 2 ∂μ := by
  simp only [frechetPower_def, ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]

omit [IsCATZeroSpace X] in
private theorem frechetRadius_sq (μ : Measure X) (z : X) :
    frechetRadius 2 μ z ^ 2 = frechetPower 2 μ z := by
  have h := frechetRadius_rpow_eq_frechetPower (p := 2) (x := z) (μ := μ) two_ne_zero
    ENNReal.ofNat_ne_top
    (continuous_const.edist continuous_id).measurable.aemeasurable
  simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] using h

omit [IsCATZeroSpace X] in
private theorem isFrechetBarycenter_two (b : X) : IsFrechetBarycenter 2 μ b ↔
    frechetPower 2 μ b ≠ ⊤ ∧ ∀ z, frechetPower 2 μ b ≤ frechetPower 2 μ z := by
  rw [isFrechetBarycenter_iff_forall_frechetPower_le two_ne_zero ENNReal.ofNat_ne_top fun z =>
    (continuous_const.edist continuous_id).measurable.aemeasurable, ← frechetRadius_sq]
  simp

/-- **Existence and uniqueness of barycenters** in a complete CAT(0) space: a probability measure
with finite second moment has exactly one quadratic barycenter. The second moment is finite at one
point if and only if it is finite at every point. -/
theorem existsUnique_isFrechetBarycenter_two [CompleteSpace X] [IsProbabilityMeasure μ] {x₀ : X}
    (h₀ : frechetRadius 2 μ x₀ ≠ ⊤) : ∃! b, IsFrechetBarycenter 2 μ b := by
  have hfin := frechetRadius_ne_top_of_ne_top one_le_two μ h₀
  have hfin' (z : X) : frechetPower 2 μ z ≠ ⊤ := by
    rw [← frechetRadius_sq]; exact ENNReal.pow_ne_top (hfin z)
  have hcont : Continuous fun z => (frechetPower 2 μ z).toReal := by
    simp only [← frechetRadius_sq, ENNReal.toReal_pow]
    exact (lipschitzWith_one_toReal_frechetRadius one_le_two μ h₀).continuous.pow 2
  obtain ⟨b, ⟨-, hb⟩, -⟩ := existsUnique_isMinOn_of_midpoint
    (f := fun z => (frechetPower 2 μ z).toReal)
    (c := 1 / 4) (by norm_num) isComplete_univ ⟨x₀, mem_univ _⟩
    (hcont.lowerSemicontinuous.lowerSemicontinuousOn _)
    ⟨0, by rintro _ ⟨z, -, rfl⟩; exact ENNReal.toReal_nonneg⟩ fun x _ y _ => by
      obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment x y
      refine ⟨γ 2⁻¹, mem_univ _, ?_⟩
      have h := hγ.frechetPower_two_add_le μ (t := 2⁻¹) (by constructor <;> norm_num)
      have h' := ENNReal.toReal_mono (by finiteness [hfin' x, hfin' y]) h
      rw [ENNReal.toReal_add (hfin' _) (by finiteness), ENNReal.toReal_add (by finiteness [hfin' x])
        (by finiteness [hfin' y])] at h'
      simp only [ENNReal.toReal_mul, measure_univ, ENNReal.toReal_pow, ← dist_edist,
        mul_one] at h'
      rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
        ENNReal.toReal_ofReal (by norm_num)] at h'
      linarith
  have hb' : IsFrechetBarycenter 2 μ b := (isFrechetBarycenter_two b).2
    ⟨hfin' b, fun z => (ENNReal.toReal_le_toReal (hfin' b) (hfin' z)).1 (hb (mem_univ z))⟩
  exact ⟨b, hb', fun c hc => subsingleton_frechetBarycenters_two μ
    (mem_frechetBarycenters.2 hc) (mem_frechetBarycenters.2 hb')⟩

/-- **The variance inequality** (K.-T. Sturm, *Probability measures on metric spaces of nonpositive
curvature*, 2003): if `b` is the barycenter of the probability measure `μ`, then
`∫ d(b, w)² dμ(w) + d(b, z)² ≤ ∫ d(z, w)² dμ(w)`. -/
theorem _root_.TauCeti.IsFrechetBarycenter.frechetPower_add_edist_sq_le [IsProbabilityMeasure μ]
    {b : X}
    (hb : IsFrechetBarycenter 2 μ b) (z : X) :
    frechetPower 2 μ b + edist b z ^ 2 ≤ frechetPower 2 μ z := by
  obtain ⟨hbtop, hmin⟩ := (isFrechetBarycenter_two b).1 hb
  rcases eq_or_ne (frechetPower 2 μ z) ⊤ with hz | hz
  · rw [hz]; exact le_top
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment b z
  have key : (frechetPower 2 μ b).toReal + dist b z ^ 2 ≤ (frechetPower 2 μ z).toReal := by
    refine add_le_of_forall_convex fun t ht => ?_
    have h := hγ.frechetPower_two_add_le μ (Ioo_subset_Icc_self ht)
    have h1 := (add_le_add_left (hmin (γ t)) _).trans h
    have h' := ENNReal.toReal_mono (by finiteness) h1
    rw [ENNReal.toReal_add hbtop (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)] at h'
    simp only [ENNReal.toReal_mul, measure_univ, ENNReal.toReal_pow, ← dist_edist,
      mul_one] at h'
    rw [ENNReal.toReal_ofReal ht.1.le, ENNReal.toReal_ofReal (sub_nonneg.2 ht.2.le),
      ENNReal.toReal_ofReal (mul_nonneg ht.1.le (sub_nonneg.2 ht.2.le))] at h'
    linarith
  rw [← ENNReal.toReal_le_toReal (by finiteness) hz, ENNReal.toReal_add hbtop (by finiteness),
    ENNReal.toReal_pow, ← dist_edist]
  exact key

/-- **The barycenter lies in the closed convex hull**: it belongs to every complete geodesically
convex set of full measure. -/
theorem _root_.TauCeti.IsFrechetBarycenter.mem_of_isGeodConvex [IsProbabilityMeasure μ] {b : X}
    (hb : IsFrechetBarycenter 2 μ b) {C : Set X} (hC : IsGeodConvex C) (hcomp : IsComplete C)
    (hμ : ∀ᵐ w ∂μ, w ∈ C) : b ∈ C := by
  obtain ⟨w, hw⟩ := hμ.exists
  obtain ⟨P, hP, hPid, -, -, hlip⟩ := exists_projection hC hcomp ⟨w, hw⟩
  have h1 : frechetPower 2 μ (P b) ≤ frechetPower 2 μ b := by
    rw [frechetPower_two, frechetPower_two]
    refine lintegral_mono_ae (hμ.mono fun w hw => ?_)
    have := hlip b w
    rw [hPid w hw, ENNReal.coe_one, one_mul] at this
    gcongr
  have h2 := (hb.frechetPower_add_edist_sq_le (P b)).trans h1
  have h3 : edist b (P b) ^ 2 ≤ 0 := by
    refine (ENNReal.add_le_add_iff_left ((isFrechetBarycenter_two b).1 hb).1).1 ?_
    rwa [add_zero]
  have h4 : b = P b := by simpa using h3
  rw [h4]; exact hP b

/-- **The barycenter map does not increase distances**, in the form for a coupling `π` of `μ` and
`ν`. -/
theorem edist_barycenters_le_lintegral [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {b c : X}
    (hb : IsFrechetBarycenter 2 μ b) (hc : IsFrechetBarycenter 2 ν c) {π : Measure (X × X)}
    (hπ : IsCoupling π μ ν) : edist b c ≤ ∫⁻ z, edist z.1 z.2 ∂π := by
  have hbtop := ((isFrechetBarycenter_two b).1 hb).1
  have hctop := ((isFrechetBarycenter_two c).1 hc).1
  have e1 (a : X) : frechetPower 2 μ a = ∫⁻ z, edist a z.1 ^ 2 ∂π := by
    rw [frechetPower_two, ← hπ.fst_eq, Measure.fst,
      lintegral_map (measurable_edist_sq a) measurable_fst]
  have e2 (a : X) : frechetPower 2 ν a = ∫⁻ z, edist a z.2 ^ 2 ∂π := by
    rw [frechetPower_two, ← hπ.snd_eq, Measure.snd,
      lintegral_map (measurable_edist_sq a) measurable_snd]
  have hpt (z : X × X) : edist b z.2 ^ 2 + edist c z.1 ^ 2 ≤
      edist b z.1 ^ 2 + edist c z.2 ^ 2 + 2 * edist b c * edist z.1 z.2 := by
    have h := catZero_quadrilateral_inequality b c z.1 z.2
    simp only [edist_dist]
    rw [← ENNReal.ofReal_pow dist_nonneg, ← ENNReal.ofReal_pow dist_nonneg,
      ← ENNReal.ofReal_pow dist_nonneg, ← ENNReal.ofReal_pow dist_nonneg,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal h
  have hm1 (a : X) : Measurable fun z : X × X => edist a z.1 ^ 2 :=
    (measurable_edist_sq a).comp measurable_fst
  have hm2 (a : X) : Measurable fun z : X × X => edist a z.2 ^ 2 :=
    (measurable_edist_sq a).comp measurable_snd
  have hint := lintegral_mono (μ := π) hpt
  have hm3 : Measurable fun z : X × X => edist b z.1 ^ 2 + edist c z.2 ^ 2 := (hm1 b).add (hm2 c)
  rw [lintegral_add_left (hm2 b), lintegral_add_left hm3, lintegral_add_left (hm1 b),
    lintegral_const_mul' _ _ (by finiteness), ← e1, ← e1, ← e2, ← e2] at hint
  have h1 := hb.frechetPower_add_edist_sq_le c
  have h2 := hc.frechetPower_add_edist_sq_le b
  rw [edist_comm c b] at h2
  set I := ∫⁻ z, edist z.1 z.2 ∂π
  have h3 : frechetPower 2 μ b + frechetPower 2 ν c + 2 * edist b c * edist b c ≤
      frechetPower 2 μ b + frechetPower 2 ν c + 2 * edist b c * I := by
    refine le_trans ?_ ((add_le_add h2 h1).trans hint)
    exact le_of_eq (by ring)
  have h4 := (ENNReal.add_le_add_iff_left (by finiteness)).1 h3
  rcases eq_or_ne (edist b c) 0 with h0 | h0
  · rw [h0]; exact zero_le
  · exact (ENNReal.mul_le_mul_iff_right (by simp [h0]) (by finiteness)).1 h4

/-- **The barycenter map is a contraction for the Wasserstein distance `W₁`** (K.-T. Sturm,
*Probability measures on metric spaces of nonpositive curvature*, 2003): `d(b(μ), b(ν)) ≤ W₁(μ, ν)`.
-/
theorem edist_barycenters_le_wassersteinEDist [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {b c : X}
    (hb : IsFrechetBarycenter 2 μ b) (hc : IsFrechetBarycenter 2 ν c) :
    edist b c ≤ wassersteinEDist 1 μ ν := by
  refine le_wassersteinEDist fun π hπ => (edist_barycenters_le_lintegral hb hc hπ).trans ?_
  simpa only [eNorm_eq_self] using
    lintegral_eNorm_le_eLpNorm_one (μ := π) (f := fun z : X × X => edist z.1 z.2)

end TopComb.LengthSpaces
