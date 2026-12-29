module

public import TopComb.BorsukUlamForms.WellSeparatedMaps
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-!
# Differences of integrals over opposite hemispheres

Let `V` be a Euclidean vector space and let `ψ₁, …, ψ_m` be continuous functions on its unit
sphere with integral `1` with respect to the surface measure, where `dim V = m + 1`. The functions
may take negative values. For a unit vector `v` let `fᵢ(v)` be the integral of `ψᵢ` over the closed
hemisphere `⟨x, v⟩ ≥ 0` minus the integral over the closed hemisphere `⟨x, v⟩ ≤ 0`. M. C. Crabb
proved that for all numbers `tᵢ` in `[-1, 1]` there is a `v` with `fᵢ(v) = tᵢ` for all `i`, if one
of two conditions holds:

* (a) there is a hyperplane `U` such that every line in `U` contains a unit vector `u` with
  `⟨x, u⟩ > 0` at all points `x` with `ψᵢ x ≠ 0`, for some `i`;
* (b) there are unit vectors `v_I` for the sets `I ⊆ {1, …, m}` with `v_{Iᶜ} = - v_I` and
  `⟨x, v_I⟩ > 0` at all points `x` with `ψᵢ x ≠ 0` for some `i ∈ I`.

These are spherical versions of a result of F. Frick and Z. Wellner and of a result of I. Bárány,
A. Hubard and J. Jerónimo on hyperplanes that divide measures in given ratios. The functions `fᵢ`
are continuous, because great spheres have measure zero, and odd, and they are well separated, so
that the theorem on the cube (`BorsukUlam.Icc_subset_range_of_wellSeparated`) applies. For (b) let
`Kᵢ` be the open convex cone of all `x` with `⟨x, v_I⟩ > 0` for all `I` that contain `i`. Points
`xᵢ ∈ Kᵢ` are linearly independent, and if `|fᵢ(v)| < 1`, then the open hemispheres `⟨x, v⟩ > 0`
and `⟨x, v⟩ < 0` both contain points of `Kᵢ`, so that the hyperplane orthogonal to `v` meets `Kᵢ`.

* `HemisphereIntegrals.toSphere_greatSphere`: great spheres are null sets.
* `HemisphereIntegrals.hemisphereDiff`: the difference of the integrals over the closed
  hemispheres, with `continuous_hemisphereDiff` and `hemisphereDiff_neg`.
* `HemisphereIntegrals.exists_hemisphereDiff_eq_of_hyperplane`: **condition (a)**.
* `HemisphereIntegrals.exists_hemisphereDiff_eq_of_signVectors`: **condition (b)**.

The source is M. C. Crabb, *A Borsuk–Ulam theorem for well separated maps*, arXiv:2401.02209.
-/

noncomputable section

open Metric Module Set MeasureTheory Filter
open scoped Pointwise RealInnerProductSpace

namespace TopComb.HemisphereIntegrals

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The great sphere orthogonal to a nonzero vector has measure zero. -/
theorem toSphere_greatSphere {v : V} (hv : v ≠ 0) :
    (volume : Measure V).toSphere {x | ⟪(x : V), v⟫ = 0} = 0 := by
  have hm : MeasurableSet {x : sphere (0 : V) 1 | ⟪(x : V), v⟫ = 0} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  rw [Measure.toSphere_apply' _ hm]
  refine mul_eq_zero_of_right _ (measure_mono_null (t := ((ℝ ∙ v)ᗮ : Submodule ℝ V)) ?_ ?_)
  · rintro _ ⟨r, -, _, ⟨x, hx, rfl⟩, rfl⟩
    refine Submodule.smul_mem _ r (Submodule.mem_orthogonal_singleton_iff_inner_left.2 hx)
  · refine Measure.addHaar_submodule _ _ fun htop => hv ?_
    have h : v ∈ (ℝ ∙ v)ᗮ := htop ▸ Submodule.mem_top
    exact inner_self_eq_zero.1 (Submodule.mem_orthogonal_singleton_iff_inner_left.1 h)

/-- The integral of `ψ` over the closed hemisphere `⟨x, v⟩ ≥ 0` minus the integral over the closed
hemisphere `⟨x, v⟩ ≤ 0`, with respect to the surface measure of the unit sphere. -/
def hemisphereDiff (ψ : sphere (0 : V) 1 → ℝ) (v : sphere (0 : V) 1) : ℝ :=
  ∫ x in {x | 0 ≤ ⟪(x : V), v⟫}, ψ x ∂(volume : Measure V).toSphere -
    ∫ x in {x | ⟪(x : V), v⟫ ≤ 0}, ψ x ∂(volume : Measure V).toSphere

variable {ψ : sphere (0 : V) 1 → ℝ}

/-- A continuous function on the unit sphere is integrable. -/
theorem integrable_toSphere (hψ : Continuous ψ) :
    Integrable ψ (volume : Measure V).toSphere :=
  hψ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace ψ)

/-- The difference as one integral. -/
theorem hemisphereDiff_eq_integral (hψ : Continuous ψ) (v : sphere (0 : V) 1) :
    hemisphereDiff ψ v = ∫ x, SignType.sign ⟪(x : V), v⟫ * ψ x ∂(volume : Measure V).toSphere := by
  have h1 : MeasurableSet {x : sphere (0 : V) 1 | 0 ≤ ⟪(x : V), v⟫} :=
    (isClosed_le continuous_const (by fun_prop)).measurableSet
  have h2 : MeasurableSet {x : sphere (0 : V) 1 | ⟪(x : V), v⟫ ≤ 0} :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  rw [hemisphereDiff, ← integral_indicator h1, ← integral_indicator h2,
    ← integral_sub ((integrable_toSphere hψ).indicator h1) ((integrable_toSphere hψ).indicator h2)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  rcases lt_trichotomy ⟪(x : V), v⟫ 0 with h | h | h
  · simp [indicator, h.le, h.not_ge, sign_neg h]
  · simp [indicator, h]
  · simp [indicator, h.le, h.not_ge, sign_pos h]

/-- The difference is an odd function of `v`. -/
theorem hemisphereDiff_neg (ψ : sphere (0 : V) 1 → ℝ) (v : sphere (0 : V) 1) :
    hemisphereDiff ψ (-v) = -hemisphereDiff ψ v := by
  simp [hemisphereDiff]

/-- The difference is a continuous function of `v`, because great spheres have measure zero. -/
theorem continuous_hemisphereDiff (hψ : Continuous ψ) : Continuous (hemisphereDiff ψ) := by
  rw [funext (hemisphereDiff_eq_integral hψ), continuous_iff_continuousAt]
  intro v
  have hm (w : sphere (0 : V) 1) : Measurable fun x : sphere (0 : V) 1 =>
      ((SignType.sign ⟪(x : V), w⟫ : SignType) : ℝ) := by
    have : (fun x : sphere (0 : V) 1 => ((SignType.sign ⟪(x : V), w⟫ : SignType) : ℝ)) =
        fun x : sphere (0 : V) 1 =>
          if 0 < ⟪(x : V), w⟫ then (1 : ℝ) else if ⟪(x : V), w⟫ < 0 then -1 else 0 := by
      ext x
      rcases lt_trichotomy ⟪(x : V), w⟫ 0 with h | h | h
      · simp [h, h.not_gt]
      · simp [h]
      · simp [h]
    rw [this]
    refine Measurable.ite (isOpen_lt continuous_const (by fun_prop)).measurableSet
      measurable_const (Measurable.ite (isOpen_lt (by fun_prop) continuous_const).measurableSet
        measurable_const measurable_const)
  refine tendsto_integral_filter_of_dominated_convergence (fun x => |ψ x|)
    (Eventually.of_forall fun w => ((hm w).mul hψ.measurable).aestronglyMeasurable)
    (Eventually.of_forall fun w => Eventually.of_forall fun x => ?_)
    (integrable_toSphere hψ).abs ?_
  · rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    cases SignType.sign ⟪(x : V), w⟫ <;> simp
  · have h0 : ∀ᵐ x : sphere (0 : V) 1 ∂(volume : Measure V).toSphere, ⟪(x : V), v⟫ ≠ 0 :=
      measure_eq_zero_iff_ae_notMem.1 (toSphere_greatSphere (ne_zero_of_mem_unit_sphere v))
    filter_upwards [h0] with x hx
    have hc : ContinuousAt (fun w : sphere (0 : V) 1 => ⟪(x : V), w⟫) v := by fun_prop
    rcases lt_or_gt_of_ne hx with h | h
    · refine (tendsto_const_nhds (x := -ψ x)).congr' ?_ |>.trans_eq ?_
      · filter_upwards [hc.eventually_lt_const h] with w hw
        simp [sign_neg hw]
      · simp [sign_neg h]
    · refine (tendsto_const_nhds (x := ψ x)).congr' ?_ |>.trans_eq ?_
      · filter_upwards [hc.eventually_const_lt h] with w hw
        simp [sign_pos hw]
      · simp [sign_pos h]

/-- If `ψ` has integral `1` and vanishes on the open hemisphere `⟨x, v⟩ < 0`, then the difference
of the integrals is `1`. -/
theorem hemisphereDiff_eq_one (hψ : Continuous ψ)
    (h1 : ∫ x, ψ x ∂(volume : Measure V).toSphere = 1) {v : sphere (0 : V) 1}
    (hv : ∀ x, ψ x ≠ 0 → 0 ≤ ⟪(x : V), v⟫) : hemisphereDiff ψ v = 1 := by
  refine (hemisphereDiff_eq_integral hψ v).trans (Eq.trans ?_ h1)
  have h0 : ∀ᵐ x : sphere (0 : V) 1 ∂(volume : Measure V).toSphere, ⟪(x : V), v⟫ ≠ 0 :=
    measure_eq_zero_iff_ae_notMem.1 (toSphere_greatSphere (ne_zero_of_mem_unit_sphere v))
  refine integral_congr_ae ?_
  filter_upwards [h0] with x hx0
  by_cases hx : ψ x = 0
  · simp [hx]
  · simp [sign_pos ((hv x hx).lt_of_ne' hx0)]

/-- **Condition (a)** of Corollary 4 of arXiv:2401.02209. Let `V` be a Euclidean vector space of
dimension greater than `m`, let `ψ₁, …, ψ_m` be continuous functions on its unit sphere with
integral `1`, and let `U` be a hyperplane such that every line `L` in `U` contains a unit vector
`u` such that `ψᵢ x ≠ 0` implies `⟨x, u⟩ > 0`, for some `i`. Then for all numbers `tᵢ` in
`[-1, 1]` there is a unit vector `v` such that the integral of `ψᵢ` over the closed hemisphere
`⟨x, v⟩ ≥ 0` minus the integral over the closed hemisphere `⟨x, v⟩ ≤ 0` is `tᵢ` for all `i`. -/
theorem exists_hemisphereDiff_eq_of_hyperplane {ι : Type*} [Fintype ι]
    (hdim : Fintype.card ι < finrank ℝ V) {ψ : ι → sphere (0 : V) 1 → ℝ}
    (hψ : ∀ i, Continuous (ψ i)) (h1 : ∀ i, ∫ x, ψ i x ∂(volume : Measure V).toSphere = 1)
    {U : Submodule ℝ V} (hU : finrank ℝ U + 1 = finrank ℝ V)
    (h : ∀ L : Submodule ℝ V, L ≤ U → finrank ℝ L = 1 →
      ∃ i, ∃ u ∈ L, ‖u‖ = 1 ∧ ∀ x, ψ i x ≠ 0 → 0 < ⟪(x : V), u⟫)
    {t : ι → ℝ} (ht : ∀ i, t i ∈ Icc (-1) 1) :
    ∃ v : sphere (0 : V) 1, ∀ i, hemisphereDiff (ψ i) v = t i := by
  have hf (i) := continuous_hemisphereDiff (hψ i)
  have hodd (i) := hemisphereDiff_neg (ψ i)
  have hsep : BorsukUlam.WellSeparated fun i => hemisphereDiff (ψ i) := by
    refine BorsukUlam.wellSeparated_of_hyperplane hf hodd hU fun u hu => ?_
    obtain ⟨i, w, hw, hw1, hi⟩ := h (ℝ ∙ (u : V)) (by simpa using hu)
      (finrank_span_singleton (ne_zero_of_mem_unit_sphere u))
    refine ⟨i, ?_⟩
    have hd : hemisphereDiff (ψ i) ⟨w, by simpa using hw1⟩ = 1 :=
      hemisphereDiff_eq_one (hψ i) (h1 i) fun x hx => (hi x hx).le
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    have hc : |c| = 1 := by simpa [norm_smul] using hw1
    rcases (abs_eq zero_le_one).1 hc with rfl | rfl
    · rw [show u = ⟨(1 : ℝ) • (u : V), by simp⟩ from Subtype.ext (by simp), hd, abs_one]
    · rw [show u = -⟨(-1 : ℝ) • (u : V), by simp⟩ from Subtype.ext (by simp), hodd, hd,
        abs_neg, abs_one]
  obtain ⟨v, hv⟩ := BorsukUlam.Icc_subset_range_of_wellSeparated hdim hf hodd hsep
    (show t ∈ Icc (-1) 1 from ⟨fun i => (ht i).1, fun i => (ht i).2⟩)
  exact ⟨v, congrFun hv⟩

/-- **Condition (b)** of Corollary 4 of arXiv:2401.02209. Let `V` be a Euclidean vector space of
dimension `m + 1`, let `ψ₁, …, ψ_m` be continuous functions on its unit sphere with integral `1`,
and let `v_I` be unit vectors for the subsets `I` of `{1, …, m}` with `v_{Iᶜ} = - v_I`, such that
`ψᵢ x ≠ 0` with `i ∈ I` implies `⟨x, v_I⟩ > 0`. Then for all numbers `tᵢ` in `[-1, 1]` there is a
unit vector `v` such that the integral of `ψᵢ` over the closed hemisphere `⟨x, v⟩ ≥ 0` minus the
integral over the closed hemisphere `⟨x, v⟩ ≤ 0` is `tᵢ` for all `i`. -/
theorem exists_hemisphereDiff_eq_of_signVectors {m : ℕ} (hdim : finrank ℝ V = m + 1)
    {ψ : Fin m → sphere (0 : V) 1 → ℝ} (hψ : ∀ i, Continuous (ψ i))
    (h1 : ∀ i, ∫ x, ψ i x ∂(volume : Measure V).toSphere = 1)
    {w : Finset (Fin m) → sphere (0 : V) 1} (hw : ∀ I, w Iᶜ = -w I)
    (h : ∀ I, ∀ i ∈ I, ∀ x, ψ i x ≠ 0 → 0 < ⟪(x : V), w I⟫)
    {t : Fin m → ℝ} (ht : ∀ i, t i ∈ Icc (-1) 1) :
    ∃ v : sphere (0 : V) 1, ∀ i, hemisphereDiff (ψ i) v = t i := by
  have hf (i) := continuous_hemisphereDiff (hψ i)
  have hodd (i) := hemisphereDiff_neg (ψ i)
  -- the open convex cones `Kᵢ`
  let K : Fin m → Set V := fun i => ⋂ I : Finset (Fin m), ⋂ _ : i ∈ I, {x | 0 < ⟪x, w I⟫}
  have hKmem {i x} : x ∈ K i ↔ ∀ I : Finset (Fin m), i ∈ I → 0 < ⟪x, (w I : V)⟫ := by simp [K]
  have hKo (i) : IsOpen (K i) := isOpen_iInter_of_finite fun I => isOpen_iInter_of_finite fun _ =>
    isOpen_lt continuous_const (by fun_prop)
  have hKc (i) : Convex ℝ (K i) := by
    refine convex_iInter fun I => convex_iInter fun _ => ?_
    intro x hx y hy a b ha hb hab
    change 0 < ⟪a • x + b • y, (w I : V)⟫
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hx' : 0 < ⟪x, (w I : V)⟫ := hx
    have hy' : 0 < ⟪y, (w I : V)⟫ := hy
    rcases ha.eq_or_lt with rfl | ha'
    · obtain rfl : b = 1 := by linarith
      simpa using hy'
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx') (mul_nonneg hb hy'.le)
  have hli (x : Fin m → V) (hx : ∀ i, x i ∈ K i) : LinearIndependent ℝ x := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let I : Finset (Fin m) := {i | 0 < c i}
    have hpos {i} (hi : 0 < c i) : 0 < c i * ⟪x i, (w I : V)⟫ :=
      mul_pos hi (hKmem.1 (hx i) I (by simpa [I] using hi))
    have hneg {i} (hi : c i < 0) : 0 < c i * ⟪x i, (w I : V)⟫ := by
      have hiI := hKmem.1 (hx i) Iᶜ (by simpa [I] using hi.le)
      rw [hw, coe_neg_sphere, inner_neg_right] at hiI
      exact mul_pos_of_neg_of_neg hi (by linarith)
    have hnn (i) : 0 ≤ c i * ⟪x i, (w I : V)⟫ := by
      rcases lt_trichotomy (c i) 0 with hi | hi | hi
      · exact (hneg hi).le
      · simp [hi]
      · exact (hpos hi).le
    have hsum : ∑ i, c i * ⟪x i, (w I : V)⟫ = 0 := by
      simpa [sum_inner, real_inner_smul_left] using congrArg (fun y => ⟪y, (w I : V)⟫) hc
    intro i
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnn i).1 hsum i (Finset.mem_univ i)
    rcases lt_trichotomy (c i) 0 with hi | hi | hi
    · exact absurd h0 (hneg hi).ne'
    · exact hi
    · exact absurd h0 (hpos hi).ne'
  have hK (v : sphere (0 : V) 1) (hv : ∀ i, |hemisphereDiff (ψ i) v| < 1) (i : Fin m) :
      ∃ x ∈ K i, ⟪x, (v : V)⟫ = 0 := by
    obtain ⟨x, hx, hxv⟩ : ∃ x, ψ i x ≠ 0 ∧ ⟪(x : V), v⟫ < 0 := by
      by_contra! hcon
      have hd := hemisphereDiff_eq_one (hψ i) (h1 i) hcon
      simpa [hd] using hv i
    obtain ⟨y, hy, hyv⟩ : ∃ y, ψ i y ≠ 0 ∧ 0 < ⟪(y : V), v⟫ := by
      by_contra! hcon
      have hd := hemisphereDiff_eq_one (hψ i) (h1 i) (v := -v) fun x hx => by
        simpa using hcon x hx
      rw [hodd] at hd
      have h2 := hv i
      rw [← abs_neg, hd] at h2
      simp at h2
    have hpc := (hKc i).isPreconnected.image (fun z => ⟪z, (v : V)⟫) (by fun_prop)
    obtain ⟨z, hz, hz0⟩ := hpc.ordConnected.out
      (mem_image_of_mem _ (hKmem.2 fun I hI => h I i hI x hx))
      (mem_image_of_mem _ (hKmem.2 fun I hI => h I i hI y hy)) ⟨hxv.le, hyv.le⟩
    exact ⟨z, hz, hz0⟩
  obtain ⟨v, hv⟩ := BorsukUlam.Icc_subset_range_of_wellSeparated (by simp [hdim]) hf hodd
    (BorsukUlam.wellSeparated_of_linearIndependent hdim hf hodd hKo hKc hli hK)
    (show t ∈ Icc (-1) 1 from ⟨fun i => (ht i).1, fun i => (ht i).2⟩)
  exact ⟨v, congrFun hv⟩

end TopComb.HemisphereIntegrals
