module

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Volume.Measure
import TopComb.PolytopeSections.HyperplaneSimplexIntegrals
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Join
import TauCeti.Analysis.Convex.Caratheodory
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# A pyramid whose largest hyperplane section is its base

Let `K` be a convex body of dimension `d - 1` in a hyperplane of a Euclidean space of dimension
`d ≥ 2`. There is a pyramid `C` over `K` such that the volume of `C ∩ H` is less than the volume of
`K` for each hyperplane `H` except the hyperplane of `K`.

Let `p` be a point of `K` such that `K` contains the ball of radius `2h` with center `p` in the
hyperplane, and let the apex of `C` be the point at height `h` over `p`. Then `C` has the volume
`h vol(K) / d`, and its width in each direction that is not orthogonal to the base is larger than
`h`. If `H` is orthogonal to the unit vector `u` and `w` is the width of `C` in the direction `u`,
then `C` contains the cones over `H ∩ C` with apices at the ends of `C` in the direction `u`. So
`w vol(H ∩ C) / d ≤ vol(C)`, which gives `vol(H ∩ C) < vol(K)` if `w > h`.

* `TopComb.PolytopeSections.volume_eq_lintegral_section`: the volume as an integral over parallel
  sections.
* `TopComb.PolytopeSections.section_mul_width_le_volume`: **the volume of a section times the width
  in the orthogonal direction is at most `d` times the volume of the convex set**.
* `TopComb.PolytopeSections.volume_pyramid_le`: the volume of a pyramid.
* `TopComb.PolytopeSections.pyramid_section_lt`: the bound for a pyramid of small height.
* `TopComb.PolytopeSections.exists_pyramid_section_lt`: **the pyramid whose largest section is its
  base**.

For `d = 1` all nonempty sections are points, and the largest section is not unique.

## References

* M.-C. Brandenburg, J. A. De Loera, C. Meroni, *The Best Ways to Slice a Polytope*,
  arXiv:2304.14239, Lemma 4.7.
-/

@[expose] public section

open Set MeasureTheory Measure Module Convex
open scoped RealInnerProductSpace ENNReal NNReal

namespace TopComb.PolytopeSections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {C K : Set E} {e p q u : E}
  {a b c h t : ℝ}

/-! ### Integrals of powers -/

private theorem integral_div_pow (m : ℕ) {L : ℝ} (hL : 0 < L) :
    ∫ x in (0 : ℝ)..L, (x / L) ^ m = L / (m + 1) := by
  simp only [div_pow, intervalIntegral.integral_div, integral_pow]
  have h1 : L ^ m ≠ 0 := by positivity
  have h2 : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  simp [pow_succ]

private theorem lintegral_Ioo_ofReal_eq (m : ℕ) {f : ℝ → ℝ} (hab : a ≤ b) (hf : Continuous f)
    (h0 : ∀ t ∈ Ioo a b, 0 ≤ f t) :
    ∫⁻ t in Ioo a b, ENNReal.ofReal (f t) ^ m = ENNReal.ofReal (∫ t in a..b, f t ^ m) := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal (f := fun t => f t ^ m)
      ((hf.pow m).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => pow_nonneg (h0 t ht) m)]
  exact setLIntegral_congr_fun measurableSet_Ioo fun t ht => (ENNReal.ofReal_pow (h0 t ht) m).symm

private theorem lintegral_cone_left (m : ℕ) (hac : a < c) :
    ∫⁻ t in Ioo a c, ENNReal.ofReal ((t - a) / (c - a)) ^ m =
      ENNReal.ofReal ((c - a) / (m + 1)) := by
  have h1 : 0 < c - a := sub_pos.2 hac
  rw [lintegral_Ioo_ofReal_eq m hac.le (by fun_prop) fun t ht =>
    div_nonneg (sub_nonneg.2 ht.1.le) h1.le,
    intervalIntegral.integral_comp_sub_right (fun x => (x / (c - a)) ^ m), sub_self,
    integral_div_pow m h1]

private theorem lintegral_cone_right (m : ℕ) (hh : 0 < h) :
    ∫⁻ t in Ioo 0 h, ENNReal.ofReal ((h - t) / h) ^ m = ENNReal.ofReal (h / (m + 1)) := by
  rw [lintegral_Ioo_ofReal_eq m hh.le (by fun_prop) fun t ht =>
    div_nonneg (sub_nonneg.2 ht.2.le) hh.le,
    intervalIntegral.integral_comp_sub_left (fun x => (x / h) ^ m), sub_self, sub_zero,
    integral_div_pow m hh]

/-! ### Sections and volume -/

section Volume

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The volume as an integral over parallel sections.** -/
theorem volume_eq_lintegral_section (hu : ‖u‖ = 1) (hC : MeasurableSet C) :
    volume C = ∫⁻ t, μHE[finrank ℝ E - 1] (C ∩ {x | ⟪u, x⟫ = t}) := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (hu ▸ one_ne_zero)
  rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume,
    EuclideanGeometry.euclideanHausdorffMeasure_eq_lintegral 0 hu0 hC, ← ofReal_norm, hu,
    ENNReal.ofReal_one, one_mul]
  refine lintegral_congr fun t => ?_
  congr 2
  ext x
  rw [SetLike.mem_coe, AffineSubspace.mem_mk', Submodule.mem_orthogonal_singleton_iff_inner_right]
  simp only [vsub_eq_sub, vadd_eq_add, add_zero, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hu, one_pow, mul_one, sub_eq_zero, mem_ofPred_eq]

omit [FiniteDimensional ℝ E] in
/-- The sections between a point of a convex set and a given section contain the images of this
section under homotheties. -/
private theorem section_mul_le_lintegral (hC : Convex ℝ C) (hq : q ∈ C) (hqa : ⟪u, q⟫ = a)
    (hac : a ≤ c) : μHE[finrank ℝ E - 1] (C ∩ {x | ⟪u, x⟫ = c}) *
      ENNReal.ofReal ((c - a) / ((finrank ℝ E - 1 : ℕ) + 1)) ≤
        ∫⁻ t in Ioo a c, μHE[finrank ℝ E - 1] (C ∩ {x | ⟪u, x⟫ = t}) := by
  rcases hac.eq_or_lt with rfl | hac
  · simp
  have h1 : 0 < c - a := sub_pos.2 hac
  rw [← lintegral_cone_left _ hac, ← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
  set s := (t - a) / (c - a) with hs
  have hs0 : 0 < s := div_pos (sub_pos.2 ht.1) h1
  have hs1 : s ≤ 1 := (div_le_one h1).2 (by linarith [ht.2])
  have h2 := euclideanHausdorffMeasure_homothety_image (finrank ℝ E - 1) q hs0.ne'
    (C ∩ {x | ⟪u, x⟫ = c})
  have h3 : ((‖s‖₊ ^ (finrank ℝ E - 1) : ℝ≥0) : ℝ≥0∞) =
      ENNReal.ofReal s ^ (finrank ℝ E - 1) := by
    rw [ENNReal.coe_pow, ← eNorm_eq_nnNorm, Real.eNorm_of_nonneg hs0.le]
  rw [ENNReal.smul_def, smul_eq_mul, h3] at h2
  rw [mul_comm, ← h2]
  refine measure_mono ?_
  rintro _ ⟨x, ⟨hxC, hxc⟩, rfl⟩
  have hxc : ⟪u, x⟫ = c := hxc
  refine ⟨?_, ?_⟩
  · rw [AffineMap.homothety_eq_lineMap, AffineMap.lineMap_apply_module]
    exact hC hq hxC (sub_nonneg.2 hs1) hs0.le (by ring)
  · rw [mem_ofPred_eq, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, inner_add_right,
      real_inner_smul_right, inner_sub_right, hxc, hqa, hs, div_mul_cancel₀ _ h1.ne']
    ring

/-- **The volume of a section and the width of a convex set**: let `C` be a compact convex set in
dimension `d`, `u` a unit vector, and let `q₁`, `q₂` be points of `C` on the two sides of the
hyperplane `H = {x | ⟪u, x⟫ = c}`. The volume of `C ∩ H` times `(⟪u, q₂⟫ - ⟪u, q₁⟫) / d` is the
volume of the bipyramid over `C ∩ H` with the apices `q₁` and `q₂`; it is at most the volume of
`C`. -/
theorem section_mul_width_le_volume {q₁ q₂ : E} (hC : Convex ℝ C) (hCc : IsCompact C)
    (hu : ‖u‖ = 1) (h₁ : q₁ ∈ C) (h₂ : q₂ ∈ C) (hc₁ : ⟪u, q₁⟫ ≤ c) (hc₂ : c ≤ ⟪u, q₂⟫) :
    μHE[finrank ℝ E - 1] (C ∩ {x | ⟪u, x⟫ = c}) *
      ENNReal.ofReal ((⟪u, q₂⟫ - ⟪u, q₁⟫) / finrank ℝ E) ≤ volume C := by
  have : Nontrivial E := ⟨u, 0, norm_ne_zero_iff.1 (hu ▸ one_ne_zero)⟩
  have hd : ((finrank ℝ E - 1 : ℕ) : ℝ) + 1 = finrank ℝ E := by
    have : 0 < finrank ℝ E := finrank_pos
    norm_cast
    omega
  have h3 := section_mul_le_lintegral hC h₁ rfl hc₁
  have h4 := section_mul_le_lintegral (u := -u) (c := -c) hC h₂ rfl (by
    rw [inner_neg_left]
    exact neg_le_neg hc₂)
  -- the second integral in terms of `u`
  have hneg (t : ℝ) : {x : E | ⟪-u, x⟫ = t} = {x | ⟪u, x⟫ = -t} := by
    ext x
    simp [neg_eq_iff_eq_neg]
  simp only [hneg, neg_neg] at h4
  rw [inner_neg_left] at h4
  have h5 : ∫⁻ t in Ioo (-⟪u, q₂⟫) (-c), μHE[finrank ℝ E - 1] (C ∩ {x | ⟪u, x⟫ = -t}) =
      ∫⁻ t in Ioo c ⟪u, q₂⟫, μHE[finrank ℝ E - 1] (C ∩ {x | ⟪u, x⟫ = t}) := by
    have h6 := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun t => μHE[finrank ℝ E - 1] (C ∩ {x | ⟪u, x⟫ = t})) (Ioo c ⟪u, q₂⟫)
    rw [← h6]
    congr 2
    ext t
    simp only [Set.mem_Ioo, mem_preimage]
    constructor <;> rintro ⟨h7, h8⟩ <;> constructor <;> linarith
  rw [h5] at h4
  rw [volume_eq_lintegral_section hu hCc.isClosed.measurableSet]
  have h6 : (⟪u, q₂⟫ - ⟪u, q₁⟫) / finrank ℝ E =
      (c - ⟪u, q₁⟫) / ((finrank ℝ E - 1 : ℕ) + 1) +
        (-c - -⟪u, q₂⟫) / ((finrank ℝ E - 1 : ℕ) + 1) := by
    rw [hd]
    ring
  rw [h6, ENNReal.ofReal_add (div_nonneg (sub_nonneg.2 hc₁) (by positivity))
    (div_nonneg (by linarith) (by positivity)), mul_add]
  refine (add_le_add h3 h4).trans ?_
  have h7 : Disjoint (Ioo ⟪u, q₁⟫ c) (Ioo c ⟪u, q₂⟫) :=
    disjoint_left.2 fun t ht ht' => ht.2.not_gt ht'.1
  rw [← lintegral_union measurableSet_Ioo h7]
  exact setLIntegral_le_lintegral _ _

end Volume

/-! ### The sections of a pyramid parallel to its base -/

/-- The points of the pyramid with base `K` and apex `q`. -/
theorem mem_pyramid_iff (hK : Convex ℝ K) (hne : K.Nonempty) {x : E} :
    x ∈ convexHull ℝ (insert q K) ↔ ∃ k ∈ K, ∃ s ∈ Icc (0 : ℝ) 1, x = q + s • (k - q) := by
  rw [convexHull_insert hne, hK.convexHull_eq, mem_convexJoin]
  simp only [mem_singleton_iff, exists_eq_left, segment_eq_image', mem_image]
  simp only [eq_comm]

/-- The section at height `t` is contained in the image of the base under a homothety. -/
theorem pyramid_section_subset (he : ‖e‖ = 1) (hK : Convex ℝ K) (hKe : K ⊆ {x | ⟪e, x⟫ = 0})
    (hp : p ∈ K) (hh : 0 < h) : convexHull ℝ (insert (p + h • e) K) ∩ {x | ⟪e, x⟫ = t} ⊆
      {x | t ∈ Icc 0 h ∧ x ∈ AffineMap.homothety (p + h • e) ((h - t) / h) '' K} := by
  rintro x ⟨hx, hxt : ⟪e, x⟫ = t⟩
  obtain ⟨k, hk, s, hs, rfl⟩ := (mem_pyramid_iff hK ⟨p, hp⟩).1 hx
  have h1 : ⟪e, p⟫ = 0 := hKe hp
  have h2 : ⟪e, k⟫ = 0 := hKe hk
  have h3 : t = h - s * h := by
    rw [← hxt]
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right, h1, h2,
      real_inner_self_eq_norm_sq, he]
    ring
  have h4 : (h - t) / h = s := by
    rw [h3]
    field_simp
    ring
  refine ⟨⟨by nlinarith [hs.2], by nlinarith [hs.1]⟩, k, hk, ?_⟩
  rw [h4, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_comm]

/-- The section of the pyramid by the hyperplane of the base is the base. -/
theorem pyramid_inter_base (he : ‖e‖ = 1) (hK : Convex ℝ K) (hKe : K ⊆ {x | ⟪e, x⟫ = 0})
    (hp : p ∈ K) (hh : 0 < h) :
    convexHull ℝ (insert (p + h • e) K) ∩ {x | ⟪e, x⟫ = 0} = K := by
  refine Subset.antisymm (fun x hx => ?_) fun x hx =>
    ⟨subset_convexHull ℝ _ (mem_insert_of_mem _ hx), hKe hx⟩
  obtain ⟨-, k, hk, rfl⟩ := pyramid_section_subset he hK hKe hp hh hx
  rw [sub_zero, div_self hh.ne', AffineMap.homothety_one]
  exact hk

section Volume

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The sections parallel to the base are at most as large as in the homothetic images. -/
theorem measure_pyramid_section_le (hd : 2 ≤ finrank ℝ E) (he : ‖e‖ = 1) (hK : Convex ℝ K)
    (hKe : K ⊆ {x | ⟪e, x⟫ = 0}) (hp : p ∈ K) (hh : 0 < h) :
    μHE[finrank ℝ E - 1] (convexHull ℝ (insert (p + h • e) K) ∩ {x | ⟪e, x⟫ = t}) ≤
      (Icc 0 h).indicator (fun t => ENNReal.ofReal ((h - t) / h) ^ (finrank ℝ E - 1) *
        μHE[finrank ℝ E - 1] K) t := by
  have hsub := pyramid_section_subset (t := t) he hK hKe hp hh
  by_cases ht : t ∈ Icc 0 h
  · rw [indicator_of_mem ht]
    refine (measure_mono (hsub.trans fun x hx => hx.2)).trans ?_
    rcases ht.2.eq_or_lt with rfl | hth
    · -- the apex
      rw [sub_self, zero_div, AffineMap.homothety_zero]
      refine (measure_mono (t := {p + t • e}) (by rintro _ ⟨k, -, rfl⟩; rfl)).trans ?_
      have h1 := euclideanHausdorffMeasure_convexHull_range_eq_zero (κ := Unit)
        (k := finrank ℝ E - 1) (by rw [Fintype.card_unit]; omega) fun _ => p + t • e
      rw [range_const, convexHull_singleton] at h1
      rw [h1]
      exact zero_le
    · have hs0 : 0 < (h - t) / h := div_pos (sub_pos.2 hth) hh
      rw [euclideanHausdorffMeasure_homothety_image _ _ hs0.ne', ENNReal.smul_def, smul_eq_mul,
        ENNReal.coe_pow, ← eNorm_eq_nnNorm, Real.eNorm_of_nonneg hs0.le]
  · rw [indicator_of_notMem ht, nonpos_iff_eq_zero, eq_empty_of_forall_notMem fun x hx =>
      ht (hsub hx).1, measure_empty]

/-- **The volume of a pyramid** of height `h` over `K` is at most `h vol(K) / d`. -/
theorem volume_pyramid_le (hd : 2 ≤ finrank ℝ E) (he : ‖e‖ = 1) (hKc : IsCompact K)
    (hK : Convex ℝ K) (hKe : K ⊆ {x | ⟪e, x⟫ = 0}) (hp : p ∈ K) (hh : 0 < h) :
    volume (convexHull ℝ (insert (p + h • e) K)) ≤
      μHE[finrank ℝ E - 1] K * ENNReal.ofReal (h / finrank ℝ E) := by
  have hc : IsCompact (convexHull ℝ (insert (p + h • e) K)) := (hKc.insert _).convexHull
  rw [volume_eq_lintegral_section he hc.isClosed.measurableSet]
  refine (lintegral_mono fun t => measure_pyramid_section_le hd he hK hKe hp hh).trans ?_
  have h1 : ((finrank ℝ E - 1 : ℕ) : ℝ) + 1 = finrank ℝ E := by
    norm_cast
    omega
  rw [lintegral_indicator measurableSet_Icc, ← restrict_Ioo_eq_restrict_Icc,
    lintegral_mul_const _ (by fun_prop), lintegral_cone_right _ hh, h1, mul_comm]

/-! ### Pyramids of small height -/

/-- A set that contains a ball of a hyperplane has positive measure. -/
private theorem measure_ne_zero_of_ball (he : ‖e‖ = 1) (hh : 0 < h) (hpe : ⟪e, p⟫ = 0)
    (hball : ∀ x, ⟪e, x⟫ = 0 → ‖x - p‖ ≤ 2 * h → x ∈ K) :
    μHE[finrank ℝ E - 1] K ≠ 0 := by
  intro h0
  have h1 : volume (Metric.closedBall (⟨p, Submodule.mem_orthogonal_singleton_iff_inner_right.2
      hpe⟩ : (ℝ ∙ e)ᗮ) (2 * h)) = 0 := by
    have hf : finrank ℝ (ℝ ∙ e)ᗮ = finrank ℝ E - 1 := by
      have h2 := (ℝ ∙ e).finrank_add_finrank_orthogonal
      rw [finrank_span_singleton (norm_ne_zero_iff.1 (he ▸ one_ne_zero))] at h2
      omega
    rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume,
      ← isometry_subtype_coe.euclideanHausdorffMeasure_image, hf]
    refine measure_mono_null ?_ h0
    rintro _ ⟨x, hx, rfl⟩
    refine hball x (Submodule.mem_orthogonal_singleton_iff_inner_right.1 x.2) ?_
    rwa [Metric.mem_closedBall, dist_eq_norm] at hx
  exact (Metric.measure_closedBall_pos volume _ (by positivity)).ne' h1

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **The width of a pyramid of small height.** If the base contains the ball of radius `2h` with
center `p` and the apex has height `h` over `p`, then the width of the pyramid in the direction of a
unit vector `u` that is not orthogonal to the base is larger than `h`. -/
theorem exists_lt_inner_sub_inner (he : ‖e‖ = 1) (hh : 0 < h) (hpe : ⟪e, p⟫ = 0)
    (hball : ∀ x, ⟪e, x⟫ = 0 → ‖x - p‖ ≤ 2 * h → x ∈ K) (hu : ‖u‖ = 1) (hue : u ≠ ⟪e, u⟫ • e) :
    ∃ q₁ ∈ convexHull ℝ (insert (p + h • e) K), ∃ q₂ ∈ convexHull ℝ (insert (p + h • e) K),
      h < ⟪u, q₂⟫ - ⟪u, q₁⟫ := by
  set b := ⟪e, u⟫ with hb
  set v := u - b • e with hv
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 (sub_ne_zero.2 hue)
  have hev : ⟪e, v⟫ = 0 := by
    rw [hv, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he, ← hb]
    ring
  have huv : ⟪u, v⟫ = ‖v‖ ^ 2 := by
    have h1 : u = v + b • e := by rw [hv, sub_add_cancel]
    rw [h1, inner_add_left, real_inner_smul_left, hev, real_inner_self_eq_norm_sq]
    ring
  have hnorm : ‖v‖ ^ 2 + b ^ 2 = 1 := by
    rw [← huv, hv, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu,
      real_inner_comm, ← hb]
    ring
  have hwidth {β : ℝ} (hβ : 0 ≤ β) (hβ2 : ‖v‖ ^ 2 + β ^ 2 = 1) : h < h * β + 2 * h * ‖v‖ := by
    have h1 : 1 < β + 2 * ‖v‖ := by
      by_contra! h2
      nlinarith [mul_nonneg hβ hv0.le, mul_pos hv0 hv0]
    nlinarith
  -- the points of the base in the directions `± v`
  have hk {σ : ℝ} (hσ : |σ| = 1) : p + (σ * (2 * h / ‖v‖)) • v ∈ K := by
    refine hball _ ?_ ?_
    · rw [inner_add_right, real_inner_smul_right, hpe, hev]
      ring
    · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul, hσ, one_mul,
        abs_of_pos (by positivity), div_mul_cancel₀ _ hv0.ne']
  have hval (σ : ℝ) : ⟪u, p + (σ * (2 * h / ‖v‖)) • v⟫ = ⟪u, p⟫ + σ * (2 * h * ‖v‖) := by
    rw [inner_add_right, real_inner_smul_right, huv]
    field_simp
  have hapex : ⟪u, p + h • e⟫ = ⟪u, p⟫ + h * b := by
    rw [inner_add_right, real_inner_smul_right, hb, real_inner_comm e u]
  have hsub : insert (p + h • e) K ⊆ convexHull ℝ (insert (p + h • e) K) := subset_convexHull ℝ _
  rcases le_total 0 b with h0 | h0
  · refine ⟨_, hsub (mem_insert_of_mem _ (hk (σ := -1) (by simp))), _, hsub (mem_insert _ _), ?_⟩
    rw [hval, hapex]
    linarith [hwidth h0 hnorm]
  · refine ⟨_, hsub (mem_insert _ _), _, hsub (mem_insert_of_mem _ (hk (σ := 1) (by simp))), ?_⟩
    rw [hval, hapex]
    linarith [hwidth (neg_nonneg.2 h0) (by rwa [neg_sq])]

/-- **The sections of a pyramid of small height.** Let `K` be a compact convex set in the hyperplane
`{x | ⟪e, x⟫ = 0}`, `‖e‖ = 1`, in dimension `d ≥ 2`, that contains the points of the hyperplane at
distance at most `2h` from `p`. Each hyperplane other than this one meets the pyramid over `K` with
the apex `p + h e` in a set of smaller volume than `K`. -/
theorem pyramid_section_lt (hd : 2 ≤ finrank ℝ E) (he : ‖e‖ = 1) (hKc : IsCompact K)
    (hK : Convex ℝ K) (hKe : K ⊆ {x | ⟪e, x⟫ = 0}) (hh : 0 < h) (hpe : ⟪e, p⟫ = 0)
    (hball : ∀ x, ⟪e, x⟫ = 0 → ‖x - p‖ ≤ 2 * h → x ∈ K) (hu : ‖u‖ = 1)
    (hne : {x | ⟪u, x⟫ = c} ≠ {x | ⟪e, x⟫ = 0}) :
    μHE[finrank ℝ E - 1] (convexHull ℝ (insert (p + h • e) K) ∩ {x | ⟪u, x⟫ = c}) <
      μHE[finrank ℝ E - 1] K := by
  have hp : p ∈ K := hball p hpe (by rw [sub_self, norm_zero]; positivity)
  have hpos := measure_ne_zero_of_ball he hh hpe hball
  have hfin : μHE[finrank ℝ E - 1] K ≠ ∞ :=
    (euclideanHausdorffMeasure_lt_top_of_isBounded he hKc.isBounded hKe).ne
  by_cases hue : u = ⟪e, u⟫ • e
  · -- hyperplanes parallel to the base
    set b := ⟪e, u⟫ with hb
    have hb1 : |b| = 1 := by
      have h1 := congrArg norm hue
      rwa [norm_smul, hu, he, mul_one, Real.norm_eq_abs, eq_comm] at h1
    have hb0 : b ≠ 0 := fun h0 => by simp [h0] at hb1
    have hset : {x : E | ⟪u, x⟫ = c} = {x | ⟪e, x⟫ = c / b} := by
      ext x
      rw [mem_ofPred_eq, mem_ofPred_eq, hue, real_inner_smul_left, eq_div_iff hb0, mul_comm]
    rw [hset] at hne ⊢
    have ht0 : c / b ≠ 0 := fun h0 => hne (by rw [h0])
    refine (measure_pyramid_section_le hd he hK hKe hp hh).trans_lt ?_
    by_cases ht : c / b ∈ Icc 0 h
    · rw [indicator_of_mem ht]
      have h1 : ENNReal.ofReal ((h - c / b) / h) < 1 := by
        rw [ENNReal.ofReal_lt_one, div_lt_one hh]
        linarith [ht.1.lt_of_ne' ht0]
      have h2 : ENNReal.ofReal ((h - c / b) / h) ^ (finrank ℝ E - 1) < 1 :=
        pow_lt_one' h1 (by omega)
      calc _ < 1 * μHE[finrank ℝ E - 1] K := (ENNReal.mul_lt_mul_iff_left hpos hfin).2 h2
        _ = _ := one_mul _
    · rw [indicator_of_notMem ht]
      exact pos_iff_ne_zero.2 hpos
  · set C := convexHull ℝ (insert (p + h • e) K) with hCdef
    have hCc : IsCompact C := (hKc.insert _).convexHull
    rcases (C ∩ {x | ⟪u, x⟫ = c}).eq_empty_or_nonempty with h0 | ⟨x, hxC, hxc⟩
    · rw [h0, measure_empty]
      exact pos_iff_ne_zero.2 hpos
    have hxc : ⟪u, x⟫ = c := hxc
    obtain ⟨q₁, hq₁, q₂, hq₂, hw⟩ := exists_lt_inner_sub_inner he hh hpe hball hu hue
    have hcont : ContinuousOn (fun x => ⟪u, x⟫) C := by fun_prop
    obtain ⟨p₁, hp₁, hmin⟩ := hCc.exists_isMinOn ⟨x, hxC⟩ hcont
    obtain ⟨p₂, hp₂, hmax⟩ := hCc.exists_isMaxOn ⟨x, hxC⟩ hcont
    have h1 := section_mul_width_le_volume (c := c) (convex_convexHull ℝ _) hCc hu hp₁ hp₂
      ((hmin hxC).trans_eq hxc) (hxc.symm.trans_le (hmax hxC))
    have h2 := h1.trans (volume_pyramid_le hd he hKc hK hKe hp hh)
    by_contra! h3
    have h4 := (mul_le_mul_left h3 _).trans h2
    rw [ENNReal.mul_le_mul_iff_right hpos hfin, ENNReal.ofReal_le_ofReal_iff (by positivity),
      div_le_div_iff_of_pos_right (by positivity)] at h4
    have h5 : ⟪u, p₁⟫ ≤ ⟪u, q₁⟫ := hmin hq₁
    have h6 : ⟪u, q₂⟫ ≤ ⟪u, p₂⟫ := hmax hq₂
    linarith

end Volume

/-! ### Convex bodies in a hyperplane -/

/-- A convex set of dimension `d - 1` in a hyperplane contains a ball of the hyperplane. -/
theorem exists_ball_subset_of_affineDim [FiniteDimensional ℝ E] (he : ‖e‖ = 1) (hK : Convex ℝ K)
    (hKe : K ⊆ {x | ⟪e, x⟫ = 0}) (hne : K.Nonempty) (hdim : affineDim K + 1 = finrank ℝ E) :
    ∃ p ∈ K, ∃ h > (0 : ℝ), ∀ x, ⟪e, x⟫ = 0 → ‖x - p‖ ≤ 2 * h → x ∈ K := by
  have hdir : vectorSpan ℝ K = (ℝ ∙ e)ᗮ := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      have hx : ⟪e, x⟫ = 0 := hKe hx
      have hy : ⟪e, y⟫ = 0 := hKe hy
      refine Submodule.mem_orthogonal_singleton_iff_inner_right.2 ?_
      change ⟪e, x - y⟫ = 0
      rw [inner_sub_right, hx, hy, sub_zero]
    · have h2 := (ℝ ∙ e).finrank_add_finrank_orthogonal
      rw [finrank_span_singleton (norm_ne_zero_iff.1 (he ▸ one_ne_zero))] at h2
      rw [affineDim_def] at hdim
      omega
  obtain ⟨p, hp⟩ := hne.intrinsicInterior hK
  have hpK := intrinsicInterior_subset hp
  obtain ⟨y, hy, rfl⟩ := mem_intrinsicInterior.1 hp
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hy)
  refine ⟨y, hpK, ε / 4, by positivity, fun x hx hxp => ?_⟩
  have hpe : ⟪e, (y : E)⟫ = 0 := hKe hpK
  have h1 : x ∈ affineSpan ℝ K := by
    have h2 : x - y ∈ (affineSpan ℝ K).direction := by
      rw [direction_affineSpan, hdir, Submodule.mem_orthogonal_singleton_iff_inner_right,
        inner_sub_right, hx, hpe, sub_zero]
    simpa using AffineSubspace.vadd_mem_of_mem_direction h2 y.2
  have h3 : (⟨x, h1⟩ : affineSpan ℝ K) ∈ Metric.ball y ε := by
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
    exact hxp.trans_lt (by linarith)
  exact hball h3

/-- **A pyramid whose largest hyperplane section is its base** (Lemma 4.7 of arXiv:2304.14239): let
`d ≥ 2`, and let `K` be a convex body of dimension `d - 1` in the hyperplane `{x | x i = 0}` of
`ℝ^d`; in the paper this is the hyperplane of the last coordinate. There are a point `p` of `K` and
a number `h > 0` such that the pyramid `C` over `K` with the apex `p + h e_i` satisfies
`C ∩ {x | x i = 0} = K`, and for each hyperplane `H` the `(d - 1)`-dimensional volume of `C ∩ H` is
at most the volume of `K`, with equality only for `H = {x | x i = 0}`. The volume of `K` is positive
and finite. -/
theorem exists_pyramid_section_lt {d : ℕ} (hd : 2 ≤ d) (i : Fin d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hKc : IsCompact K) (hK : Convex ℝ K)
    (hKi : K ⊆ {x | x i = 0}) (hdim : affineDim K = d - 1) :
    ∃ p ∈ K, ∃ h > (0 : ℝ), ∃ C, C = convexHull ℝ (insert (p + h • EuclideanSpace.single i 1) K) ∧
      C ∩ {x | x i = 0} = K ∧
      (∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 → ∀ β : ℝ,
        μHE[d - 1] (C ∩ {x | ⟪v, x⟫ = β}) ≤ μHE[d - 1] K ∧
          (μHE[d - 1] (C ∩ {x | ⟪v, x⟫ = β}) = μHE[d - 1] K →
            {x | ⟪v, x⟫ = β} = {x | x i = 0})) ∧
      0 < μHE[d - 1] K ∧ μHE[d - 1] K < ∞ := by
  have hne : K.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    rw [affineDim_def, vectorSpan_empty, finrank_bot] at hdim
    omega
  set e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1 with he
  have he1 : ‖e‖ = 1 := by simp [he]
  have hei : {x : EuclideanSpace ℝ (Fin d) | x i = 0} = {x | ⟪e, x⟫ = 0} := by
    ext x
    simp [he, EuclideanSpace.inner_single_left]
  have hfr : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  rw [hei] at hKi
  obtain ⟨p, hp, h, hh, hball⟩ := exists_ball_subset_of_affineDim he1 hK hKi hne (by
    rw [hfr, hdim]
    omega)
  have hpe : ⟪e, p⟫ = 0 := hKi hp
  have hbase := pyramid_inter_base he1 hK hKi hp hh
  have hpos := measure_ne_zero_of_ball he1 hh hpe hball
  have hfin := euclideanHausdorffMeasure_lt_top_of_isBounded he1 hKc.isBounded hKi
  rw [hfr] at hpos hfin
  refine ⟨p, hp, h, hh, _, rfl, by rw [hei, hbase], fun v hv β => ?_, pos_iff_ne_zero.2 hpos,
    hfin⟩
  rw [hei]
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hset : {x : EuclideanSpace ℝ (Fin d) | ⟪v, x⟫ = β} = {x | ⟪‖v‖⁻¹ • v, x⟫ = ‖v‖⁻¹ * β} := by
    ext x
    rw [mem_ofPred_eq, mem_ofPred_eq, real_inner_smul_left,
      mul_right_inj' (inv_ne_zero hv0.ne')]
  by_cases h1 : {x : EuclideanSpace ℝ (Fin d) | ⟪v, x⟫ = β} = {x | ⟪e, x⟫ = 0}
  · exact ⟨by rw [h1, hbase], fun _ => h1⟩
  · have h2 : μHE[d - 1] (convexHull ℝ (insert (p + h • e) K) ∩ {x | ⟪v, x⟫ = β}) <
        μHE[d - 1] K := by
      rw [hset] at h1 ⊢
      have h3 := pyramid_section_lt (by rwa [hfr]) he1 hKc hK hKi hh hpe hball
        (norm_smul_inv_norm (𝕜 := ℝ) hv) h1
      rwa [hfr] at h3
    exact ⟨h2.le, fun h3 => (h2.ne h3).elim⟩

end TopComb.PolytopeSections
