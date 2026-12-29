module

public import TopComb.UncountableUnions.AdmissibleSets
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Arbitrary unions of convex sets are measurable

The union of an arbitrary family of convex sets with nonempty interior in a finite-dimensional real
vector space is Lebesgue measurable, that is, measurable up to a null set, and has the Baire
property. In particular this holds for arbitrary families of nondegenerate simplices in `ℝⁿ`. The
sets are neither assumed to be closed nor bounded, and the Baire property holds in every topological
vector space.

For the measure, let `U` be the union of the interiors. If a point `x` lies in a member `s` of the
family, then the images of a ball in `s` under homotheties with centre `x` lie in `U` and occupy a
fixed fraction of small balls about `x`. So `x` is not a density point of the complement of `U`, and
the union differs from `U` by a null set.

## Main results

* `measure_sUnion_sdiff_interiors_eq_zero`: the union of the convex sets and the union of their
  interiors differ by a null set.
* `nullMeasurableSet_sUnion_of_convex`, `baireMeasurableSet_sUnion_of_convex`: measurability.
* `measurable_iUnion_simplex`: the union of a family of `n`-simplices in `ℝⁿ`.

## References

* M. Balcerzak, A. Kharazishvili, *On uncountable unions and intersections of measurable sets*,
  Georgian Math. J. 6 (1999), 201–212.
-/

@[expose] public section

open Set Topology MeasureTheory Metric Filter Module
open scoped ENNReal

namespace TopComb.UncountableUnions

section Baire

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E]

/-- Convex sets with nonempty interior are admissible. -/
theorem _root_.Convex.isAdmissible {s : Set E} (hs : Convex ℝ s) (hne : (interior s).Nonempty) :
    IsAdmissible s := by
  rw [IsAdmissible, hs.closure_interior_eq_closure_of_nonempty_interior hne]
  exact subset_closure

/-- **Unions of convex sets have the Baire property** (M. Balcerzak, A. Kharazishvili,
*On uncountable unions and intersections of measurable sets*, the category part of Theorem 1.1 and
the remark after it): in a real topological vector space, the union of an arbitrary family of convex
sets with nonempty interior has the Baire property. -/
theorem baireMeasurableSet_sUnion_of_convex {𝓕 : Set (Set E)}
    (h𝓕 : ∀ s ∈ 𝓕, Convex ℝ s ∧ (interior s).Nonempty) : BaireMeasurableSet (⋃₀ 𝓕) :=
  baireMeasurableSet_sUnion fun s hs ↦ (h𝓕 s hs).1.isAdmissible (h𝓕 s hs).2

end Baire

section Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- A set `N` that is disjoint from the interior of a convex set `s` with nonempty interior does not
have density `1` at the points of `s`. -/
theorem not_tendsto_measure_inter_div_of_convex {s N : Set E} (hs : Convex ℝ s)
    (hne : (interior s).Nonempty) (hN : Disjoint N (interior s)) {x : E} (hx : x ∈ s) :
    ¬ Tendsto (fun r ↦ μ (N ∩ closedBall x r) / μ (closedBall x r)) (𝓝[>] 0) (𝓝 1) := by
  intro hlim
  obtain ⟨y, hy⟩ := hne
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior y hy
  set R := dist y x + ρ with hR
  have hRpos : 0 < R := by positivity
  set κ : ℝ≥0∞ := ENNReal.ofReal ((ρ / R) ^ finrank ℝ E) with hκ
  have hκpos : κ ≠ 0 := by
    rw [hκ, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have hle : ∀ᶠ r in 𝓝[>] (0 : ℝ), μ (N ∩ closedBall x r) / μ (closedBall x r) + κ ≤ 1 := by
    filter_upwards [Ioc_mem_nhdsGT hRpos] with r hr
    obtain ⟨hr0, hrR⟩ := hr
    set c := r / R with hc
    have hc0 : 0 < c := by positivity
    have hc1 : c ≤ 1 := (div_le_one hRpos).2 hrR
    set B := ball (x + c • (y - x)) (c * ρ) with hB
    -- The shrunken ball lies in the interior of `s` and in the ball with radius `r`.
    have hBs : B ⊆ interior s := by
      intro z hz
      have hz' : x + c⁻¹ • (z - x) ∈ ball y ρ := by
        rw [mem_ball, dist_eq_norm] at hz ⊢
        have : x + c⁻¹ • (z - x) - y = c⁻¹ • (z - (x + c • (y - x))) := by
          rw [smul_sub, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hc0.ne', one_smul]
          abel
        rw [this, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ hc0]
        exact hz
      have := hs.add_smul_sub_mem_interior hx (hball hz') ⟨hc0, hc1⟩
      rwa [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hc0.ne', one_smul,
        add_sub_cancel] at this
    have hBr : B ⊆ closedBall x r := by
      refine ball_subset_closedBall.trans (closedBall_subset_closedBall' ?_)
      rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg hc0.le, ← dist_eq_norm, ← mul_add,
        add_comm ρ, ← hR, hc, div_mul_cancel₀ _ hRpos.ne']
    have hb0 : μ (closedBall x r) ≠ 0 := (measure_closedBall_pos μ x hr0).ne'
    have hbt : μ (closedBall x r) ≠ ⊤ := measure_closedBall_lt_top.ne
    have hκB : κ = μ B / μ (closedBall x r) := by
      have h1 : μ (ball (0 : E) 1) ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
      rw [hB, μ.addHaar_ball_of_pos _ (by positivity), μ.addHaar_closedBall _ hr0.le,
        ENNReal.mul_div_mul_right _ _ h1 measure_ball_lt_top.ne,
        ← ENNReal.ofReal_div_of_pos (by positivity), ← div_pow, hκ, hc]
      congr 2
      field_simp
    rw [hκB, ← ENNReal.add_div, ENNReal.div_le_iff hb0 hbt, one_mul,
      ← measure_union ((hN.mono_right hBs).mono_left inter_subset_left) measurableSet_ball]
    exact measure_mono (union_subset inter_subset_right hBr)
  have h1 : (1 : ℝ≥0∞) + κ ≤ 1 := le_of_tendsto (hlim.add_const κ) hle
  have h2 : κ ≤ 0 :=
    ENNReal.le_of_add_le_add_left ENNReal.one_ne_top (h1.trans (add_zero (1 : ℝ≥0∞)).ge)
  exact hκpos (nonpos_iff_eq_zero.1 h2)

/-- The union of a family of convex sets with nonempty interior and the union of their interiors
differ by a null set. -/
theorem measure_sUnion_sdiff_interiors_eq_zero {𝓕 : Set (Set E)}
    (h𝓕 : ∀ s ∈ 𝓕, Convex ℝ s ∧ (interior s).Nonempty) :
    μ (⋃₀ 𝓕 \ ⋃ s ∈ 𝓕, interior s) = 0 := by
  set N := ⋃₀ 𝓕 \ ⋃ s ∈ 𝓕, interior s
  have h := Besicovitch.ae_tendsto_measure_inter_div μ N
  rw [ae_iff] at h
  refine le_antisymm ?_ zero_le
  rw [← h]
  refine (Measure.restrict_apply_self μ N).ge.trans (measure_mono ?_)
  rintro x ⟨⟨s, hs, hxs⟩, hx⟩
  have hdisj : Disjoint N (interior s) :=
    Set.disjoint_left.2 fun y hy hys ↦ hy.2 (mem_iUnion₂.2 ⟨s, hs, hys⟩)
  exact not_tendsto_measure_inter_div_of_convex μ (h𝓕 s hs).1 (h𝓕 s hs).2 hdisj hxs

/-- **Unions of convex sets are measurable** (M. Balcerzak, A. Kharazishvili, *On uncountable unions
and intersections of measurable sets*, the measure part of Theorem 1.1 and the remark after it): in
a finite-dimensional space, the union of an arbitrary family of convex sets with nonempty interior
is Lebesgue measurable. -/
theorem nullMeasurableSet_sUnion_of_convex {𝓕 : Set (Set E)}
    (h𝓕 : ∀ s ∈ 𝓕, Convex ℝ s ∧ (interior s).Nonempty) : NullMeasurableSet (⋃₀ 𝓕) μ := by
  have hsub : (⋃ s ∈ 𝓕, interior s) ⊆ ⋃₀ 𝓕 := by
    rw [sUnion_eq_biUnion]
    exact iUnion₂_mono fun s _ ↦ interior_subset
  rw [← union_sdiff_cancel hsub]
  exact (isOpen_biUnion fun _ _ ↦ isOpen_interior).measurableSet.nullMeasurableSet.union
    (NullMeasurableSet.of_null (measure_sUnion_sdiff_interiors_eq_zero μ h𝓕))

end Measure

/-- A nondegenerate `n`-simplex in `ℝⁿ` has an interior point. -/
theorem interior_convexHull_simplex_nonempty {n : ℕ}
    (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) :
    (interior (convexHull ℝ (range Δ.points))).Nonempty := by
  rw [interior_convexHull_nonempty_iff_affineSpan_eq_top,
    Δ.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one]
  simp

/-- **Unions of simplices** (M. Balcerzak, A. Kharazishvili, *On uncountable unions and
intersections of measurable sets*, Theorem 1.1): the union of an arbitrary family of nondegenerate
closed `n`-simplices in `ℝⁿ` is Lebesgue measurable and has the Baire property. -/
theorem measurable_iUnion_simplex {n : ℕ} {ι : Type*}
    (Δ : ι → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) :
    NullMeasurableSet (⋃ i, convexHull ℝ (range (Δ i).points)) ∧
      BaireMeasurableSet (⋃ i, convexHull ℝ (range (Δ i).points)) := by
  have h : ∀ s ∈ range fun i ↦ convexHull ℝ (range (Δ i).points),
      Convex ℝ s ∧ (interior s).Nonempty := by
    rintro _ ⟨i, rfl⟩
    exact ⟨convex_convexHull ℝ _, interior_convexHull_simplex_nonempty (Δ i)⟩
  rw [← sUnion_range]
  exact ⟨nullMeasurableSet_sUnion_of_convex volume h, baireMeasurableSet_sUnion_of_convex h⟩

end TopComb.UncountableUnions
