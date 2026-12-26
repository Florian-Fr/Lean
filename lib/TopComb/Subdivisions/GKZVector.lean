module

public import TopComb.Subdivisions.Section
public import TopComb.Subdivisions.SimplexIntegral
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# The vector of a triangulation of Gelfand, Kapranov and Zelevinsky

Let `a : ι → E` be a finite point configuration in a real vector space of finite dimension `d` with
an additive Haar measure `μ`, for instance the Lebesgue measure of `ℝ ^ d`.

* `gkzVector μ T`: the vector whose `i`-th entry is the sum of the volumes of the cells of `T` that
  contain `i`. Cells of lower dimension have volume `0`.
* `integral_eq_sum_cells`: an integral over the convex hull of the configuration is the sum of the
  integrals over the cells of a subdivision.
* `integral_coords`: the integral of the coordinates of a triangulation is `(d + 1)⁻¹` times its
  vector.
* `sum_gkzVector_mul_eq`: the pairing of the vector of `T` with heights `h` is `d + 1` times the
  integral of the linear interpolation of `h` on the cells of `T`.
* `lowerHullIntegral_le`, `lowerHullIntegral_eq_iff`: it is at least `d + 1` times the integral of
  the lower hull of `h`, with equality if and only if `T` refines the regular subdivision for `h`.

## References

* I. Gelfand, M. Kapranov, A. Zelevinsky, *Discriminants, resultants and multidimensional
  determinants*.
* J. De Loera, J. Rambau, F. Santos, *Triangulations. Structures for algorithms and applications*.
-/

@[expose] public section

open MeasureTheory Finset Module
open Set (range)

namespace TopComb.Subdivisions

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : ι → E} {w h : ι → ℝ} {x : E} {C D : Finset ι}

theorem isCompact_convexHull_range (a : ι → E) : IsCompact (convexHull ℝ (range a)) :=
  (Set.finite_range a).isCompact_convexHull ℝ

omit [Fintype ι] in
theorem isCompact_convexHull_image (a : ι → E) (C : Finset ι) :
    IsCompact (convexHull ℝ (a '' (C : Set ι))) :=
  (C.finite_toSet.image a).isCompact_convexHull ℝ

variable [FiniteDimensional ℝ E]

/-- The lower hull is a continuous function on the convex hull of the configuration. -/
theorem continuousOn_lowerHull (a : ι → E) (h : ι → ℝ) :
    ContinuousOn (lowerHull a h) (convexHull ℝ (range a)) := by
  obtain ⟨k, -, hk, hle⟩ := exists_isTriangulation_le_regularSubdivision a h Filter.univ_mem
  refine ContinuousOn.congr (f := fun x => ∑ i, (regularSubdivision a k).coords x i * h i) ?_
    fun x hx => ((Subdivision.le_regularSubdivision_iff_coords hk).1 hle x hx).symm
  have := Subdivision.continuousOn_coords hk
  fun_prop

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

omit [Fintype ι] in
/-- The convex hulls of different cells of a subdivision meet in a set of measure zero. -/
theorem Subdivision.aedisjoint (S : Subdivision a) (hC : C ∈ S.cells) (hD : D ∈ S.cells)
    (hne : C ≠ D) :
    AEDisjoint μ (convexHull ℝ (a '' (C : Set ι))) (convexHull ℝ (a '' (D : Set ι))) := by
  set P := convexHull ℝ (a '' (C : Set ι))
  set Q := convexHull ℝ (a '' (D : Set ι))
  have hP : μ (frontier P) = 0 := (convex_convexHull ℝ _).addHaar_frontier μ
  have hQ : μ (frontier Q) = 0 := (convex_convexHull ℝ _).addHaar_frontier μ
  refine measure_mono_null (t := frontier P ∪ frontier Q) ?_ (measure_union_null hP hQ)
  rintro x ⟨hxP, hxQ⟩
  by_contra H
  rw [Set.mem_union, not_or, (isCompact_convexHull_image a C).isClosed.frontier_eq,
    (isCompact_convexHull_image a D).isClosed.frontier_eq] at H
  have h1 : x ∈ interior P := by_contra fun h => H.1 ⟨hxP, h⟩
  have h2 : x ∈ interior Q := by_contra fun h => H.2 ⟨hxQ, h⟩
  exact Set.disjoint_left.1 (S.disjoint hC hD hne) (interior_subset_intrinsicInterior h1)
    (interior_subset_intrinsicInterior h2)

open scoped Classical in
/-- An integral over the convex hull of the configuration is the sum of the integrals over the cells
of a subdivision. -/
theorem integral_eq_sum_cells {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Subdivision a) {f : E → F} (hf : IntegrableOn f (convexHull ℝ (range a)) μ) :
    ∫ x in convexHull ℝ (range a), f x ∂μ =
      ∑ C with C ∈ S.cells, ∫ x in convexHull ℝ (a '' (C : Set ι)), f x ∂μ := by
  have hU : convexHull ℝ (range a) = ⋃ C : {C // C ∈ S.cells}, convexHull ℝ (a '' (C.1 : Set ι)) := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    · intro hx
      obtain ⟨C, hC, hxC⟩ := S.exists_mem hx
      exact ⟨⟨C, hC⟩, hxC⟩
    · rintro ⟨C, hxC⟩
      exact convexHull_mono (Set.image_subset_range a _) hxC
  have hf' : IntegrableOn f (⋃ C : {C // C ∈ S.cells}, convexHull ℝ (a '' (C.1 : Set ι))) μ := hU ▸ hf
  have h1 := integral_iUnion_ae
    (fun C : {C // C ∈ S.cells} =>
      (isCompact_convexHull_image a C.1).measurableSet.nullMeasurableSet (μ := μ))
    (fun C D hne => S.aedisjoint μ C.2 D.2 fun h => hne (Subtype.ext h)) hf'
  rw [← hU, tsum_fintype] at h1
  rw [h1]
  exact (sum_subtype (univ.filter (· ∈ S.cells)) (by simp)
    fun C => ∫ x in convexHull ℝ (a '' (C : Set ι)), f x ∂μ).symm

omit [Fintype ι] in
theorem measure_convexHull_eq_zero (hC : affineSpan ℝ (a '' (C : Set ι)) ≠ ⊤) :
    μ (convexHull ℝ (a '' (C : Set ι))) = 0 :=
  measure_mono_null (convexHull_subset_affineSpan _) (Measure.addHaar_affineSubspace μ _ hC)

open scoped Classical in
/-- **The vector of a triangulation** of Gelfand, Kapranov and Zelevinsky: the entry with index `i`
is the sum of the volumes of the cells that contain `i`. -/
noncomputable def gkzVector (S : Subdivision a) (i : ι) : ℝ :=
  ∑ C with C ∈ S.cells ∧ i ∈ C, μ.real (convexHull ℝ (a '' (C : Set ι)))

variable {T : Subdivision a}

open scoped Classical in
private theorem integral_coords_cell (hT : T.IsTriangulation) (hC : C ∈ T.cells) (i : ι) :
    (finrank ℝ E + 1) * ∫ x in convexHull ℝ (a '' (C : Set ι)), T.coords x i ∂μ =
      if i ∈ C then μ.real (convexHull ℝ (a '' (C : Set ι))) else 0 := by
  by_cases hspan : affineSpan ℝ (a '' (C : Set ι)) = ⊤
  swap
  · have h0 := measure_convexHull_eq_zero μ hspan
    rw [Measure.restrict_eq_zero.2 h0]
    simp [Measure.real, h0]
  have hr : range (fun j : C => a j) = a '' (C : Set ι) := by ext; simp
  let b : AffineBasis C ℝ E := ⟨fun j => a j, hT C hC, by rw [hr, hspan]⟩
  have hb : range b = a '' (C : Set ι) := hr
  have hcoord : ∀ x ∈ convexHull ℝ (a '' (C : Set ι)),
      T.coords x i = if h : i ∈ C then b.coord ⟨i, h⟩ x else 0 := by
    intro x hx
    let W : ι → ℝ := fun i => if h : i ∈ C then b.coord ⟨i, h⟩ x else 0
    have hW (j : C) : W j = b.coord j x := by simp [W]
    have hW0 : ∀ i ∉ C, W i = 0 := fun i hi => by simp [W, hi]
    have hrep : IsRep a W x := by
      refine ⟨fun i => ?_, ?_, ?_⟩
      · by_cases hi : i ∈ C
        · rw [hW ⟨i, hi⟩]
          rw [← hb, b.convexHull_eq_nonneg_coord] at hx
          exact hx ⟨i, hi⟩
        · rw [hW0 i hi]
      · rw [← sum_attach_cell W hW0, ← b.sum_coord_apply_eq_one x]
        exact sum_congr rfl fun j _ => hW j
      · rw [← sum_attach_cell (fun i => W i • a i) fun i hi => by simp [hW0 i hi]]
        conv_rhs => rw [← b.linear_combination_coord_eq_self x]
        exact sum_congr rfl fun j _ => by rw [hW j]; rfl
    rw [Subdivision.coords_eq hT hC hrep fun i hi => not_not.1 (mt (hW0 i) hi)]
  rw [setIntegral_congr_fun (isCompact_convexHull_image a C).measurableSet hcoord]
  split_ifs with hi
  · have := card_mul_integral_coord b μ ⟨i, hi⟩
    rw [b.ind.affineSpan_eq_top_iff_card_eq_finrank_add_one.1 b.tot, hb] at this
    exact_mod_cast this
  · simp

theorem integrableOn_coords (hT : T.IsTriangulation) :
    IntegrableOn T.coords (convexHull ℝ (range a)) μ :=
  (Subdivision.continuousOn_coords hT).integrableOn_compact (isCompact_convexHull_range a)

/-- **The integral of the coordinates of a triangulation** over the convex hull of the configuration
is its vector divided by `d + 1`. -/
theorem integral_coords (hT : T.IsTriangulation) :
    ∫ x in convexHull ℝ (range a), T.coords x ∂μ = ((finrank ℝ E : ℝ) + 1)⁻¹ • gkzVector μ T := by
  classical
  have hd : (finrank ℝ E : ℝ) + 1 ≠ 0 := by positivity
  rw [eq_inv_smul_iff₀ hd, integral_eq_sum_cells μ T (integrableOn_coords μ hT)]
  ext i
  have hsub (C : Finset ι) (hC : C ∈ T.cells) :
      IntegrableOn T.coords (convexHull ℝ (a '' (C : Set ι))) μ :=
    (integrableOn_coords μ hT).mono_set (convexHull_mono (Set.image_subset_range a _))
  rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_sum, gkzVector, ← filter_filter,
    sum_filter (p := fun C : Finset ι => i ∈ C)]
  refine sum_congr rfl fun C hC => ?_
  have hC : C ∈ T.cells := by simpa using hC
  rw [← integral_coords_cell μ hT hC i, eval_integral fun j => (integrable_pi_iff.1 (hsub C hC)) j]

/-- The pairing of the vector of a triangulation with heights is `d + 1` times the integral of the
linear interpolation of the heights. -/
theorem sum_gkzVector_mul_eq (hT : T.IsTriangulation) (h : ι → ℝ) :
    ∑ i, gkzVector μ T i * h i =
      (finrank ℝ E + 1) * ∫ x in convexHull ℝ (range a), ∑ i, T.coords x i * h i ∂μ := by
  have hd : (finrank ℝ E : ℝ) + 1 ≠ 0 := by positivity
  have hint := integrable_pi_iff.1 (integrableOn_coords μ hT)
  have h1 : gkzVector μ T =
      ((finrank ℝ E : ℝ) + 1) • ∫ x in convexHull ℝ (range a), T.coords x ∂μ := by
    rw [integral_coords μ hT, smul_inv_smul₀ hd]
  rw [integral_finsetSum _ fun i _ => (hint i).mul_const (h i), mul_sum, h1]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_mul_const, Pi.smul_apply, eval_integral hint, smul_eq_mul, mul_assoc]

/-- The integral of the lower hull over the convex hull of the configuration, multiplied by `d + 1`.
-/
noncomputable def lowerHullIntegral (a : ι → E) (h : ι → ℝ) : ℝ :=
  (finrank ℝ E + 1) * ∫ x in convexHull ℝ (range a), lowerHull a h x ∂μ

private theorem integrableOn_interpolation (hT : T.IsTriangulation) (h : ι → ℝ) :
    IntegrableOn (fun x => ∑ i, T.coords x i * h i) (convexHull ℝ (range a)) μ :=
  integrable_finsetSum _ fun i _ =>
    (integrable_pi_iff.1 (integrableOn_coords μ hT) i).mul_const (h i)

private theorem integrableOn_lowerHull (a : ι → E) (h : ι → ℝ) :
    IntegrableOn (lowerHull a h) (convexHull ℝ (range a)) μ :=
  (continuousOn_lowerHull a h).integrableOn_compact (isCompact_convexHull_range a)

theorem lowerHullIntegral_le (hT : T.IsTriangulation) (h : ι → ℝ) :
    lowerHullIntegral μ a h ≤ ∑ i, gkzVector μ T i * h i := by
  rw [sum_gkzVector_mul_eq μ hT, lowerHullIntegral]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact setIntegral_mono_on (integrableOn_lowerHull μ a h) (integrableOn_interpolation μ hT h)
    (isCompact_convexHull_range a).measurableSet fun x hx => T.lowerHull_le_coords h hx

/-- **The pairing of the vector of a triangulation with heights is minimal if and only if the
triangulation refines the regular subdivision.** -/
theorem lowerHullIntegral_eq_iff (ha : affineSpan ℝ (range a) = ⊤) (hT : T.IsTriangulation)
    (h : ι → ℝ) :
    ∑ i, gkzVector μ T i * h i = lowerHullIntegral μ a h ↔ T ≤ regularSubdivision a h := by
  have hd : (finrank ℝ E : ℝ) + 1 ≠ 0 := by positivity
  have hmeas := (isCompact_convexHull_range a).measurableSet
  rw [sum_gkzVector_mul_eq μ hT, lowerHullIntegral, mul_right_inj' hd,
    Subdivision.le_regularSubdivision_iff_coords hT]
  constructor
  swap
  · exact fun H => setIntegral_congr_fun hmeas H
  intro H
  have hint1 := integrableOn_interpolation μ hT h
  have hint2 := integrableOn_lowerHull μ a h
  have h0 : ∫ x in convexHull ℝ (range a), (∑ i, T.coords x i * h i - lowerHull a h x) ∂μ = 0 := by
    rw [integral_sub hint1 hint2, H, sub_self]
  rw [setIntegral_eq_zero_iff_of_nonneg_ae ((ae_restrict_iff' hmeas).2 (.of_forall fun x hx =>
    sub_nonneg.2 (T.lowerHull_le_coords h hx))) (hint1.sub hint2)] at h0
  have hc := Subdivision.continuousOn_coords hT
  have hcl : convexHull ℝ (range a) ⊆ closure (interior (convexHull ℝ (range a))) := by
    rw [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior
      (interior_convexHull_nonempty_iff_affineSpan_eq_top.2 ha)]
    exact subset_closure
  have := Measure.eqOn_of_ae_eq h0 (ContinuousOn.sub (by fun_prop) (continuousOn_lowerHull a h))
    continuousOn_const hcl
  exact fun x hx => sub_eq_zero.1 (this hx)

end TopComb.Subdivisions
