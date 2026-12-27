module

public import TopComb.ConvexSurfaceArea.Basic
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# The surface area of a simplex

The surface area of a `d`-dimensional simplex in a Euclidean space of dimension `d ≥ 1` is the sum
of the volumes of its facets (`toReal_surfaceArea_closedInterior`). For `d = 2` this says that the
perimeter of a triangle is the sum of the lengths of its three sides
(`toReal_surfaceArea_convexHull_triangle`).
-/

@[expose] public section

open Affine MeasureTheory Measure Module Set
open scoped ENNReal

namespace TopComb.ConvexSurfaceArea

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The topological interior of a simplex of full dimension `n ≥ 1` consists of the points with
positive barycentric coordinates. -/
theorem interior_closedInterior {n : ℕ} [NeZero n] (hn : finrank ℝ E = n) (s : Simplex ℝ E n) :
    interior s.closedInterior = s.interior := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (hn ▸ NeZero.pos n)
  have hspan : affineSpan ℝ (range s.points) = ⊤ :=
    s.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp [hn])
  let b : AffineBasis (Fin (n + 1)) ℝ E := ⟨s.points, s.independent, hspan⟩
  have hb : ⇑b = s.points := rfl
  rw [← s.convexHull_eq_closedInterior, ← hb, b.interior_convexHull]
  ext x
  have h1 := b.sum_coord_apply_eq_one x
  have h2 := b.affineCombination_coord_eq_self x
  rw [hb] at h2
  rw [mem_ofPred_eq, ← h2, Simplex.affineCombination_mem_interior_iff h1, h2]
  refine ⟨fun h i ↦ ⟨h i, ?_⟩, fun h i ↦ (h i).1⟩
  obtain ⟨j, hj⟩ := exists_ne i
  rw [← h1]
  exact Finset.single_lt_sum hj (Finset.mem_univ _) (Finset.mem_univ _) (h j) fun k _ _ ↦ (h k).le

/-- The frontier of a simplex of full dimension `n ≥ 1` is the union of its facets. -/
theorem frontier_closedInterior {n : ℕ} [NeZero n] (hn : finrank ℝ E = n) (s : Simplex ℝ E n) :
    frontier s.closedInterior = ⋃ i, (s.faceOpposite i).closedInterior := by
  rw [s.isClosed_closedInterior.frontier_eq, interior_closedInterior hn,
    s.closedInterior_sdiff_interior]

variable [MeasurableSpace E] [BorelSpace E]

/-- The volume of a simplex is finite. -/
theorem euclideanHausdorffMeasure_closedInterior_ne_top {n : ℕ} (s : Simplex ℝ E n) :
    μHE[n] s.closedInterior ≠ ∞ := fun h ↦ s.volume_pos.ne' <| by
  rw [s.volume_eq_euclideanHausdorffMeasure_real_closedInterior, measureReal_def, h,
    ENNReal.toReal_top]

/-- Two facets of a simplex intersect in a set of volume zero. -/
theorem euclideanHausdorffMeasure_facet_inter_facet {n : ℕ} [NeZero n] (s : Simplex ℝ E n)
    {i j : Fin (n + 1)} (hij : i ≠ j) :
    μHE[n - 1] ((s.faceOpposite i).closedInterior ∩ (s.faceOpposite j).closedInterior) = 0 := by
  -- the barycentric coordinates `i` and `j` of the points in the intersection are zero
  have key : ∀ p ∈ (s.faceOpposite i).closedInterior ∩ (s.faceOpposite j).closedInterior,
      ∃ w : Fin (n + 1) → ℝ, ∑ k, w k = 1 ∧ (∀ k, w k ∈ Icc (0 : ℝ) 1) ∧ w i = 0 ∧ w j = 0 ∧
        Finset.univ.affineCombination ℝ s.points w = p := by
    rintro p ⟨h1, h2⟩
    obtain ⟨w, hw, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype
      (s.closedInterior_subset_affineSpan
        (s.closedInterior_faceOpposite_subset_closedInterior i h1))
    have h3 := (Simplex.affineCombination_mem_closedInterior_iff hw).1
      (s.closedInterior_faceOpposite_subset_closedInterior i h1)
    rw [Simplex.faceOpposite, Simplex.affineCombination_mem_closedInterior_face_iff_mem_Icc _ _ hw]
      at h1 h2
    exact ⟨w, hw, h3, h1.2 i (by simp), h2.2 j (by simp), rfl⟩
  obtain _ | _ | m := n
  · exact absurd rfl (NeZero.ne 0)
  · refine measure_mono_null (fun p hp ↦ ?_) measure_empty
    obtain ⟨w, hw, -, hi, hj, -⟩ := key p hp
    have h : ∀ k, w k = 0 := fun k ↦ by
      have : k = i ∨ k = j := by omega
      rcases this with rfl | rfl <;> assumption
    simp [h] at hw
  · have hc : ({i, j}ᶜ : Finset (Fin (m + 2 + 1))).card = m + 1 := by
      rw [Finset.card_compl, Finset.card_pair hij, Fintype.card_fin]
      omega
    refine measure_mono_null (t := (s.face hc).closedInterior) (fun p hp ↦ ?_) ?_
    · obtain ⟨w, hw, h1, hi, hj, rfl⟩ := key p hp
      rw [Simplex.affineCombination_mem_closedInterior_face_iff_mem_Icc _ _ hw]
      refine ⟨fun k _ ↦ h1 k, fun k hk ↦ ?_⟩
      have : k = i ∨ k = j := by simpa [or_iff_not_imp_left] using hk
      rcases this with rfl | rfl <;> assumption
    · exact (euclideanHausdorffMeasure_zero_or_top (show m < m + 2 - 1 by omega) _).resolve_right
        (euclideanHausdorffMeasure_closedInterior_ne_top _)

/-- **The surface area of a simplex** of full dimension `n ≥ 1` is the sum of the volumes of its
facets. -/
theorem toReal_surfaceArea_closedInterior {n : ℕ} [NeZero n] (hn : finrank ℝ E = n)
    (s : Simplex ℝ E n) :
    (surfaceArea s.closedInterior).toReal = ∑ i, (s.faceOpposite i).volume := by
  rw [surfaceArea, hn, frontier_closedInterior hn, measure_iUnion₀, tsum_fintype,
    ENNReal.toReal_sum fun i _ ↦ euclideanHausdorffMeasure_closedInterior_ne_top _]
  · simp_rw [Simplex.volume_eq_euclideanHausdorffMeasure_real_closedInterior, measureReal_def]
  · exact fun i j hij ↦ euclideanHausdorffMeasure_facet_inter_facet s hij
  · exact fun i ↦ (s.faceOpposite i).measurableSet_closedInterior.nullMeasurableSet

/-- **The perimeter of a triangle** is the sum of the lengths of its three sides. -/
theorem toReal_surfaceArea_convexHull_triangle (hE : finrank ℝ E = 2) {p q r : E}
    (h : AffineIndependent ℝ ![p, q, r]) :
    (surfaceArea (convexHull ℝ {p, q, r})).toReal = dist p q + dist q r + dist r p := by
  let s : Simplex ℝ E 2 := ⟨![p, q, r], h⟩
  have hs : convexHull ℝ {p, q, r} = s.closedInterior := by
    rw [← s.convexHull_eq_closedInterior]
    congr 1
    ext x
    simp only [s, Matrix.range_cons, Matrix.range_empty, union_empty, mem_insert_iff,
      mem_singleton_iff, mem_union]
  have hv (i : Fin 3) : (s.faceOpposite i).volume =
      dist ((s.faceOpposite i).points 0) ((s.faceOpposite i).points 1) :=
    Simplex.volume_eq_dist (s.faceOpposite i)
  rw [hs, toReal_surfaceArea_closedInterior hE, Fin.sum_univ_three, hv, hv, hv]
  simp only [Simplex.faceOpposite_point_eq_point_succAbove]
  change dist q r + dist p r + dist p q = dist p q + dist q r + dist r p
  rw [dist_comm r p]
  ring

end TopComb.ConvexSurfaceArea
