module

public import GeodesicComplexity.Defs
public import GeodesicComplexity.Tetrahedron
public import Mathlib.Analysis.Normed.Affine.AddTorsor

@[expose] public section

/-! # Midpoints of tetrahedron geodesics

Two applications of the minimum-distance formula lift the halves of a geodesic to a broken
segment. Equality in the Euclidean triangle inequality identifies its midpoint with the
midpoint of the straight segment to a nearest lift.
-/

noncomputable section

namespace GeodesicComplexity.Tetrahedron

open Set unitInterval

/-- The middle time of a geodesic. -/
def halfTime : I := ⟨1 / 2, by constructor <;> norm_num⟩

/-- The midpoint projected from the development plane. -/
def projectedMidpoint (x y : Plane) : Tetrahedron :=
  mk ((1 / 2 : ℝ) • (x + y))

@[continuity, fun_prop] theorem continuous_projectedMidpoint :
    Continuous (fun z : Plane × Plane => projectedMidpoint z.1 z.2) := by
  unfold projectedMidpoint
  fun_prop

/-- The projection of the Euclidean segment between two lifts. -/
def segment (x z : Plane) : C(I, Tetrahedron) :=
  ⟨fun t => mk (AffineMap.lineMap x z (t : ℝ)), by
    simp only [AffineMap.lineMap_apply_module]
    fun_prop⟩

/-- A straight segment to a nearest lift projects to a geodesic. -/
theorem isGeodesic_segment {x z : Plane} (h : dist (mk x) (mk z) = dist x z) :
    IsGeodesic (segment x z) := by
  have hupper (s t : I) :
      dist (segment x z s) (segment x z t) ≤ dist x z * |(s : ℝ) - t| := by
    change dist (mk (AffineMap.lineMap x z (s : ℝ))) (mk (AffineMap.lineMap x z (t : ℝ))) ≤ _
    exact (dist_mk_le _ _).trans_eq (by
      rw [dist_lineMap_lineMap, Real.dist_eq, mul_comm])
  have hzero : segment x z 0 = mk x := by
    change mk (AffineMap.lineMap x z 0) = mk x
    rw [AffineMap.lineMap_apply_zero]
  have hone : segment x z 1 = mk z := by
    change mk (AffineMap.lineMap x z 1) = mk z
    rw [AffineMap.lineMap_apply_one]
  refine ⟨dist x z, fun s t => ?_⟩
  suffices hordered : ∀ s t : I, s ≤ t →
      dist (segment x z s) (segment x z t) = dist x z * |(s : ℝ) - t| by
    rcases le_total s t with hst | hts
    · exact hordered s t hst
    · rw [dist_comm, hordered t s hts, abs_sub_comm]
  intro s t hst
  refine le_antisymm (hupper s t) ?_
  have hs := hupper 0 s
  have ht := hupper t 1
  have ha : |(s : ℝ) - t| = (t : ℝ) - s := by
    rw [abs_of_nonpos (sub_nonpos.mpr (show (s : ℝ) ≤ (t : ℝ) from hst)), neg_sub]
  rw [hzero] at hs
  rw [hone] at ht
  change dist (mk x) (segment x z s) ≤ dist x z * |0 - (s : ℝ)| at hs
  change dist (segment x z t) (mk z) ≤ dist x z * |(t : ℝ) - 1| at ht
  rw [zero_sub, abs_neg, abs_of_nonneg s.2.1] at hs
  rw [abs_of_nonpos (sub_nonpos.mpr t.2.2), neg_sub] at ht
  have hsum := dist_triangle4 (mk x) (segment x z s) (segment x z t) (mk z)
  rw [h] at hsum
  rw [ha]
  linarith

private theorem eq_half_add_of_dist (x u z : Plane)
    (h : dist x z = dist x u + dist u z) (he : dist x u = dist u z) :
    u = (1 / 2 : ℝ) • (x + z) := by
  by_cases h0 : dist x u = 0
  · have hx := dist_eq_zero.mp h0
    have hz := dist_eq_zero.mp (he.symm.trans h0)
    rw [hx, ← hz, ← two_smul ℝ u, smul_smul]
    norm_num
  · simp only [dist_eq_norm] at h he h0
    have hsum : x - u + (u - z) = x - z := by abel
    have hnorm : ‖x - u + (u - z)‖ = ‖x - u‖ + ‖u - z‖ := by rwa [hsum]
    have hvec := norm_add_eq_iff_real.mp hnorm
    have hsub : x - u = u - z := by
      rw [← he] at hvec
      exact smul_right_injective _ h0 hvec
    calc
      u = (1 / 2 : ℝ) • (u + u) := by rw [← two_smul ℝ u, smul_smul]; norm_num
      _ = (1 / 2 : ℝ) • (x + z) := by
        congr 1
        calc
          u + u = (u - z) + u + z := by abel
          _ = x + z := by rw [← hsub]; abel

private theorem geodesic_half_dist (γ : GX Tetrahedron) :
    dist (γ.1 0) (γ.1 halfTime) = dist (γ.1 0) (γ.1 1) / 2 ∧
    dist (γ.1 halfTime) (γ.1 1) = dist (γ.1 0) (γ.1 1) / 2 := by
  obtain ⟨c, hc⟩ := γ.2
  constructor <;> rw [hc, hc 0 1] <;> norm_num [halfTime, div_eq_mul_inv]

/-- Every geodesic midpoint comes from a straight segment to a nearest lift of its endpoint. -/
theorem exists_nearest_midpoint (γ : GX Tetrahedron) {x y : Plane}
    (h : π γ = (mk x, mk y)) :
    ∃ z, SameOrbit y z ∧ dist x z = dist (mk x) (mk y) ∧
      γ.1 halfTime = projectedMidpoint x z := by
  have h0 : γ.1 0 = mk x := congrArg Prod.fst h
  have h1 : γ.1 1 = mk y := congrArg Prod.snd h
  obtain ⟨a, ha⟩ := mk_surjective (γ.1 halfTime)
  obtain ⟨u, hu, hdu⟩ := exists_dist_eq x a
  have hmu : mk u = γ.1 halfTime := (mk_eq_mk_iff.mpr hu).symm.trans ha
  obtain ⟨z, hz, hdz⟩ := exists_dist_eq u y
  obtain ⟨hleft, hright⟩ := geodesic_half_dist γ
  rw [h0, h1, ← ha, hdu] at hleft
  rw [h0, h1, ← hmu, hdz] at hright
  have hdist : dist x z = dist (mk x) (mk y) := le_antisymm
    (by linarith [dist_triangle x u z]) (dist_mk_le_of_sameOrbit x hz)
  have hm := eq_half_add_of_dist x u z (by linarith) (hleft.trans hright.symm)
  exact ⟨z, hz, hdist, hmu.symm.trans (congrArg mk hm)⟩

end GeodesicComplexity.Tetrahedron
