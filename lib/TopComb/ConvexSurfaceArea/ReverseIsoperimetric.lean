module

public import TopComb.Convex.SymmetricBodies
public import TopComb.ConvexSurfaceArea.RegularSimplex
import TopComb.Convex.InscribedEllipsoids
import TopComb.ConvexSurfaceArea.GaugeFormula
import TopComb.ConvexVolume.ContactVolumes

/-!
# The reverse isoperimetric inequality

A convex body of volume one can have arbitrarily large surface area. K. Ball's reverse
isoperimetric inequality says that a suitable affine image does not: every convex body in an
`n`-dimensional Euclidean space has an affine image of volume one whose surface area is at most
that of the regular simplex of volume one, and if the body is symmetric about the origin, then it
has a linear image of volume one whose surface area is at most `2 n`, that of the unit cube.

The affine image is the one in which the inscribed ellipsoid of largest volume is a ball. If this is
the unit ball, then the surface area is at most `n` times the volume `V`, and a dilation to volume
one gives the surface area at most `n V ^ (1 / n)`. The volume `V` is at most that of the regular
simplex, respectively the cube, circumscribed about the unit ball by the theorems of
`TopComb.ConvexVolume.ContactVolumes`.

## Main results

* `TopComb.ConvexSurfaceArea.exists_affineEquiv_surfaceArea_le`: all convex bodies.
* `TopComb.ConvexSurfaceArea.exists_linearEquiv_surfaceArea_le`: symmetric convex bodies.

The surface areas of the regular simplex and of the cube are in
`surfaceArea_closedInterior_of_equilateral` and `surfaceArea_unitCube`.

## References

* K. Ball, *Volume ratios and a reverse isoperimetric inequality*, J. London Math. Soc. 44 (1991),
  351–359
* J. Matoušek, *Lectures on Discrete Geometry*, p. 337
-/

@[expose] public section

open Metric Module MeasureTheory Set
open scoped ENNReal Pointwise

namespace TopComb.ConvexSurfaceArea

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K : Set E}

private theorem volume_univ_of_subsingleton [Subsingleton E] : volume (univ : Set E) = 1 := by
  rw [← (stdOrthonormalBasis ℝ E).volume_parallelepiped]
  exact congrArg volume (Subsingleton.eq_univ_of_nonempty ⟨_, mem_image_of_mem _
    (left_mem_Icc.2 zero_le_one)⟩).symm

/-- **Dilation to volume one.** If a compact convex set `K` in a Euclidean space of dimension
`n ≥ 1` contains the unit ball and has volume at most `V`, then its dilation of volume one has
surface area at most `n V ^ (1 / n)`. -/
theorem exists_smul_volume_eq_one_surfaceArea_le (hn : finrank ℝ E ≠ 0) (hK : Convex ℝ K)
    (hKc : IsCompact K) (hB : closedBall (0 : E) 1 ⊆ K) {V : ℝ} (hV : 0 ≤ V)
    (hKV : volume K ≤ ENNReal.ofReal V) :
    ∃ c : ℝ, 0 < c ∧ volume (c • K) = 1 ∧
      surfaceArea (c • K) ≤ ENNReal.ofReal (finrank ℝ E * V ^ (1 / finrank ℝ E : ℝ)) := by
  set n := finrank ℝ E
  have hfin : volume K ≠ ∞ := hKc.measure_ne_top
  have hpos : 0 < volume K := (measure_ball_pos volume (0 : E) one_pos).trans_le
    (measure_mono (ball_subset_closedBall.trans hB))
  set v := (volume K).toReal
  have hv : 0 < v := ENNReal.toReal_pos hpos.ne' hfin
  have hvK : volume K = ENNReal.ofReal v := (ENNReal.ofReal_toReal hfin).symm
  have hvV : v ≤ V := (ENNReal.ofReal_le_ofReal_iff hV).1 (hvK ▸ hKV)
  set a := v ^ (1 / n : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos hv _
  have han : a ^ n = v := by
    change (v ^ (1 / n : ℝ)) ^ n = v
    rw [one_div, Real.rpow_inv_natCast_pow hv.le hn]
  refine ⟨a⁻¹, inv_pos.2 ha, ?_, ?_⟩
  · rw [Measure.addHaar_smul, abs_of_pos (by positivity), hvK, ← ENNReal.ofReal_mul (by positivity),
      inv_pow, han, inv_mul_cancel₀ hv.ne', ENNReal.ofReal_one]
  · have h1 := ofReal_mul_surfaceArea_le_finrank_mul_volume hK one_pos
      (ball_subset_closedBall.trans hB)
    rw [ENNReal.ofReal_one, one_mul] at h1
    rw [surfaceArea_smul (inv_ne_zero ha.ne'), Real.eNorm_eq_ofReal (by positivity),
      ← ENNReal.ofReal_pow (by positivity)]
    refine (mul_le_mul_right h1 _).trans ?_
    rw [hvK, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : a⁻¹ ^ (n - 1) * (n * v) = n * a := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [← han, hm, Nat.succ_sub_one, pow_succ, inv_pow]
      field_simp
    change a⁻¹ ^ (n - 1) * (n * v) ≤ n * V ^ (1 / n : ℝ)
    rw [h2]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hv.le hvV (by positivity)) (by positivity)

/-- **The reverse isoperimetric inequality for symmetric convex bodies** (K. Ball). Every symmetric
convex body in an `n`-dimensional Euclidean space has a linear image of volume one with surface area
at most `2 n`, the surface area of the unit cube, see `surfaceArea_unitCube`. -/
theorem exists_linearEquiv_surfaceArea_le (hK : IsSymmetricBody K) :
    ∃ A : E ≃ₗ[ℝ] E, volume (A '' K) = 1 ∧ surfaceArea (A '' K) ≤ 2 * finrank ℝ E := by
  rcases eq_or_ne (finrank ℝ E) 0 with hn | hn
  · have : Subsingleton E := finrank_zero_iff.1 hn
    obtain ⟨x, hx⟩ := hK.interior_nonempty
    have h1 : K = univ := Subsingleton.eq_univ_of_nonempty ⟨x, interior_subset hx⟩
    refine ⟨LinearEquiv.refl ℝ E, ?_, by simp [h1, surfaceArea]⟩
    simp [h1, volume_univ_of_subsingleton]
  obtain ⟨S, hS⟩ := exists_isMaxInscribedEllipsoid hK.isCompact hK.interior_nonempty
  obtain ⟨c, T, rfl⟩ := hS.isEllipsoid
  obtain rfl := hS.center_eq_zero hK.convex hK.isCompact hK.neg_mem
  obtain ⟨m, u, w, h⟩ := hS.exists_isContactDecomposition hK.convex hK.isCompact
  set K' := (fun x ↦ 0 + T x) ⁻¹' K
  have hK' : K' = T.symm '' K := by
    ext x
    simp [K', ContinuousLinearEquiv.image_symm_eq_preimage]
  have hconv : Convex ℝ K' := convex_preimage_add_map hK.convex 0 (T : E →L[ℝ] E)
  have hB : closedBall (0 : E) 1 ⊆ K' := closedBall_subset_preimage_iff.2 hS.subset
  have hV := h.volume_le_two_pow hconv
    (fun x hx ↦ by simpa [K'] using hK.neg_mem _ hx) hB
  obtain ⟨a, ha, h1, h2⟩ := exists_smul_volume_eq_one_surfaceArea_le hn hconv
    (isCompact_preimage_add_map hK.isCompact 0 T) hB (V := 2 ^ finrank ℝ E) (by positivity)
    (by rwa [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat])
  refine ⟨T.symm.toLinearEquiv.trans (LinearEquiv.smulOfNeZero ℝ E a ha.ne'), ?_⟩
  have h3 : T.symm.toLinearEquiv.trans (LinearEquiv.smulOfNeZero ℝ E a ha.ne') '' K = a • K' := by
    rw [hK', ← image_smul, image_image]
    rfl
  rw [h3]
  refine ⟨h1, h2.trans_eq ?_⟩
  rw [one_div, Real.pow_rpow_inv_natCast zero_le_two hn, mul_comm, ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]

/-- **The reverse isoperimetric inequality** (K. Ball). Every convex body in an `n`-dimensional
Euclidean space has an affine image of volume one with surface area at most
`n ^ (3 / 2) (n + 1) ^ ((n + 1) / (2 n)) / (n !) ^ (1 / n)`, the surface area of the regular simplex
of volume one, see `surfaceArea_closedInterior_of_equilateral`. -/
theorem exists_affineEquiv_surfaceArea_le (hK : Convex ℝ K) (hKc : IsCompact K)
    (hi : (interior K).Nonempty) :
    ∃ f : E ≃ᵃ[ℝ] E, volume (f '' K) = 1 ∧
      surfaceArea (f '' K) ≤ ENNReal.ofReal (regularSimplexSurfaceArea (finrank ℝ E)) := by
  rcases eq_or_ne (finrank ℝ E) 0 with hn | hn
  · have : Subsingleton E := finrank_zero_iff.1 hn
    obtain ⟨x, hx⟩ := hi
    have h1 : K = univ := Subsingleton.eq_univ_of_nonempty ⟨x, interior_subset hx⟩
    refine ⟨AffineEquiv.refl ℝ E, ?_, by simp [h1, surfaceArea]⟩
    simp [h1, volume_univ_of_subsingleton]
  obtain ⟨S, hS⟩ := exists_isMaxInscribedEllipsoid hKc hi
  obtain ⟨c, T, rfl⟩ := hS.isEllipsoid
  obtain ⟨m, u, w, h⟩ := hS.exists_isContactDecomposition hK hKc
  set K' := (fun x ↦ c + T x) ⁻¹' K
  have hK' : K' = (fun x ↦ T.symm (x - c)) '' K := by
    ext x
    refine ⟨fun hx ↦ ⟨c + T x, hx, by simp⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    simpa [K'] using hy
  have hconv : Convex ℝ K' := convex_preimage_add_map hK c (T : E →L[ℝ] E)
  have hcomp : IsCompact K' := isCompact_preimage_add_map hKc c T
  have hB : closedBall (0 : E) 1 ⊆ K' := closedBall_subset_preimage_iff.2 hS.subset
  have h0 := regularSimplexVolume_pos (finrank ℝ E)
  obtain ⟨a, ha, h1, h2⟩ := exists_smul_volume_eq_one_surfaceArea_le hn hconv hcomp hB
    (by positivity) (h.volume_le_regularSimplexVolume hn hconv hcomp hB)
  refine ⟨(AffineEquiv.constVAdd ℝ E (-c)).trans
    (T.symm.toLinearEquiv.trans (LinearEquiv.smulOfNeZero ℝ E a ha.ne')).toAffineEquiv, ?_⟩
  have h3 : (AffineEquiv.constVAdd ℝ E (-c)).trans
      (T.symm.toLinearEquiv.trans (LinearEquiv.smulOfNeZero ℝ E a ha.ne')).toAffineEquiv '' K =
        a • K' := by
    rw [hK', ← image_smul, image_image]
    refine image_congr fun x _ ↦ ?_
    change a • T.symm (-c + x) = a • T.symm (x - c)
    rw [neg_add_eq_sub]
  rw [h3, regularSimplexSurfaceArea_eq hn]
  exact ⟨h1, h2⟩

end TopComb.ConvexSurfaceArea
