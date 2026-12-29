module

public import TopComb.CubeSlicing.BallIntegralInequality
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.Euclidean.Volume.Measure
import TopComb.CubeSlicing.SliceAverages
import Mathlib.MeasureTheory.Function.SpecialFunctions.Sinc
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Ball's theorem on hyperplane sections of the cube

Every section of the unit cube `[0, 1]^n` by a hyperplane has `(n - 1)`-dimensional volume at most
`√2`, and for `n ≥ 2` the section by `x_0 + x_1 = 1` has volume `√2`.

Let `u` be a unit normal vector. By `TopComb.CubeSlicing.volume_slice_le_of_forall_heatKernel` it is
enough to bound the averages of heat kernels in the direction `u` over the cube.

* If some coordinate has `|u_i| ≥ 1/√2`, then integration over `x_i` gives the bound
  `1 / |u_i| ≤ √2`.
* Otherwise the averages are at most `∫ ∏ |sinc (π u_i ξ)| dξ`. Hölder's inequality with the
  exponents `1 / u_i² ≥ 2`, whose reciprocals have the sum one, and Ball's integral inequality give
  the bound `∏ √2^(u_i²) = √2`.

## Main results

* `TopComb.CubeSlicing.lintegral_prod_sinc_le`: the bound `√2` for the integral of the product.
* `TopComb.CubeSlicing.euclideanHausdorffMeasure_cube_inter_hyperplane_le`: Ball's theorem.
* `TopComb.CubeSlicing.volume_centeredCube_section_le`: the same for linear subspaces and the cube
  `[-1/2, 1/2]^n`, with the volume of the subspace.
* `TopComb.CubeSlicing.euclideanHausdorffMeasure_cube_inter_diagonal`: a section of volume `√2`.

## References

* K. Ball, *Cube slicing in ℝⁿ*, Proc. Amer. Math. Soc. 97 (1986), 465–473
* J. Matoušek, *Lectures on Discrete Geometry*, Section 13.1, p. 313
-/

@[expose] public section

open MeasureTheory Set Real Filter Module
open scoped ENNReal Topology RealInnerProductSpace

namespace TopComb.CubeSlicing

/-! ### Hölder's inequality -/

private theorem lintegral_sinc_factor_le {c : ℝ} (h0 : c ≠ 0) (hc : |c| ≤ 1 / √2) :
    ∫⁻ ξ, ENNReal.ofReal (|sinc (π * (c * ξ))| ^ (1 / c ^ 2)) ≤ ENNReal.ofReal √2 := by
  have hc0 : 0 < |c| := abs_pos.2 h0
  have hs2 : 0 < √2 := by positivity
  have h2 : c ^ 2 ≤ 1 / 2 := by
    rw [← sq_abs]
    calc |c| ^ 2 ≤ (1 / √2) ^ 2 := by gcongr
      _ = 1 / 2 := by rw [div_pow, sq_sqrt two_pos.le, one_pow]
  have hp : 2 ≤ 1 / c ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h3 : ∫⁻ ξ, ENNReal.ofReal (|sinc (π * (c * ξ))| ^ (1 / c ^ 2)) =
      ∫⁻ ξ, ENNReal.ofReal (|sinc (π * ξ)| ^ (1 / c ^ 2)) ∂(volume.map (c * ·)) :=
    (lintegral_map (f := fun ξ ↦ ENNReal.ofReal (|sinc (π * ξ)| ^ (1 / c ^ 2))) (by fun_prop)
      (measurable_const_mul c)).symm
  rw [h3, Real.map_volume_mul_left h0, lintegral_smul_measure, smul_eq_mul, abs_inv]
  refine (mul_le_mul' le_rfl (lintegral_abs_sinc_rpow_le hp)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity), show 2 / (1 / c ^ 2) = c ^ 2 * 2 by field_simp,
    sqrt_mul (sq_nonneg c), sqrt_sq_eq_abs, ← mul_assoc, inv_mul_cancel₀ hc0.ne', one_mul]

/-- If `∑ c_i² = 1` and `|c_i| ≤ 1/√2` for all `i`, then the integral of `∏ |sinc (π c_i ξ)|` is at
most `√2`. -/
theorem lintegral_prod_sinc_le {n : ℕ} {c : Fin n → ℝ} (h1 : ∑ i, c i ^ 2 = 1)
    (hc : ∀ i, |c i| ≤ 1 / √2) :
    ∫⁻ ξ, ∏ i, ENNReal.ofReal |sinc (π * (c i * ξ))| ≤ ENNReal.ofReal √2 := by
  classical
  set S : Finset (Fin n) := {i | c i ≠ 0} with hS
  have hSc (i : Fin n) (hi : i ∉ S) : c i = 0 := by simpa [hS] using hi
  have hSc' (i : Fin n) (hi : i ∈ S) : c i ≠ 0 := by simpa [hS] using hi
  have hsum : ∑ i ∈ S, c i ^ 2 = 1 := by
    rw [← h1]
    exact Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by rw [hSc i hi]; norm_num
  have h2 (ξ : ℝ) : ∏ i, ENNReal.ofReal |sinc (π * (c i * ξ))| =
      ∏ i ∈ S, ENNReal.ofReal (|sinc (π * (c i * ξ))| ^ (1 / c i ^ 2)) ^ (c i ^ 2) := by
    rw [← Finset.prod_subset (Finset.subset_univ S) fun i _ hi ↦ by rw [hSc i hi]; simp]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have h3 : c i ^ 2 ≠ 0 := pow_ne_zero 2 (hSc' i hi)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (sq_nonneg _), ← rpow_mul (abs_nonneg _),
      one_div_mul_cancel h3, rpow_one]
  simp only [h2]
  refine (ENNReal.lintegral_prod_norm_pow_le S (fun i _ ↦ Measurable.aemeasurable (by fun_prop))
    hsum fun i _ ↦ sq_nonneg _).trans ?_
  calc _ ≤ ∏ i ∈ S, ENNReal.ofReal √2 ^ (c i ^ 2) :=
        Finset.prod_le_prod fun i hi ↦ ENNReal.rpow_le_rpow
          (lintegral_sinc_factor_le (hSc' i hi) (hc i)) (sq_nonneg _)
    _ = _ := by
        simp only [ENNReal.ofReal_rpow_of_nonneg (sqrt_nonneg 2) (sq_nonneg _)]
        rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ by positivity,
          ← rpow_sum_of_nonneg (sqrt_nonneg 2) fun i _ ↦ sq_nonneg _, hsum, rpow_one]

/-! ### The centred cube -/

variable {n : ℕ}

private theorem heatKernel_average_le {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {b : ℝ}
    (hb : 0 < b) (s : ℝ) :
    ∫⁻ x in {x : EuclideanSpace ℝ (Fin n) | x.ofLp ∈ centeredCube n},
      ENNReal.ofReal (heatKernel b (⟪u, x⟫ - s)) ≤ ENNReal.ofReal √2 := by
  have h1 : ∑ i, u i ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hu, one_pow]
  have hm : MeasurableSet (centeredCube n) := .univ_pi fun _ ↦ measurableSet_Icc
  have h2 : ∫⁻ x in {x : EuclideanSpace ℝ (Fin n) | x.ofLp ∈ centeredCube n},
      ENNReal.ofReal (heatKernel b (⟪u, x⟫ - s)) =
      ∫⁻ x in centeredCube n, ENNReal.ofReal (heatKernel b (∑ j, u j * x j - s)) := by
    rw [← (PiLp.volume_preserving_ofLp (Fin n)).setLIntegral_comp_preimage hm
      (by fun_prop)]
    refine lintegral_congr fun x ↦ ?_
    simp [PiLp.inner_apply, mul_comm]
  rw [h2]
  by_cases h : ∃ i, 1 / √2 < |u i|
  · obtain ⟨i, hi⟩ := h
    have hi0 : 0 < |u i| := lt_trans (by positivity) hi
    refine (lintegral_heatKernel_le_inv hb _ s (abs_pos.1 hi0)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [inv_le_comm₀ hi0 (by positivity), ← one_div]
    exact hi.le
  · push Not at h
    exact (lintegral_heatKernel_le_lintegral_prod_sinc hb _ s).trans (lintegral_prod_sinc_le h1 h)

private theorem convex_cube : Convex ℝ {x : EuclideanSpace ℝ (Fin n) | x.ofLp ∈ centeredCube n} :=
  (convex_pi fun _ _ ↦ convex_Icc _ _).is_linear_preimage
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap.isLinear

private theorem centered_slice_le {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (t : ℝ) :
    μHE[n - 1] ({x : EuclideanSpace ℝ (Fin n) | x.ofLp ∈ centeredCube n} ∩ {x | ⟪x, u⟫ = t}) ≤
      ENNReal.ofReal √2 := by
  set K := {x : EuclideanSpace ℝ (Fin n) | x.ofLp ∈ centeredCube n} with hK
  have hKm : MeasurableSet K :=
    (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp)
      (.univ_pi fun _ ↦ measurableSet_Icc)
  obtain ⟨p, hp, hpt⟩ : ∃ p ∈ K, ⟪u, p⟫ ≠ t := by
    by_cases ht : t = 0
    · refine ⟨(1 / 2 : ℝ) • u, fun i _ ↦ ?_, ?_⟩
      · have h1 : |u i| ≤ 1 := by simpa [hu] using PiLp.norm_apply_le u i
        rw [abs_le] at h1
        simp only [PiLp.smul_apply, smul_eq_mul]
        constructor <;> linarith
      · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hu, ht]
        norm_num
    · refine ⟨0, fun i _ ↦ ?_, by rw [inner_zero_right]; exact fun h ↦ ht h.symm⟩
      simp only [PiLp.zero_apply]
      constructor <;> norm_num
  have h1 := volume_slice_le_of_forall_heatKernel convex_cube hKm hu
    (fun b s hb ↦ heatKernel_average_le hu hb s) hp hpt
  have h2 := TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq hu t
  rw [finrank_euclideanSpace, Fintype.card_fin] at h2
  rw [← Measure.restrict_apply hKm, h2, Measure.map_apply (by fun_prop) hKm]
  refine le_trans (le_of_eq ?_) h1
  congr 1
  ext y
  rw [mem_preimage, add_comm]
  rfl

/-- Every section of the cube `[-1/2, 1/2]^n` by a linear subspace of dimension `n - 1` has volume
at most `√2`. -/
theorem volume_centeredCube_section_le {L : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hL : finrank ℝ L + 1 = n) :
    volume {x : L | (x : EuclideanSpace ℝ (Fin n)).ofLp ∈ centeredCube n} ≤ ENNReal.ofReal √2 := by
  have h1 : finrank ℝ Lᗮ = 1 := by
    have := L.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace, Fintype.card_fin] at this
    omega
  obtain ⟨u, hu, hu0⟩ := Lᗮ.exists_mem_ne_zero_of_ne_bot fun h ↦ by
    rw [h, finrank_bot] at h1
    exact zero_ne_one h1
  rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume,
    ← isometry_subtype_coe.euclideanHausdorffMeasure_image, show finrank ℝ L = n - 1 by omega]
  refine (measure_mono ?_).trans (centered_slice_le (norm_smul_inv_norm (𝕜 := ℝ) hu0) 0)
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨hx, ?_⟩
  rw [mem_ofPred_eq, real_inner_smul_right, (Submodule.mem_orthogonal _ _).1 hu _ x.2, mul_zero]

/-! ### Ball's theorem -/

/-- **Ball's theorem on sections of the cube.** Every section of the unit cube `[0, 1]^n` by a
hyperplane `⟪u, x⟫ = t`, `u ≠ 0`, has `(n - 1)`-dimensional volume at most `√2`. -/
theorem euclideanHausdorffMeasure_cube_inter_hyperplane_le {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ≠ 0) (t : ℝ) :
    μHE[n - 1] ({x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Icc (0 : ℝ) 1} ∩ {x | ⟪u, x⟫ = t}) ≤
      ENNReal.ofReal √2 := by
  have hu0 : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  set v : EuclideanSpace ℝ (Fin n) := ‖u‖⁻¹ • u with hv
  have hv1 : ‖v‖ = 1 := by rw [hv, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu0]
  set c : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ) with hc
  have hset : {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Icc (0 : ℝ) 1} ∩ {x | ⟪u, x⟫ = t} =
      (IsometryEquiv.addRight c) '' ({x : EuclideanSpace ℝ (Fin n) | x.ofLp ∈ centeredCube n} ∩
        {x | ⟪x, v⟫ = ‖u‖⁻¹ * t - ⟪c, v⟫}) := by
    rw [← IsometryEquiv.preimage_symm]
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, IsometryEquiv.addRight_symm,
      IsometryEquiv.addRight_apply, inner_add_left, inner_neg_left, centeredCube, mem_univ_pi]
    refine and_congr (forall_congr' fun i ↦ ?_) ?_
    · simp only [PiLp.add_apply, PiLp.neg_apply, hc, mem_Icc]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    · rw [hv, real_inner_smul_right, real_inner_smul_right, real_inner_comm u x,
        ← sub_eq_add_neg, sub_left_inj]
      exact (mul_right_inj' (inv_ne_zero hu0)).symm
  rw [hset, (IsometryEquiv.addRight c).isometry.euclideanHausdorffMeasure_image]
  exact centered_slice_le hv1 _

/-- **Ball's theorem on sections of the cube**, for hyperplanes given as affine subspaces. -/
theorem euclideanHausdorffMeasure_cube_inter_affineSubspace_le
    {H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} (hH : finrank ℝ H.direction + 1 = n) :
    μHE[n - 1] ({x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Icc (0 : ℝ) 1} ∩ H) ≤
      ENNReal.ofReal √2 := by
  rcases (H : Set (EuclideanSpace ℝ (Fin n))).eq_empty_or_nonempty with h | ⟨p, hp⟩
  · simp [h]
  have h1 : finrank ℝ H.directionᗮ = 1 := by
    have := H.direction.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace, Fintype.card_fin] at this
    omega
  obtain ⟨u, hu, hu0⟩ := H.directionᗮ.exists_mem_ne_zero_of_ne_bot fun h ↦ by
    rw [h, finrank_bot] at h1
    exact zero_ne_one h1
  refine (measure_mono (inter_subset_inter_right _ fun x hx ↦ ?_)).trans
    (euclideanHausdorffMeasure_cube_inter_hyperplane_le hu0 ⟪u, p⟫)
  have h2 := (Submodule.mem_orthogonal' _ _).1 hu _ (AffineSubspace.vsub_mem_direction hx hp)
  rw [vsub_eq_sub, inner_sub_right, sub_eq_zero] at h2
  exact h2

/-! ### A section of volume `√2` -/

/-- The isometry `y ↦ (y_0 / √2, 1 - y_0 / √2, y_1, …, y_m)`. -/
private noncomputable def diagonalMap (m : ℕ) (y : EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin (m + 2)) :=
  WithLp.toLp 2 (Fin.cons (y 0 / √2) (Fin.cons (1 - y 0 / √2) fun j ↦ y j.succ))

private theorem isometry_diagonalMap (m : ℕ) : Isometry (diagonalMap m) := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  congr 1
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ (n := m)]
  simp only [diagonalMap, Real.dist_eq, sq_abs, Fin.cons_zero, Fin.cons_succ]
  rw [← add_assoc]
  congr 1
  have h : √2 ^ 2 = 2 := sq_sqrt two_pos.le
  field_simp
  rw [h]
  ring

/-- **Ball's bound is attained.** In dimension `m + 2` the section of the unit cube by the
hyperplane `x_0 + x_1 = 1` has volume `√2`. -/
theorem euclideanHausdorffMeasure_cube_inter_diagonal (m : ℕ) :
    μHE[m + 1] ({x : EuclideanSpace ℝ (Fin (m + 2)) | ∀ i, x i ∈ Icc (0 : ℝ) 1} ∩
      {x | x 0 + x 1 = 1}) = ENNReal.ofReal √2 := by
  have hs : 0 < √2 := by positivity
  refine le_antisymm ?_ ?_
  · have h := euclideanHausdorffMeasure_cube_inter_hyperplane_le (n := m + 2)
      (u := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1) (fun h ↦ by
        simpa using congrArg (fun x : EuclideanSpace ℝ (Fin (m + 2)) ↦ x 0) h) 1
    simpa [inner_add_left, EuclideanSpace.inner_single_left] using h
  · set B : Set (Fin (m + 1) → ℝ) := univ.pi (Fin.cons (Icc 0 √2) fun _ ↦ Icc 0 1) with hB
    have hBm : MeasurableSet B := .univ_pi fun i ↦ by
      refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [measurableSet_Icc]
    have h1 : μHE[m + 1] (WithLp.ofLp ⁻¹' B : Set (EuclideanSpace ℝ (Fin (m + 1)))) =
        ENNReal.ofReal √2 := by
      rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
        (PiLp.volume_preserving_ofLp (Fin (m + 1))).measure_preimage
          hBm.nullMeasurableSet, hB, volume_pi_pi, Fin.prod_univ_succ]
      simp
    rw [← h1, ← (isometry_diagonalMap m).euclideanHausdorffMeasure_image]
    refine measure_mono ?_
    rintro _ ⟨y, hy, rfl⟩
    have h0 : y 0 ∈ Icc 0 √2 := by simpa using hy 0 (mem_univ _)
    have h2 (j : Fin m) : y j.succ ∈ Icc (0 : ℝ) 1 := by simpa using hy j.succ (mem_univ _)
    have h3 : 0 ≤ y 0 / √2 := div_nonneg h0.1 hs.le
    have h4 : y 0 / √2 ≤ 1 := (div_le_one hs).2 h0.2
    refine ⟨fun i ↦ ?_, ?_⟩
    · refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ ?_) j) i
      · simpa [diagonalMap] using ⟨h3, h4⟩
      · simpa [diagonalMap] using ⟨h4, h3⟩
      · simpa [diagonalMap] using h2 k
    · change y 0 / √2 + (1 - y 0 / √2) = 1
      ring

end TopComb.CubeSlicing
