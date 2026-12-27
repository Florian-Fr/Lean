module

public import TopComb.Convex.Ellipsoids
public import Mathlib.LinearAlgebra.AffineSpace.Basis

/-!
# Simplices and cubes between two homothetic ellipsoids

The ratios in John's lemma cannot be improved. If an `n`-dimensional simplex `Δ` lies between an
ellipsoid `S` and the image of `S` under a homothety with ratio `t ≥ 0` from the centre of `S`, then
`t ≥ n`. If the cube `[-1, 1]ⁿ` lies between two such ellipsoids, then `t ≥ √n`.

For the simplex let `λᵢ` be the barycentric coordinates. A vertex is `vᵢ = c + t T xᵢ` with
`‖xᵢ‖ ≤ 1`, and `λᵢ ≥ 0` holds at the point `c - T xᵢ` of `S`. Hence `1 = λᵢ(vᵢ) ≤ (1 + t) λᵢ(c)`,
and the sum over the `n + 1` vertices is `n + 1 ≤ 1 + t`. This argument needs only that `S` is
symmetric about `c`. For the cube, some vertex `σ` satisfies `‖T⁻¹ (σ - c)‖² ≥ ∑ ‖T⁻¹ eᵢ‖²` by the
parallelogram law, and `S` can only lie in the cube if `‖T⁻¹ eᵢ‖ ≥ 1`.

## Main results

* `TopComb.le_of_affineEllipsoid_subset_simplex_subset`: the bound for simplices.
* `TopComb.sqrt_le_of_affineEllipsoid_subset_cube_subset`: the bound for the cube.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Section 13.4, p. 325
-/

public section

open Module Set Metric
open scoped RealInnerProductSpace

namespace TopComb

section Simplex

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The ratio `n` for simplices.** If an `n`-dimensional simplex contains the (possibly
degenerate) ellipsoid `c + T(B)` and lies in `c + t T(B)`, then `t ≥ n`. See J. Matoušek, *Lectures
on Discrete Geometry*, p. 325. -/
theorem le_of_affineEllipsoid_subset_simplex_subset {n : ℕ} (b : AffineBasis (Fin (n + 1)) ℝ E)
    {c : E} {T : V →L[ℝ] E} {t : ℝ} (ht : 0 ≤ t)
    (h1 : affineEllipsoid c T ⊆ convexHull ℝ (range b))
    (h2 : convexHull ℝ (range b) ⊆ affineEllipsoid c (t • T)) : (n : ℝ) ≤ t := by
  have key (i) : 1 ≤ (1 + t) * b.coord i c := by
    obtain ⟨x, hx, hxb⟩ := mem_affineEllipsoid.1 (h2 (subset_convexHull ℝ _ (mem_range_self i)))
    have h3 : c + T (-x) ∈ convexHull ℝ (range b) :=
      affineEllipsoid_subset_iff.1 h1 (-x) (by rwa [norm_neg])
    rw [b.convexHull_eq_nonneg_coord] at h3
    have h4 : 0 ≤ b.coord i (c + T (-x)) := h3 i
    have h5 (v : E) : b.coord i (c + v) = (b.coord i).linear v + b.coord i c := by
      rw [add_comm c v]
      exact (b.coord i).map_vadd c v
    have h6 := b.coord_apply_eq i
    rw [← hxb, h5, _root_.smul_apply, map_smul, smul_eq_mul] at h6
    rw [h5, map_neg, map_neg] at h4
    nlinarith
  have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ key i
  rw [← Finset.mul_sum, b.sum_coord_apply_eq_one] at h3
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Nat.cast_add, Nat.cast_one] at h3
  linarith

end Simplex

section Cube

variable {ι : Type*} [Fintype ι]

/-- Among the sums `w + ∑ ± vᵢ` one has a square norm of at least `‖w‖² + ∑ ‖vᵢ‖²`. -/
theorem exists_sign_norm_sq_le {κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset κ) (v : κ → E) (w : E) : ∃ σ : κ → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) ∧
      ‖w‖ ^ 2 + ∑ i ∈ s, ‖v i‖ ^ 2 ≤ ‖w + ∑ i ∈ s, σ i • v i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, by simp⟩
  | insert j s hj ih =>
    obtain ⟨σ, hσ, h⟩ := ih
    set z := w + ∑ i ∈ s, σ i • v i with hz
    have hsum (ε : ℝ) : w + ∑ i ∈ insert j s, Function.update σ j ε i • v i = z + ε • v j := by
      rw [Finset.sum_insert hj, Function.update_self, hz, add_comm (ε • v j), ← add_assoc]
      congr 2
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]
    have hupd {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (i) :
        Function.update σ j ε i = 1 ∨ Function.update σ j ε i = -1 := by
      rcases eq_or_ne i j with rfl | hij
      · simpa using hε
      · simpa [Function.update_of_ne hij] using hσ i
    have hpar := parallelogram_law_with_norm ℝ z (v j)
    rw [Finset.sum_insert hj]
    rcases le_total (‖z - v j‖) (‖z + v j‖) with h1 | h1
    · refine ⟨Function.update σ j 1, hupd (Or.inl rfl), ?_⟩
      rw [hsum, one_smul]
      nlinarith [norm_nonneg (z - v j)]
    · refine ⟨Function.update σ j (-1), hupd (Or.inr rfl), ?_⟩
      rw [hsum, neg_one_smul, ← sub_eq_add_neg]
      nlinarith [norm_nonneg (z + v j)]

/-- **The ratio `√n` for the cube.** If the cube `[-1, 1]ⁿ` contains the ellipsoid `c + T(B)` and
lies in `c + t T(B)` for some `t ≥ 0`, then `t ≥ √n`. The centre `c` is arbitrary. See J. Matoušek,
*Lectures on Discrete Geometry*, p. 325. -/
theorem sqrt_le_of_affineEllipsoid_subset_cube_subset {c : EuclideanSpace ℝ ι}
    {T : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι} {t : ℝ} (ht : 0 ≤ t)
    (h1 : affineEllipsoid c (T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) ⊆
      {x | ∀ i, |x i| ≤ 1})
    (h2 : {x : EuclideanSpace ℝ ι | ∀ i, |x i| ≤ 1} ⊆
      affineEllipsoid c (t • (T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι))) :
    √(Fintype.card ι) ≤ t := by
  classical
  let e : ι → EuclideanSpace ℝ ι := fun i ↦ EuclideanSpace.single i 1
  -- The vectors `T⁻¹ eᵢ` have norm at least `1`, since `T` maps short vectors to the cube.
  have he (i : ι) : 1 ≤ ‖T.symm (e i)‖ := by
    by_contra! hlt
    set v := T.symm (e i)
    have hv0 : 0 < ‖v‖ := by
      refine norm_pos_iff.2 fun h ↦ ?_
      have h3 : e i = 0 := T.symm.injective (h.trans (map_zero T.symm).symm)
      have h4 := congrArg (fun x : EuclideanSpace ℝ ι ↦ x i) h3
      simp [e] at h4
    have hTv : T v = e i := T.apply_symm_apply _
    have h3 (s : ℝ) (hs : |s| = ‖v‖⁻¹) : |c i + s| ≤ 1 := by
      have h4 := affineEllipsoid_subset_iff.1 h1 (s • v) (by
        rw [norm_smul, Real.norm_eq_abs, hs, inv_mul_cancel₀ hv0.ne']) i
      rw [ContinuousLinearEquiv.coe_coe, map_smul, hTv] at h4
      simpa [e] using h4
    have h4 : 1 < ‖v‖⁻¹ := (one_lt_inv₀ hv0).2 hlt
    have h5 := abs_le.1 (h3 ‖v‖⁻¹ (abs_of_pos (inv_pos.2 hv0)))
    have h6 := abs_le.1 (h3 (-‖v‖⁻¹) (by rw [abs_neg, abs_of_pos (inv_pos.2 hv0)]))
    linarith [h5.2, h6.1]
  obtain ⟨σ, hσ, h⟩ := exists_sign_norm_sq_le Finset.univ (fun i ↦ T.symm (e i)) (-T.symm c)
  let p : EuclideanSpace ℝ ι := ∑ i, σ i • e i
  have hp (i : ι) : p i = σ i := by simp [p, e, Finset.sum_apply, Pi.single_apply]
  have hpc : p ∈ {x : EuclideanSpace ℝ ι | ∀ i, |x i| ≤ 1} := fun i ↦ by
    rw [hp]
    rcases hσ i with h | h <;> simp [h]
  obtain ⟨x, hx, hxp⟩ := mem_affineEllipsoid.1 (h2 hpc)
  have h3 : -T.symm c + ∑ i, σ i • T.symm (e i) = t • x := by
    have h4 : T.symm p = ∑ i, σ i • T.symm (e i) := by simp [p]
    rw [← h4, ← hxp]
    simp
  rw [h3, norm_smul, Real.norm_of_nonneg ht] at h
  have h4 : (Fintype.card ι : ℝ) ≤ ∑ i, ‖T.symm (e i)‖ ^ 2 := by
    have h5 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ one_le_pow₀ (he i) (n := 2)
    simpa using h5
  refine Real.sqrt_le_iff.2 ⟨ht, ?_⟩
  have h5 : (t * ‖x‖) ^ 2 ≤ t ^ 2 :=
    pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right ht hx) 2
  nlinarith [sq_nonneg ‖-T.symm c‖]

end Cube

end TopComb
