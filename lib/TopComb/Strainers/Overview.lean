module

public import TopComb.Strainers.AlmostIsometries
public import TopComb.Strainers.Angles
public import TopComb.Strainers.PlaneEstimates
public import TopComb.Strainers.Precompactness

/-!
# Strainers in Alexandrov spaces

Section 10.8 of D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001: `m` pairs of
points `(a i, b i)` in almost opposite and pairwise almost orthogonal directions from a point `p`
form a strainer for `p`. The distances from the points `a i` are then coordinates near `p`, as in
`ℝ^m`. The number `κ` is an arbitrary lower curvature bound, and no result assumes that the space is
locally compact or of finite dimension.

## Definitions

* `pointAngle κ p a b`: the comparison angle at `p` in the plane of curvature `κ`.
* `IsStrainer κ ε p a b`: the points `a i`, `b i` form an `(m, ε)`-strainer for `p`;
  `IsStrained κ m ε p`: there is an `(m, ε)`-strainer for `p`; `IsStrainedPoint κ m p`: the same
  with `ε = 1 / (100 m)`.
* `strainerNumber κ X`, `localStrainerNumber κ x`: the strainer number of a space and at a point.
* `distCoord a`: the distances from the points `a i`, with values in a Euclidean space.

## Main results

* `isOpen_setOf_isStrained`: strained points form an open set; `IsStrainer.eventually`,
  `IsStrainer.exists_forall_abs_sub_lt`: strainers are stable under small changes of the distances,
  also from one space to another one.
* `IsStrainer.eventually_isOpen`: distance coordinates are open near a strained point.
* `IsStrained.improve`: near an `(m, ε)`-strained point there are `(m, ε')`-strained points for all
  `ε' > 0`.
* `IsStrainer.eventually_chart`, `IsStrainedPoint.exists_chart`: distance coordinates of maximal
  strainers are bi-Lipschitz charts; `IsStrainer.eventually_chart_near_one`,
  `IsAlexandrov.exists_chart_near_one`: they are almost isometries for small `ε`.
* `IsAlexandrov.strainerNumber_eq_dimH`, `IsAlexandrov.localStrainerNumber_eq_dimH`: **the Hausdorff
  dimension is the strainer number**; `IsAlexandrov.exists_dimH_eq`: it is an integer or infinite.
* `IsAlexandrov.isOpen_and_dense_isStrained`, `IsAlexandrov.exists_chartedSpace`: in an
  `n`-dimensional space the `(n, ε)`-strained points form an open dense set, and the `n`-strained
  points a manifold.
* `IsAlexandrov.measure_ball_pos`, `IsAlexandrov.measure_ball_lt_top`: the `n`-dimensional volume of
  balls in an `n`-dimensional space is positive and finite;
  `IsAlexandrov.properSpace_of_dimH_ne_top`: finite-dimensional spaces are proper;
  `uniformlyTotallyBounded_of_dimH_le`: a precompact family.
* `isStrained_iff_exists_upperAngle`: strained points in terms of the angles between shortest paths.

## Example

In `ℝⁿ` the points `p + e i` and `p - e i` for the standard basis `e` form an `(n, ε)`-strainer for
`p`, for every `ε > 0` (`isStrainer_euclideanSpace`), and the strainer number is `n`.
-/

public section

open Real Set TauCeti TopComb.LengthSpaces TopComb.AlexandrovSpaces

namespace TopComb.Strainers

/-- The comparison angle for `κ = 0` is right if the theorem of Pythagoras holds. -/
theorem pointAngle_eq_pi_div_two {X : Type*} [MetricSpace X] {p a b : X} (ha : p ≠ a) (hb : p ≠ b)
    (h : dist a b ^ 2 = dist p a ^ 2 + dist p b ^ 2) : pointAngle 0 p a b = π / 2 := by
  have h1 := dist_sq_eq_sub_mul_cos p a b
  have h2 : dist p a * dist p b * cos (pointAngle 0 p a b) = 0 := by linarith
  have h3 := (mul_eq_zero.1 h2).resolve_left
    (mul_pos (dist_pos.2 ha) (dist_pos.2 hb)).ne'
  have h4 : arccos (cos (pointAngle 0 p a b)) = pointAngle 0 p a b :=
    arccos_cos (compAngle_nonneg _ _ _ _) (compAngle_le_pi _ _ _ _)
  rw [← h4, h3, arccos_zero]

/-- **The standard strainer in `ℝⁿ`**: the points `p + e i` and `p - e i`. -/
theorem isStrainer_euclideanSpace {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ℝ} (hε : 0 < ε)
    (p : EuclideanSpace ℝ ι) : IsStrainer 0 ε p (fun i => p + EuclideanSpace.single i 1)
      (fun i => p - EuclideanSpace.single i 1) := by
  have horth {i j : ι} (hij : i ≠ j) (s t : ℝ) (hs : s ≠ 0) (ht : t ≠ 0) :
      pointAngle 0 p (p + s • EuclideanSpace.single i 1) (p + t • EuclideanSpace.single j 1) =
        π / 2 := by
    refine pointAngle_eq_pi_div_two (by simp [hs]) (by simp [ht]) ?_
    rw [dist_add_left, dist_self_add_right, dist_self_add_right, dist_eq_norm,
      @norm_sub_sq ℝ, real_inner_smul_left, real_inner_smul_right,
      EuclideanSpace.inner_single_left]
    simp [hij]
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · rw [pointAngle_eq_pi _ (by simp) (by simp) (by simp [pi_pos])]
    · linarith
    · have h1 : dist (p + EuclideanSpace.single i (1 : ℝ)) (p - EuclideanSpace.single i 1) = 2 := by
        rw [dist_eq_norm, add_sub_sub_cancel, ← two_smul ℝ, norm_smul]
        simp
      rw [h1]
      simp
      norm_num
  · have k (s t : ℝ) (hs : s ≠ 0) (ht : t ≠ 0) := horth hij s t hs ht
    have e (i : ι) : p - EuclideanSpace.single i (1 : ℝ) =
        p + (-1 : ℝ) • EuclideanSpace.single i 1 := by rw [neg_one_smul, sub_eq_add_neg]
    have e' (i : ι) : p + EuclideanSpace.single i (1 : ℝ) =
        p + (1 : ℝ) • EuclideanSpace.single i 1 := by rw [one_smul]
    simp only [e, e']
    constructor <;> rw [k _ _ (by norm_num) (by norm_num)] <;> linarith

/-- Every point of `ℝⁿ` is `(n, ε)`-strained for all `ε > 0`, and the strainer number is `n`. -/
example (n : ℕ) : (∀ (p : EuclideanSpace ℝ (Fin n)) (ε : ℝ), 0 < ε → IsStrained 0 n ε p) ∧
    strainerNumber 0 (EuclideanSpace ℝ (Fin n)) = n := by
  refine ⟨fun p ε hε => ⟨_, _, isStrainer_euclideanSpace hε p⟩, ?_⟩
  have h := IsAlexandrov.strainerNumber_eq_dimH (EuclideanSpace ℝ (Fin n)) 0
  rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin] at h
  exact_mod_cast h

end TopComb.Strainers
