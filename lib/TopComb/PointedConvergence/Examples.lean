module

public import TopComb.PointedConvergence.Cones

/-!
# Examples for pointed convergence

* `not_tendsto_closedBall_example`: spaces with two points at distance `1 + 1 / (n + 1)` converge to
  a space with two points at distance `1`, but closed balls of radius `1` in them do not converge to
  a closed ball of radius `1` of the limit. So the limit has to be a length space in the theorem on
  the convergence of balls.
* `FivePointSpace`: a space with five points, in which the balls of every radius about two points
  are isometric, but no isometry of the space sends the first point to the second. So convergence of
  balls does not imply pointed convergence.
* `tendstoPointed_two_points_apart`: spaces with two points at distance `n` converge to a point as
  pointed spaces, but not for the Gromov–Hausdorff distance. So the bound of the diameters is needed
  in `TendstoPointed.tendsto_correspondenceEGHDist`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Exercises 8.1.2, 8.1.4 and
  8.1.5
-/

@[expose] public section

open Filter Metric Set Topology TopComb.MetricConvergence
open scoped ENNReal

namespace TopComb.PointedConvergence

/-! ### Two points -/

/-- The subspace `{0, 1}` of the real line. -/
abbrev TwoPointSpace : Type := ({0, 1} : Set ℝ)

namespace TwoPointSpace

/-- The point `0`. -/
def zero : TwoPointSpace := ⟨0, by simp⟩

/-- The point `1`. -/
def one : TwoPointSpace := ⟨1, by simp⟩

theorem dist_zero_one : dist zero one = 1 := by
  rw [Subtype.dist_eq, Real.dist_eq]
  simp [zero, one]

theorem dist_eq_one {x y : TwoPointSpace} (h : x ≠ y) : dist x y = 1 := by
  obtain ⟨x, rfl | rfl⟩ := x <;> obtain ⟨y, rfl | rfl⟩ := y
  · exact absurd rfl h
  · exact dist_zero_one
  · rw [dist_comm]
    exact dist_zero_one
  · exact absurd rfl h

theorem dist_le_one (x y : TwoPointSpace) : dist x y ≤ 1 := by
  by_cases h : x = y
  · rw [h, dist_self]
    exact zero_le_one
  · exact (dist_eq_one h).le

end TwoPointSpace

open TwoPointSpace

/-- In the space with two points at distance `c > 1` the closed balls of radius `1` have one
point. -/
theorem subsingleton_closedBall_scaledSpace {c : ℝ} (hc : 1 < c) (x : ScaledSpace c TwoPointSpace) :
    (closedBall x 1).Subsingleton := by
  have key (a : ScaledSpace c TwoPointSpace) (ha : a ∈ closedBall x 1) : a = x := by
    by_contra hne
    rw [mem_closedBall, dist_scaledSpace, dist_eq_one ((toScaled c).symm.injective.ne hne),
      mul_one, abs_of_pos (by linarith)] at ha
    linarith
  exact fun a ha b hb ↦ (key a ha).trans (key b hb).symm

theorem isApproxIsometry_toScaled_symm {c : ℝ} (hc : 0 ≤ c) :
    IsApproxIsometry c (toScaled (1 + c) : TwoPointSpace ≃ _).symm := by
  refine (toScaled _).symm.surjective.isApproxIsometry hc
    ((toScaled _).surjective.forall.2 fun a ↦ (toScaled _).surjective.forall.2 fun b ↦ ?_)
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, dist_toScaled,
    abs_of_nonneg (by linarith : 0 ≤ 1 + c), abs_sub_comm, add_mul, one_mul,
    add_sub_cancel_left, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right hc (dist_le_one a b)

/-- **Closed balls need not converge.** The compact spaces with two points at distance
`1 + 1 / (n + 1)` converge to the space with two points at distance `1`, but no sequence of closed
balls of radius `1` in them converges to a closed ball of radius `1` of the limit (D. Burago, Y.
Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 8.1.4). -/
theorem not_tendsto_closedBall_example :
    Tendsto (fun n : ℕ ↦ correspondenceEGHDist
      (ScaledSpace (1 + 1 / ((n : ℝ) + 1)) TwoPointSpace) TwoPointSpace) atTop (𝓝 0) ∧
    ∀ (x : ∀ n : ℕ, ScaledSpace (1 + 1 / ((n : ℝ) + 1)) TwoPointSpace) (y : TwoPointSpace),
      ¬ Tendsto (fun n : ℕ ↦ correspondenceEGHDist (closedBall (x n) 1) (closedBall y 1)) atTop
        (𝓝 0) := by
  refine ⟨?_, fun x y h ↦ ?_⟩
  · exact tendsto_correspondenceEGHDist_of_isApproxIsometry
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (.of_forall fun n ↦ ⟨_, isApproxIsometry_toScaled_symm (by positivity)⟩)
  · have h1 (n : ℕ) : ediam (univ : Set (closedBall (x n) 1)) = 0 :=
      have := (subsingleton_closedBall_scaledSpace
        (lt_add_of_pos_right 1 (by positivity)) (x n)).coe_sort
      ediam_subsingleton subsingleton_univ
    have h2 : 1 ≤ ediam (univ : Set (closedBall y 1)) := by
      have h3 := edist_le_ediam_of_mem
        (mem_univ (⟨zero, dist_le_one _ _⟩ : closedBall y 1))
        (mem_univ (⟨one, dist_le_one _ _⟩ : closedBall y 1))
      rwa [Subtype.edist_eq, edist_dist, dist_zero_one, ENNReal.ofReal_one] at h3
    obtain ⟨n, hn⟩ := (h.eventually_lt_const (u := 2⁻¹) (by simp)).exists
    have h3 := h2.trans (ediam_le_ediam_add_correspondenceEGHDist (X := closedBall y 1)
      (Y := closedBall (x n) 1))
    rw [h1, zero_add, correspondenceEGHDist_comm] at h3
    have h4 := ENNReal.mul_lt_mul_right (two_ne_zero) ENNReal.ofNat_ne_top hn
    rw [ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top] at h4
    exact h3.not_gt h4

/-- **The bound of the diameters.** The spaces with two points at distance `n + 1` converge to a
space with one point as pointed spaces, but not for the Gromov–Hausdorff distance (compare D.
Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 8.1.2 (1)). -/
theorem tendstoPointed_two_points_apart :
    TendstoPointed (fun n : ℕ ↦ toScaled ((n : ℝ) + 1) zero) atTop PUnit.unit.{1} ∧
    ¬ Tendsto (fun n : ℕ ↦ correspondenceEGHDist (ScaledSpace ((n : ℝ) + 1) TwoPointSpace)
      PUnit.{1}) atTop (𝓝 0) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · have h1 : IsTangentCone zero PUnit.unit.{1} := by
      have hs : ({zero} : Set TwoPointSpace) ∈ 𝓝 zero :=
        Metric.mem_nhds_iff.2 ⟨1, one_pos, fun x hx ↦ by
          by_contra hne
          exact (mem_ball.1 hx).ne (dist_eq_one hne)⟩
      refine (isTangentCone_subtype_iff (mem_singleton zero) hs).1 fun r ε hε ↦
        .of_forall fun c ↦ ⟨fun _ ↦ PUnit.unit.{1}, rfl, fun x _ x' _ ↦ ?_, fun y hy ↦
          ⟨toScaled c ⟨zero, rfl⟩, mem_closedBall_self ?_, ?_⟩⟩
      · rw [Subsingleton.elim x x']
        simpa using hε.le
      · have : (0 : ℝ) ≤ r - ε := dist_nonneg.trans (mem_closedBall.1 hy)
        linarith
      · change dist PUnit.unit.{1} PUnit.unit.{1} ≤ ε
        rw [dist_self]
        exact hε.le
    exact h1.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  · obtain ⟨n, hn⟩ := (h.eventually_lt_const (u := 2⁻¹) (by simp)).exists
    have h1 : 1 ≤ ediam (univ : Set (ScaledSpace ((n : ℝ) + 1) TwoPointSpace)) := by
      refine le_trans ?_ (edist_le_ediam_of_mem (mem_univ (toScaled _ zero))
        (mem_univ (toScaled _ one)))
      rw [edist_dist, dist_toScaled, dist_zero_one, mul_one, abs_of_pos (by positivity)]
      exact ENNReal.one_le_ofReal.2 (by linarith [n.cast_nonneg (α := ℝ)])
    have h2 := h1.trans (ediam_le_ediam_add_correspondenceEGHDist (Y := PUnit.{1}))
    rw [ediam_subsingleton subsingleton_univ, zero_add] at h2
    have h3 := ENNReal.mul_lt_mul_right (two_ne_zero) ENNReal.ofNat_ne_top hn
    rw [ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top] at h3
    exact h2.not_gt h3

/-! ### Five points -/

/-- A space with five points `0, 1, 2, 3, 4`. The distance of two different points is `1` if their
numbers differ by `1`, and otherwise `2`. -/
def FivePointSpace : Type := Fin 5

namespace FivePointSpace

/-- The distance as a natural number. -/
def natDist (i j : Fin 5) : ℕ :=
  if i = j then 0 else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then 1 else 2

/-- The point with the number `i`. -/
def pt (i : Fin 5) : FivePointSpace := i

noncomputable instance : MetricSpace FivePointSpace where
  dist i j := (natDist i j : ℝ)
  dist_self i := by
    have : ∀ i, natDist i i = 0 := by decide
    exact_mod_cast this i
  dist_comm i j := by
    have : ∀ i j, natDist i j = natDist j i := by decide
    exact_mod_cast this i j
  dist_triangle i j k := by
    have : ∀ i j k, natDist i k ≤ natDist i j + natDist j k := by decide
    exact_mod_cast this i j k
  eq_of_dist_eq_zero {i j} h := by
    have : ∀ i j, natDist i j = 0 → i = j := by decide
    exact this i j (Nat.cast_eq_zero.1 h)

theorem dist_pt (i j : Fin 5) : dist (pt i) (pt j) = (natDist i j : ℝ) := rfl

theorem dist_eq_one_iff (i j : FivePointSpace) : dist i j = 1 ↔ natDist i j = 1 := Nat.cast_eq_one

instance : Fintype FivePointSpace := inferInstanceAs (Fintype (Fin 5))

instance : DecidableEq FivePointSpace := inferInstanceAs (DecidableEq (Fin 5))

/-- The permutation `i ↦ i + 1` of the points, modulo `5`. -/
def shift : FivePointSpace ≃ FivePointSpace :=
  (Equiv.addRight (1 : Fin 5) : Fin 5 ≃ Fin 5)

/-- The balls of every radius about the points `1` and `2` are isometric. -/
theorem nonempty_isometryEquiv_ball (r : ℝ) : Nonempty (ball (pt 1) r ≃ᵢ ball (pt 2) r) := by
  by_cases hr : r ≤ 2
  · have h1 : ∀ a, natDist (shift a) 2 = natDist a 1 := by decide
    have h2 : ∀ a b, natDist a 1 < 2 → natDist b 1 < 2 →
        natDist (shift a) (shift b) = natDist a b := by decide
    have h3 (a : ball (pt 1) r) : natDist a.1 1 < 2 := by
      have h : (natDist a.1 1 : ℝ) < r := a.2
      exact_mod_cast h.trans_le hr
    refine ⟨⟨shift.subtypeEquiv fun a ↦ ?_, Isometry.of_dist_eq fun a b ↦ ?_⟩⟩
    · change (natDist a 1 : ℝ) < r ↔ (natDist (shift a) 2 : ℝ) < r
      rw [h1]
    · exact congrArg Nat.cast (h2 a.1 b.1 (h3 a) (h3 b))
  · have h (i : Fin 5) : ball (pt i) r = univ := by
      refine eq_univ_of_forall fun a ↦ ?_
      have h1 : ∀ a i, natDist a i ≤ 2 := by decide
      have h2 : (natDist a i : ℝ) ≤ 2 := by exact_mod_cast h1 a i
      exact h2.trans_lt (not_le.1 hr)
    rw [h, h]
    exact ⟨.refl _⟩

/-- No isometry of the space sends the point `1` to the point `2`. -/
theorem not_pointedIsometric : ¬ PointedIsometric (pt 1) (pt 2) := by
  rintro ⟨e, he⟩
  -- the only point at distance `1` from the point `0` is the point `1`
  have h1 : ∀ a, natDist 0 a = 1 → a = 1 := by decide
  have h2 : ∀ b, natDist b 2 = 1 → ∃ c, natDist b c = 1 ∧ c ≠ 2 := by decide
  have h3 : dist (e (pt 0)) (pt 2) = 1 := by
    rw [← he, e.dist_eq, dist_eq_one_iff]
    decide
  obtain ⟨c, hc, hc2⟩ := h2 (e (pt 0)) ((dist_eq_one_iff _ _).1 h3)
  have h4 : dist (pt 0) (e.symm (pt c)) = 1 := by
    rw [← e.dist_eq, e.apply_symm_apply, dist_eq_one_iff]
    exact hc
  have h5 : e.symm (pt c) = pt 1 := h1 _ ((dist_eq_one_iff _ _).1 h4)
  exact hc2 (show pt c = pt 2 by rw [← he, ← h5, e.apply_symm_apply])

/-- **Convergence of balls does not imply pointed convergence.** The constant sequence of the space
with the point `2` does not converge to the space with the point `1`, although the balls of every
radius converge to each other (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Exercise 8.1.5). -/
theorem not_tendstoPointed_example :
    ¬ TendstoPointed (fun _ : ℕ ↦ pt 2) atTop (pt 1) ∧
    ∀ r, Tendsto (fun _ : ℕ ↦ correspondenceEGHDist (ball (pt 2) r) (ball (pt 1) r)) atTop
      (𝓝 0) := by
  refine ⟨fun h ↦ not_pointedIsometric (h.pointedIsometric (tendstoPointed_const _ _)),
    fun r ↦ ?_⟩
  obtain ⟨e⟩ := nonempty_isometryEquiv_ball r
  have h := e.symm.isApproxIsometry.correspondenceEGHDist_le
  simp only [mul_zero, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at h
  rw [h]
  exact tendsto_const_nhds

end FivePointSpace

end TopComb.PointedConvergence
