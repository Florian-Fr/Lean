module

public import TopComb.GroupTheory.RotationGroup.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The prescribed square in the unit sphere

The four corners from Theorem 1 of hexagon:2610.00484v1 have height `1 / √7`.
Two corners differing in one sign have squared distance `12/7`, and the diagonals
have squared length `24/7`.
-/

@[expose] public section

noncomputable section

open Matrix TopComb.RotationGroup

namespace TopComb.SphereTable

open Real

/-- Three-dimensional Euclidean space. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- Distance of the plane of the square from the center. -/
def height : ℝ := 1 / √7

theorem height_sq : height^2 = 1/7 := by
  rw [height, div_pow, Real.sq_sqrt (by norm_num), one_pow]

theorem height_pos : 0 < height := by unfold height; positivity

/-- A signed coordinate before the height scaling. -/
def offset (i : Bool) : ℝ := if i then √3 else -√3

theorem offset_sq (i : Bool) : (offset i)^2 = 3 := by
  cases i <;> simp [offset]

/-- The points `(±√3, ±√3, 1) / √7`. -/
def corner (i j : Bool) : Space :=
  WithLp.toLp 2 ![height * offset i, height * offset j, height]

/-- The vertex set of the prescribed square. -/
def Q : Set Space := Set.range fun p : Bool × Bool => corner p.1 p.2

theorem corner_mem (i j : Bool) : corner i j ∈ Q := ⟨(i,j), rfl⟩

theorem norm_corner (i j : Bool) : ‖corner i j‖ = 1 := by
  have h : ‖corner i j‖^2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [corner, mul_pow, height_sq, offset_sq]
    norm_num
  nlinarith [norm_nonneg (corner i j)]

theorem square_on_sphere : Q ⊆ Metric.sphere 0 1 := by
  rintro _ ⟨⟨i,j⟩,rfl⟩
  simpa [Metric.mem_sphere] using norm_corner i j

private theorem offset_dist (i j : Bool) :
    (height * offset i - height * offset j)^2 = if i = j then 0 else 12/7 := by
  rw [← mul_sub, mul_pow, height_sq]
  cases i <;> cases j <;> simp [offset] <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

/-- All six pair distances, including the two diagonals. -/
theorem corner_dist_sq (i j k l : Bool) :
    dist (corner i j) (corner k l) ^ 2 =
      (if i = k then 0 else 12/7) + (if j = l then 0 else 12/7) := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp [corner, offset_dist]

theorem card_Q : Q.ncard = 4 := by
  have hi : Function.Injective (fun p : Bool × Bool => corner p.1 p.2) := by
    rintro ⟨i,j⟩ ⟨k,l⟩ (he : corner i j = corner k l)
    have h := corner_dist_sq i j k l
    rw [he, dist_self] at h
    split_ifs at h <;> first | exact Prod.ext (by assumption) (by assumption) | norm_num at h
  rw [Q, Set.ncard_range_of_injective hi]
  simp

/-- A rotated vertex belongs to the same unit sphere. -/
theorem rotated_on_sphere (R : SO3) (x : Space) (hx : x ∈ Q) :
    R.val.toEuclideanLin x ∈ Metric.sphere 0 1 := by
  have h : ‖R.val.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [sq]
    exact RotationGroup.dotProduct_mulVec_mulVec R x.ofLp x.ofLp
  have hn : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using square_on_sphere hx
  rw [Metric.mem_sphere, dist_zero_right]
  nlinarith [norm_nonneg (R.val.toEuclideanLin x)]

end TopComb.SphereTable
