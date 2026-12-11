module

public import TopComb.MotionPlanning.GeometryExtra

@[expose] public section

/-!
# First-coordinate identities

The vertical projections used by the induction preserve the first coordinate
in all steps starting at the circle. The exceptional equator of a ball lies
on its boundary.
-/

noncomputable section

open Set Metric Topology
open TopComb.Examples (Sphere)

namespace TopComb.MotionPlanning

@[simp] theorem initVec_zero {n : ℕ} (x : Vec (n + 2)) :
    initVec x 0 = x 0 := rfl

@[simp] theorem upper_zero {n : ℕ} (x : Disk (n + 1)) :
    (upper x).val 0 = x.val 0 := by
  exact append_castSucc (initVec x.val) (height x) (0 : Fin (n + 1))

@[simp] theorem lower_zero {n : ℕ} (x : Disk (n + 1)) :
    (lower x).val 0 = x.val 0 := by
  exact append_castSucc (initVec x.val) (-height x) (0 : Fin (n + 1))

@[simp] theorem projDisk_zero {n : ℕ} (x : Sphere (n + 1)) :
    (projDisk x).val 0 = x.val 0 := rfl

theorem disk_norm_eq_one_of_equator {n : ℕ} {x : Disk n} (hx : x ∈ equator n) :
    ‖x.val‖ = 1 := by
  have hu := (upper x).property
  rw [upper_val_of_equator hx] at hu
  exact mem_sphere_zero_iff_norm.mp hu

theorem last_zero_of_projDisk_equator {n : ℕ} {x : Sphere (n + 1)}
    (hx : projDisk x ∈ equator n) : x.val (Fin.last (n + 1)) = 0 := by
  by_contra hn
  exact projDisk_not_mem_equator hn hx

theorem upper_projDisk_positive {n : ℕ} {x : Sphere (n + 1)}
    (hx : IsPositive x.val) : IsPositive (upper (projDisk x)).val := by
  by_cases he : projDisk x ∈ equator n
  · rw [upper_val_of_equator he]
    exact (isPositive_iff_initVec_of_last_zero (last_zero_of_projDisk_equator he)).mp hx
  · exact upper_positive he

end TopComb.MotionPlanning
