module

public import TopComb.MotionPlanning.Geometry

@[expose] public section

noncomputable section

open Set Metric Topology
open TopComb.Examples (Sphere)

namespace TopComb.MotionPlanning

/-- Include the boundary sphere in its closed ball. -/
def toDisk {n : ℕ} (x : Sphere n) : Disk n :=
  ⟨x.val, sphere_subset_closedBall x.property⟩

@[simp] theorem toDisk_val {n : ℕ} (x : Sphere n) : (toDisk x).val = x.val := rfl

theorem continuous_toDisk {n : ℕ} : Continuous (@toDisk n) :=
  continuous_subtype_val.subtype_mk _

/-- Project the next sphere to the closed ball by deleting its last coordinate. -/
def projDisk {n : ℕ} (x : Sphere (n + 1)) : Disk n :=
  ⟨initVec x.val, mem_closedBall_zero_iff.mpr <|
    (norm_initVec_le _).trans (mem_sphere_zero_iff_norm.mp x.property).le⟩

@[simp] theorem projDisk_val {n : ℕ} (x : Sphere (n + 1)) :
    (projDisk x).val = initVec x.val := rfl

theorem continuous_projDisk {n : ℕ} : Continuous (@projDisk n) :=
  (continuous_initVec.comp continuous_subtype_val).subtype_mk _

@[simp] theorem toDisk_neg {n : ℕ} (x : Sphere n) : toDisk (-x) = -toDisk x := rfl

@[simp] theorem projDisk_neg {n : ℕ} (x : Sphere (n + 1)) :
    projDisk (-x) = -projDisk x := by
  apply Subtype.ext
  exact initVec_neg _

@[simp] theorem height_neg {n : ℕ} (x : Disk n) : height (-x) = height x := by
  simp [height]

@[simp] theorem upper_neg {n : ℕ} (x : Disk n) : upper (-x) = -lower x := by
  apply Subtype.ext
  change append (initVec (-x.val)) (height (-x)) = -append (initVec x.val) (-height x)
  rw [initVec_neg, height_neg, ← append_neg]
  simp

@[simp] theorem lower_neg {n : ℕ} (x : Disk n) : lower (-x) = -upper x := by
  apply Subtype.ext
  change append (initVec (-x.val)) (-height (-x)) = -append (initVec x.val) (height x)
  rw [initVec_neg, height_neg, append_neg]

@[simp] theorem neg_mem_equator_iff {n : ℕ} (x : Disk n) :
    -x ∈ equator n ↔ x ∈ equator n := by simp [equator]

theorem upper_toDisk_of_equator {n : ℕ} {x : Sphere n} (hx : toDisk x ∈ equator n) :
    upper (toDisk x) = x := by
  apply Subtype.ext
  exact upper_val_of_equator hx

theorem height_toDisk_eq_abs_last {n : ℕ} (x : Sphere n) :
    height (toDisk x) = |x.val (Fin.last n)| := by
  have hn := norm_initVec_sq_add_last_sq x.val
  have hs : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have hh := height_sq (toDisk x)
  simp only [toDisk_val, hs] at hn hh
  nlinarith [height_nonneg (toDisk x), abs_nonneg (x.val (Fin.last n)),
    sq_abs (x.val (Fin.last n))]

theorem upper_toDisk_of_last_nonneg {n : ℕ} {x : Sphere n}
    (hx : 0 ≤ x.val (Fin.last n)) : upper (toDisk x) = x := by
  apply Subtype.ext
  change append (initVec x.val) (height (toDisk x)) = x.val
  rw [height_toDisk_eq_abs_last, abs_of_nonneg hx, append_initVec]

theorem lower_toDisk_of_last_nonpos {n : ℕ} {x : Sphere n}
    (hx : x.val (Fin.last n) ≤ 0) : lower (toDisk x) = x := by
  apply Subtype.ext
  change append (initVec x.val) (-height (toDisk x)) = x.val
  rw [height_toDisk_eq_abs_last, abs_of_nonpos hx, neg_neg, append_initVec]

theorem chordTime_toDisk_of_last_pos {n : ℕ} {x : Sphere n}
    (hx : 0 < x.val (Fin.last n)) : chordTime (toDisk x) = 0 := by
  simp [chordTime, height_toDisk_eq_abs_last, abs_of_pos hx]

theorem chordTime_toDisk_of_last_neg {n : ℕ} {x : Sphere n}
    (hx : x.val (Fin.last n) < 0) : chordTime (toDisk x) = 1 := by
  unfold chordTime
  rw [height_toDisk_eq_abs_last, abs_of_neg hx]
  simp only [toDisk_val]
  apply (div_eq_one_iff_eq (by nlinarith : 2 * -x.val (Fin.last n) ≠ 0)).mpr
  ring

theorem toDisk_mem_equator_iff {n : ℕ} (x : Sphere n) :
    toDisk x ∈ equator n ↔ x.val (Fin.last n) = 0 := by
  simp [equator, height_toDisk_eq_abs_last]

theorem projDisk_norm_lt {n : ℕ} {x : Sphere (n + 1)}
    (hx : x.val (Fin.last (n + 1)) ≠ 0) : ‖(projDisk x).val‖ < 1 := by
  have hn := norm_initVec_sq_add_last_sq x.val
  have hs : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  rw [hs] at hn
  change ‖initVec x.val‖ < 1
  nlinarith [sq_pos_of_ne_zero hx, norm_nonneg (initVec x.val)]

theorem projDisk_norm_eq_one_of_last_zero {n : ℕ} {x : Sphere (n + 1)}
    (hx : x.val (Fin.last (n + 1)) = 0) : ‖(projDisk x).val‖ = 1 := by
  have hn := norm_initVec_sq_add_last_sq x.val
  have hs : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  rw [hs, hx] at hn
  change ‖initVec x.val‖ = 1
  nlinarith [norm_nonneg (initVec x.val)]

/-- On the equator of the next sphere, the projection is on the boundary. -/
def projSphere {n : ℕ} (x : Sphere (n + 1))
    (hx : x.val (Fin.last (n + 1)) = 0) : Sphere n :=
  ⟨initVec x.val, mem_sphere_zero_iff_norm.mpr (projDisk_norm_eq_one_of_last_zero hx)⟩

@[simp] theorem projSphere_val {n : ℕ} (x : Sphere (n + 1))
    (hx : x.val (Fin.last (n + 1)) = 0) :
    (projSphere x hx).val = initVec x.val := rfl

@[simp] theorem toDisk_projSphere {n : ℕ} (x : Sphere (n + 1))
    (hx : x.val (Fin.last (n + 1)) = 0) : toDisk (projSphere x hx) = projDisk x := rfl

theorem not_mem_equator_of_norm_lt {n : ℕ} {x : Disk n} (hx : ‖x.val‖ < 1) :
    x ∉ equator n := by
  have hi := norm_initVec_le x.val
  intro he
  change height x = 0 at he
  have hh := height_sq x
  rw [he] at hh
  nlinarith [norm_nonneg (initVec x.val), norm_nonneg x.val]

theorem projDisk_not_mem_equator {n : ℕ} {x : Sphere (n + 1)}
    (hx : x.val (Fin.last (n + 1)) ≠ 0) : projDisk x ∉ equator n :=
  not_mem_equator_of_norm_lt (projDisk_norm_lt hx)

theorem isPositive_iff_initVec_of_last_zero {n : ℕ} {x : Vec (n + 1)}
    (hx : x (Fin.last n) = 0) : IsPositive x ↔ IsPositive (initVec x) := by
  constructor
  · rintro ⟨i, hi, hiz⟩
    have hilast : i ≠ Fin.last n := by intro heq; simp [heq, hx] at hi
    obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hilast
    exact ⟨j, hi, fun k hk => hiz k.castSucc (by simpa using hk)⟩
  · rintro ⟨i, hi, hiz⟩
    refine ⟨i.castSucc, hi, ?_⟩
    intro j
    refine Fin.lastCases (fun _ => hx) (fun k hk => ?_) j
    exact hiz k (by simpa using hk)

@[simp] theorem projDisk_upper_eq_lower {n : ℕ} (x : Disk (n + 1)) :
    projDisk (upper x) = projDisk (lower x) := by
  apply Subtype.ext
  simp [projDisk, upper, lower]

theorem projDisk_upper_norm_lt {n : ℕ} {x : Disk (n + 1)}
    (hx : x ∉ equator (n + 1)) : ‖(projDisk (upper x)).val‖ < 1 := by
  apply projDisk_norm_lt
  simpa [upper] using (height_mem_Ioc hx).1.ne'

theorem projDisk_lower_norm_lt {n : ℕ} {x : Disk (n + 1)}
    (hx : x ∉ equator (n + 1)) : ‖(projDisk (lower x)).val‖ < 1 := by
  rw [← projDisk_upper_eq_lower]
  exact projDisk_upper_norm_lt hx

theorem sphere_zero_last_ne_zero (x : Sphere 0) : x.val (Fin.last 0) ≠ 0 := by
  intro h
  apply sphere_ne_zero x
  ext i
  have hi : i = Fin.last 0 := by apply Fin.ext; simp
  simpa [hi] using h

theorem sphere_zero_isPositive_iff (x : Sphere 0) :
    IsPositive x.val ↔ 0 < x.val (Fin.last 0) := by
  constructor
  · rintro ⟨i, hi, _⟩
    have hi' : i = Fin.last 0 := by apply Fin.ext; simp
    simpa [hi'] using hi
  · exact isPositive_of_last_pos

end TopComb.MotionPlanning
