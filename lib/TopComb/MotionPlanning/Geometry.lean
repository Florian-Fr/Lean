module

public import TopComb.Index.Antipodal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Tactic

@[expose] public section

/-!
# Euclidean geometry for lifted motion planning

The positive half of a sphere is selected by its last nonzero coordinate.
For a point of a closed ball, the vertical projections to the boundary are
obtained by adjoining `±sqrt (1 - ‖initVec‖²)`. The positive square root also
provides a continuous admissible window width, including dimension zero.
The sphere is the library's `Examples.Sphere n` (`Index/Antipodal.lean`).
-/

noncomputable section

open Set Metric Topology
open TopComb.Examples (Sphere)

namespace TopComb.MotionPlanning

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Disk (n : ℕ) := closedBall (0 : Vec (n + 1)) 1

/-- Definition 3.4: the last nonzero coordinate is positive. -/
def IsPositive {n : ℕ} (x : Vec n) : Prop :=
  ∃ i, 0 < x i ∧ ∀ j, i < j → x j = 0

theorem IsPositive.not_neg {n : ℕ} {x : Vec n} (hx : IsPositive x) :
    ¬ IsPositive (-x) := by
  rintro ⟨j, hj, hjzero⟩
  obtain ⟨i, hi, hizero⟩ := hx
  rcases lt_trichotomy i j with h | rfl | h
  · simp [hizero j h] at hj
  · simpa using (not_lt_of_ge hi.le : ¬ x i < 0)
      (by simpa using hj)
  · have hz : x i = 0 := by simpa using hjzero i h
    simp [hz] at hi

theorem isPositive_or_neg {n : ℕ} {x : Vec n} (hx : x ≠ 0) :
    IsPositive x ∨ IsPositive (-x) := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter fun i => x i ≠ 0
  have hs : s.Nonempty := by
    by_contra h
    apply hx
    ext i
    have hi : i ∉ s := by simp [Finset.not_nonempty_iff_eq_empty.mp h]
    simpa [s] using hi
  let i := s.max' hs
  have hi : x i ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem s hs)).2
  have hmax : ∀ j, i < j → x j = 0 := by
    intro j hj
    by_contra hz
    have hjmem : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hz⟩
    exact (not_le_of_gt hj) (Finset.le_max' s j hjmem)
  rcases hi.lt_or_gt with hi | hi
  · exact Or.inr ⟨i, by simpa using hi, fun j hj => by simp [hmax j hj]⟩
  · exact Or.inl ⟨i, hi, hmax⟩

theorem isPositive_neg_iff {n : ℕ} {x : Vec n} (hx : x ≠ 0) :
    IsPositive (-x) ↔ ¬ IsPositive x := by
  constructor
  · intro h h'; exact h'.not_neg h
  · intro h; exact (isPositive_or_neg hx).resolve_left h

theorem isPositive_of_last_pos {n : ℕ} {x : Vec (n + 1)}
    (h : 0 < x (Fin.last n)) : IsPositive x :=
  ⟨Fin.last n, h, fun j hj => False.elim (not_lt_of_ge (Fin.le_last j) hj)⟩

theorem IsPositive.last_nonneg {n : ℕ} {x : Vec (n + 1)} (h : IsPositive x) :
    0 ≤ x (Fin.last n) := by
  obtain ⟨i, hi, hz⟩ := h
  rcases (Fin.le_last i).eq_or_lt with rfl | hlt
  · exact hi.le
  · rw [hz _ hlt]

theorem sphere_ne_zero {n : ℕ} (x : Sphere n) : (x : Vec (n + 1)) ≠ 0 := by
  have h : ‖(x : Vec (n + 1))‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  intro hzero
  simp [hzero] at h

theorem sphere_positive_or_neg {n : ℕ} (x : Sphere n) :
    IsPositive (x : Vec (n + 1)) ∨ IsPositive (-x : Sphere n).val := by
  exact isPositive_or_neg (sphere_ne_zero x)

/-- Delete the last coordinate. -/
def initVec {n : ℕ} (x : Vec (n + 1)) : Vec n :=
  WithLp.toLp 2 (fun i => x i.castSucc)

/-- Adjoin a last coordinate. -/
def append {n : ℕ} (x : Vec n) (a : ℝ) : Vec (n + 1) :=
  WithLp.toLp 2 (Fin.snoc (fun i => x i) a)

@[simp] theorem initVec_apply {n : ℕ} (x : Vec (n + 1)) (i : Fin n) :
    initVec x i = x i.castSucc := rfl

@[simp] theorem append_castSucc {n : ℕ} (x : Vec n) (a : ℝ) (i : Fin n) :
    append x a i.castSucc = x i := by simp [append]

@[simp] theorem append_last {n : ℕ} (x : Vec n) (a : ℝ) :
    append x a (Fin.last n) = a := by simp [append]

@[simp] theorem initVec_append {n : ℕ} (x : Vec n) (a : ℝ) :
    initVec (append x a) = x := by ext i; simp

@[simp] theorem append_initVec {n : ℕ} (x : Vec (n + 1)) :
    append (initVec x) (x (Fin.last n)) = x := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

@[simp] theorem initVec_neg {n : ℕ} (x : Vec (n + 1)) : initVec (-x) = -initVec x := by
  ext i; rfl

@[simp] theorem append_neg {n : ℕ} (x : Vec n) (a : ℝ) :
    append (-x) (-a) = -append x a := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

@[fun_prop] theorem continuous_initVec {n : ℕ} : Continuous (@initVec n) :=
  (PiLp.continuous_toLp _ _).comp (continuous_pi fun _ => PiLp.continuous_apply _ _ _)

theorem continuous_append {n : ℕ} : Continuous (fun p : Vec n × ℝ => append p.1 p.2) := by
  apply (PiLp.continuous_toLp _ _).comp
  refine continuous_pi fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [append] using (continuous_snd : Continuous (fun p : Vec n × ℝ => p.2))
  · simpa [append, Function.comp_def] using (PiLp.continuous_apply _ _ j).comp
      (continuous_fst : Continuous (fun p : Vec n × ℝ => p.1))

theorem norm_initVec_sq_add_last_sq {n : ℕ} (x : Vec (n + 1)) :
    ‖initVec x‖ ^ 2 + (x (Fin.last n)) ^ 2 = ‖x‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, initVec_apply, Fin.sum_univ_castSucc]

theorem norm_append_sq {n : ℕ} (x : Vec n) (a : ℝ) :
    ‖append x a‖ ^ 2 = ‖x‖ ^ 2 + a ^ 2 := by
  simpa using (norm_initVec_sq_add_last_sq (append x a)).symm

theorem norm_initVec_le {n : ℕ} (x : Vec (n + 1)) : ‖initVec x‖ ≤ ‖x‖ := by
  nlinarith [norm_initVec_sq_add_last_sq x, sq_nonneg (x (Fin.last n)),
    norm_nonneg x, norm_nonneg (initVec x)]

/-- The height of the upper endpoint of the vertical chord through a ball point.
It is also the window width used in the extension argument. -/
def height {n : ℕ} (x : Disk n) : ℝ := Real.sqrt (1 - ‖initVec x.val‖ ^ 2)

theorem disk_norm_le {n : ℕ} (x : Disk n) : ‖x.val‖ ≤ 1 :=
  mem_closedBall_zero_iff.mp x.property

theorem initVec_disk_norm_le {n : ℕ} (x : Disk n) : ‖initVec x.val‖ ≤ 1 :=
  (norm_initVec_le _).trans (disk_norm_le x)

theorem height_sq {n : ℕ} (x : Disk n) : height x ^ 2 = 1 - ‖initVec x.val‖ ^ 2 := by
  unfold height
  exact Real.sq_sqrt (by nlinarith [initVec_disk_norm_le x, norm_nonneg (initVec x.val)])

theorem height_nonneg {n : ℕ} (x : Disk n) : 0 ≤ height x := Real.sqrt_nonneg _

theorem height_le_one {n : ℕ} (x : Disk n) : height x ≤ 1 := by
  nlinarith [height_sq x, height_nonneg x, sq_nonneg ‖initVec x.val‖]

theorem abs_last_le_height {n : ℕ} (x : Disk n) : |x.val (Fin.last n)| ≤ height x := by
  have hn := norm_initVec_sq_add_last_sq x.val
  have hb := disk_norm_le x
  have hh := height_sq x
  have ha := sq_abs (x.val (Fin.last n))
  nlinarith [height_nonneg x, norm_nonneg x.val, abs_nonneg (x.val (Fin.last n))]

theorem continuous_height {n : ℕ} : Continuous (@height n) := by
  unfold height
  fun_prop

def equator (n : ℕ) : Set (Disk n) := {x | height x = 0}

theorem isClosed_equator (n : ℕ) : IsClosed (equator n) :=
  isClosed_eq continuous_height continuous_const

theorem height_mem_Ioc {n : ℕ} {x : Disk n} (hx : x ∉ equator n) :
    height x ∈ Ioc (0 : ℝ) 1 :=
  ⟨lt_of_le_of_ne (height_nonneg x) (Ne.symm hx), height_le_one x⟩

theorem last_zero_of_equator {n : ℕ} {x : Disk n} (hx : x ∈ equator n) :
    x.val (Fin.last n) = 0 := by
  have h := abs_last_le_height x
  change height x = 0 at hx
  rw [hx] at h
  exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))

def upper {n : ℕ} (x : Disk n) : Sphere n :=
  ⟨append (initVec x.val) (height x), mem_sphere_zero_iff_norm.mpr (by
    have h := norm_append_sq (initVec x.val) (height x)
    have hh := height_sq x
    nlinarith [norm_nonneg (append (initVec x.val) (height x))])⟩

def lower {n : ℕ} (x : Disk n) : Sphere n :=
  ⟨append (initVec x.val) (-height x), mem_sphere_zero_iff_norm.mpr (by
    have h := norm_append_sq (initVec x.val) (-height x)
    have hh := height_sq x
    nlinarith [norm_nonneg (append (initVec x.val) (-height x))])⟩

theorem continuous_upper {n : ℕ} : Continuous (@upper n) := by
  apply Continuous.subtype_mk
  exact continuous_append.comp
    ((continuous_initVec.comp continuous_subtype_val).prodMk continuous_height)

theorem continuous_lower {n : ℕ} : Continuous (@lower n) := by
  apply Continuous.subtype_mk
  exact continuous_append.comp
    ((continuous_initVec.comp continuous_subtype_val).prodMk continuous_height.neg)

theorem upper_eq_lower_of_equator {n : ℕ} {x : Disk n} (hx : x ∈ equator n) :
    upper x = lower x := by
  change height x = 0 at hx
  apply Subtype.ext
  simp [upper, lower, hx]

theorem upper_val_of_equator {n : ℕ} {x : Disk n} (hx : x ∈ equator n) :
    (upper x).val = x.val := by
  change append (initVec x.val) (height x) = x.val
  change height x = 0 at hx
  rw [hx, ← last_zero_of_equator hx, append_initVec]

theorem upper_positive {n : ℕ} {x : Disk n} (hx : x ∉ equator n) :
    IsPositive (upper x).val :=
  isPositive_of_last_pos (by simpa [upper] using (height_mem_Ioc hx).1)

/-- Position along the vertical chord, from its upper to its lower endpoint. -/
def chordTime {n : ℕ} (x : Disk n) : ℝ :=
  (height x - x.val (Fin.last n)) / (2 * height x)

theorem chordTime_mem_Icc {n : ℕ} {x : Disk n} (hx : x ∉ equator n) :
    chordTime x ∈ Icc (0 : ℝ) 1 := by
  have hh := (height_mem_Ioc hx).1
  have hl := abs_le.mp (abs_last_le_height x)
  constructor
  · exact div_nonneg (sub_nonneg.mpr hl.2) (by positivity)
  · apply (div_le_one (by positivity : 0 < 2 * height x)).mpr
    linarith

theorem continuousOn_chordTime {n : ℕ} : ContinuousOn (@chordTime n) (equator n)ᶜ := by
  apply ContinuousOn.div
  · exact continuous_height.continuousOn.sub
      ((PiLp.continuous_apply _ _ _).comp continuous_subtype_val).continuousOn
  · exact (continuous_const.mul continuous_height).continuousOn
  · intro x hx
    exact mul_ne_zero (by norm_num) hx

end TopComb.MotionPlanning
