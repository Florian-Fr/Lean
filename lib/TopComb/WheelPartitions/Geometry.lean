module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-!
# Parabolic wheels

A polygon inscribed in the parabola has side equations read off from
consecutive parameters. Scaling their affine equations to value one on
the side gives the radial decomposition of the plane from an interior point.
-/

@[expose] public section

noncomputable section

open Set

namespace TopComb.WheelPartitions

/-- Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The closing side and the consecutive chords. -/
abbrev Edge (m : ℕ) := Option (Fin m)

/-- The center region and the outer cells. -/
abbrev Label (m : ℕ) := Option (Edge m)

/-- Data of a polygon with `m` lower edges and one closing edge. The
parabola is translated to put its point of height `H` on the vertical
axis at height `b`. The dilation factor is `r`. -/
structure Frame (m : ℕ) where
  /-- Parameters of the consecutive vertices. -/
  t : ℕ → ℝ
  /-- Half-width. -/
  w : ℝ
  /-- Height of the interior point before translation. -/
  H : ℝ
  /-- Height of the interior point after translation. -/
  b : ℝ
  /-- Dilation about the interior point. -/
  r : ℝ

namespace Frame

variable {m : ℕ} (F : Frame m)

/-- Strictly ordered parameters and a center above each lower side
and below the closing side. -/
structure Valid : Prop where
  size : 2 ≤ m
  start : F.t 0 = -F.w
  finish : F.t m = F.w
  inc : ∀ i j, i < j → j ≤ m → F.t i < F.t j
  lower : ∀ i, i < m → 0 < F.H + F.t i * F.t (i + 1)
  upper : F.H < F.w ^ 2
  pos : 0 < F.r

/-- Center of dilation. -/
def hub : Plane := !₂[0, F.b]

/-- Scaled point of parameter `u` on the parabola. -/
def pt (u : ℝ) : Plane := !₂[F.r * u, F.b + F.r * (u ^ 2 - F.H)]

/-- Vertices in counterclockwise order. -/
def vertex (i : Fin (m + 1)) := F.pt (F.t i)

/-- Lower abscissa of a chord before scaling. -/
def lo : Edge m → ℝ
  | none => -F.w
  | some i => F.t i

/-- Upper abscissa of a chord before scaling. -/
def hi : Edge m → ℝ
  | none => F.w
  | some i => F.t (i.val + 1)

/-- Linear numerator, relative to the hub. -/
def num (p : Plane) : Edge m → ℝ
  | none => p 1 - F.b
  | some i => (F.t i + F.t (i.val + 1)) * p 0 - (p 1 - F.b)

/-- Supporting offset relative to the hub. -/
def gap : Edge m → ℝ
  | none => F.w ^ 2 - F.H
  | some i => F.H + F.t i * F.t (i.val + 1)

/-- Radial gauge of one side. -/
def gauge (i : Edge m) (p : Plane) := F.num p i / F.gap i

/-- The affine functions whose maximality domains are the wheel cells. -/
def score : Label m → Plane → ℝ
  | none => fun _ => F.r
  | some i => F.gauge i

/-- Maximality domains. -/
def cell (i : Label m) : Set Plane := {p | ∀ j, F.score j p ≤ F.score i p}

/-- All side values are bounded by `l`. -/
def Below (p : Plane) (l : ℝ) : Prop := ∀ j, F.gauge j p ≤ l

variable {F} (h : F.Valid)

theorem central_iff {p : Plane} : p ∈ F.cell none ↔ F.Below p F.r := by
  exact ⟨fun hp i => hp (some i), fun hp j => by cases j; exact le_rfl; exact hp _⟩

theorem outer_iff {p : Plane} {i : Edge m} :
    p ∈ F.cell (some i) ↔ F.r ≤ F.gauge i p ∧ F.Below p (F.gauge i p) := by
  exact ⟨fun hp => ⟨hp none, fun j => hp (some j)⟩, fun hp j => by
    cases j; exact hp.1; exact hp.2 _⟩

namespace Valid

include h

theorem width : 0 < F.w := by
  have hv := h.inc 0 m (by have := h.size; omega) le_rfl
  rw [h.start, h.finish] at hv
  linarith

theorem gap_pos (i : Edge m) : 0 < F.gap i := by
  cases i with
  | none => exact sub_pos.mpr h.upper
  | some i => exact h.lower _ i.isLt

theorem span (i : Edge m) : F.lo i < F.hi i := by
  cases i with
  | none => exact neg_lt_self h.width
  | some i => exact h.inc _ _ (Nat.lt_succ_self _) i.isLt

theorem mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) : F.t i ≤ F.t j := by
  rcases hij.eq_or_lt with rfl | ht
  · exact le_rfl
  · exact (h.inc i j ht hj).le

theorem below_iff {p : Plane} {l : ℝ} :
    F.Below p l ↔ ∀ j, F.num p j ≤ l * F.gap j :=
  forall_congr' fun i => div_le_iff₀ (h.gap_pos i)


theorem side_bound {j : ℕ} (hj : j ≤ m) : F.Below (F.pt (F.t j)) F.r := by
  refine h.below_iff.mpr ?_
  rintro (_ | i)
  · change F.b + F.r * (F.t j ^ 2 - F.H) - F.b ≤ F.r * (F.w ^ 2 - F.H)
    have hlo := h.mono (Nat.zero_le j) hj
    have hhi := h.mono hj le_rfl
    rw [h.start] at hlo
    rw [h.finish] at hhi
    have he := mul_nonneg h.pos.le
      (mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr hlo))
    linarith
  · change (F.t i + F.t (i.val + 1)) * (F.r * F.t j) -
        (F.b + F.r * (F.t j ^ 2 - F.H) - F.b) ≤ F.r * (F.H + F.t i * F.t (i.val + 1))
    have he : 0 ≤ (F.t j - F.t i) * (F.t j - F.t (i.val + 1)) := by
      rcases le_or_gt j i.val with hj' | hj'
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (h.mono hj' i.isLt.le))
          (sub_nonpos.mpr (h.mono (by omega) i.isLt))
      · exact mul_nonneg (sub_nonneg.mpr (h.mono hj'.le hj))
          (sub_nonneg.mpr (h.mono hj' hj))
    linarith [mul_nonneg h.pos.le he]

theorem ends (i : Edge m) :
    (∃ j ≤ m, F.lo i = F.t j) ∧ (∃ j ≤ m, F.hi i = F.t j) := by
  cases i with
  | none => exact ⟨⟨0, Nat.zero_le _, h.start.symm⟩, m, le_rfl, h.finish.symm⟩
  | some i => exact ⟨⟨i, i.isLt.le, rfl⟩, _, i.isLt, rfl⟩

theorem peak (i : Edge m) {u : ℝ} (hu : u = F.lo i ∨ u = F.hi i) :
    F.gauge i (F.pt u) = F.r := by
  apply (div_eq_iff (h.gap_pos i).ne').mpr
  cases i with
  | none =>
    change F.b + F.r * (u ^ 2 - F.H) - F.b = F.r * (F.w ^ 2 - F.H)
    rcases hu with rfl | rfl <;> simp only [lo, hi] <;> ring
  | some i =>
    change (F.t i + F.t (i.val + 1)) * (F.r * u) -
      (F.b + F.r * (u ^ 2 - F.H) - F.b) = F.r * (F.H + F.t i * F.t (i.val + 1))
    rcases hu with rfl | rfl <;> simp only [lo, hi] <;> ring

end Valid
end Frame
end TopComb.WheelPartitions
