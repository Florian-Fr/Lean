module

public import TopComb.SquareSnap.Board
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Set.Prod

/-!
# Closed cubical carriers and integral separators

The cell containing a position in its relative interior has closed
carrier given by coordinate floors and ceilings. Two such carriers
are disjoint precisely when some axis admits a grid separator.
-/

@[expose] public section

noncomputable section

open Finset Set

namespace TopComb.SquareSnap

variable {n w h : ℕ}

/-- Closure of the open cell of the subdivided line containing x. -/
def interval (x : ℝ) := Icc (⌊x⌋₊ : ℝ) (⌈x⌉₊ : ℝ)

/-- Closure of the open cell containing the center. -/
def carrier (p : Pt) := interval p.1 ×ˢ interval p.2

theorem interval_shape (x : ℝ) :
    interval x = {(⌊x⌋₊ : ℝ)} ∨ interval x = Icc (⌊x⌋₊ : ℝ) (⌊x⌋₊+1 : ℝ) := by
  by_cases he : ⌈x⌉₊ = ⌊x⌋₊
  · left
    rw [interval,he,Set.Icc_self]
  right
  have hu := Nat.ceil_le_floor_add_one x
  have hl := Nat.floor_le_ceil x
  rw [interval,show ⌈x⌉₊ = ⌊x⌋₊+1 by omega,Nat.cast_succ]

theorem mem_carrier {p : Pt} (hp : Box w h p) : p ∈ carrier p :=
  ⟨⟨Nat.floor_le hp.1.1,Nat.le_ceil _⟩,⟨Nat.floor_le hp.2.1,Nat.le_ceil _⟩⟩

theorem sep_iff {x y : ℝ} (hy : 0 ≤ y) :
    GridSep x y ↔ (⌈x⌉₊ : ℝ) < (⌊y⌋₊ : ℝ) := by
  rw [Nat.cast_lt]
  constructor
  · rintro ⟨k,hx,hk⟩
    have hl : k+1 ≤ ⌊y⌋₊ := Nat.le_floor (by simpa using hk)
    exact Nat.lt_of_le_of_lt (Nat.ceil_le.mpr hx) hl
  intro he
  refine ⟨⌈x⌉₊,Nat.le_ceil _,?_⟩
  have hh : (⌈x⌉₊ : ℝ)+1 ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast he
  exact hh.trans (Nat.floor_le hy)

theorem interval_disjoint {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Disjoint (interval x) (interval y) ↔ GridSep x y ∨ GridSep y x := by
  rw [sep_iff hy,sep_iff hx,Set.disjoint_left]
  constructor
  · intro h
    by_contra! h'
    have hu : (⌊x⌋₊:ℝ) ≤ ⌈x⌉₊ := by exact_mod_cast Nat.floor_le_ceil x
    have hv : (⌊y⌋₊:ℝ) ≤ ⌈y⌉₊ := by exact_mod_cast Nat.floor_le_ceil y
    exact h (a := max (⌊x⌋₊:ℝ) (⌊y⌋₊:ℝ))
      ⟨le_max_left _ _,max_le hu h'.1⟩ ⟨le_max_right _ _,max_le h'.2 hv⟩
  rintro (h|h) a ha hb
  · exact h.not_ge (hb.1.trans ha.2)
  exact h.not_ge (ha.1.trans hb.2)

theorem disjoint_iff {p q : Pt} (hp : Box w h p) (hq : Box w h q) :
    Disjoint (carrier p) (carrier q) ↔ GridSep p.1 q.1 ∨ GridSep q.1 p.1 ∨
      GridSep p.2 q.2 ∨ GridSep q.2 p.2 := by
  rw [carrier,carrier,Set.disjoint_prod,interval_disjoint hp.1.1 hq.1.1,
    interval_disjoint hp.2.1 hq.2.1,or_assoc]

theorem cubical (p : Discrete n w h) (i j : Fin n) (hne : i ≠ j) :
    Disjoint (carrier (p.val i)) (carrier (p.val j)) :=
  (disjoint_iff (p.property.1 i) (p.property.1 j)).mpr (p.property.2 i j hne)

end TopComb.SquareSnap
