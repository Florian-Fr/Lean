module

public import TopComb.SquareSnap.Board
public import TopComb.GridWire.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith

/-!
# Filling a unit grid interval

A point of the wire lies in a closed interval between two lattice
sites. The two sites coincide when the point is a grid vertex.
-/

@[expose] public section

noncomputable section

open TopComb.SquareBraids TopComb.SquareSnap TopComb.GridWire Finset
open scoped Classical

namespace TopComb.VacancyFill

variable {p q n : ℕ} {u v w : Site p q} {x y : Pt}

/-- Coordinatewise bounds of the wire interval. -/
def Inside (u v : Site p q) (x : Pt) : Prop :=
  ((xy u).1 ≤ x.1 ∧ x.1 ≤ (xy v).1) ∧ ((xy u).2 ≤ x.2 ∧ x.2 ≤ (xy v).2)

/-- Endpoint conditions for a vertex or a single horizontal or vertical edge. -/
def Short (u v : Site p q) : Prop :=
  (ofLex v).1.val ≤ (ofLex u).1.val + 1 ∧ (ofLex v).2.val ≤ (ofLex u).2.val + 1 ∧
    ((ofLex u).1 = (ofLex v).1 ∨ (ofLex u).2 = (ofLex v).2)

private theorem close (t : ℝ) : ⌈t⌉₊ ≤ ⌊t⌋₊ + 1 := by
  rw [Nat.ceil_le]
  push_cast
  exact (Nat.lt_floor_add_one t).le

theorem interval (x : Pt) (hx : x ∈ Wire p q) :
    ∃ u v : Site p q, Short u v ∧ Inside u v x := by
  obtain ⟨⟨⟨ha,hb⟩,⟨hc,hd⟩⟩,he⟩ := hx
  let a : Fin (p+1) := ⟨⌊x.1⌋₊,Nat.lt_succ_of_le (Nat.floor_le_of_le hb)⟩
  let b : Fin (p+1) := ⟨⌈x.1⌉₊,Nat.lt_succ_of_le (Nat.ceil_le.mpr hb)⟩
  let c : Fin (q+1) := ⟨⌊x.2⌋₊,Nat.lt_succ_of_le (Nat.floor_le_of_le hd)⟩
  let d : Fin (q+1) := ⟨⌈x.2⌉₊,Nat.lt_succ_of_le (Nat.ceil_le.mpr hd)⟩
  refine ⟨toLex (a,c),toLex (b,d),⟨close _,close _,?_⟩,
    ⟨Nat.floor_le ha,Nat.le_ceil _⟩,⟨Nat.floor_le hc,Nat.le_ceil _⟩⟩
  change a = b ∨ c = d
  rcases he with ⟨i,hi⟩|⟨j,hj⟩
  · exact .inl (Fin.ext (by simp [a,b,hi]))
  exact .inr (Fin.ext (by simp [c,d,hj]))

theorem site_box (u : Site p q) : Box p q (xy u) := by
  simp only [Box,xy]
  exact ⟨⟨by positivity,by exact_mod_cast Nat.le_of_lt_succ (ofLex u).1.isLt⟩,
    by positivity,by exact_mod_cast Nat.le_of_lt_succ (ofLex u).2.isLt⟩

theorem Inside.box (hx : Inside u v x) : Box p q x := by
  have hu := site_box u
  have hv := site_box v
  exact ⟨⟨hu.1.1.trans hx.1.1,hx.1.2.trans hv.1.2⟩,hu.2.1.trans hx.2.1,hx.2.2.trans hv.2.2⟩

theorem Inside.reflect (hx : Inside u v x) : Inside u v (xy v + (xy u - x)) := by
  obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩ := hx
  simp only [Inside,Prod.fst_add,Prod.fst_sub,Prod.snd_add,Prod.snd_sub]
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

end TopComb.VacancyFill
