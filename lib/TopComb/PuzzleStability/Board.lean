module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Ordered unit squares in a rectangle

The north-east corner is the origin as in González, Kahle and
Wawrykow, arXiv:2602.21300, §2. A point records the center of an
open unit square. Touching sides are allowed.
-/

@[expose] public section

noncomputable section

open Finset Set

namespace TopComb.PuzzleStability

variable {n w h : ℕ}

/-- The ambient space of tuples of centers. -/
abbrev Layout (n : ℕ) := Fin n → ℝ × ℝ

/-- Maximum of the two absolute coordinate differences. -/
def gap (u v : ℝ × ℝ) := max |u.1 - v.1| |u.2 - v.2|

/-- The point configuration space. -/
abbrev Points (n : ℕ) := {p : Layout n // Function.Injective p}

/-- The allowed interval of center coordinates along one axis. -/
def Inside (w : ℕ) (x : ℝ) := -(w : ℝ) + 1/2 ≤ x ∧ x ≤ -(1/2)

/-- The defining inequalities of the square configuration space. -/
def Fits (w h : ℕ) (p : Layout n) :=
  (∀ i, Inside w (p i).1 ∧ Inside h (p i).2) ∧
  ∀ i j, i ≠ j → 1 ≤ gap (p i) (p j)

/-- Ordered open unit squares in the rectangle. -/
abbrev Squares (n w h : ℕ) := {p : Layout n // Fits w h p}

theorem gap_pos {u v : ℝ × ℝ} (hne : u ≠ v) : 0 < gap u v := by
  by_contra! h
  rw [gap,max_le_iff] at h
  apply hne
  ext
  · exact sub_eq_zero.mp (abs_nonpos_iff.mp h.1)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h.2)

theorem distinct {p : Layout n} (hp : ∀ i j, i ≠ j → 0 < gap (p i) (p j)) :
    Function.Injective p := by
  intro i j he
  by_contra h
  have ht := hp _ _ h
  simp [he,gap] at ht

theorem Fits.injective {p : Layout n} (hp : Fits w h p) : Function.Injective p :=
  distinct fun i j hij => lt_of_lt_of_le zero_lt_one (hp.2 i j hij)

/-- The inclusion of the square configuration space into the point space. -/
def inclusion (n w h : ℕ) : C(Squares n w h, Points n) where
  toFun p := ⟨p.val,p.property.injective⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- A board fits inside a larger board with the same north-east corner. -/
def enlarge (n : ℕ) {w' h' : ℕ} (hw : w ≤ w') (hh : h ≤ h') :
    C(Squares n w h, Squares n w' h') where
  toFun p := ⟨p.val,fun i => by
    obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := p.property.1 i
    exact ⟨⟨le_trans (by gcongr) a,b⟩,⟨le_trans (by gcongr) c,d⟩⟩,p.property.2⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

end TopComb.PuzzleStability
