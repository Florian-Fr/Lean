module

public import Mathlib.Algebra.Group.Commute.Basic
public import Mathlib.Tactic.Group

/-!
# The two presentations of §7

Indices run from 1 to m = n−1. The swapped pairs are (2,3) through
(2φ,2φ+1). The formula for h in terms of g is triangular, with
a conjugated difference in the second position of a swapped pair.
-/

@[expose] public section

noncomputable section

open scoped Classical

universe u

namespace TopComb.SquareBraids

variable {A : Type u} [Group A] {m φ i j : ℕ} {g h : ℕ → A}

/-- The index j is the first position of a swapped pair. -/
def SwapAt (φ j : ℕ) := 2 ≤ j ∧ j ≤ 2 * φ ∧ j % 2 = 0

/-- The special commutator in the third line of (27). -/
def Special (φ i j : ℕ) := j = i + 1 ∧ SwapAt φ j

/-- Relations (27) on generators g. -/
def Raw (φ m : ℕ) (g : ℕ → A) :=
  ∀ i j, 1 ≤ i → i < j → j < m →
    Commute (g i) (if Special φ i j then g m * (g j)⁻¹ else (g j)⁻¹ * g m)

/-- Relations (29) are `Distant m h h`. -/
def Distant (m : ℕ) (g h : ℕ → A) :=
  ∀ i j, 1 ≤ i → i + 2 ≤ j → j ≤ m → Commute (g i) (h j)

/-- Prefixes omit generator one. -/
def pre (g : ℕ → A) (j : ℕ) := if 2 ≤ j then g j else 1

/-- Adjacent difference. -/
def delta (g : ℕ → A) (j : ℕ) := (pre g j)⁻¹ * g (j+1)

/-- Inverse substitution for the change of basis on p. 22. -/
def decode (φ : ℕ) (g : ℕ → A) (v : ℕ) :=
  if v ≤ 1 then g v else
  if SwapAt φ (v-1) then
    delta g (v-2) * delta g (v-1) * (delta g (v-2))⁻¹
  else delta g (v-1)

theorem plain (hj : 1 ≤ j) (hs : ¬SwapAt φ j) :
    decode φ g (j+1) = delta g j := by
  simp [decode,hs,show ¬j+1 ≤ 1 by omega]

theorem swapped (hs : SwapAt φ j) :
    decode φ g (j+1) = delta g (j-1) * delta g j * (delta g (j-1))⁻¹ := by
  have h := hs.1
  simp [decode,hs,show ¬j+1 ≤ 1 by omega]

theorem before_swap (hs : SwapAt φ j) : decode φ g j = delta g (j-1) := by
  unfold SwapAt at hs
  have h : ¬SwapAt φ (j-1) := by unfold SwapAt; omega
  simpa only [Nat.sub_add_cancel (show 1 ≤ j by omega)] using
    (plain (g := g) (by omega) h)

theorem pre_self (j : ℕ) : Commute (g j) (pre g j) := by
  unfold pre
  split
  · exact Commute.refl _
  exact Commute.one_right _

theorem conj_iff {x y z : A} (h : Commute x y) :
    Commute x (y * z * y⁻¹) ↔ Commute x z := by
  refine ⟨fun H => ?_,fun H => (h.mul_right H).mul_right h.inv_right⟩
  simpa only [← mul_assoc,inv_mul_cancel,one_mul,inv_mul_cancel_right] using
    (h.inv_right.mul_right H).mul_right h

theorem tail_iff {x y z : A} (h : Commute x z) :
    Commute x (y * z) ↔ Commute x y := by
  exact ⟨fun H => by simpa using H.mul_right h.inv_right,
    fun H => H.mul_right h⟩

end TopComb.SquareBraids
