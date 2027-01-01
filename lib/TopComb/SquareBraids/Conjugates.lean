module

public import TopComb.SquareBraids.Propagation

/-!
# Every exponent between the two generators

An instance of (27) supplies a commutator in the required interval.
Two shorter intervals identify the relation at every succeeding
position with its predecessor.
-/

@[expose] public section

noncomputable section

open scoped Classical

universe u

namespace TopComb.SquareBraids

variable {A : Type u} [Group A] {m φ i j : ℕ} {g h : ℕ → A}

/-- The position that gives the chosen relation in (27). -/
def anchor (φ i j : ℕ) := if Special φ i j then 0 else (φ-i/2)-(φ-j/2)

theorem anchor_lt (φ : ℕ) (hi : 1 ≤ i) (hij : i < j) : anchor φ i j + i < j := by
  unfold anchor
  split
  · omega
  rename_i hs
  by_cases h : i+1 = j
  · subst j
    by_cases h₂ : 2 ≤ i+1 ∧ i+1 ≤ 2*φ ∧ (i+1)%2 = 0
    · exact (hs ⟨rfl,h₂⟩).elim
    omega
  omega

theorem at_anchor (_hi : 1 ≤ i) (hij : i < j) :
    At φ m g i j (anchor φ i j) ↔
    Commute (g i) (if Special φ i j then g m * (g j)⁻¹ else (g j)⁻¹ * g m) := by
  rw [at_iff,anchor]
  split
  · rename_i hs
    have he : offset φ i - offset φ j - ((0 : ℕ) : ℤ) = 1 := by
      unfold Special SwapAt at hs
      unfold offset
      omega
    rw [he,move,zpow_one]
    simp [mul_assoc]
  have he : offset φ i - offset φ j - (((φ-i/2)-(φ-j/2) : ℕ) : ℤ) = 0 := by
    unfold offset
    omega
  rw [he]
  simp [move]

theorem Raw.all (hr : Raw φ m g) (hi : 1 ≤ i) (hij : i < j) (hj : j < m)
    (s : ℕ) (hs : s+i < j) : At φ m g i j s := by
  induction h : j-i using Nat.strong_induction_on generalizing i j s with
  | ind n ih =>
    have hc (a : ℕ) (ha : a+i < j) : At φ m g i j a ↔ At φ m g i j 0 := by
      induction a with
      | zero => exact Iff.rfl
      | succ a l =>
        have h₁ : At φ m g i (i+1) 0 :=
          ih (i+1-i) (by omega) hi (by omega) (by omega) 0 (by omega) rfl
        have h₂ : At φ m g (i+1) j a :=
          ih (j-(i+1)) (by omega) (by omega) (by omega) hj a (by omega) rfl
        exact (propagate h₁ h₂).trans (l (by omega))
    exact (hc _ hs).mpr ((hc _ (anchor_lt φ hi hij)).mp
      ((at_anchor hi hij).mpr (hr i j hi hij hj)))

end TopComb.SquareBraids
