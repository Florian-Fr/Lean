module

public import TopComb.ChainOpt.Short

/-!
# The two possible rank exchanges in length two

Changing the rank pair by (1,-1) transfers one unit of homology
from the left endpoint to the right. The opposite exchange reverses
the transfer.
-/

@[expose] public section

open Finset

namespace TopComb.ChainOpt

variable {n m k : ℕ} {a r s : ℕ → ℕ}

/-- Rank data for two differentials with exterior zero arrows. -/
def pair (x y : ℕ) : ℕ → ℕ
  | 1 => x
  | 2 => y
  | _ => 0

theorem pair_feasible {x y : ℕ} (h₀ : x ≤ a 0) (h₁ : x+y ≤ a 1) (h₂ : y ≤ a 2) :
    Feasible 2 a (pair x y) := by
  refine ⟨rfl,rfl,?_⟩
  intro i hi
  have hb : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hb with rfl|rfl|rfl <;> simp only [pair,Nat.reduceAdd] <;> omega

theorem pair_betti (a : ℕ → ℕ) (x y : ℕ) :
    betti a (pair x y) 0 = a 0 - x ∧ betti a (pair x y) 1 = a 1 - (x+y) ∧
      betti a (pair x y) 2 = a 2 - y := by simp [betti,pair]

theorem two_split (h : Feasible 2 a r) :
    a 0 = r 1 + betti a r 0 ∧ a 1 = r 1 + r 2 + betti a r 1 ∧
      a 2 = r 2 + betti a r 2 := by
  have h₀ := h.split (i := 0) (by decide)
  have h₁ := h.split (i := 1) (by decide)
  have h₂ := h.split (i := 2) (by decide)
  have hx := h.1
  have hy := h.2.1
  simp only [Nat.reduceAdd] at *
  omega

theorem two_squares (a r : ℕ → ℕ) :
    squares 2 a r = betti a r 0 ^ 2 + betti a r 1 ^ 2 + betti a r 2 ^ 2 := by
  simp [squares,sum_range_succ]

theorem exchange_left (h : Maximum 2 a r) (hy : 0 < r 2) :
    betti a r 0 ≤ betti a r 2 + 1 := by
  by_contra! he
  obtain ⟨h₀,h₁,h₂⟩ := two_split h.1
  let s := pair (r 1+1) (r 2-1)
  have hs : Feasible 2 a s := pair_feasible (by omega) (by omega) (by omega)
  have hu := h.le_squares hs
  rw [two_squares,two_squares] at hu
  obtain ⟨hs₀,hs₁,hs₂⟩ := pair_betti a (r 1+1) (r 2-1)
  have hx : betti a r 0 = betti a s 0 + 1 := by unfold s; omega
  have hb : betti a s 1 = betti a r 1 := by unfold s; omega
  have hz : betti a s 2 = betti a r 2 + 1 := by unfold s; omega
  rw [hx,hb,hz] at hu
  rw [hx] at he
  nlinarith only [he,hu]

theorem exchange_right (h : Maximum 2 a r) (hx : 0 < r 1) :
    betti a r 2 ≤ betti a r 0 + 1 := by
  by_contra! he
  obtain ⟨h₀,h₁,h₂⟩ := two_split h.1
  let s := pair (r 1-1) (r 2+1)
  have hs : Feasible 2 a s := pair_feasible (by omega) (by omega) (by omega)
  have hu := h.le_squares hs
  rw [two_squares,two_squares] at hu
  obtain ⟨hs₀,hs₁,hs₂⟩ := pair_betti a (r 1-1) (r 2+1)
  have hy : betti a r 2 = betti a s 2 + 1 := by unfold s; omega
  have hb : betti a s 1 = betti a r 1 := by unfold s; omega
  have hz : betti a s 0 = betti a r 0 + 1 := by unfold s; omega
  rw [hy,hb,hz] at hu
  rw [hy] at he
  nlinarith only [he,hu]

end TopComb.ChainOpt
