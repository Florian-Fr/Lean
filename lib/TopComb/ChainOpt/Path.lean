module

public import TopComb.ChainOpt.Short

/-!
# Alternating rank adjustments in an arbitrary length

In the path with edge capacities determined by the graded dimensions,
a Betti number is unused vertex capacity. Alternating changes by one on
an odd number of consecutive edges reduce both endpoint deficits.
-/

@[expose] public section

open Finset

namespace TopComb.ChainOpt

variable {n m k : ℕ} {a r s : ℕ → ℕ}

/-- An even path from u to i along which every second rank is positive. -/
def OpenPath (r : ℕ → ℕ) (u i : ℕ) :=
  u ≤ i ∧ (i-u)%2 = 0 ∧ ∀ j, u < j → j ≤ i → (j-u)%2 = 0 → 0 < r j

/-- Some unused vertex capacity can be propagated to i. -/
def Reach (a r : ℕ → ℕ) (i : ℕ) :=
  ∃ u, 0 < betti a r u ∧ OpenPath r u i

variable {u i : ℕ}

theorem start (h : 0 < betti a r i) : Reach a r i :=
  ⟨i,h,le_rfl,by omega,fun j hj hg => by omega⟩

theorem extend (h : Reach a r i) (hr : 0 < r (i+2)) : Reach a r (i+2) := by
  obtain ⟨u,hu,hui,he,hp⟩ := h
  refine ⟨u,hu,by omega,by omega,fun j hj gj ej => ?_⟩
  by_cases hi : j ≤ i
  · exact hp j hj hi ej
  rw [show j = i+2 by omega]
  exact hr

/-- Increase the first, third and subsequent odd edges of the path,
and decrease all intervening edges. -/
def adjust (r : ℕ → ℕ) (u i j : ℕ) :=
  if u < j ∧ j ≤ i+1 then
    if (j-u)%2 = 0 then r j - 1 else r j + 1
  else r j

theorem adjust_sum (h : OpenPath r u i) (j : ℕ) :
    adjust r u i j + adjust r u i (j+1) =
      r j + r (j+1) + if j = u ∨ j = i+1 then 1 else 0 := by
  obtain ⟨hui,he,hp⟩ := h
  have h₀ := hp j
  have h₁ := hp (j+1)
  unfold adjust
  split_ifs <;> omega

theorem adjust_feasible (h : Feasible n a r) (hp : OpenPath r u i) (hi : i < n)
    (hu : 0 < betti a r u) (hv : 0 < betti a r (i+1)) :
    Feasible n a (adjust r u i) := by
  refine ⟨by simp [adjust,h.1],?_,?_⟩
  · rw [adjust,ite_eq_right (by omega),h.2.1]
  intro j hj
  rw [adjust_sum hp]
  have hs := h.split hj
  split
  · next he =>
      rcases he with rfl|rfl <;> omega
  omega

theorem Maximum.stop (h : Maximum n a r) (hi : i < n) (hr : Reach a r i) :
    betti a r (i+1) = 0 := by
  obtain ⟨u,hu,hp⟩ := hr
  by_contra! he
  apply h.no_drop (adjust_feasible h.1 hp hi hu (Nat.pos_of_ne_zero he))
  · intro j _
    rw [betti,adjust_sum hp,betti]
    omega
  refine ⟨u,by have := hp.1; omega,?_⟩
  rw [betti,adjust_sum hp,ite_eq_left (Or.inl rfl)]
  unfold betti at *
  omega

end TopComb.ChainOpt
