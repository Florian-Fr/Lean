module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Rank strata of chain complexes

The numerical data and the dimension formula from §2 of Ababneh and
Kahle, arXiv:2602.10783. The vector spaces have indices 0 through n,
with ranks zero at the two exterior arrows.
-/

@[expose] public section

open Finset

namespace TopComb.ChainOpt

/-- Feasibility condition of Proposition 2.1. -/
def Feasible (n : ℕ) (a r : ℕ → ℕ) : Prop :=
  r 0 = 0 ∧ r (n+1) = 0 ∧ ∀ i ≤ n, r i + r (i+1) ≤ a i

/-- Dimension polynomial of Proposition 2.2 on feasible ranks. -/
def dim (n : ℕ) (a r : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range n, r (i+1) * (a i + a (i+1) - r i - r (i+1))

/-- Rank vector of a stratum of greatest dimension. -/
def Maximum (n : ℕ) (a r : ℕ → ℕ) : Prop :=
  Feasible n a r ∧ ∀ s, Feasible n a s → dim n a s ≤ dim n a r

/-- Homology dimension in degree i, by rank-nullity. -/
def betti (a r : ℕ → ℕ) (i : ℕ) : ℕ := a i - (r i + r (i+1))

/-- Euler characteristic of the graded vector space. -/
def euler (n : ℕ) (a : ℕ → ℕ) : ℤ :=
  ∑ i ∈ range (n+1), (-1 : ℤ)^i * a i

/-- Total homology dimension. -/
def total (n : ℕ) (a r : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range (n+1), betti a r i

/-- The sum of squared Betti numbers. -/
def squares (n : ℕ) (a r : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range (n+1), betti a r i ^ 2

end TopComb.ChainOpt
