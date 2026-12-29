module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Order.Interval.Finset.Nat

/-! # Rainbow regularity of rational matrices (arXiv:1404.1537, §1) -/

@[expose] public section

namespace TopComb.RainbowRado
open Finset Matrix

variable {ρ ι : Type*} [Fintype ι] {k : ℕ}

/-- The part of a color class in the initial interval of positive integers. -/
def part (N : ℕ) (c : ℕ → Fin k) (i : Fin k) : Finset ℕ :=
  {x ∈ Icc 1 N | c x = i}

/-- A partition of `[kn]` into `k` classes of size `n`. -/
def Equitable (n : ℕ) (c : ℕ → Fin k) : Prop :=
  ∀ i, #(part (k * n) c i) = n

/-- A positive integral solution of the homogeneous system. -/
def Positive (A : Matrix ρ ι ℚ) (x : ι → ℕ) : Prop :=
  (∀ i, 0 < x i) ∧ A *ᵥ (fun i => (x i : ℚ)) = 0

/-- A solution on `[N]` with pairwise different colors. -/
def Rainbow (A : Matrix ρ ι ℚ) (N : ℕ) (c : ℕ → Fin k) : Prop :=
  ∃ x, Positive A x ∧ (∀ i, x i ≤ N) ∧ Function.Injective (c ∘ x)

/-- Rainbow partition `k`-regularity, Definition 1.1. -/
def PartitionRegular (A : Matrix ρ ι ℚ) (k : ℕ) : Prop :=
  0 < k ∧ ∀ n : ℕ, 0 < n → ∀ c : ℕ → Fin k, Equitable n c → Rainbow A (k * n) c

/-- Rainbow regularity, Definition 1.1. -/
def Regular (A : Matrix ρ ι ℚ) : Prop :=
  ∃ K, ∀ k ≥ K, PartitionRegular A k

/-- Robust rainbow regularity, Definition 1.4. The threshold is uniform in `N`. -/
def Robust (A : Matrix ρ ι ℚ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ K, ∀ k ≥ K, ∀ N : ℕ, 0 < N →
    ∀ c : ℕ → Fin k, (∀ i, (part N c i).Nonempty) →
      (∀ i, (#(part N c i) : ℝ) ≤ (C - ε) * N / Real.sqrt k) → Rainbow A N c

/-- The rank condition in Theorem 1.5(iii). -/
def StableRank (A : Matrix ρ ι ℚ) : Prop := by
  classical
  exact ∀ i j, i ≠ j →
    (A.submatrix id (fun a : {r // r ≠ i ∧ r ≠ j} => a.val)).rank = A.rank

/-- The pairwise independence condition in Theorem 1.5(iv). -/
def Separates (A : Matrix ρ ι ℚ) : Prop :=
  ∀ i j, i ≠ j → ∃ x y : ι → ℚ,
    A *ᵥ x = 0 ∧ A *ᵥ y = 0 ∧ x i * y j ≠ x j * y i

end TopComb.RainbowRado
