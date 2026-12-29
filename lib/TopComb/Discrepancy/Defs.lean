module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Discrepancy of Boolean rows with marked sets: definitions

The packing condition (3.1), the scale `ρ_n` and partial assignments.

Source: M. Kim, A. Lopez, J. Seo, P. Soberón, *Topological Tverberg theorems with tolerance*,
arXiv:2612.30206.
-/

@[expose] public section

open Finset

namespace TopComb.Discrepancy

variable {S : Type}

/-- The packing condition (3.1), exponent `k`, rows `I g a`, marked sets `T g`. -/
def PackingCond {G A : Type} (k E : ℕ) (C η : ℝ) [DecidableEq S]
    (I : G → A → S → Bool) (T : G → Finset S) : Prop :=
  ∀ (U : Finset S) (h : ℕ), 1 ≤ h → h ≤ #U → ∀ P : Finset (G × A),
    (∀ p ∈ P, (#(T p.1) : ℝ) ≤ η * h) →
    (∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → h ≤ #{s ∈ U | I p.1 p.2 s ≠ I p'.1 p'.2 s}) →
    (#P : ℝ) ≤ C * ((#U : ℝ) / h) ^ k * max 1 ((#U : ℝ) ^ (1 - 1 / (k : ℝ)) / h) ^ E

/-- The scale `ρ_n = n ^ (1 / 2 - 1 / (2 k))`. -/
noncomputable def rho (k n : ℕ) : ℝ := (n : ℝ) ^ (1 / 2 - 1 / (2 * k) : ℝ)

/-- The coloring `χ` extends the partial assignment `w`. -/
def Realizes {A : Type} (χ : S → A) (w : S → Option A) : Prop := ∀ s a, w s = some a → χ s = a

/-- The support of a partial assignment. -/
noncomputable def assigned [Fintype S] {A : Type} (w : S → Option A) : Finset S :=
  {s | (w s).isSome}

end TopComb.Discrepancy
