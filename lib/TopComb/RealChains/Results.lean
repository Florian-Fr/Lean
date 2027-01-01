module

public import TopComb.RealChains.Density
public import TopComb.RealChains.Homology
public import TopComb.ChainOpt.Uniform
public import TopComb.ChainOpt.Options

/-!
# Almost sure homology for random real chain complexes

Ababneh and Kahle, Theorems 3.1–3.3 and 4.1–4.3. The surface law
is a probability measure whenever its mass is positive and finite.
The exceptional sets are null for every choice of density.
-/

@[expose] public section

noncomputable section

open Set Module TopComb.ChainOpt Filter MeasureTheory
open scoped Topology ENNReal Classical

namespace TopComb.RealChains


variable {a : ℕ → ℕ} {k m : ℕ}

/-- Theorem 3.1. The Betti numbers use truncated subtraction. -/
theorem one
    [MeasurableSpace (Ambient 1 a)] [BorelSpace (Ambient 1 a)]
    (f : Ambient 1 a → ℝ≥0∞) :
    ∀ᵐ d ∂law f, ranks d 1 = min (a 0) (a 1) ∧
      betti a (ranks d) 0 = a 0 - a 1 ∧ betti a (ranks d) 1 = a 1 - a 0 :=
  (ae_maximal f).mono fun _ h => length_one h.2

/-- Theorem 3.2. The right-hand extreme gives β₂ = a₂ − a₁. -/
theorem two
    [MeasurableSpace (Ambient 2 a)] [BorelSpace (Ambient 2 a)]
    (f : Ambient 2 a → ℝ≥0∞) :
    ∀ᵐ d ∂law f, TwoCases a (ranks d) ∧ total 2 a (ranks d) = (euler 2 a).natAbs :=
  (ae_maximal f).mono fun _ h => ⟨length_two h.2,two_total h.2⟩

/-- Theorem 3.3. The leftmost of the four inequalities suffices. -/
theorem three
    [MeasurableSpace (Ambient 3 a)] [BorelSpace (Ambient 3 a)]
    (f : Ambient 3 a → ℝ≥0∞) (hl : a 0 ≤ a 1) :
    ∀ᵐ d ∂law f, total 3 a (ranks d) = (euler 3 a).natAbs :=
  (ae_maximal f).mono fun _ h => length_three h.2 hl

/-- Theorem 4.1. The homology quotients vanish in every degree. -/
theorem odd
    [MeasurableSpace (Ambient (2*k+1) a)] [BorelSpace (Ambient (2*k+1) a)]
    (f : Ambient (2*k+1) a → ℝ≥0∞) (ha : ∀ i ≤ 2*k+1, a i = m) :
    ∀ᵐ d ∂law f, d ∈ locus (2*k+1) a ∧
      ∀ i : Fin (2*k+1+1), finrank ℝ (homology d i) = 0 := by
  filter_upwards [ae_maximal f] with d h
  exact ⟨h.1,fun i => (homology_dim d h.1 i).trans
    (odd_exact h.2 ha i.val (Nat.le_of_lt_succ i.isLt))⟩

/-- Theorems 4.2 and 4.3. All odd Betti numbers vanish. -/
theorem even
    [MeasurableSpace (Ambient (2*k) a)] [BorelSpace (Ambient (2*k) a)]
    (f : Ambient (2*k) a → ℝ≥0∞) (ha : ∀ i ≤ 2*k, a i = m) :
    ∀ᵐ d ∂law f, total (2*k) a (ranks d) = (euler (2*k) a).natAbs ∧
      (∀ i < k, betti a (ranks d) (2*i+1) = 0) ∧
      ∀ i ≤ k, betti a (ranks d) (2*i) = m/(k+1) ∨
        betti a (ranks d) (2*i) = (m+k)/(k+1) :=
  (ae_maximal f).mono fun _ h => ⟨even_total h.2 ha,even_zero h.2 ha,even_options h.2 ha⟩

end TopComb.RealChains
