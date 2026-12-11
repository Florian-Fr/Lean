module

public import TopologicalFLM.SpinVertices
public import TopComb.Cohomology.Projective.Detection
public import TopComb.Cohomology.DoubleCover.Product
public import TopComb.Cohomology.ModTwo.BinomialCupPower
public import TopComb.Cohomology.LieGroups.SpinHeight

/-! The Spin class has a nonzero power of degree `2 ^ Nat.clog 2 n - 1`.
Multiplying two projective test maps detects this power in every rank. -/

public section
noncomputable section
namespace TopologicalFLM.Geometry
open TopComb TopComb.Geometry

open TauCeti Examples ConnectedCover Height.DoubleCover
open _root_.CliffordAlgebra

/-- The logarithmic and exponential forms of the sharp Spin estimate. -/
theorem special_orthogonal_spin_bound {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    (n : ℕ) (hn : 2 ≤ n) (e : ContinuousMap.HomotopyEquiv K.Realization (SO n)) :
    Bound (maxPow n-1) 2 (Fintype.card V) := by
  have : NeZero n := ⟨by omega⟩
  have hm : n ≤ maxPow n := Nat.le_pow_clog (by decide) n
  have h := Postnikov.pull_ne e (spin_top_power n hn)
  rw [height_map] at h
  simpa only [show maxPow n-2+1=maxPow n-1 by omega, Nat.card_eq_fintype_card, Bound, Nat.cast_ofNat]
    using Height.cup_power_bound K _ _ h

/-- Both inequalities in (34), for finite simplicial homotopy models of SO(n). -/
theorem special_orthogonal_verified {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    (n : ℕ) (hn : 2 ≤ n) (e : ContinuousMap.HomotopyEquiv K.Realization (SO n)) :
    Real.exp (Real.sqrt (maxPow n-1 : ℕ)/2)/2 ≤ (Fintype.card V : ℝ) ∧
    Real.exp (Real.sqrt (n-1 : ℕ)/2)/2 ≤ Real.exp (Real.sqrt (maxPow n-1 : ℕ)/2)/2 :=
  special_orthogonal K orthogonal_input_verified n hn e

/-- Corollary 8 for SO(n) with D = n - 1, through Corollary 24 with r = 1. -/
theorem special_orthogonal_estimates {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    (n : ℕ) (hn : 2 ≤ n) (e : ContinuousMap.HomotopyEquiv K.Realization (SO n)) :
    Postnikov.Estimates 1 (maxPow n - 1) (Fintype.card V) ∧
    Postnikov.Estimates 1 (n - 1) (Fintype.card V) :=
  special_orthogonal_estimates_of_inputs K orthogonal_input_verified n hn e

end TopologicalFLM.Geometry
