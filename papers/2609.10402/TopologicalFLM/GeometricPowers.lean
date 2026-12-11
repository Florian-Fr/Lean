module

public import TopologicalFLM.SphereProducts
public import TauCeti.Topology.ComplexProjectiveSpace.Basic
public import TauCeti.Topology.QuaternionicProjectiveSpace.Basic
public import TopComb.Cohomology.Powers

@[expose] public section
noncomputable section
namespace TopologicalFLM.Geometry
open TopComb TopComb.Geometry

open CategoryTheory TauCeti Topology Postnikov ContinuousMap
variable {V X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [Fintype V] (K : AbstractSimplicialComplex V)

variable {R : Type} [CommRing R] {p : ℕ}

theorem estimate_zero (r) [Nonempty X] (e : HomotopyEquiv K.Realization X) :
    Estimates r 0 (Fintype.card V) := by
  obtain ⟨i,_⟩ := Stars.covered K (e.invFun (Classical.arbitrary X))
  have : Nonempty V := ⟨i⟩
  have := constant_pos r
  simp only [Estimates,Nat.cast_zero,zero_div,Real.sqrt_zero,Real.exp_zero]
  exact ⟨by positivity,by exact_mod_cast (show 1 ≤ Fintype.card V from Fintype.card_pos)⟩

theorem power_bound [Nonempty X] (e : HomotopyEquiv K.Realization X) (hp : 0 < p)
    {n} (h : HasPower X R p n) : Estimates p (p*n) (Fintype.card V) := by
  cases n with
  | zero => exact estimate_zero K _ e
  | succ l =>
    obtain ⟨x,hx⟩ := h l rfl
    exact homotopy_generated_bound K (nodes K (by positivity) (pull_ne e hx)) e (gen_power x l) hx

theorem quaternion_projective_of_inputs (h : QuaternionInput) (n) (e : HomotopyEquiv K.Realization (QuaternionicProjectiveSpace n)) :
    Estimates 4 (4*n) (Fintype.card V) := power_bound K e (by decide) (h n)

/-- General form of the cohomologically symplectic application. -/
theorem cohomologically_symplectic [Nonempty X] (m) (e : HomotopyEquiv K.Realization X)
    (h : HasPower X ℝ 2 m) : Estimates 2 (2*m) (Fintype.card V) := power_bound K e (by decide) h
end TopologicalFLM.Geometry
