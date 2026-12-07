module

public import TopologicalFLM.SphereProducts
public import TauCeti.Topology.ComplexProjectiveSpace.Basic
public import TauCeti.Topology.QuaternionicProjectiveSpace.Basic

@[expose] public section
noncomputable section
namespace TopologicalFLM.Geometry

open CategoryTheory TauCeti Topology Postnikov ContinuousMap
variable {V X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [Fintype V] (K : AbstractSimplicialComplex V)

variable {R : Type} [CommRing R] {p : ℕ}
abbrev co (R : Type) [CommRing R] := ModuleCat.of ℤ R
abbrev Class (X : Type) [TopologicalSpace X] (R : Type) [CommRing R] (d : ℕ) := H X (co R) d
/-- Power with exponent l+1. -/
def posPower (x : Class X R p) : (l : ℕ) → Class X R (p*(l+1))
  | 0 => by rw [zero_add,mul_one];exact x
  | l+1 => cup (multiplication R) (Nat.mul_succ _ _).symm (posPower x l) x

theorem gen_power (x : Class X R p) (l) : Generated X p _ _ (posPower x l) := by
  induction l with
  | zero => exact .input _ (by simp)
  | succ l ih => exact .mul _ _ ih (.input _ le_rfl)

theorem pull_cast {m n : ℕ} (h : m=n) (f : C(X,Y)) (x : Class Y R m) :
    pull f (co R) n (cast (congrArg (fun t => ↥(Class Y R t)) h) x) =
    cast (congrArg (fun t => ↥(Class X R t)) h) (pull f _ m x) := by cases h; rfl

theorem power_map (x : Class Y R p) (f : C(X,Y)) (l) :
    pull f _ _ (posPower x l) = posPower (pull f _ _ x) l := by
  induction l with
  | zero => simp [posPower];exact pull_cast (mul_one p).symm f x
  | succ l ih => simp only [posPower,natural_cup,ih]

def HasPower (X : Type) [TopologicalSpace X] (R : Type) [CommRing R] (p n : ℕ) :=
  ∀ l,n=l+1 → ∃ x : Class X R p,posPower x l ≠ 0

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

/-- Hatcher, Algebraic Topology, Thm. 3.12 and Cor. 3.16, restricted to the top powers. -/
def ComplexInput := ∀ n,HasPower (ComplexProjectiveSpace n) ℤ 2 n
def QuaternionInput := ∀ n,HasPower (QuaternionicProjectiveSpace n) ℤ 4 n

theorem complex_projective (h : ComplexInput) (n) (e : HomotopyEquiv K.Realization (ComplexProjectiveSpace n)) :
    Estimates 2 (2*n) (Fintype.card V) := power_bound K e (by decide) (h n)
theorem quaternion_projective (h : QuaternionInput) (n) (e : HomotopyEquiv K.Realization (QuaternionicProjectiveSpace n)) :
    Estimates 4 (4*n) (Fintype.card V) := power_bound K e (by decide) (h n)

/-- General form of the cohomologically symplectic application. -/
theorem cohomologically_symplectic [Nonempty X] (m) (e : HomotopyEquiv K.Realization X)
    (h : HasPower X ℝ 2 m) : Estimates 2 (2*m) (Fintype.card V) := power_bound K e (by decide) h
end TopologicalFLM.Geometry
