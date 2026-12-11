module

public import TauCeti.Topology.ComplexProjectiveSpace.Basic
public import TauCeti.Topology.QuaternionicProjectiveSpace.Basic
public import TopComb.Cohomology.ModTwo.CupPowers
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TopComb.Cohomology.Generated
public import TopComb.Cohomology.ModTwo.Basic
public import TopComb.Cohomology.Singular

@[expose] public section

/-!
# Powers of cohomology classes and the classical groups

Cohomology with coefficients in a commutative ring (`Geometry.Class`), positive powers
`Geometry.posPower` and their naturality, the statements `Geometry.HasPower` and
`Geometry.QuaternionInput`, the groups `SO n`, `Unitary n`, `SU n`, and the naturality of mod-2
powers (`Geometry.height_map`).

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/GeometricPowers.lean` (general part), `TopologicalFLM/ClassicalGroups.lean` (general
part).
-/

noncomputable section
namespace TopComb.Geometry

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

def QuaternionInput := ∀ n,HasPower (QuaternionicProjectiveSpace n) ℤ 4 n

end TopComb.Geometry

end

@[expose] public section

noncomputable section
namespace TopComb.Geometry

open CategoryTheory TauCeti Topology Postnikov ContinuousMap
variable {V X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [Fintype V] (K : AbstractSimplicialComplex V)

open MonoidalCategory
abbrev SO (n : ℕ) := ↥(Matrix.specialOrthogonalGroup (Fin n) ℝ)
abbrev Unitary (n : ℕ) := ↥(Matrix.unitaryGroup (Fin n) ℂ)
abbrev SU (n : ℕ) := ↥(Matrix.specialUnitaryGroup (Fin n) ℂ)
abbrev maxPow (n : ℕ) := 2^Nat.clog 2 n
/-- The degree-one part of the classical truncated polynomial
presentation of H*(SO(n);F₂) (reference [26] of [2609.10402]). -/
def OrthogonalInput := ∀ n,2 ≤ n → ∃ x : Height.H (SO n) 1,∀ l,l+1 < maxPow n → Height.power x l ≠ 0

theorem height_map (a : Height.H Y 1) (f : C(X,Y)) (l) :
    pull f Height.R _ (Height.power a l) = Height.power (pull f Height.R _ a) l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [Height.power,Height.power,←ih]
    exact (TopCat.singularCup_naturality (TopCat.ofHom f) Height.F (λ_ Height.R).inv (λ_ Height.R).hom
      1 (l+1) (l+1+1) _ a (Height.power a l)).symm

abbrev degree (j : ℕ) := 2*j-1

def seq (m : ℕ) := 2^m+1
theorem seq_ge (m : ℕ) : 2 ≤ seq m := by have : 0 < 2^m := pow_pos (by decide) _;unfold seq;omega

theorem seq_log_le {n : ℕ} (hn : 2 ≤ n) : seq (Nat.log 2 (n-1)) ≤ n := by
  have h : 2 ^ Nat.log 2 (n-1) ≤ n-1 := Nat.pow_log_le_self _ (by omega)
  unfold seq
  omega

end TopComb.Geometry

end

end
