module

public import TopologicalFLM.GeometricPowers
public import TopologicalFLM.CupPowers
public import Mathlib.LinearAlgebra.UnitaryGroup

@[expose] public section
noncomputable section
namespace TopologicalFLM.Geometry

open CategoryTheory TauCeti Topology Postnikov ContinuousMap
variable {V X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [Fintype V] (K : AbstractSimplicialComplex V)

open MonoidalCategory
abbrev SO (n : ℕ) := ↥(Matrix.specialOrthogonalGroup (Fin n) ℝ)
abbrev Unitary (n : ℕ) := ↥(Matrix.unitaryGroup (Fin n) ℂ)
abbrev SU (n : ℕ) := ↥(Matrix.specialUnitaryGroup (Fin n) ℂ)
abbrev maxPow (n : ℕ) := 2^Nat.clog 2 n
/-- The degree-one part of the classical truncated polynomial
presentation of H*(SO(n);F₂), v2 [26]. -/
def OrthogonalInput := ∀ n,2 ≤ n → ∃ x : Height.H (SO n) 1,∀ l,l+1 < maxPow n → Height.power x l ≠ 0

theorem height_map (a : Height.H Y 1) (f : C(X,Y)) (l) :
    pull f Height.R _ (Height.power a l) = Height.power (pull f Height.R _ a) l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [Height.power,Height.power,←ih]
    exact (TopCat.singularCup_naturality (TopCat.ofHom f) Height.F (λ_ Height.R).inv (λ_ Height.R).hom
      1 (l+1) (l+1+1) _ a (Height.power a l)).symm

/-- Both explicit inequalities in (34) from the indicated degree-one power. -/
theorem special_orthogonal (h : OrthogonalInput) (n) (hn : 2 ≤ n) (e : HomotopyEquiv K.Realization (SO n)) :
    Real.exp (Real.sqrt (maxPow n-1:ℕ)/2)/2 ≤ (Fintype.card V:ℝ) ∧
    Real.exp (Real.sqrt (n-1:ℕ)/2)/2 ≤ Real.exp (Real.sqrt (maxPow n-1:ℕ)/2)/2 := by
  have hs : n ≤ maxPow n := (Nat.clog_le_iff_le_pow (by decide)).mp le_rfl
  obtain ⟨a,ha⟩ := h n hn
  let l := maxPow n - 2
  have hl : l+1=maxPow n-1 := by unfold l;omega
  have hh : Height.power (pull e.toFun Height.R 1 a) l ≠ 0 := by
    rw [←height_map]
    exact pull_ne e (ha l (by omega))
  have hb := (Height.cup_power_bound K _ _ hh).2
  rw [hl,Nat.card_eq_fintype_card] at hb
  exact ⟨hb,by gcongr⟩

abbrev degree (j : ℕ) := 2*j-1

def seq (m : ℕ) := 2^m+1
theorem seq_ge (m : ℕ) : 2 ≤ seq m := by have : 0 < 2^m := pow_pos (by decide) _;unfold seq;omega

theorem seq_log_le {n : ℕ} (hn : 2 ≤ n) : seq (Nat.log 2 (n-1)) ≤ n := by
  have h : 2 ^ Nat.log 2 (n-1) ≤ n-1 := Nat.pow_log_le_self _ (by omega)
  unfold seq
  omega

end TopologicalFLM.Geometry
