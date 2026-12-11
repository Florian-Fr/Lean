module

public import TopologicalFLM.GeometricPowers
public import TopologicalFLM.CupPowers
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TopComb.Cohomology.Powers

@[expose] public section
noncomputable section
namespace TopologicalFLM.Geometry
open TopComb TopComb.Geometry

open CategoryTheory TauCeti Topology Postnikov ContinuousMap
variable {V X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [Fintype V] (K : AbstractSimplicialComplex V)

open MonoidalCategory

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

/-- Corollary 8 for SO(n), as in the paper's proof: Corollary 24 with r = 1 applied to
the degree-one class whose power of degree maxPow n - 1 ≥ n - 1 is nonzero. -/
theorem special_orthogonal_estimates_of_inputs (h : OrthogonalInput) (n) (hn : 2 ≤ n)
    (e : HomotopyEquiv K.Realization (SO n)) :
    Estimates 1 (maxPow n - 1) (Fintype.card V) ∧ Estimates 1 (n - 1) (Fintype.card V) := by
  have hs : n ≤ maxPow n := (Nat.clog_le_iff_le_pow (by decide)).mp le_rfl
  obtain ⟨a,ha⟩ := h n hn
  have hp (l : ℕ) (hl : l+1 < maxPow n) : Height.power (pull e.toFun Height.R 1 a) l ≠ 0 := by
    rw [←height_map]
    exact pull_ne e (ha l hl)
  have h2 := Height.two_le_card K _ (hp 0 (by omega))
  have hb := (Height.cup_power_bound K _ (maxPow n - 2) (hp _ (by omega))).1
  rw [show maxPow n - 2 + 1 = maxPow n - 1 by omega,Nat.card_eq_fintype_card] at hb
  have hN : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast h2
  have hL : 0 ≤ Real.log (2*(Fintype.card V : ℝ)) := Real.log_nonneg (by linarith)
  have hlog : Real.log (2*(Fintype.card V : ℝ)) ≤ 2*Real.log (Fintype.card V) := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith [Real.log_le_log (by norm_num) hN]
  have hsq := pow_le_pow_left₀ hL hlog 2
  have hc : constant 1 = 110592 := by norm_num [constant_eq,Nat.factorial]
  have h1 : Estimates 1 (maxPow n - 1) (Fintype.card V) := by
    refine estimates_of_le h2 ?_
    rw [hc]
    nlinarith [sq_nonneg (Real.log (Fintype.card V))]
  exact ⟨h1,h1.mono (by omega)⟩

end TopologicalFLM.Geometry
