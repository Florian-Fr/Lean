module

public import RandomInvolution.Cover
public import Mathlib.Topology.Homotopy.Lifting
public import TauCeti.Topology.Homotopy.HomotopyGroup.Covering

@[expose] public section

/-!
# Homotopy groups of `Z(G)` from those of `Z̃(G)`

The deduction of Theorem 1 (1)–(3) of arXiv:2210.11316 from Theorem 9 (1)–(2), for a fixed graph
`G`: since `|Z̃(G)| → |Z(G)|` is a double cover (`theorem_11_cover`),

* if `|Z̃(G)|` is simply connected, `π₁(Z(G)) ≅ ℤ/2` at every basepoint
  (`pi_one_Z_of_simplyConnected`);
* `π_k(Z(G)) ≅ π_k(Z̃(G))` for every `k ≥ 2` (`homotopyGroup_Z_equiv`).
-/

noncomputable section
open TopComb
open scoped Topology

namespace RandomInvolution

/-- The two units of `ℤ` form a cyclic group of order two. -/
def unitsMulEquiv : ℤˣ ≃* Multiplicative (ZMod 2) where
  toFun u := if u = 1 then 1 else Multiplicative.ofAdd 1
  invFun a := if a = 1 then 1 else -1
  left_inv u := by rcases Int.units_eq_one_or u with rfl | rfl <;> decide
  right_inv a := by
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective a
    fin_cases a <;> decide
  map_mul' u w := by
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or w with rfl | rfl <;> decide

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Theorem 1 (1) of arXiv:2210.11316, the deterministic step after Theorem 9: if `|Z̃(G)|` is
simply connected, then `π₁(Z(G)) ≅ ℤ/2` at every basepoint. -/
theorem pi_one_Z_of_simplyConnected [SimplyConnectedSpace (Ztilde G)] (y : Zpoints G) :
    Nonempty (FundamentalGroup (Zpoints G) y ≃* Multiplicative (ZMod 2)) := by
  let := OrbitCover.signs (iota G) (iota_involutive G)
  have hp : IsQuotientCoveringMap (proj G) ℤˣ := theorem_11_cover G
  obtain ⟨x, hx⟩ := proj_surjective G y
  exact ⟨((hp.fundamentalGroupEquiv ⟨x, hx⟩).trans
    (MulOpposite.opMulEquiv (M := ℤˣ)).symm).trans unitsMulEquiv⟩

/-- Theorem 1 (2)–(3) of arXiv:2210.11316, the deterministic step after Theorem 9:
`π_k(Z(G)) ≅ π_k(Z̃(G))` for every `k ≥ 2`. -/
theorem homotopyGroup_Z_equiv (k : ℕ) (x : Ztilde G) :
    Nonempty (π_ (k + 2) (Ztilde G) x ≃* π_ (k + 2) (Zpoints G) (proj G x)) := by
  let := OrbitCover.signs (iota G) (iota_involutive G)
  have hp : IsQuotientCoveringMap (proj G) ℤˣ := theorem_11_cover G
  exact ⟨hp.isCoveringMap.homotopyGroupPiMulEquiv x k⟩

end RandomInvolution
