module

public import TopComb.MW.LML.BlockDescent
public import TopComb.MW.LML.BlockRankReduction

@[expose] public section

/-! # Transverse rank stability for the prescribed relative surgery framing -/

namespace TopComb.MW.LinearFrame.LML

/-- In the surgery range a change of the marked product framing can be corrected
in the directions transverse to the prescribed annulus. Its stabilization then
extends on the full closed disk with exactly the required boundary values. -/
theorem blockRimStability : BlockRimStabilityStmt :=
  blockRimStability_of_oneStep fun _ _ hk hr δ => exists_blockRim_descent hk hr δ

end TopComb.MW.LinearFrame.LML
