module

public import TopComb.PosetSorting.GapModel
public import TopComb.Convex.NetworkFaces

/-! # Three support directions for the gaps of a marked chain -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace TopComb.PosetSorting.GapModel

variable {V E : Type*} (P : GapModel V E)

def base (e : E) : ℝ := if e = P.c then 3 else if e ∈ P.B then 1 else 0

def first (e : E) : ℝ := if e = P.a ∨ e = P.c then 1 else 0

def second (e : E) : ℝ := if e = P.b ∨ e = P.c then 1 else 0

def outer (e : E) : ℝ := if e = P.c then 1 else 0

end TopComb.PosetSorting.GapModel
