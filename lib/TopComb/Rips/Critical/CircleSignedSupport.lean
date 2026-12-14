module

public import TopComb.Circle.Separation
public import TopComb.Rips.Critical.CirclePacking
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-!
# Signed samples on one half-turn of the circle (forwarding module)

The signed samples are constructed in `Circle/Separation.lean`
(`TopComb.Circle.exists_halfTurn_rep`, `TopComb.Circle.exists_signed_samples_of_radius`,
`TopComb.Circle.exists_signed_samples`); the names below are deprecated aliases.
-/

namespace TopComb.Rips

@[deprecated (since := "2026-12-13")] alias exists_halfTurn_rep :=
  TopComb.Circle.exists_halfTurn_rep
@[deprecated (since := "2026-12-13")] alias exists_signed_samples_of_radius :=
  TopComb.Circle.exists_signed_samples_of_radius
@[deprecated (since := "2026-12-13")] alias exists_signed_samples :=
  TopComb.Circle.exists_signed_samples

end TopComb.Rips
