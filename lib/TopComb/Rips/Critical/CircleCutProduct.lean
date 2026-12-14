module

public import TopComb.Circle.Separation
public import TopComb.Rips.Critical.CircleTransitions
public import TopComb.Rips.Critical.CirclePacking

@[expose] public section

/-!
# Strict separation of cyclic supports by products of linear forms (forwarding module)

The product of cut forms is constructed in `Circle/Separation.lean`
(`TopComb.Circle.CircleTransitions.exists_separator_of_samples`); the name below is a deprecated
alias.
-/

namespace TopComb.Rips.CircleTransitions

@[deprecated (since := "2026-12-13")] alias exists_separator_of_samples :=
  TopComb.Circle.CircleTransitions.exists_separator_of_samples

end TopComb.Rips.CircleTransitions
