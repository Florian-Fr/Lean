module

public import TopComb.Circle.Transitions

@[expose] public section

/-!
# Counting the sign changes of an ordered antipodal half-circle (forwarding module)

The transition count moved to `TopComb.Circle.Transitions` (namespace
`TopComb.Circle.CircleTransitions`); the names below are deprecated aliases.
-/

namespace TopComb.Rips.CircleTransitions

@[deprecated (since := "2026-12-13")] alias changes := TopComb.Circle.CircleTransitions.changes
@[deprecated (since := "2026-12-13")] alias preceding :=
  TopComb.Circle.CircleTransitions.preceding
@[deprecated (since := "2026-12-13")] alias signed_prefix :=
  TopComb.Circle.CircleTransitions.signed_prefix
@[deprecated (since := "2026-12-13")] alias odd_card_changes :=
  TopComb.Circle.CircleTransitions.odd_card_changes
@[deprecated (since := "2026-12-13")] alias card_changes_le :=
  TopComb.Circle.CircleTransitions.card_changes_le

end TopComb.Rips.CircleTransitions
