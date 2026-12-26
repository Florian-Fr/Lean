import TopComb.Connectivity.SpaceJoin

/-!
# The connectivity of joins

The join `X ∗ Y` (`TopComb.QuotientJoin X Y`) is the quotient of `X × Y × [0, 1]` in which
`(x, y, 0)` does not depend on `x` and `(x, y, 1)` does not depend on `y`. If `X` is `k`-connected
and `Y` is `l`-connected, then `X ∗ Y` is `(k + l + 2)`-connected
(`TopComb.isNConnected_quotientJoin`).

`TopologicalSpace.IsNConnected n X` says that `X` is nonempty and its homotopy groups `π_ i X x`,
`i ≤ n`, are trivial. `TopologicalSpace.IsConnBelow m X` says the same for `i < m`; it includes
"`(-1)`-connected", which means nonempty, as the case `m = 0`, and
`TopComb.isConnBelow_quotientJoin` is the theorem in this form. The spaces are in `Type`.
-/

open TopComb TopologicalSpace
open scoped Topology

/-- The join of two circles (a three-sphere) is simply connected, and its second homotopy group is
trivial. -/
example : SimplyConnectedSpace (QuotientJoin Circle Circle) ∧
    ∀ z : QuotientJoin Circle Circle, Subsingleton (π_ 2 (QuotientJoin Circle Circle) z) := by
  have hc : IsNConnected 0 Circle := isNConnected_zero_iff_pathConnectedSpace.2 inferInstance
  have h : IsNConnected 2 (QuotientJoin Circle Circle) := isNConnected_quotientJoin hc hc
  exact ⟨h.simplyConnectedSpace one_le_two, h.2 2 le_rfl⟩

/-- The join of three nonempty spaces is simply connected. For three discrete spaces with three
points it is the complex of the rainbow simplices with nine vertices in three colors. -/
example {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [Nonempty X]
    [Nonempty Y] [Nonempty Z] : SimplyConnectedSpace (QuotientJoin (QuotientJoin X Y) Z) := by
  have hXY : IsConnBelow 1 (QuotientJoin X Y) :=
    isConnBelow_quotientJoin ((isConnBelow_zero X).2 ‹_›) ((isConnBelow_zero Y).2 ‹_›)
  have h : IsConnBelow 2 (QuotientJoin (QuotientJoin X Y) Z) :=
    isConnBelow_quotientJoin hXY ((isConnBelow_zero Z).2 ‹_›)
  exact (isConnBelow_succ_iff_isNConnected'.1 h).simplyConnectedSpace le_rfl
