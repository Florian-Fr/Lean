module

public import Mathlib.Order.Defs.PartialOrder

@[expose] public section

namespace MetricReconstruction

/-- The side of a scale cut to which an endpoint is assigned. For rank rectangle
counts, a closed birth and an open death are assigned to the cell before the cut. -/
inductive PersistenceEndpointSide where
  | before
  | after
  deriving DecidableEq

/-- Membership of a decorated coordinate in a cell bounded by two cuts. -/
def PersistenceEndpointSide.InCell {α : Type*} [Preorder α]
    (side : PersistenceEndpointSide) (lo hi x : α) : Prop :=
  match side with
  | .before => lo < x ∧ x ≤ hi
  | .after => lo ≤ x ∧ x < hi

end MetricReconstruction
