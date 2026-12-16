module

public import TopComb.Index.GroupGenus
public import TopComb.Index.Genus

@[expose] public section

/-!
# Group genus and involution genus

The group genus for the two-element group `ℤˣ` agrees with `TopComb.Z2.genus`
(`TopComb.GroupGenus.genus_z2`). Its open slices are exactly the open sets disjoint from their
antipodal translates (`TopComb.GroupGenus.genusLE_z2_iff`, in `TopComb.Index.Genus`). This
identifies the general Schwarz genus, as in Definition 2.1 of arXiv:1211.5003, with the
Krasnosel'skii–Schwarz genus of an involution.

For normal spaces with continuous action, the index comparison in `TopComb.Index.Genus`
therefore applies to the group genus. No freeness assumption is needed for the compatibility
statements: both definitions take the value `∞` when the action has a fixed point.
-/

noncomputable section

namespace TopComb.GroupGenus

variable {X : Type*} [TopologicalSpace X] [MulAction ℤˣ X]

/-- Schwarz genus for the two-element group agrees with Krasnosel'skii–Schwarz genus,
including the empty space and actions which are not free. -/
theorem genus_z2 : genus ℤˣ X = Z2.genus X := by
  simp only [genus, Z2.genus, genusLE_z2_iff]

/-- For a normal space, the genus upper bound `d + 1` for the two-element group is equivalent
to an antipodal sphere-index upper bound `d` (Schwarz's genus-index correspondence). -/
theorem genusLE_z2_succ_iff [NormalSpace X] [ContinuousConstSMul ℤˣ X] {d : ℕ} :
    GenusLE ℤˣ X (d + 1) ↔ Z2.IndexLE X d := by
  rw [genusLE_z2_iff, Z2.genusLE_succ_iff]

/-- The numerical genus-index upper-bound correspondence for the two-element group,
in the normal-space form of Schwarz's genus-index correspondence. -/
theorem genus_z2_le_succ_iff [NormalSpace X] [ContinuousConstSMul ℤˣ X] {d : ℕ} :
    genus ℤˣ X ≤ (d + 1 : ℕ) ↔ Z2.ind X ≤ d := by
  rw [genus_z2, Z2.genus_le_succ_iff]

/-- The group genus of an involution is the index plus one, in the normal-space form of
Schwarz's genus-index correspondence. The empty space is covered by `genus_eq_zero_iff`. -/
theorem genus_z2_eq_succ_iff [NormalSpace X] [ContinuousConstSMul ℤˣ X] {d : ℕ} :
    genus ℤˣ X = (d + 1 : ℕ) ↔ Z2.ind X = d := by
  rw [genus_z2, Z2.genus_eq_succ_iff]

end TopComb.GroupGenus
