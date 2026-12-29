module

public import PaperLib.Topology.Dimension.CoveringDimension

/-!
# The compact topological dimension

The compact topological dimension `dim_c X` of a space is the supremum of the covering dimensions of
its compact subsets (`TopComb.compactCoveringDim`). It is used by B. Kleiner, *The local structure
of length spaces with curvature bounded above*, Math. Z. 231 (1999), 409–456, and by S. Ivanov,
*On Helly's theorem in geodesic spaces*, arXiv:1401.6654. The empty space has the value `⊥`.
-/

@[expose] public section

namespace TopComb

variable {X : Type*} [TopologicalSpace X]

variable (X) in
/-- The **compact topological dimension** `dim_c X`: the supremum of the covering dimensions of the
compact subsets of `X`. -/
noncomputable def compactCoveringDim : WithBot ℕ∞ :=
  ⨆ (K : Set X) (_ : IsCompact K), coveringDim K

/-- The compact topological dimension is at most `n` if and only if every compact subset has
covering dimension at most `n`. -/
theorem compactCoveringDim_le_iff {n : ℕ} :
    compactCoveringDim X ≤ n ↔ ∀ K : Set X, IsCompact K → HasCoveringDimLE K n := by
  simp only [compactCoveringDim, iSup_le_iff, coveringDim_le_iff]

end TopComb
