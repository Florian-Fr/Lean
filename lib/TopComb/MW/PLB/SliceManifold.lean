module

public import TopComb.MW.PLB.Statements
public import TopComb.PLMfd.SliceManifold

@[expose] public section

/-!
# `SliceManifoldStmt` (Lemma X)

`TopComb.MW.L4.sliceManifoldStmt : SliceManifoldStmt`, from `TopComb.isPLManifold_slice` and
`TopComb.isPLInteriorPoint_slice_iff`.
-/

noncomputable section

namespace TopComb.MW.L4

/-- **Lemma X.** -/
theorem sliceManifoldStmt : SliceManifoldStmt := fun _ _ _ _ _ _ hδ hσ hv =>
  ⟨isPLManifold_slice hδ hσ hv, fun _ hx => isPLInteriorPoint_slice_iff hδ hσ hv hx⟩

end TopComb.MW.L4
