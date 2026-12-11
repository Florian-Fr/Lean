module

public import TopComb.MW.Main.LMLAngularTower
public import TopComb.MW.Main.LMLInitialFixedChart

@[expose] public section

/-! # The relative local model from the unstabilized annular tube -/

namespace TopComb.MW.LinearFrame.LML

/-- An extended tube respecting the prescribed annulus gives both sheets and
both relative collar conditions in the original coordinates. -/
theorem RelativeProblem.hasRelativeLocalModel_of_extendedTube {k : ℕ} (B : RelativeProblem k)
    (T : ExtendedTube B.data B.annulus) : HasRelativeLocalModel B.data B.annulus := by
  obtain ⟨Q⟩ := T.exists_fixedChart B.dimension B.end_eq
  exact B.hasRelativeLocalModel_of_initialChart Q

/-- The only geometric input to this implication is existence of a product
tube in the original slice, with the prescribed parametrization at its seam. -/
theorem lmlInput_of_annularTubes (k : ℕ)
    (tube : ∀ B : RelativeProblem k, Nonempty (ExtendedTube B.data B.annulus)) : LMLInput k := by
  intro d ni nr D hdim hrank A hpl hi hend hm hoff
  let B : RelativeProblem k := ⟨d,ni,nr,D,hdim,hrank,A,hpl,hi,hend,hm,hoff⟩
  obtain ⟨T⟩ := tube B
  exact B.hasRelativeLocalModel_of_extendedTube T

end TopComb.MW.LinearFrame.LML
