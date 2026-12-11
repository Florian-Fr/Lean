module

public import TopComb.MW.LML.BlockPoleCorrection
public import TopComb.MW.LML.BlockPrismRimConcordance
public import TopComb.MW.LML.BlockFacetDescent
public import TopComb.MW.LML.BlockStabilizeLast

@[expose] public section

/-! # One-rank desuspension of a positive-dimensional compact block rim

The relative meridian concordance aligns the north section. The sublevel
comparison aligns a small north facet, from which the rank-smaller correction
is obtained by restriction. Both changes are absorbed by actual ambient
extensions.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

/-- A block rim change has a rank-smaller correction in the LML stable range. -/
theorem exists_blockRim_descent {k m : ℕ} (hk : 0 < k) (hr : k+2 ≤ m) (δ : BlockRim k (m+1)) :
    ∃ a : BlockRim k m, RimExtends ((stabilizeLast a.val).trans δ.val) := by
  obtain ⟨f,U,bottom,top,block,pole⟩ := exists_block_pole_correction hk hr δ
  obtain ⟨C⟩ := exists_rimConcordance_of_prism f U bottom top
  obtain ⟨a,h⟩ := exists_north_block_correction_of_fixed_pole (by omega) ⟨δ.val.trans f,block⟩ pole
  refine ⟨a,(h.trans C.extends.symm).congr (fun x => ?_)⟩
  exact f.toHomeomorph.symm_apply_apply _

end TopComb.MW.LinearFrame.LML
