module

public import TopComb.Dimension.FreeActionGenus
public import TopComb.Index.GroupGenusGIndex
public import TopComb.Index.GroupGenusZ2

/-!
# The index of a free paracompact space and Dold's theorem

For a free continuous action of a finite group `G` on a paracompact Hausdorff space `Y` of covering
dimension at most `n`:
* `TopComb.GIndex.gIndex_le_of_coveringDimLE`: `ind_G Y ≤ n` (J. Matoušek, *Using the Borsuk–Ulam
  Theorem*, p. 151, footnote 3);
* `TopComb.Z2.ind_le_of_coveringDimLE`: `ind Y ≤ n` for free `ℤ₂`-spaces (p. 96, footnote 2);
* `TopComb.GIndex.isEmpty_equivariantMap_of_coveringDimLE`: Dold's theorem, no `G`-map from an
  `n`-connected `G`-space to `Y` when `G` is nontrivial (Theorem 6.2.6 of the book;
  A. Dold, *Simple proofs of some Borsuk–Ulam results*, Contemp. Math. 19 (1983)).

All three come from `TopComb.GroupGenus.genusLE_succ_of_coveringDimLE` (the translates of `n + 1`
open slices cover `Y`) and the genus–index bridge `TopComb.GroupGenus.genus_le_succ_iff_gIndex_le`.
-/

@[expose] public section

noncomputable section

namespace TopComb

open GroupGenus

variable {Y : Type*} [TopologicalSpace Y] [ParacompactSpace Y] [T2Space Y] {n : ℕ}

namespace GIndex

variable {G : Type} [Group G] [Finite G] [MulAction G Y] [ContinuousConstSMul G Y]

/-- **`ind_G Y ≤ dim Y`** for a free paracompact `G`-space `Y`. -/
theorem gIndex_le_of_coveringDimLE (hfree : IsFreeAction G Y) (hdim : CoveringDimLE Y n) :
    gIndex G Y ≤ n :=
  genus_le_succ_iff_gIndex_le.1 (genus_le_iff.2 (genusLE_succ_of_coveringDimLE hfree hdim))

/-- **Dold's theorem for paracompact spaces.** For a nontrivial finite group `G`, there is no
`G`-map from an `n`-connected `G`-space to a free paracompact `G`-space of covering dimension at
most `n`. -/
theorem isEmpty_equivariantMap_of_coveringDimLE [Nontrivial G] {X : Type*} [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (hX : TopologicalSpace.IsConnBelow (n + 1) X)
    (hfree : IsFreeAction G Y) (hdim : CoveringDimLE Y n) : IsEmpty (EquivariantMap G X Y) := by
  refine ⟨fun f => ?_⟩
  have h := (natCast_lt_gIndex_of_isConnBelow hX).trans_le
    ((gIndex_mono f).trans (gIndex_le_of_coveringDimLE hfree hdim))
  exact lt_irrefl _ h

end GIndex

namespace Z2

variable [MulAction ℤˣ Y] [ContinuousConstSMul ℤˣ Y]

/-- **`ind Y ≤ dim Y`** for a free paracompact `ℤ₂`-space `Y`. -/
theorem ind_le_of_coveringDimLE (hfree : IsFreeAction ℤˣ Y) (hdim : CoveringDimLE Y n) :
    ind Y ≤ n :=
  genus_z2_le_succ_iff.1 (GroupGenus.genus_le_iff.2 (genusLE_succ_of_coveringDimLE hfree hdim))

end Z2

end TopComb
