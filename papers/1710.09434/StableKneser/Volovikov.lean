module

public import TopComb.Volovikov.SphereIndex

@[expose] public section

/-! # Volovikov's lemma for mod-`p` cohomology spheres -/

open TopComb TopComb.Volovikov

namespace StableKneser

/-- Lemma 5.1 for a finitistic paracompact Hausdorff cohomology sphere.
The group acts without a global fixed point on the target. The source
has vanishing reduced mod-`p` singular cohomology through degree `n`. -/
theorem lemma_5_1_cohomologySphere {p n : ℕ} [Fact p.Prime]
    {G X Y : Type} [Group G] [Finite G] [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction G X] [MulAction G Y] [ContinuousConstSMul G X] [ContinuousConstSMul G Y]
    [ParacompactSpace Y] [T2Space Y]
    (hcomm : ∀ g h : G, g * h = h * g) (hexp : ∀ g : G, g ^ p = 1)
    (hfin : Cech.Finitistic Y) (hfree : ∀ y : Y, ∃ g : G, g • y ≠ y)
    (hX : AcyclicThrough (ZMod p) X n) (hY : IsCohomologySphere (ZMod p) Y n) :
    ¬ Nonempty (EquivariantMap G X Y) :=
  not_equivariant_of_index_le_of_acyclicThrough hX
    (volovikovIndex_cohomologySphere hcomm hexp hfin hfree hY).le

end StableKneser
