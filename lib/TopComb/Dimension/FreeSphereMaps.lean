module

public import TopComb.Dimension.Dold
public import TopComb.CellAction.GIndex
import TopComb.Dimension.PaperLib
import PaperLib.Topology.Dimension.NobelingPontryagin

/-!
# Equivariant maps between spheres

Dold's theorem compares the connectivity of the source sphere with the covering dimension
of the target sphere. The dimension bound comes from the vendored PaperLib. Specializing
to a cyclic group of prime order gives the statement of the Borsuk–Ulam theorem in M. Singh,
*A simple proof of the Borsuk–Ulam theorem for ℤₚ-actions* (arXiv:1008.1134), where it is
unnumbered. Only the statement is formalized; the proof here is Dold's, not Singh's.
-/

@[expose] public section

namespace TopComb

open Examples

/-- The unit sphere in real Euclidean space of dimension `n + 1` has covering dimension at
most `n`, in the finite open refinement formulation. -/
theorem coveringDimLE_sphere (n : ℕ) : CoveringDimLE (Sphere n) n :=
  coveringDimLE_iff_hasCoveringDimLE.mpr (hasCoveringDimLE_sphere n)

/-- For a nontrivial finite group acting continuously on two spheres, freeness on the
target alone forces the dimension inequality for an equivariant map. -/
theorem le_of_equivariantMap_sphere {G : Type} [Group G] [Finite G] [Nontrivial G] {n m : ℕ}
    [MulAction G (Sphere n)] [ContinuousConstSMul G (Sphere n)]
    [MulAction G (Sphere m)] [ContinuousConstSMul G (Sphere m)]
    (hfree : IsFreeAction G (Sphere m)) (f : EquivariantMap G (Sphere n) (Sphere m)) :
    n ≤ m := by
  by_contra! h
  exact (GIndex.isEmpty_equivariantMap_of_coveringDimLE
    ((isConnBelow_sphere n).mono (Nat.succ_le_of_lt h)) hfree (coveringDimLE_sphere m)).false f

/-- **The Borsuk–Ulam theorem as stated in Singh (arXiv:1008.1134).** For free continuous
actions of the cyclic group of prime order `p`, an equivariant map from the `n`-sphere to the
`m`-sphere implies `n ≤ m`. -/
theorem le_of_free_cyclic_sphere_map {p n m : ℕ} [Fact p.Prime]
    [MulAction (Multiplicative (ZMod p)) (Sphere n)]
    [ContinuousConstSMul (Multiplicative (ZMod p)) (Sphere n)]
    [MulAction (Multiplicative (ZMod p)) (Sphere m)]
    [ContinuousConstSMul (Multiplicative (ZMod p)) (Sphere m)]
    (_hsource : IsFreeAction (Multiplicative (ZMod p)) (Sphere n))
    (htarget : IsFreeAction (Multiplicative (ZMod p)) (Sphere m))
    (f : EquivariantMap (Multiplicative (ZMod p)) (Sphere n) (Sphere m)) : n ≤ m :=
  le_of_equivariantMap_sphere htarget f

end TopComb
