module

public import TopComb.TransformationGroups.OrbitTypeFiniteness

/-! # Finiteness of the actual stabilizers for a toral action -/

@[expose] public section

open Set MulAction

namespace TopComb

/-- On an orientable manifold of finite type the isotropy groups themselves form
a finite set. This also works for disconnected compact abelian Lie groups. -/
theorem finite_stabilizers_of_isFiniteType {M : Type*} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] {n : ℕ} (hMe : Cech.IsLocallyEuclidean n M)
    (ho : Cech.IsOrientable ℤ n M) (hft : Cech.IsFiniteType M)
    {G : Type*} [CommGroup G] [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [MulAction G M] [ContinuousSMul G M]
    (hM : IsLocallySmooth G M) :
    (range (stabilizer G : M → Subgroup G)).Finite := by
  obtain ⟨K, hK, hP⟩ :=
    exists_isCompact_inter_connectedComponentIn_fixedPoints_nonempty hMe ho hft hG hM
  exact finite_range_stabilizer_of_inter_connectedComponentIn_nonempty hG hM hK hP

end TopComb
