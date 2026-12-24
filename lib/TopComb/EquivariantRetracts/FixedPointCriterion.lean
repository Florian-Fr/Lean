module

public import TopComb.EquivariantRetracts.Characterization
public import TopComb.TransformationGroups.TrivialFixed

/-! # Fixed-point tests for equivariant Euclidean neighbourhood retracts -/

@[expose] public section

open Set MulAction TopologicalSpace

namespace TopComb

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [MetrizableSpace X] [SeparableSpace X] {n : ℕ}

/-- The all-subgroups form of Jaworowski's criterion. Necessity holds even for
subgroups which are neither isotropy groups nor closed. -/
theorem isGENR_iff_all_fixedPoints (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hdim : HasCoveringDimLE X n) :
    IsGENR G X ↔ LocallyCompactSpace X ∧ (range (orbitTypeOf G : X → OrbitType G)).Finite ∧
      ∀ H : Subgroup G, IsENR (fixedSubMulAction H X) := by
  constructor
  · intro h
    exact ⟨h.isENR.locallyCompactSpace, ((isGENR_iff hG).mp h).2.2.2.2.1,
      fun H => (h.fixedPoints H).isENR⟩
  · rintro ⟨hX, hf, he⟩
    exact (isGENR_iff hG).mpr ⟨inferInstance, inferInstance, ⟨n, hdim⟩, hX, hf,
      fun x => he (stabilizer G x)⟩

/-- For a finite group no separate orbit-type or local compactness assumptions
are needed. The trivial subgroup already tests the underlying space. -/
theorem isGENR_iff_fixedPoints_of_finite [Finite G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hdim : HasCoveringDimLE X n) :
    IsGENR G X ↔ ∀ H : Subgroup G, IsENR (fixedSubMulAction H X) := by
  rw [isGENR_iff_all_fixedPoints hG hdim]
  refine ⟨fun h => h.2.2, fun h => ⟨?_, ?_, h⟩⟩
  · exact ((h ⊥).of_homeomorph (fixedSubMulActionBotHomeomorph G X)).locallyCompactSpace
  · exact (Set.finite_range (OrbitType.mk : Subgroup G → OrbitType G)).subset
      (fun _ ⟨x, hx⟩ => ⟨stabilizer G x, hx⟩)

end TopComb
