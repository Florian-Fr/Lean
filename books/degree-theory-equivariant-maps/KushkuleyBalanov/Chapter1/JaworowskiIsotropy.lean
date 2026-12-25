module

public import TopComb.EquivariantRetracts.Characterization

/-!
# Chapter 1, §1.3. Jaworowski's characterization in terms of the isotropy groups

A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*,
Corollary 1.3 (p. 27). The assumption that the fixed point set is a Euclidean neighbourhood retract
is made for the isotropy groups of the action, as in the book.
-/

@[expose] public section

open Set TopologicalSpace MulAction TopComb

namespace KushkuleyBalanov

/-- **Corollary 1.3** (Jaworowski, p. 27). Let the compact Lie group `G` act with finitely many
orbit types on a locally compact separable metric space `X` of finite covering dimension. Then `X`
is a `G`-ENR if and only if `X^H` is a Euclidean neighbourhood retract for each isotropy group `H`
of `X`. -/
theorem corollary_1_3_isotropy {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TopologicalSpace X] [MetrizableSpace X] [SeparableSpace X]
    [LocallyCompactSpace X] [MulAction G X] [ContinuousSMul G X]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {n : ℕ} (hd : HasCoveringDimLE X n)
    (hfin : (range (orbitTypeOf G : X → OrbitType G)).Finite) :
    IsGENR G X ↔ ∀ x : X, IsENR (fixedSubMulAction (stabilizer G x) X) := by
  rw [isGENR_iff hG]
  exact ⟨fun h => h.2.2.2.2.2, fun h => ⟨‹_›, ‹_›, ⟨n, hd⟩, ‹_›, hfin, h⟩⟩

end KushkuleyBalanov
