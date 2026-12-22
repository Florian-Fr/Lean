module

public import KushkuleyBalanov.Chapter1.Kuratowski
public import TopComb.Dimension.OrbitSpace
public import TopComb.TransformationGroups.TrivialFixed

/-!
# Equivariant extension on the free part

Kushkuley and Balanov, Chapter 1, §1.3, Lemma 1.17 (p. 26). Only one isotropy
type occurs off the prescribed subset, and the pertinent fixed space is the entire
target. A dimension bound on the complement itself suffices because the orbit
projection there admits local sections.
-/

@[expose] public section

open Set Topology TopologicalSpace MulAction TopComb

namespace KushkuleyBalanov

variable {G X Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [MetrizableSpace X] [MulAction G X]
  [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [CompactSpace Y] {A : Set X} {n : ℕ}
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (ha : IsClosed A)
  (hi : ∀ g : G, ∀ a ∈ A, g • a ∈ A) (hfree : ∀ x ∉ A, stabilizer G x = ⊥)
  (hY : IsENR Y) (hc : IsConnBelow n Y) (f : C(A, Y))
  (hf : ∀ g : G, ∀ a : A, f ⟨g • (a : X), hi g a a.2⟩ = g • f a)

include hG ha hfree hY hc hf

/-- **Lemma 1.17** (p. 26) for compact Euclidean neighborhood retracts. The
dimension bound concerns the orbit space of the free complement. -/
theorem lemma_1_17
    (hdim : HasCoveringDimLE (Quotient.mk (orbitRel G X) '' Aᶜ : Set (orbitRel.Quotient G X)) n) :
    ∃ F : C(X, Y), (∀ g : G, ∀ x, F (g • x) = g • F x) ∧ ∀ a : A, F a = f a := by
  have ht (x : X) (hx : x ∉ A) : orbitTypeOf G x = OrbitType.mk ⊥ :=
    congrArg OrbitType.mk (hfree x hx)
  have hfin : (orbitTypeOf G '' Aᶜ).Finite :=
    (finite_singleton (OrbitType.mk (⊥ : Subgroup G))).subset
      (image_subset_iff.mpr fun x hx => ht x hx)
  refine theorem_1_3 hG ha hi hfin ?_ f hf
  rintro H ⟨x, hx, rfl⟩
  rw [hfree x hx]
  have he : pointsOfType G (⊥ : Subgroup G) \ A = Aᶜ := by
    ext y
    exact ⟨fun h => h.2, fun hy => ⟨ht y hy, hy⟩⟩
  let e := fixedSubMulActionBotHomeomorph G Y
  have : Nonempty Y := hc.1
  have : Nonempty (fixedSubMulAction (⊥ : Subgroup G) Y) := ⟨e.symm (Classical.choice hc.1)⟩
  refine ⟨n, he.symm ▸ hdim, e.symm.compactSpace, ?_, (IsConnBelow.homeomorph_iff e n).mpr hc⟩
  exact isENR_iff.mpr ((isENR_iff.mp hY).of_homeomorph e.symm)

omit ha hY hc hf in
include hi in
/-- The free complement projects onto a subset of the orbit space of no
larger dimension. The quotient of the complement embeds onto this image. -/
theorem hasCoveringDimLE_free_image (hdim : HasCoveringDimLE (Aᶜ : Set X) n) :
    HasCoveringDimLE (Quotient.mk (orbitRel G X) '' Aᶜ : Set (orbitRel.Quotient G X)) n := by
  let S : SubMulAction G X := ⟨Aᶜ, fun g x hx hg => hx (by
    simpa using hi g⁻¹ (g • x) hg)⟩
  have : MetrizableSpace S := (IsEmbedding.subtypeVal : IsEmbedding ((↑) : S → X)).metrizableSpace
  have ht (s : S) : orbitTypeOf G s = OrbitType.mk ⊥ := by
    apply congrArg OrbitType.mk
    refine bot_unique fun g hg => ?_
    have hm : g ∈ stabilizer G (s : X) := congrArg Subtype.val (mem_stabilizer_iff.mp hg)
    rwa [hfree s s.2] at hm
  have hd := hasCoveringDimLE_orbitRel_quotient_of_forall_orbitTypeOf_eq hG ht hdim
  let p := orbitSpaceMap ((↑) : S → X) fun g s => SubMulAction.val_smul g s
  have he : range p = Quotient.mk (orbitRel G X) '' Aᶜ := by
    ext q
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨s, rfl⟩ := Quotient.mk_surjective u
      exact ⟨s, s.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Quotient.mk (orbitRel G S) ⟨x, hx⟩, rfl⟩
  rw [← he]
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := S)
  exact (isEmbedding_orbitSpaceMap_subtype S).toHomeomorph.symm.isEmbedding.hasCoveringDimLE hd

/-- Lemma 1.17 with a dimension bound on the complement before taking orbits. -/
theorem lemma_1_17_of_dim (hdim : HasCoveringDimLE (Aᶜ : Set X) n) :
    ∃ F : C(X, Y), (∀ g : G, ∀ x, F (g • x) = g • F x) ∧ ∀ a : A, F a = f a := by
  apply lemma_1_17 hG ha hi hfree hY hc f hf
  exact hasCoveringDimLE_free_image hG hi hfree hdim

end KushkuleyBalanov
