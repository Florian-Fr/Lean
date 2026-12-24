module

public import TopComb.CompactLie.StructureTheorem

/-!
# Chapter 0, Section 6: the structure of compact connected Lie groups

Theorem 0.6.9 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), p. 30, for Mathlib's model of a Lie group: a group `G` with a smooth structure
`LieGroup I ∞ G` modelled on a finite-dimensional real space `E`, as in
`CompactTransformationGroups/Chapter0Section6.lean`.

The identity component `T₀` of the centre is `connectedComponentIn (Subgroup.center G : Set G) 1`.
A topological group is *simple* as on p. 29: it is nonabelian and has no nontrivial proper
connected normal subgroups. The factors `G₁, …, G_k` form a family indexed by `Fin k`, and `K` is
the kernel of the multiplication homomorphism `φ : T₀ × G₁ × ⋯ × G_k → G`; the isomorphism
`(T₀ × G₁ × ⋯ × G_k) / K ≈ G` is an isomorphism of topological groups induced by `φ`.

* Theorem 0.6.9: `theorem_0_6_9`, and the decomposition of the Lie algebra
  `𝔤 = 𝔷 ⊕ 𝔤₁ ⊕ ⋯ ⊕ 𝔤_k` (p. 29) in `theorem_0_6_9_lieAlgebra`.

The proof follows the book: an `Ad`-invariant inner product splits the Lie algebra into its centre
and its simple ideals `𝔤ᵢ`, and `Gᵢ` is the identity component of the subgroup of the closure of
the commutator subgroup centralizing the other ideals. That `Gᵢ` is simple and that each simple
normal subgroup is one of the `Gᵢ` (stated on p. 29 without proof) is proved by showing that a
subgroup normalized by `Gᵢ` and containing a noncentral element of `Gᵢ` contains a neighbourhood
of `1` in `Gᵢ`.
-/

@[expose] public section

open Manifold

open scoped ContDiff

namespace CompactTransformationGroups

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)

/-- **Theorem 0.6.9**, the Lie algebra (p. 29). The Lie algebra `𝔤` of a compact Lie group is
`𝔷 ⊕ 𝔤₁ ⊕ ⋯ ⊕ 𝔤_k`, where `𝔷` is its centre and `𝔤₁, …, 𝔤_k` are its finitely many simple
ideals (minimal nonzero ideals that are not abelian). -/
theorem theorem_0_6_9_lieAlgebra {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [CompactSpace G] :
    let 𝔤 := LeftInvariantDerivation I G
    let s := {J : LieIdeal ℝ 𝔤 | IsAtom J ∧ ¬IsLieAbelian J}
    LieAlgebra.center ℝ 𝔤 ⊔ sSup s = ⊤ ∧ s.Finite ∧ Disjoint (LieAlgebra.center ℝ 𝔤) (sSup s) ∧
      sSupIndep s :=
  TopComb.CompactLieStructure.lieAlgebra_eq_center_sup_simpleIdeals I

/-- **Theorem 0.6.9** (p. 30). Let `G` be a compact connected Lie group. Then
`G ≈ (T₀ × G₁ × ⋯ × G_k) / K`, where `T₀` is the identity component of the centre of `G`, the
`Gᵢ` are the simple normal subgroups of `G` (closed, connected, distinct, and every normal
subgroup that is nonabelian and has no nontrivial proper connected normal subgroups is one of
them), and `K` is a finite central subgroup of the product: the kernel of the multiplication
homomorphism `φ : T₀ × G₁ × ⋯ × G_k → G`, which is continuous and surjective. -/
theorem theorem_0_6_9 {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [CompactSpace G] [ConnectedSpace G] :
    ∃ (k : ℕ) (T₀ : Subgroup G) (S : Fin k → Subgroup G) (φ : T₀ × (∀ i, S i) →* G),
      (T₀ : Set G) = connectedComponentIn (Subgroup.center G : Set G) 1 ∧
      IsClosed (T₀ : Set G) ∧
      (∀ i, IsClosed (S i : Set G) ∧ IsConnected (S i : Set G)) ∧
      Function.Injective S ∧
      {N : Subgroup G | N.Normal ∧ (∃ a b : N, a * b ≠ b * a) ∧
        ∀ L : Subgroup N, L.Normal → IsConnected (L : Set N) → L = ⊥ ∨ L = ⊤} = Set.range S ∧
      (∀ t : T₀, φ (t, 1) = t) ∧ (∀ i (g : S i), φ (1, Pi.mulSingle i g) = g) ∧
      Continuous φ ∧ Function.Surjective φ ∧
      (φ.ker : Set (T₀ × ∀ i, S i)).Finite ∧ φ.ker ≤ Subgroup.center (T₀ × ∀ i, S i) ∧
      ∃ e : ((T₀ × ∀ i, S i) ⧸ φ.ker) ≃ₜ* G, ∀ x, e (QuotientGroup.mk x) = φ x :=
  TopComb.CompactLieStructure.exists_structure I

end CompactTransformationGroups
