module

public import TopComb.CompactLie.Stabilizer
public import TopComb.CompactLie.Abelian

/-!
# Chapter 0, Section 5: compact Lie groups as orthogonal groups

Statements of Theorems 0.5.1 and 0.5.2, Lemma 0.5.3 and Theorem 0.5.4 of G. E. Bredon,
*Introduction to Compact Transformation Groups*. `O(n)` is `Matrix.orthogonalGroup (Fin n) ℝ`
with the subspace topology of the matrices, and a representation `ρ : G →* O(m)` acts on
`ℝᵐ = EuclideanSpace ℝ (Fin m)` by `Matrix.toEuclideanLin (ρ g)`.

The book calls a topological group Lie if it admits analytic local coordinates near `e` (p. 22).
In Theorem 0.5.1 "Lie group" is PaperLib's property `TopologicalGroup.IsFiniteDimRealLieGroup G`:
`G` is Hausdorff with a smooth (`C^∞`) Lie group structure for charts in some `ℝᵈ`. The other
results use the model of Section 0.6: a smooth structure `LieGroup I ∞ G` modelled on a
finite-dimensional real space `E` (such a group is Hausdorff and a topological group).

In Lemma 0.5.3 and Theorem 0.5.4 the book's `ℝⁿ`, the Lie algebra in canonical coordinates, is
the Lie algebra `LeftInvariantDerivation I G` of left-invariant derivations, with `n = dim E`, and
`exp` is TauCeti's exponential `lieExp`. The circle group `T¹ = U(1) ≅ ℝ/ℤ` (p. 26) is `Circle`,
`Tᵏ` is `Fin k → Circle`, and `ℝⁿ⁻ᵏ` is the additive group `Fin (n - k) → ℝ`, written
multiplicatively.
-/

@[expose] public section

open Manifold

open scoped ContDiff

namespace CompactTransformationGroups

/-- **Theorem 0.5.1** (p. 23). A compact group is a Lie group if and only if it is isomorphic to a
closed subgroup of `O(n)` for some `n`. -/
theorem theorem_0_5_1 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] :
    TopologicalGroup.IsFiniteDimRealLieGroup G ↔
      ∃ (n : ℕ) (K : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)),
        IsClosed (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)) ∧ Nonempty (G ≃ₜ* K) :=
  TopComb.isFiniteDimRealLieGroup_iff_exists_orthogonal

/-- **Theorem 0.5.2** (p. 24). Let `G` be a compact Lie group and `H ⊆ G` a closed subgroup. Then
there exist a representation `ρ : G → O(m)`, for some `m`, and a point `v ∈ ℝᵐ` with `G_v = H`. -/
theorem theorem_0_5_2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E M) {G : Type*} [TopologicalSpace G]
    [ChartedSpace M G] [Group G] [LieGroup I ∞ G] [CompactSpace G] (H : Subgroup G)
    (hH : IsClosed (H : Set G)) :
    ∃ (m : ℕ) (ρ : G →* Matrix.orthogonalGroup (Fin m) ℝ) (v : EuclideanSpace ℝ (Fin m)),
      Continuous ρ ∧
        {g : G | Matrix.toEuclideanLin (ρ g : Matrix (Fin m) (Fin m) ℝ) v = v} = H :=
  TopComb.exists_orthogonalHom_stabilizer_eq_of_lieGroup I H hH

section Abelian

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E M)
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [CommGroup G] [LieGroup I ∞ G]

/-- **Lemma 0.5.3** (p. 25). Let `G` be a connected abelian `n`-dimensional Lie group. Then
`exp : ℝⁿ → G` is a homomorphism (for the additive structure of `ℝⁿ`) and identifies `ℝⁿ` with the
universal covering group of `G`. Here `ℝⁿ` is the Lie algebra of `G`, of dimension `n = dim E`;
`exp` is a homomorphism, surjective, a covering map and a local diffeomorphism, and the Lie algebra
is simply connected. -/
theorem lemma_0_5_3 [ConnectedSpace G] :
    haveI : T2Space G := I.t2Space_of_lieGroup ∞
    haveI : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
    Module.finrank ℝ (LeftInvariantDerivation I G) = Module.finrank ℝ E ∧
      (∀ X Y : LeftInvariantDerivation I G, lieExp (X + Y) = lieExp X * lieExp Y) ∧
      Function.Surjective (lieExp (I := I) (G := G)) ∧
      IsCoveringMap (lieExp (I := I) (G := G)) ∧
      IsLocalDiffeomorph 𝓘(ℝ, LeftInvariantDerivation I G) I ∞ (lieExp (I := I) (G := G)) ∧
      SimplyConnectedSpace (LeftInvariantDerivation I G) :=
  haveI : T2Space G := I.t2Space_of_lieGroup ∞
  haveI : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
  ⟨TopComb.finrank_leftInvariantDerivation I, TauCeti.lieExp_add,
    TauCeti.lieExp_surjective_of_preconnectedSpace, TopComb.isCoveringMap_lieExp I,
    TopComb.isLocalDiffeomorph_lieExp I,
    TopComb.simplyConnectedSpace_leftInvariantDerivation I⟩

include I in
/-- **Theorem 0.5.4** (p. 26). A connected abelian Lie group `G` is isomorphic to `Tᵏ × ℝⁿ⁻ᵏ` for
some `n, k`. Here `n = dim E` is the dimension of `G` and `k ≤ n`; the isomorphism is one of
topological groups. -/
theorem theorem_0_5_4 [ConnectedSpace G] :
    ∃ k ≤ Module.finrank ℝ E,
      Nonempty (G ≃ₜ* (Fin k → Circle) × Multiplicative (Fin (Module.finrank ℝ E - k) → ℝ)) :=
  TopComb.exists_continuousMulEquiv_pi_circle_prod I

end Abelian

end CompactTransformationGroups
