module

public import TopComb.TransformationGroups.Mostow

/-!
# Chapter II, Section 10: linear embedding of `G`-spaces

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Chapter II, Section 10: Mostow's theorem that a finite-dimensional separable metric `G`-space with
finitely many orbit types embeds equivariantly in a euclidean space with an orthogonal action
(Theorem II.10.1), the closed form for locally compact spaces (Corollary II.10.2), and the remark
after Corollary II.10.2 that the representation depends only on `dim X/G` and the orbit types.

Encodings. As in Section 9, a compact Lie group is a compact group with a smooth structure
`LieGroup I ∞ G` modelled on a finite-dimensional real space `E`; `X/G` is
`MulAction.orbitRel.Quotient G X` and orbit types are `OrbitType G`. A separable metric space is a
metrizable space with a countable dense subset (`MetrizableSpace`, `SeparableSpace`). Dimension is
the Lebesgue covering dimension of the vendored PaperLib: `X` is finite-dimensional when
`HasCoveringDimLE X d` for some `d : ℕ`. "Only finitely many orbit types" is the finiteness of the
set of types `orbitTypeOf G x`, `x ∈ X`. An orthogonal `G`-action on the euclidean space `ℝᵐ` is a
continuous homomorphism `ρ : G →* O(m)` (`Matrix.orthogonalGroup (Fin m) ℝ`) acting on
`EuclideanSpace ℝ (Fin m)` by `TopComb.orthogonalOp ρ g`; an equivariant embedding is a topological
embedding `f : X → ℝᵐ` with `f (g • x) = ρ(g) (f x)`, whose image is then an invariant subspace.
In the remark, the type `Σ = (H₁, …, H_k)` is a family of closed, mutually nonconjugate subgroups,
and a `G`-space of type `Σ` is as in Section 9 (`TopComb.HasOrbitTypesIn`).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TopComb TopologicalSpace

open scoped ContDiff

universe u

namespace CompactTransformationGroups

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E M)
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]

include I

/-- **Theorem II.10.1** (Mostow; p. 111). If `X` is a finite-dimensional, separable metric
`G`-space, `G` compact Lie, and if there are only a finite number of orbit types, then there is an
equivariant embedding of `X` as an invariant subspace of some euclidean space with an orthogonal
`G`-action. -/
theorem theorem_II_10_1 [CompactSpace G] {X : Type u} [TopologicalSpace X] [MetrizableSpace X]
    [SeparableSpace X] [MulAction G X] [ContinuousSMul G X] {d : ℕ} (hdim : HasCoveringDimLE X d)
    (hfin : (range (orbitTypeOf G : X → OrbitType G)).Finite) :
    ∃ (m : ℕ) (ρ : G →* Matrix.orthogonalGroup (Fin m) ℝ) (f : X → EuclideanSpace ℝ (Fin m)),
      Continuous ρ ∧ IsEmbedding f ∧ ∀ (g : G) (x : X), f (g • x) = orthogonalOp ρ g (f x) :=
  exists_isEmbedding_orthogonal_of_lieGroup I hdim hfin

/-- **Corollary II.10.2** (p. 111). If `X`, as in Theorem II.10.1, is also locally compact, then
the embedding may be taken to be as a closed subspace. -/
theorem corollary_II_10_2 [CompactSpace G] {X : Type u} [TopologicalSpace X] [MetrizableSpace X]
    [SeparableSpace X] [LocallyCompactSpace X] [MulAction G X] [ContinuousSMul G X] {d : ℕ}
    (hdim : HasCoveringDimLE X d) (hfin : (range (orbitTypeOf G : X → OrbitType G)).Finite) :
    ∃ (m : ℕ) (ρ : G →* Matrix.orthogonalGroup (Fin m) ℝ) (f : X → EuclideanSpace ℝ (Fin m)),
      Continuous ρ ∧ IsClosedEmbedding f ∧
        ∀ (g : G) (x : X), f (g • x) = orthogonalOp ρ g (f x) :=
  exists_isClosedEmbedding_orthogonal_of_lieGroup I hdim hfin

/-- **The remark after Corollary II.10.2** (p. 112). The orthogonal representation of `G` in
which the embedding of Theorem II.10.1 occurs depends only on `dim X/G` and on the orbit types
which occur in `X`: for `n : ℕ` and a type `Σ = (H₁, …, H_k)` there is one continuous orthogonal
representation `ρ : G →* O(m)` in which every separable metric `G`-space `X` of type `Σ` with
`dim X/G ≤ n` embeds equivariantly. -/
theorem remark_II_10_2 [CompactSpace G] {k : ℕ} (Hs : Fin k → Subgroup G)
    (hHs : ∀ i, IsClosed (Hs i : Set G))
    (hHs' : Pairwise fun i j => OrbitType.mk (Hs i) ≠ OrbitType.mk (Hs j)) (n : ℕ) :
    ∃ (m : ℕ) (ρ : G →* Matrix.orthogonalGroup (Fin m) ℝ), Continuous ρ ∧
      ∀ (X : Type u) [TopologicalSpace X] [MetrizableSpace X] [SeparableSpace X] [MulAction G X]
        [ContinuousSMul G X], HasOrbitTypesIn G (range fun i => OrbitType.mk (Hs i)) X →
        HasCoveringDimLE (orbitRel.Quotient G X) n →
        ∃ f : X → EuclideanSpace ℝ (Fin m), IsEmbedding f ∧
          ∀ (g : G) (x : X), f (g • x) = orthogonalOp ρ g (f x) :=
  exists_orthogonal_forall_isEmbedding_of_lieGroup I Hs hHs
    (fun _ _ h => by_contra fun hij => hHs' hij h) n

end CompactTransformationGroups
