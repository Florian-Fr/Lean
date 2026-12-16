module

public import TopComb.TransformationGroups.Classification
public import TopComb.CompactLie.LieBridge

/-!
# Chapter II, Section 9: universal `G`-spaces

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), Chapter II, Section 9: `G`-spaces of a given type (p. 105), `n`-universal `G`-spaces
(Definition II.9.6) and the classifying property of their orbit spaces (Theorem II.9.7).

Encodings. As in Section 7, a compact Lie group is a compact group with a smooth structure
`LieGroup I ∞ G` modelled on a finite-dimensional real space `E`; `G`-spaces are Hausdorff spaces
with a continuous action, `X/G` is `MulAction.orbitRel.Quotient G X`, orbit types are
`OrbitType G`, the orbit structure of a `G`-space is `TopComb.orbitStructure G`, and the
pull-back `f*Y` is `TopComb.Pullback f`. Dimension is the Lebesgue covering dimension of the
vendored PaperLib: `dim X ≤ n` is `HasCoveringDimLE X n`, and `dim W ≤ n - 1` is
`HasCoveringDimLT W n` (for `n = 0`, `W` is empty).

The type `Σ = (H₁, …, H_k)` is a family `Hs : Fin k → Subgroup G`; a `G`-space has type `Σ` when the
type of each of its orbits is the type of some `G/Hᵢ`, that is,
`TopComb.HasOrbitTypesIn G (range fun i => OrbitType.mk (Hs i)) X`. Following the convention of
p. 105, in Theorem II.9.7 the `Hᵢ` are closed and represent distinct types. An `n`-universal
`G`-space is `TopComb.IsNUniversal.{u} G n Σ Y`; the metrizable `G`-spaces `X` in Definition II.9.6
range over a fixed universe `u`. An equivariant map `φ : A → Y` on a closed invariant subspace `A`
is an `EquivariantMap G A Y` on a `SubMulAction G X` with closed carrier; it preserves the orbit
structure when the induced map `A/G → Y/G` does. "Equivalent over `B`" is an equivariant
homeomorphism commuting with the projections to `B`. A homotopy `f₀ ≃ f₁ : W → Y/G` preserving the
orbit structure is a `ContinuousMap.Homotopy f₀ f₁` all of whose stages induce the orbit structure
of `f₀` on `W`. In Theorem II.9.7(ii) `Y` is metrizable, so that the pull-backs of `Y` over
metrizable spaces are metrizable `G`-spaces, to which `n`-universality applies.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TopComb TopologicalSpace

open scoped ContDiff

universe u v w

namespace CompactTransformationGroups

/-- **`G`-spaces of type `Σ`** (p. 105). A `G`-space `X` has type `Σ = (H₁, …, H_k)` when each
orbit type occurring in `X` is the type of some `G/Hᵢ`. -/
theorem hasOrbitTypesIn_iff {G X : Type*} [Group G] [MulAction G X] {k : ℕ}
    (Hs : Fin k → Subgroup G) :
    HasOrbitTypesIn G (range fun i => OrbitType.mk (Hs i)) X ↔
      ∀ x : X, ∃ i, OrbitType.mk (Hs i) = orbitTypeOf G x :=
  Iff.rfl

/-- **Definition II.9.6** (p. 110). A `G`-space `Y` of type `Σ = (H₁, …, H_k)` is `n`-universal
for `G`-structures of type `Σ` when it satisfies the conclusion of Theorem II.9.5: for every
metrizable `G`-space `X` of type `Σ` with `dim X/G ≤ n`, any orbit structure preserving
equivariant map `φ : A → Y` on a closed invariant subspace `A` of `X` can be extended to an orbit
structure preserving equivariant map `ψ : X → Y`. -/
theorem isNUniversal_iff {G : Type*} [Group G] [TopologicalSpace G] (n : ℕ) {k : ℕ}
    (Hs : Fin k → Subgroup G) (Y : Type*) [TopologicalSpace Y] [MulAction G Y] :
    IsNUniversal.{u} G n (range fun i => OrbitType.mk (Hs i)) Y ↔
      HasOrbitTypesIn G (range fun i => OrbitType.mk (Hs i)) Y ∧
        ∀ (X : Type u) [TopologicalSpace X] [MetrizableSpace X] [MulAction G X]
          [ContinuousSMul G X], HasOrbitTypesIn G (range fun i => OrbitType.mk (Hs i)) X →
          HasCoveringDimLE (orbitRel.Quotient G X) n →
          ∀ A : SubMulAction G X, IsClosed (A : Set X) → ∀ φ : EquivariantMap G A Y,
            PreservesOrbitStructure G (orbitStructure G) (orbitStructure G)
              (orbitSpaceMap φ φ.map_smul) →
            ∃ ψ : EquivariantMap G X Y,
              PreservesOrbitStructure G (orbitStructure G) (orbitStructure G)
                (orbitSpaceMap ψ ψ.map_smul) ∧ ∀ a : A, ψ a = φ a :=
  Iff.rfl

section LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E M)
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]

include I

/-- **Theorem II.9.7(i)** (p. 110). Let `G` be a compact Lie group, `Σ = (H₁, …, H_k)` with the
`Hᵢ` closed and mutually nonconjugate, and let `Y` be `n`-universal for `G`-structures of type
`Σ`. If `X` is a metrizable `G`-space of type `Σ` with `dim X/G ≤ n`, then there is an orbit
structure preserving map `f : X/G → Y/G` such that `X` is equivalent over `X/G` to `f*Y`. -/
theorem theorem_II_9_7_part1 [CompactSpace G] {n k : ℕ} (Hs : Fin k → Subgroup G)
    (_hHs : ∀ i, IsClosed (Hs i : Set G))
    (_hHs' : Pairwise fun i j => OrbitType.mk (Hs i) ≠ OrbitType.mk (Hs j))
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousSMul G Y]
    (hY : IsNUniversal.{u} G n (range fun i => OrbitType.mk (Hs i)) Y) (X : Type u)
    [TopologicalSpace X] [MetrizableSpace X] [MulAction G X] [ContinuousSMul G X]
    (hX : HasOrbitTypesIn G (range fun i => OrbitType.mk (Hs i)) X)
    (hdim : HasCoveringDimLE (orbitRel.Quotient G X) n) :
    ∃ f : C(orbitRel.Quotient G X, orbitRel.Quotient G Y),
      PreservesOrbitStructure G (orbitStructure G) (orbitStructure G) f ∧
      ∃ Θ : EquivariantHomeomorph G X (Pullback f),
        ∀ x, Pullback.fst f (Θ x) = Quotient.mk (orbitRel G X) x :=
  have := (isFiniteDimRealLieGroup_of_lieGroup I G).isTopologicalGroup
  hY.exists_equivariantHomeomorph_pullback X hX hdim

/-- **Theorem II.9.7(ii)** (p. 110). Let `G` be a compact Lie group, `Σ = (H₁, …, H_k)` with the
`Hᵢ` closed and mutually nonconjugate, and let `Y` be a metrizable `G`-space that is
`n`-universal for `G`-structures of type `Σ`. If `W` is a metrizable space with `dim W ≤ n - 1`
and `f₀, f₁ : W → Y/G` are maps inducing the same orbit structure on `W`, then `f₀*Y` and `f₁*Y`
are equivalent over `W` if and only if `f₀` is homotopic, preserving orbit structure, to `f₁`. -/
theorem theorem_II_9_7_part2 [CompactSpace G] {n k : ℕ} (Hs : Fin k → Subgroup G)
    (_hHs : ∀ i, IsClosed (Hs i : Set G))
    (_hHs' : Pairwise fun i j => OrbitType.mk (Hs i) ≠ OrbitType.mk (Hs j))
    {Y : Type w} [TopologicalSpace Y] [MetrizableSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    (hY : IsNUniversal.{max v w} G n (range fun i => OrbitType.mk (Hs i)) Y) {W : Type v}
    [TopologicalSpace W] [MetrizableSpace W] (hW : HasCoveringDimLT W n)
    (f₀ f₁ : C(W, orbitRel.Quotient G Y))
    (hf : ∀ w, orbitStructure G (f₀ w) = orbitStructure G (f₁ w)) :
    (∃ Θ : EquivariantHomeomorph G (Pullback f₀) (Pullback f₁),
        ∀ p, Pullback.fst f₁ (Θ p) = Pullback.fst f₀ p) ↔
      ∃ H : ContinuousMap.Homotopy f₀ f₁,
        ∀ t w, orbitStructure G (H (t, w)) = orbitStructure G (f₀ w) :=
  hY.exists_equivariantHomeomorph_pullback_iff (isFiniteDimRealLieGroup_of_lieGroup I G) hW hf

end LieGroup

end CompactTransformationGroups
