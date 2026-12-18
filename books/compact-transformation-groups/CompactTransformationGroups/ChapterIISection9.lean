module

public import TopComb.TransformationGroups.Classification
public import TopComb.CompactLie.LieBridge
public import TopComb.Dimension.PolyhedronExtension
public import TopComb.TransformationGroups.OneTypeExtension
public import TopComb.TransformationGroups.UniversalBundle
public import TopComb.TransformationGroups.StructureBundle

/-!
# Chapter II, Section 9: universal `G`-spaces

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Chapter II, Section 9: the extension of maps into connected compact polyhedra (Lemma II.9.1) and of
cross sections of bundles with such fibers (Lemma II.9.2), the extension of equivariant maps into
associated `G/H`-bundles (Theorem II.9.3) and into their cones (Lemma II.9.4), `G`-spaces of a given
type (p. 105), `n`-universal `G`-spaces (Definition II.9.6), the `n`-universality of Palais joins of
associated bundles (Theorem II.9.5) and the classifying property of orbit spaces of `n`-universal
`G`-spaces (Theorem II.9.7).

Encodings. As in Section 7, a compact Lie group is a compact group with a smooth structure
`LieGroup I ∞ G` modelled on a finite-dimensional real space `E`; `G`-spaces are Hausdorff spaces
with a continuous action, `X/G` is `MulAction.orbitRel.Quotient G X`, orbit types are `OrbitType G`,
the orbit structure of a `G`-space is `TopComb.orbitStructure G`, and the pull-back `f*Y` is
`TopComb.Pullback f`. Dimension is the Lebesgue covering dimension of the vendored PaperLib:
`dim X ≤ n` is `HasCoveringDimLE X n`, and `dim W ≤ n - 1` is `HasCoveringDimLT W n` (for `n = 0`,
`W` is empty). Paracompact spaces are Hausdorff, as in the book. A compact polyhedron is a space
homeomorphic to the realization `|L|` (TauCeti) of a simplicial complex `L` on a finite vertex type,
and "`(n - 1)`-connected" is `IsConnBelow n` (nonempty, with trivial homotopy groups in degrees
below `n`). Bundles with fiber `F` and structure group `K` are as in `ChapterIIBundles.lean`:
`TopComb.IsStructureBundle (fun f k => k⁻¹ • f) p Φ` for a set `Φ` of charts
`TopComb.BundleChart F p`, and a cross section over `A ⊆ B` is a map `σ : A → X` with
`p (σ a) = a`. With `K = N(H)/H` (`TopComb.NormalizerQuotient H`), the total space of a principal
`K`-bundle is a compact Hausdorff space with a free continuous action of `K`, and the associated
bundle `(G/H) ×_K P` is the balanced product
`TauCeti.BalancedProduct (NormalizerQuotient H) (G ⧸ H) P`, on which `G` acts through `G/H`
(`TopComb.balancedProductSMulLeft`). A `G`-space has type `G/H` when all its orbits have type `G/H`
(`TopComb.IsOrbitOfType`). The closed cone `CY` is `TopComb.ClosedCone Y`, with cone coordinate
`TopComb.ClosedCone.coord : CY → [0, 1]`, so that `φ⁻¹(0)` is the set where the coordinate of `φ`
vanishes; `X_(H)` is `TopComb.pointsOfType G H`. "`Y` embeds in an orthogonal `G`-action as a
neighborhood equivariant retract" is `TopComb.IsOrthogonalNeighborhoodRetract G Y`: an equivariant
embedding into `ℝᵐ` with a continuous orthogonal representation of `G`, and an equivariant
retraction of an invariant open neighborhood of the image. The Palais join `Y₁ ⊛ ⋯ ⊛ Y_k` is
`TopComb.palaisJoin G Y`, an invariant subset of `CY₁ × ⋯ × CY_k`.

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

open Set Topology MulAction TopComb TopologicalSpace TauCeti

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

/-- **Lemma II.9.1** (p. 104). Let `X` be a paracompact space of dimension at most `n` and let
`P` be a compact `(n - 1)`-connected polyhedron. Then any map of a closed subspace `A ⊆ X` into `P`
can be extended to `X`. -/
theorem lemma_II_9_1 {X : Type*} [TopologicalSpace X] [ParacompactSpace X] [T2Space X] {n : ℕ}
    (hdim : HasCoveringDimLE X n) {V : Type*} [Finite V] (L : AbstractSimplicialComplex V)
    {P : Type*} [TopologicalSpace P] (e : L.Realization ≃ₜ P) (hP : IsConnBelow n P)
    {A : Set X} (hA : IsClosed A) (φ : C(A, P)) :
    ∃ F : C(X, P), ∀ a : A, F a = φ a :=
  exists_extension_of_hasCoveringDimLE_of_homeomorph hdim L e hP hA φ

/-- **Lemma II.9.2** (p. 104). Let `B` be a paracompact space of dimension at most `n`, and let
`ξ : X → B` (the book's `E → B`) be a bundle whose fiber `F` is a compact `(n - 1)`-connected
polyhedron. Then every cross section of `ξ` over a closed set `A ⊆ B` can be extended to a global
cross section. -/
theorem lemma_II_9_2 {B : Type*} [TopologicalSpace B] [ParacompactSpace B] [T2Space B] {n : ℕ}
    (hdim : HasCoveringDimLE B n) {K F X : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [T2Space K] [TopologicalSpace F] [T2Space F] [MulAction K F]
    [ContinuousSMul K F] [TopologicalSpace X] [T2Space X] {p : X → B}
    {Φ : Set (BundleChart F p)} (hΦ : IsStructureBundle (fun (f : F) (k : K) => k⁻¹ • f) p Φ)
    {V : Type*} [Finite V] (L : AbstractSimplicialComplex V) (e : L.Realization ≃ₜ F)
    (hF : IsConnBelow n F) {A : Set B} (hA : IsClosed A) (σ : C(A, X)) (hσ : ∀ a, p (σ a) = a) :
    ∃ τ : C(B, X), (∀ b, p (τ b) = b) ∧ ∀ a : A, τ a = σ a := by
  refine exists_section_extension_of_hasCoveringDimLE hdim L e hF (fun b => ?_) hA σ hσ
  obtain ⟨φ, -, hb⟩ := hΦ.exists_mem b
  exact ⟨φ.base, φ.isOpen_base, hb, φ.toHomeomorph, φ.proj_toHomeomorph⟩

section LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E M)
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]

include I

/-- **Theorem II.9.3** (p. 105). Let `H ⊆ G` be closed, `K = N(H)/H`, and let `P` (the book's `E`)
be the total space of a principal `K`-bundle (a compact Hausdorff space with a free action of `K`)
which is a compact `(n - 1)`-connected polyhedron. Then the associated `G/H`-bundle
`Y = (G/H) ×_K P` has the following property: if `X` is a paracompact `G`-space of type `G/H` with
`dim X/G ≤ n`, then any equivariant map `φ : A → Y`, `A ⊆ X` closed and invariant, extends to an
equivariant map `ψ : X → Y`. -/
theorem theorem_II_9_3 [CompactSpace G] {H : Subgroup G} (hH : IsClosed (H : Set G)) {n : ℕ}
    {P : Type*} [TopologicalSpace P] [CompactSpace P] [T2Space P]
    [MulAction (NormalizerQuotient H) P] [ContinuousSMul (NormalizerQuotient H) P]
    (hfree : ∀ (k : NormalizerQuotient H) (p : P), k • p = p → k = 1) {V : Type*} [Finite V]
    (L : AbstractSimplicialComplex V) (e : L.Realization ≃ₜ P) (hP : IsConnBelow n P) :
    letI := balancedProductSMulLeft (NormalizerQuotient H) (G ⧸ H) P G
    ∀ (X : Type*) [TopologicalSpace X] [ParacompactSpace X] [T2Space X] [MulAction G X]
      [ContinuousSMul G X], (∀ x : X, IsOrbitOfType (orbit G x) H) →
      HasCoveringDimLE (orbitRel.Quotient G X) n → ∀ A : SubMulAction G X,
      IsClosed (A : Set X) →
      ∀ φ : EquivariantMap G A (BalancedProduct (NormalizerQuotient H) (G ⧸ H) P),
        ∃ ψ : EquivariantMap G X (BalancedProduct (NormalizerQuotient H) (G ⧸ H) P),
          ∀ a : A, ψ a = φ a :=
  fun _ _ _ _ _ _ hX hdim A hA φ =>
    exists_equivariantMap_extension_balancedProduct I hH hfree L e hP hX hdim A hA φ

/-- **Lemma II.9.4** (p. 106). Let `H`, `n` and `Y = (G/H) ×_K P` be as in Theorem II.9.3, with
`Y` embedded in an orthogonal `G`-action as a neighborhood equivariant retract. Let `X` be a
`G`-space such that `X/G` is metrizable with `dim X/G ≤ n`, let `A ⊆ X` be closed and invariant,
and let `φ : A → CY` be equivariant with `φ⁻¹(0) ∩ X_(H) = ∅`. Then `φ` extends to an equivariant
map `ψ : X → CY` with `ψ⁻¹(0) ∩ X_(H) = ∅`. -/
theorem lemma_II_9_4 [CompactSpace G] {H : Subgroup G} (hH : IsClosed (H : Set G)) {n : ℕ}
    {P : Type*} [TopologicalSpace P] [CompactSpace P] [T2Space P]
    [MulAction (NormalizerQuotient H) P] [ContinuousSMul (NormalizerQuotient H) P]
    (hfree : ∀ (k : NormalizerQuotient H) (p : P), k • p = p → k = 1) {V : Type*} [Finite V]
    (L : AbstractSimplicialComplex V) (e : L.Realization ≃ₜ P) (hP : IsConnBelow n P) :
    letI := balancedProductSMulLeft (NormalizerQuotient H) (G ⧸ H) P G
    IsOrthogonalNeighborhoodRetract G (BalancedProduct (NormalizerQuotient H) (G ⧸ H) P) →
    ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
      [MetrizableSpace (orbitRel.Quotient G X)], HasCoveringDimLE (orbitRel.Quotient G X) n →
      ∀ A : SubMulAction G X, IsClosed (A : Set X) →
      ∀ φ : EquivariantMap G A (ClosedCone (BalancedProduct (NormalizerQuotient H) (G ⧸ H) P)),
        (∀ a : A, (a : X) ∈ pointsOfType G H → ClosedCone.coord (φ a) ≠ 0) →
        ∃ ψ : EquivariantMap G X (ClosedCone (BalancedProduct (NormalizerQuotient H) (G ⧸ H) P)),
          (∀ a : A, ψ a = φ a) ∧ ∀ x ∈ pointsOfType G H, ClosedCone.coord (ψ x) ≠ 0 :=
  fun hYr _ _ _ _ _ _ hX A hA φ hφ =>
    exists_closedCone_extension_balancedProduct I hH hfree L e hP hYr hX A hA φ hφ

section Join

-- `G` acts on each `(G/Hᵢ) ×_{Kᵢ} Pᵢ` through the left action on `G/Hᵢ`.
attribute [local instance] balancedProductSMulLeft

/-- **Theorem II.9.5** (p. 109). Let `Σ = (H₁, …, H_k)`, the `Hᵢ` being mutually nonconjugate
closed subgroups of `G`, `Kᵢ = N(Hᵢ)/Hᵢ`, and `Yᵢ = (G/Hᵢ) ×_{Kᵢ} Pᵢ` with `Pᵢ` (the book's `Eᵢ`)
the total space of a principal `Kᵢ`-bundle which is a compact `(n - 1)`-connected polyhedron, each
`Yᵢ` embedded in an orthogonal `G`-action as a neighborhood equivariant retract. Then the Palais
join `Y = Y₁ ⊛ ⋯ ⊛ Y_k` is `n`-universal for `G`-structures of type `Σ`: any orbit structure
preserving equivariant map `φ : A → Y` on a closed invariant subspace `A` of a metrizable `G`-space
`X` of type `Σ` with `dim X/G ≤ n` extends to an orbit structure preserving equivariant map
`ψ : X → Y` (`CompactTransformationGroups.isNUniversal_iff`). -/
theorem theorem_II_9_5 [CompactSpace G] {n k : ℕ} (Hs : Fin k → Subgroup G)
    (hHs : ∀ i, IsClosed (Hs i : Set G))
    (hHs' : Pairwise fun i j => OrbitType.mk (Hs i) ≠ OrbitType.mk (Hs j)) (P : Fin k → Type w)
    [∀ i, TopologicalSpace (P i)] [∀ i, CompactSpace (P i)] [∀ i, T2Space (P i)]
    [∀ i, MulAction (NormalizerQuotient (Hs i)) (P i)]
    [∀ i, ContinuousSMul (NormalizerQuotient (Hs i)) (P i)]
    (hfree : ∀ i (k : NormalizerQuotient (Hs i)) (p : P i), k • p = p → k = 1)
    {V : Fin k → Type*} [∀ i, Finite (V i)] (L : ∀ i, AbstractSimplicialComplex (V i))
    (e : ∀ i, (L i).Realization ≃ₜ P i) (hP : ∀ i, IsConnBelow n (P i)) :
    (∀ i, IsOrthogonalNeighborhoodRetract G
      (BalancedProduct (NormalizerQuotient (Hs i)) (G ⧸ Hs i) (P i))) →
    IsNUniversal.{u} G n (range fun i => OrbitType.mk (Hs i))
      (palaisJoin G fun i => BalancedProduct (NormalizerQuotient (Hs i)) (G ⧸ Hs i) (P i)) :=
  fun hYr => isNUniversal_palaisJoin_balancedProduct I Hs hHs
    (fun _ _ h => by_contra fun hij => hHs' hij h) P hfree L e hP hYr

end Join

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
