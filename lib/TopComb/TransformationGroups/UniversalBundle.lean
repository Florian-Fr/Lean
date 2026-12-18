module

public import TopComb.TransformationGroups.OneTypeExtension
public import TopComb.TransformationGroups.PalaisJoin
public import TopComb.CompactLie.LieBridge
public import TopComb.TransformationGroups.ParacompactOrbit

/-!
# Universal `G`-spaces from associated bundles

For a compact Lie group `G`, a closed subgroup `H`, `K = N(H)/H` and a compact Hausdorff space `P`
with a free action of `K` which is an `(n - 1)`-connected compact polyhedron, the associated bundle
`Y = (G/H) ×_K P` has the extension property of Theorem II.9.3 of G. E. Bredon, *Introduction to
Compact Transformation Groups* (`TopComb.hasTypeExtensionProperty_balancedProduct`). Consequently
Lemma II.9.4 holds for `Y` (`TopComb.exists_closedCone_extension_balancedProduct`), and the Palais
join of such bundles is `n`-universal (Theorem II.9.5,
`TopComb.isNUniversal_palaisJoin_balancedProduct`), as soon as the bundles embed in orthogonal
actions as neighborhood equivariant retracts.

The proofs use of `P` only that it is a compact `(n - 1)`-connected Euclidean neighborhood retract
(`TopComb.IsEuclideanNeighborhoodRetract`), through Lemma II.9.1 for such spaces
(`TopComb.exists_extension_of_hasCoveringDimLE_of_isEuclideanNeighborhoodRetract`). The forms
`TopComb.hasTypeExtensionProperty_balancedProduct_of_isEuclideanNeighborhoodRetract`,
`TopComb.exists_closedCone_extension_balancedProduct_of_isEuclideanNeighborhoodRetract` and
`TopComb.isNUniversal_palaisJoin_balancedProduct_of_isEuclideanNeighborhoodRetract` take this
hypothesis; the polyhedral forms are the case of compact polyhedra
(`TopComb.IsEuclideanNeighborhoodRetract.of_homeomorph_realization`).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function TauCeti

open scoped ContDiff

universe u v w

namespace TopComb

attribute [local instance] balancedProductSMulLeft

section Generic

variable {G : Type v} [Group G]

/-- The orbits of `(G/H) ×_K P` have type `G/H`. -/
theorem orbitTypeOf_balancedProduct {H : Subgroup G} {P : Type w}
    [MulAction (NormalizerQuotient H) P]
    (hfree : ∀ (k : NormalizerQuotient H) (p : P), k • p = p → k = 1)
    (y : BalancedProduct (NormalizerQuotient H) (G ⧸ H) P) :
    orbitTypeOf G y = OrbitType.mk H :=
  orbitTypeOf_eq_mk_iff_isOrbitOfType.2 (isOrbitOfType_balancedProduct hfree y)

/-- `(G/H) ×_K P` is compact for compact `G` and `P`. -/
theorem compactSpace_balancedProduct [TopologicalSpace G] [CompactSpace G] {H : Subgroup G}
    {P : Type w} [TopologicalSpace P] [CompactSpace P] [MulAction (NormalizerQuotient H) P] :
    CompactSpace (BalancedProduct (NormalizerQuotient H) (G ⧸ H) P) :=
  Quotient.compactSpace

end Generic

section LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E M)
  {G : Type v} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G] [CompactSpace G]

include I

/-- **The associated bundle `(G/H) ×_K P` has the extension property of Theorem II.9.3**, for a
compact Hausdorff space `P` with a free action of `K = N(H)/H` which is an `(n - 1)`-connected
Euclidean neighborhood retract. -/
theorem hasTypeExtensionProperty_balancedProduct_of_isEuclideanNeighborhoodRetract
    {H : Subgroup G} (hH : IsClosed (H : Set G)) {n : ℕ} {P : Type w} [TopologicalSpace P]
    [CompactSpace P] [T2Space P] [MulAction (NormalizerQuotient H) P]
    [ContinuousSMul (NormalizerQuotient H) P]
    (hfree : ∀ (k : NormalizerQuotient H) (p : P), k • p = p → k = 1)
    (hPr : IsEuclideanNeighborhoodRetract P) (hP : TopologicalSpace.IsConnBelow n P) :
    HasTypeExtensionProperty.{u} G H n (BalancedProduct (NormalizerQuotient H) (G ⧸ H) P) := by
  intro X _ _ _ _ _ _ hX hdim A hA φ
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ParacompactSpace X := paracompactSpace_of_orbitRel_quotient (G := G)
  exact exists_equivariantMap_extension_balancedProduct_of_isEuclideanNeighborhoodRetract I hH
    hfree hPr hP (fun x => orbitTypeOf_eq_mk_iff_isOrbitOfType.1 (hX x)) hdim A hA φ

/-- **The associated bundle `(G/H) ×_K P` has the extension property of Theorem II.9.3.** -/
theorem hasTypeExtensionProperty_balancedProduct {H : Subgroup G} (hH : IsClosed (H : Set G))
    {n : ℕ} {P : Type w} [TopologicalSpace P] [CompactSpace P] [T2Space P]
    [MulAction (NormalizerQuotient H) P] [ContinuousSMul (NormalizerQuotient H) P]
    (hfree : ∀ (k : NormalizerQuotient H) (p : P), k • p = p → k = 1) {V : Type*} [Finite V]
    (L : AbstractSimplicialComplex V) (e : L.Realization ≃ₜ P)
    (hP : TopologicalSpace.IsConnBelow n P) :
    HasTypeExtensionProperty.{u} G H n (BalancedProduct (NormalizerQuotient H) (G ⧸ H) P) :=
  have : Nonempty P := hP.1
  hasTypeExtensionProperty_balancedProduct_of_isEuclideanNeighborhoodRetract I hH hfree
    (IsEuclideanNeighborhoodRetract.of_homeomorph_realization L e) hP

/-- **Lemma II.9.4 for associated bundles, Euclidean neighborhood retract form.** Let `G` be a
compact Lie group, `H` a closed subgroup, `K = N(H)/H`, `P` a compact Hausdorff space with a free
action of `K` which is an `(n - 1)`-connected Euclidean neighborhood retract, and
`Y = (G/H) ×_K P`, embedded in an orthogonal action as a neighborhood equivariant retract. Let `X`
be a `G`-space with `X/G` metrizable and `dim X/G ≤ n`, and `φ : A → CY` an equivariant map on a
closed invariant `A` with `φ⁻¹(0) ∩ X_(H) = ∅`. Then `φ` extends to an equivariant `ψ : X → CY`
with `ψ⁻¹(0) ∩ X_(H) = ∅`. -/
theorem exists_closedCone_extension_balancedProduct_of_isEuclideanNeighborhoodRetract
    {H : Subgroup G} (hH : IsClosed (H : Set G)) {n : ℕ} {P : Type w} [TopologicalSpace P]
    [CompactSpace P] [T2Space P] [MulAction (NormalizerQuotient H) P]
    [ContinuousSMul (NormalizerQuotient H) P]
    (hfree : ∀ (k : NormalizerQuotient H) (p : P), k • p = p → k = 1)
    (hPr : IsEuclideanNeighborhoodRetract P) (hP : TopologicalSpace.IsConnBelow n P)
    (hYr : IsOrthogonalNeighborhoodRetract G (BalancedProduct (NormalizerQuotient H) (G ⧸ H) P))
    {X : Type u} [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
    [TopologicalSpace.MetrizableSpace (orbitRel.Quotient G X)]
    (hX : HasCoveringDimLE (orbitRel.Quotient G X) n)
    (A : SubMulAction G X) (hA : IsClosed (A : Set X))
    (φ : EquivariantMap G A (ClosedCone (BalancedProduct (NormalizerQuotient H) (G ⧸ H) P)))
    (hφ : ∀ a : A, (a : X) ∈ pointsOfType G H → ClosedCone.coord (φ a) ≠ 0) :
    ∃ ψ : EquivariantMap G X (ClosedCone (BalancedProduct (NormalizerQuotient H) (G ⧸ H) P)),
      (∀ a : A, ψ a = φ a) ∧ ∀ x ∈ pointsOfType G H, ClosedCone.coord (ψ x) ≠ 0 := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have := continuousSMul_balancedProduct (G := G) (H := H) (E := P)
  have := t2Space_balancedProduct (G := G) (E := P) hH
  have := compactSpace_balancedProduct (G := G) (H := H) (P := P)
  obtain ⟨p₀⟩ := hP.1
  have : Nonempty (BalancedProduct (NormalizerQuotient H) (G ⧸ H) P) :=
    ⟨associatedFixedMap p₀⟩
  exact exists_closedCone_extension (isFiniteDimRealLieGroup_of_lieGroup I G) hH
    (orbitTypeOf_balancedProduct hfree)
    (hasTypeExtensionProperty_balancedProduct_of_isEuclideanNeighborhoodRetract.{u} I hH hfree hPr
      hP) hYr hX A hA φ hφ

/-- **Lemma II.9.4 for associated bundles.** Let `G` be a compact Lie group, `H` a closed
subgroup, `K = N(H)/H`, `P` a compact Hausdorff space with a free action of `K` which is an
`(n - 1)`-connected compact polyhedron, and `Y = (G/H) ×_K P`, embedded in an orthogonal action as
a neighborhood equivariant retract. Let `X` be a `G`-space with `X/G` metrizable and
`dim X/G ≤ n`, and `φ : A → CY` an equivariant map on a closed invariant `A` with
`φ⁻¹(0) ∩ X_(H) = ∅`. Then `φ` extends to an equivariant `ψ : X → CY` with
`ψ⁻¹(0) ∩ X_(H) = ∅`. -/
theorem exists_closedCone_extension_balancedProduct {H : Subgroup G} (hH : IsClosed (H : Set G))
    {n : ℕ} {P : Type w} [TopologicalSpace P] [CompactSpace P] [T2Space P]
    [MulAction (NormalizerQuotient H) P] [ContinuousSMul (NormalizerQuotient H) P]
    (hfree : ∀ (k : NormalizerQuotient H) (p : P), k • p = p → k = 1) {V : Type*} [Finite V]
    (L : AbstractSimplicialComplex V) (e : L.Realization ≃ₜ P)
    (hP : TopologicalSpace.IsConnBelow n P)
    (hYr : IsOrthogonalNeighborhoodRetract G (BalancedProduct (NormalizerQuotient H) (G ⧸ H) P))
    {X : Type u} [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
    [TopologicalSpace.MetrizableSpace (orbitRel.Quotient G X)]
    (hX : HasCoveringDimLE (orbitRel.Quotient G X) n)
    (A : SubMulAction G X) (hA : IsClosed (A : Set X))
    (φ : EquivariantMap G A (ClosedCone (BalancedProduct (NormalizerQuotient H) (G ⧸ H) P)))
    (hφ : ∀ a : A, (a : X) ∈ pointsOfType G H → ClosedCone.coord (φ a) ≠ 0) :
    ∃ ψ : EquivariantMap G X (ClosedCone (BalancedProduct (NormalizerQuotient H) (G ⧸ H) P)),
      (∀ a : A, ψ a = φ a) ∧ ∀ x ∈ pointsOfType G H, ClosedCone.coord (ψ x) ≠ 0 :=
  have : Nonempty P := hP.1
  exists_closedCone_extension_balancedProduct_of_isEuclideanNeighborhoodRetract I hH hfree
    (IsEuclideanNeighborhoodRetract.of_homeomorph_realization L e) hP hYr hX A hA φ hφ

/-- **Theorem II.9.5 for associated bundles, Euclidean neighborhood retract form.** Let `G` be a
compact Lie group, `H₁, …, H_k` closed subgroups representing distinct types, `Kᵢ = N(Hᵢ)/Hᵢ`,
`Pᵢ` compact Hausdorff spaces with free actions of `Kᵢ` which are `(n - 1)`-connected Euclidean
neighborhood retracts, and `Yᵢ = (G/Hᵢ) ×_{Kᵢ} Pᵢ`,
embedded in orthogonal actions as neighborhood equivariant retracts. Then the Palais join
`Y₁ ⊛ ⋯ ⊛ Y_k` is `n`-universal for `G`-structures of type `(H₁, …, H_k)`. -/
theorem isNUniversal_palaisJoin_balancedProduct_of_isEuclideanNeighborhoodRetract {k n : ℕ}
    (Hs : Fin k → Subgroup G)
    (hHs : ∀ i, IsClosed (Hs i : Set G))
    (hnc : ∀ i j, OrbitType.mk (Hs i) = OrbitType.mk (Hs j) → i = j) (P : Fin k → Type w)
    [∀ i, TopologicalSpace (P i)] [∀ i, CompactSpace (P i)] [∀ i, T2Space (P i)]
    [∀ i, MulAction (NormalizerQuotient (Hs i)) (P i)]
    [∀ i, ContinuousSMul (NormalizerQuotient (Hs i)) (P i)]
    (hfree : ∀ i (k : NormalizerQuotient (Hs i)) (p : P i), k • p = p → k = 1)
    (hPr : ∀ i, IsEuclideanNeighborhoodRetract (P i))
    (hP : ∀ i, TopologicalSpace.IsConnBelow n (P i))
    (hYr : ∀ i, IsOrthogonalNeighborhoodRetract G
      (BalancedProduct (NormalizerQuotient (Hs i)) (G ⧸ Hs i) (P i))) :
    IsNUniversal.{u} G n (range fun i => OrbitType.mk (Hs i))
      (palaisJoin G fun i => BalancedProduct (NormalizerQuotient (Hs i)) (G ⧸ Hs i) (P i)) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ∀ i, ContinuousSMul G (BalancedProduct (NormalizerQuotient (Hs i)) (G ⧸ Hs i) (P i)) :=
    fun i => continuousSMul_balancedProduct
  have : ∀ i, T2Space (BalancedProduct (NormalizerQuotient (Hs i)) (G ⧸ Hs i) (P i)) :=
    fun i => t2Space_balancedProduct (hHs i)
  have : ∀ i, CompactSpace (BalancedProduct (NormalizerQuotient (Hs i)) (G ⧸ Hs i) (P i)) :=
    fun i => compactSpace_balancedProduct
  have : ∀ i, Nonempty (BalancedProduct (NormalizerQuotient (Hs i)) (G ⧸ Hs i) (P i)) :=
    fun i => let ⟨p₀⟩ := (hP i).1; ⟨associatedFixedMap p₀⟩
  exact isNUniversal_palaisJoin (isFiniteDimRealLieGroup_of_lieGroup I G) Hs hHs hnc _
    (fun i => orbitTypeOf_balancedProduct (hfree i))
    (fun i => hasTypeExtensionProperty_balancedProduct_of_isEuclideanNeighborhoodRetract.{u} I
      (hHs i) (hfree i) (hPr i) (hP i))
    hYr

/-- **Theorem II.9.5 for associated bundles.** Let `G` be a compact Lie group, `H₁, …, H_k` closed
subgroups representing distinct types, `Kᵢ = N(Hᵢ)/Hᵢ`, `Pᵢ` compact Hausdorff spaces with free
actions of `Kᵢ` which are `(n - 1)`-connected compact polyhedra, and `Yᵢ = (G/Hᵢ) ×_{Kᵢ} Pᵢ`,
embedded in orthogonal actions as neighborhood equivariant retracts. Then the Palais join
`Y₁ ⊛ ⋯ ⊛ Y_k` is `n`-universal for `G`-structures of type `(H₁, …, H_k)`. -/
theorem isNUniversal_palaisJoin_balancedProduct {k n : ℕ} (Hs : Fin k → Subgroup G)
    (hHs : ∀ i, IsClosed (Hs i : Set G))
    (hnc : ∀ i j, OrbitType.mk (Hs i) = OrbitType.mk (Hs j) → i = j) (P : Fin k → Type w)
    [∀ i, TopologicalSpace (P i)] [∀ i, CompactSpace (P i)] [∀ i, T2Space (P i)]
    [∀ i, MulAction (NormalizerQuotient (Hs i)) (P i)]
    [∀ i, ContinuousSMul (NormalizerQuotient (Hs i)) (P i)]
    (hfree : ∀ i (k : NormalizerQuotient (Hs i)) (p : P i), k • p = p → k = 1)
    {V : Fin k → Type*} [∀ i, Finite (V i)] (L : ∀ i, AbstractSimplicialComplex (V i))
    (e : ∀ i, (L i).Realization ≃ₜ P i) (hP : ∀ i, TopologicalSpace.IsConnBelow n (P i))
    (hYr : ∀ i, IsOrthogonalNeighborhoodRetract G
      (BalancedProduct (NormalizerQuotient (Hs i)) (G ⧸ Hs i) (P i))) :
    IsNUniversal.{u} G n (range fun i => OrbitType.mk (Hs i))
      (palaisJoin G fun i => BalancedProduct (NormalizerQuotient (Hs i)) (G ⧸ Hs i) (P i)) :=
  have : ∀ i, Nonempty (P i) := fun i => (hP i).1
  isNUniversal_palaisJoin_balancedProduct_of_isEuclideanNeighborhoodRetract I Hs hHs hnc P hfree
    (fun i => IsEuclideanNeighborhoodRetract.of_homeomorph_realization (L i) (e i)) hP hYr

end LieGroup

end TopComb
