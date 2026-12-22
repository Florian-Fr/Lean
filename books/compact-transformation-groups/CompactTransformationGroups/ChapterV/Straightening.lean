module

public import TopComb.CompactLie.LieBridge
public import TopComb.TransformationGroups.StraighteningGeneral

/-!
# The Straightening Lemma: Section V.4

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), Section V.4 up to the Tube Theorem (pp. 238–242): the group `Homeo_I^G(M_π)`, the
monomorphism of `[N(H) ∩ N(K)]/H` into it, Lemma V.4.1 (the Straightening Lemma) and the group
`S(π)` of a general equivariant map `π : G/H → G/K`.

Encodings. A compact Lie group `G` (`LieGroup I ∞ G`); the statements install
`IsTopologicalGroup G`, a consequence of `LieGroup I ∞ G` (`topologicalGroup_of_lieGroup`), with
`haveI`, as the actions on `G/H`, `G/K` and the mapping cylinder are built from continuous
translations.

The mapping cylinder `M_π` of `π : G/H → G/K` is `TauCeti.MappingCylinder π.toContinuousMap`, the
cylinder `I × G/H` glued to `G/K` along `(1, x) ↦ π x`; its points are `mkCyl π (t, x)` and
`mkBase π y`. The book glues `G/K` at `t = 0`: the book's parameter `t` is `1 - height`, where
`height : M_π → I` (`TopComb.MappingCylinder.height`) is the identification of the orbit space
`M_π*` with `I`. `G` acts by `g • [t, x] = [t, g x]` and `g • y = g y`; the canonical projection
`G/H → G/K` is `TopComb.cosetProjection`, and an equivariant map `G/H → G/K` is
`TopComb.homogeneousMap H K a ha : g H ↦ g a⁻¹ K` (`R_a`, Theorem I.4.2).

`Homeo_I^G(M_π)` is `TopComb.equivariantHomeomorphOver G (height π)`, the subgroup of the group
`M_π ≃ₜ M_π` of homeomorphisms consisting of the equivariant ones commuting with `height`
(`TopComb.straighteningGroup hHK` for the canonical projection), with the compact-open topology
induced from `C(M_π, M_π)` (`TopComb.homeomorphCompactOpen`). Right translation `R_n` by
`n ∈ N(H) ∩ N(K)` is `g H ↦ g n⁻¹ H`, as in the book; the action of `N(H) ∩ N(K)` on `M_π` is
`TopComb.straighteningHom hHK`, and `[N(H) ∩ N(K)]/H` is the quotient group
`P ⧸ H.subgroupOf P`, `P = N(H) ⊓ N(K)`, embedded by `TopComb.straighteningQuotientEquiv`.

"`A` is a strong deformation retract of `X`" is a retraction `r : X → A` (`r a = a` on `A`)
together with a homotopy from the identity of `X` to `r` relative to `A`
(`ContinuousMap.HomotopyRel`).
-/

@[expose] public section

open Set MulAction TopComb Topology TauCeti.MappingCylinder TopComb.MappingCylinder

open scoped ContDiff
open scoped TopComb.CompactOpenHomeomorph

namespace CompactTransformationGroups

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]

include I

omit [FiniteDimensional ℝ E] in
/-- **The group `Homeo_I^G(M_π)`** (p. 238). Let `H ⊆ K` be closed subgroups of `G` and
`π : G/H → G/K` the canonical projection. The group `Homeo_I^G(M_π)` of equivariant
self-homeomorphisms of `M_π` over `I`, with the compact-open topology, is a topological group. -/
theorem remark_V_4_topologicalGroup {H K : Subgroup G} (hH : IsClosed (H : Set G))
    (hK : IsClosed (K : Set G)) (hHK : H ≤ K) :
    haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    IsTopologicalGroup (straighteningGroup hHK) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  exact isTopologicalGroup_straighteningGroup hHK hH hK

/-- **The monomorphism `[N(H) ∩ N(K)]/H → Homeo_I^G(M_π)`** (p. 238). Let `H ⊆ K` be closed
subgroups of `G` and `π : G/H → G/K` the canonical projection. `N(H) ∩ N(K)` acts on `M_π` by the
right translations `R_n` on `G/H` and on `G/K`; the kernel of this action is `H`, and the induced
monomorphism of `[N(H) ∩ N(K)]/H` into `Homeo_I^G(M_π)` is a closed embedding. -/
theorem remark_V_4_monomorphism {H K : Subgroup G} (hH : IsClosed (H : Set G))
    (hK : IsClosed (K : Set G)) (hHK : H ≤ K) :
    haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    (∀ (n : ↥(Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G)))
        (t : unitInterval) (g : G),
      (straighteningHom hHK n).1 (mkCyl (cosetProjection hHK).toContinuousMap (t, (g : G ⧸ H))) =
        mkCyl (cosetProjection hHK).toContinuousMap (t, ((g * (n : G)⁻¹ : G) : G ⧸ H))) ∧
    (∀ (n : ↥(Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G))) (g : G),
      (straighteningHom hHK n).1 (mkBase (cosetProjection hHK).toContinuousMap (g : G ⧸ K)) =
        mkBase (cosetProjection hHK).toContinuousMap ((g * (n : G)⁻¹ : G) : G ⧸ K)) ∧
    (straighteningHom hHK).ker =
      H.subgroupOf (Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G)) ∧
    IsClosedEmbedding fun x : ↥(Subgroup.normalizer (H : Set G) ⊓
        Subgroup.normalizer (K : Set G)) ⧸
        H.subgroupOf (Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G)) =>
      (straighteningQuotientEquiv hHK x : straighteningGroup hHK) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  exact ⟨straighteningHom_apply_mkCyl hHK, straighteningHom_apply_mkBase hHK,
    straighteningHom_ker hHK, isClosedEmbedding_straighteningQuotient hHK
      (isFiniteDimRealLieGroup_of_lieGroup I G) hH hK⟩

/-- **Lemma V.4.1** (the Straightening Lemma, p. 238). Let `H ⊆ K` be closed subgroups of `G` and
`π : G/H → G/K` the canonical projection. The subgroup `[N(H) ∩ N(K)]/H` is a strong deformation
retract of `Homeo_I^G(M_π)`. -/
theorem lemma_V_4_1 {H K : Subgroup G} (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
    (hHK : H ≤ K) :
    haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    ∃ r : C(straighteningGroup hHK, ((straighteningHom hHK).range : Set (straighteningGroup hHK))),
      (∀ x : ((straighteningHom hHK).range : Set (straighteningGroup hHK)), r x = x) ∧
      Nonempty ((ContinuousMap.id (straighteningGroup hHK)).HomotopyRel
        ((ContinuousMap.subtypeVal _).comp r)
        ((straighteningHom hHK).range : Set (straighteningGroup hHK))) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  exact exists_strongDeformationRetraction_straighteningGroup hHK hH hK
    (isFiniteDimRealLieGroup_of_lieGroup I G)

/-- **The group `S(π)`** (pp. 241–242). Let `H`, `K` be closed subgroups of `G` and
`π = R_a : G/H → G/K` an equivariant map (Theorem I.4.2), `K' = a⁻¹ K a ⊇ H` and
`π' : G/H → G/K'` the canonical projection. Then `R_a : G/K' → G/K` induces a `G`-equivariant
homeomorphism `M_π' ≅ M_π` over `I`, hence an isomorphism `Homeo_I^G(M_π') ≅ Homeo_I^G(M_π)`,
which carries `[N(H) ∩ N(K')]/H` onto a subgroup `S(π)` of `Homeo_I^G(M_π)`; `S(π)` is a strong
deformation retract of `Homeo_I^G(M_π)`. Here `N(K') = a⁻¹ N(K) a`, and `n ∈ N(H) ∩ N(K')`
acts on `M_π` by `R_n` on `G/H` and `R_{a n a⁻¹}` on `G/K`, with kernel `H`. -/
theorem remark_V_4_1_general {H K : Subgroup G} (hH : IsClosed (H : Set G))
    (hK : IsClosed (K : Set G)) (a : G) (ha : ∀ h ∈ H, a * h * a⁻¹ ∈ K) :
    haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    (∀ (g : G)
        (m : TauCeti.MappingCylinder (cosetProjection (le_conjSubgroup a ha)).toContinuousMap),
      cylinderConjHomeomorph a ha (g • m) = g • cylinderConjHomeomorph a ha m) ∧
    (∀ m : TauCeti.MappingCylinder (cosetProjection (le_conjSubgroup a ha)).toContinuousMap,
      height (homogeneousMap H K a ha).toContinuousMap (cylinderConjHomeomorph a ha m) =
        height (cosetProjection (le_conjSubgroup a ha)).toContinuousMap m) ∧
    (∀ n : ↥(Subgroup.normalizer (H : Set G) ⊓
        Subgroup.normalizer (conjSubgroup K a : Set G)),
      straighteningGroupHomeomorph a ha (straighteningHom (le_conjSubgroup a ha) n) =
        straighteningHomOf a ha n) ∧
    (∀ n : G, n ∈ Subgroup.normalizer (conjSubgroup K a : Set G) ↔
      a * n * a⁻¹ ∈ Subgroup.normalizer (K : Set G)) ∧
    (∀ (n : ↥(Subgroup.normalizer (H : Set G) ⊓
        Subgroup.normalizer (conjSubgroup K a : Set G))) (t : unitInterval) (g : G),
      (straighteningHomOf a ha n).1
          (mkCyl (homogeneousMap H K a ha).toContinuousMap (t, (g : G ⧸ H))) =
        mkCyl (homogeneousMap H K a ha).toContinuousMap (t, ((g * (n : G)⁻¹ : G) : G ⧸ H))) ∧
    (∀ (n : ↥(Subgroup.normalizer (H : Set G) ⊓
        Subgroup.normalizer (conjSubgroup K a : Set G))) (g : G),
      (straighteningHomOf a ha n).1 (mkBase (homogeneousMap H K a ha).toContinuousMap (g : G ⧸ K)) =
        mkBase (homogeneousMap H K a ha).toContinuousMap
          ((g * (a * (n : G) * a⁻¹)⁻¹ : G) : G ⧸ K)) ∧
    (straighteningHomOf a ha).ker = H.subgroupOf
      (Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (conjSubgroup K a : Set G)) ∧
    ∃ r : C(equivariantHomeomorphOver G (height (homogeneousMap H K a ha).toContinuousMap),
        (straighteningSubgroup a ha : Set (equivariantHomeomorphOver G
          (height (homogeneousMap H K a ha).toContinuousMap)))),
      (∀ x : (straighteningSubgroup a ha : Set (equivariantHomeomorphOver G
          (height (homogeneousMap H K a ha).toContinuousMap))), r x = x) ∧
      Nonempty ((ContinuousMap.id (equivariantHomeomorphOver G
          (height (homogeneousMap H K a ha).toContinuousMap))).HomotopyRel
        ((ContinuousMap.subtypeVal _).comp r)
        (straighteningSubgroup a ha : Set (equivariantHomeomorphOver G
          (height (homogeneousMap H K a ha).toContinuousMap)))) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  exact ⟨cylinderConjHomeomorph_smul a ha, height_cylinderConjHomeomorph a ha, fun _ => rfl,
    fun _ => mem_normalizer_conjSubgroup_iff, straighteningHomOf_apply_mkCyl a ha,
    straighteningHomOf_apply_mkBase a ha, straighteningHomOf_ker a ha,
    exists_strongDeformationRetraction_straighteningSubgroup a ha
      (isFiniteDimRealLieGroup_of_lieGroup I G) hH hK⟩

end CompactTransformationGroups
