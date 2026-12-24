module

public import TopComb.EquivariantHomotopy.FamilyHomology.NormalizerComponent
public import TopComb.TransformationGroups.SmoothBundles.TangentBundle

/-!
# Chapter II, Section 7: the tangent bundle of `G/N`

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Exercise II.(7.8), 5 (p. 155). Let `N` be
the normalizer of the closed subgroup `H` of the compact Lie group `G`, and let `L` be the tangent
space of `G/N` at `eN`, with the action of `N` by the differentials of the left translations
(`TopComb.cosetIsotropyAction`). The exercise has three parts: the tangent bundle of `G/N` is
`G ×_N L`, the component of `(G/N)^H` containing `eN` is a point
(`TomDieck.exercise_II_7_8_5_component` in `TomDieck.ChapterII.Section7Join`), and `L^H = {0}`.
-/

public section

noncomputable section

open Bundle Set Topology Manifold TopComb TauCeti TwistedProduct

open scoped ContDiff Manifold

namespace TomDieck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]
  [T2Space G] [CompactSpace G]

/-- **Exercise II.(7.8), 5** (p. 155), the tangent bundle. Let `N` be a closed subgroup of the
compact Lie group `G`, for example the normalizer of a closed subgroup `H`, and let `L` be the
tangent space of `G/N` at `eN` with the action of `N` by differentials. There is an equivariant
diffeomorphism `Φ : G ×_N L ≅ T(G/N)` over `G/N`, given by `Φ[g, v] = g v`, where `g` acts on
`T(G/N)` by the differential of the left translation. -/
theorem exercise_II_7_8_5_tangentBundle {N : Subgroup G} (hN : IsClosed (N : Set G)) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hN
    haveI := Subgroup.isManifold_quotientOfIsClosed (I := I) hN
    haveI := contMDiffConstSMul_coset I hN
    letI := cosetIsotropyAction I hN
    letI := smoothChartedSpace I (isSmoothSubgroupAction_cosetIsotropyAction I hN)
    ∃ Φ : TwistedProduct N (Subgroup.QuotientModelSpace I N)
        ≃ₘ^∞⟮𝓘(ℝ, SmoothModelSpace I N (Subgroup.QuotientModelSpace I N)),
          𝓘(ℝ, Subgroup.QuotientModelSpace I N).tangent⟯
        TangentBundle 𝓘(ℝ, Subgroup.QuotientModelSpace I N) (G ⧸ N),
      (∀ (g : G) (z), Φ (g • z) = g • Φ z) ∧ (∀ z, (Φ z).proj = twistedProj z) ∧
      ∀ (g : G) (v : Subgroup.QuotientModelSpace I N), Φ (TwistedProduct.mk g v) =
        g • (⟨((1 : G) : G ⧸ N), v⟩ :
          TangentBundle 𝓘(ℝ, Subgroup.QuotientModelSpace I N) (G ⧸ N)) :=
  ⟨tangentCosetDiffeomorph I hN, tangentCosetDiffeomorph_smul I hN,
    proj_tangentCosetDiffeomorph I hN, tangentCosetDiffeomorph_mk I hN⟩

/-- **Exercise II.(7.8), 5** (p. 155), `L^H = {0}`. Let `N` be the normalizer of the closed subgroup
`H` of the compact Lie group `G`, and let `L` be the tangent space of `G/N` at `eN` with the action
of `N` by differentials. The only vector of `L` which is fixed by `H` is zero. -/
theorem exercise_II_7_8_5_fixedVectors {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    letI := cosetIsotropyAction I (Subgroup.isClosed_normalizer hH)
    {v : Subgroup.QuotientModelSpace I (Subgroup.normalizer (H : Set G)) |
      ∀ n : Subgroup.normalizer (H : Set G), (n : G) ∈ H → n • v = v} = {0} := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ := cosetIsotropyAction I (Subgroup.isClosed_normalizer hH)
  ext v
  refine ⟨fun hv ↦ eq_zero_of_fixed_cosetIsotropy_normalizer I hH _ v hv, ?_⟩
  rintro rfl n -
  exact smul_zero n

end TomDieck
