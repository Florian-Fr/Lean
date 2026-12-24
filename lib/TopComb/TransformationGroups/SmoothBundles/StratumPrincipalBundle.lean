module

public import TopComb.TransformationGroups.SmoothActions.NormalStrata
public import TopComb.TransformationGroups.SmoothBundles.AssociatedOrbitBundle

/-!
# The smooth principal bundles of the strata of a smooth action

Let the compact Lie group `G` act smoothly on the manifold `M`, let `H` be a closed subgroup of `G`
and `V` a representation of `H`, and let `M_α ⊆ M` be the stratum of the normal orbit type
`α = [H, V]`. The set `(M_α)^H` of the points of `M_α` with isotropy group `H` is a submanifold of
`M` on which the Lie group `N(H)/H` acts smoothly, `(M_α)^H → M_α/G` is a smooth principal
`N(H)/H`-bundle, and `[g H, x] ↦ g x` is an equivariant diffeomorphism
`G/H ×_{N(H)/H} (M_α)^H ≅ M_α` (T. tom Dieck, *Transformation Groups*, p. 71).

* `isCosetAtlas_normalStratum`: the atlas of the orbit charts of `M_α`;
* `mem_fixedSubMulAction_normalStratum_iff`: `(M_α)^H` consists of the points of `M_α` with isotropy
  group `H`;
* `isSmoothEmbedding_fixedPoint_normalStratum`: `(M_α)^H` is a submanifold of `M`;
* `exists_diffeomorph_balanced_normalStratum`: the diffeomorphism `G/H ×_{N(H)/H} (M_α)^H ≅ M_α`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function Manifold TauCeti Filter Module

open scoped ContDiff Manifold

namespace TopComb

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- The composition of smooth embeddings of finite-dimensional manifolds without boundary is a
smooth embedding. -/
theorem isSmoothEmbedding_comp {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    [FiniteDimensional ℝ E₂] [FiniteDimensional ℝ E₃]
    {H₁ H₂ H₃ : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂] [TopologicalSpace H₃]
    {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂} {I₃ : ModelWithCorners ℝ E₃ H₃}
    [I₁.Boundaryless] [I₂.Boundaryless] [I₃.Boundaryless]
    {X Y Z : Type*} [TopologicalSpace X] [ChartedSpace H₁ X] [IsManifold I₁ ∞ X]
    [TopologicalSpace Y] [ChartedSpace H₂ Y] [IsManifold I₂ ∞ Y]
    [TopologicalSpace Z] [ChartedSpace H₃ Z] [IsManifold I₃ ∞ Z] {g : Y → Z} {f : X → Y}
    (hg : IsSmoothEmbedding I₂ I₃ ∞ g) (hf : IsSmoothEmbedding I₁ I₂ ∞ f) :
    IsSmoothEmbedding I₁ I₃ ∞ (g ∘ f) := by
  refine ⟨(hg.contMDiff.comp hf.contMDiff).isImmersion_of_injective_mfderiv (by simp) fun x ↦ ?_,
    hg.isEmbedding.comp hf.isEmbedding⟩
  rw [mfderiv_comp x (hg.contMDiff.mdifferentiable (by simp) _)
    (hf.contMDiff.mdifferentiable (by simp) _)]
  exact ((hg.contMDiff.contMDiffOn.isImmersionAt_iff_injective_mfderiv isOpen_univ (mem_univ _)
    (by simp)).1 (hg.isImmersion.isImmersionAt _)).comp
      ((hf.contMDiff.contMDiffOn.isImmersionAt_iff_injective_mfderiv isOpen_univ (mem_univ _)
        (by simp)).1 (hf.isImmersion.isImmersionAt _))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
  (M : Type*) [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  [SecondCountableTopology M] [MulAction G M] [ContMDiffSMul I IM ∞ G M]
  {H : Subgroup G} (hH : IsClosed (H : Set G))
  (V : Type*) [AddCommGroup V] [Module ℝ V] [DistribMulAction H V]

/-- The orbit charts of the stratum of `[H, V]` form an atlas with fibre `G/H`. -/
theorem isCosetAtlas_normalStratum :
    IsCosetAtlas I hH (fun j : {ψ // IsOrbitChart I hH IM (StratumModelSpace (EM := EM) I H V)
      (normalStratum I IM H V : SubMulAction G M) ψ} ↦ j.1) :=
  isOrbitAtlas_normalStratum I IM M hH V

variable {M V} in
include hH in
/-- The points of the stratum `M_α`, `α = [H, V]`, that are fixed by `H` are the points of `M_α`
with isotropy group `H`. -/
theorem mem_fixedSubMulAction_normalStratum_iff
    (x : (normalStratum I IM H V : SubMulAction G M)) :
    x ∈ fixedSubMulAction H (normalStratum I IM H V : SubMulAction G M) ↔
      stabilizer G (x : M) = H := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := IM) ∞
  rw [← SubMulAction.stabilizer_of_subMul]
  refine ⟨stabilizer_eq_of_mem_fixedSubMulAction
    (isCosetAtlas_normalStratum I IM M hH V).isOrbitOfType_orbit, fun h k hk ↦ ?_⟩
  rw [← h] at hk
  exact hk

/-- **The points of `M_α` with isotropy group `H` form a submanifold of `M`.** -/
theorem isSmoothEmbedding_fixedPoint_normalStratum :
    letI := (isCosetAtlas_normalStratum I IM M hH V).fixedPointChartedSpace
    IsSmoothEmbedding (𝓘(ℝ, NormalizerQuotientModelSpace I H hH).prod
      𝓘(ℝ, StratumModelSpace (EM := EM) I H V)) IM ∞
      (fun x : fixedSubMulAction H (normalStratum I IM H V : SubMulAction G M) ↦
        ((x : (normalStratum I IM H V : SubMulAction G M)) : M)) := by
  have h := isCosetAtlas_normalStratum I IM M hH V
  let _ := h.fixedPointChartedSpace
  have := h.isManifold_fixedPoint
  let _ := h.total
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hH
  have := Subgroup.isManifold_quotientOfIsClosed (I := I) hH
  have : IsManifold (𝓘(ℝ, Subgroup.QuotientModelSpace I H).prod
      𝓘(ℝ, StratumModelSpace (EM := EM) I H V)) ∞
      (normalStratum I IM H V : SubMulAction G M) := IsOrbitAtlas.isManifold_total h
  have h1 : IsSmoothEmbedding (𝓘(ℝ, Subgroup.QuotientModelSpace I H).prod
      𝓘(ℝ, StratumModelSpace (EM := EM) I H V)) IM ∞
      (Subtype.val : ↥(normalStratum I IM H V : SubMulAction G M) → M) :=
    isSmoothEmbedding_subtype_val_of_orbitCharts I hH IM _
      (exists_isOrbitChart_normalStratum hH finrank_euclideanSpace_fin)
  exact isSmoothEmbedding_comp h1 h.isSmoothEmbedding_fixedPoint_val

/-- **The stratum as an associated bundle** (T. tom Dieck, *Transformation Groups*, p. 71). The map
`[g H, x] ↦ g x` is an equivariant diffeomorphism `G/H ×_{N(H)/H} (M_α)^H ≅ M_α`, for the smooth
structure of the stratum `M_α`, `α = [H, V]`, as a submanifold of `M`. -/
theorem exists_diffeomorph_balanced_normalStratum :
    letI := (isCosetAtlas_normalStratum I IM M hH V).balancedChartedSpace
    letI := normalStratumChartedSpace I IM M hH V
    letI := balancedProductSMulLeft (NormalizerQuotient H) (G ⧸ H)
      (fixedSubMulAction H (normalStratum I IM H V : SubMulAction G M)) G
    ∃ D : BalancedProduct (NormalizerQuotient H) (G ⧸ H)
        (fixedSubMulAction H (normalStratum I IM H V : SubMulAction G M))
        ≃ₘ^∞⟮𝓘(ℝ, BalancedModelSpace hH (StratumModelSpace (EM := EM) I H V) I),
          𝓘(ℝ, Subgroup.QuotientModelSpace I H).prod 𝓘(ℝ, StratumModelSpace (EM := EM) I H V)⟯
        (normalStratum I IM H V : SubMulAction G M),
      (∀ (g : G) (x : fixedSubMulAction H (normalStratum I IM H V : SubMulAction G M)),
        D (BalancedProduct.mk _ (g : G ⧸ H) x) =
          g • (x : (normalStratum I IM H V : SubMulAction G M))) ∧
        ∀ (g : G) (z), D (g • z) = g • D z := by
  have h := isCosetAtlas_normalStratum I IM M hH V
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := IM) ∞
  exact ⟨h.balancedDiffeomorph, h.balancedDiffeomorph_mk, h.balancedDiffeomorph_smul⟩

end TopComb
