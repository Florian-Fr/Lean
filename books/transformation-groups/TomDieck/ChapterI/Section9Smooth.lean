module

public import TopComb.TransformationGroups.EquivariantTubularNeighborhood.NormalBundle
public import TopComb.TransformationGroups.SmoothBundles.FixedPointSplitting
public import TopComb.TransformationGroups.SmoothBundles.InverseTangentBundle
public import TopComb.TransformationGroups.SmoothBundles.OrbitNormalBundle
public import TopComb.TransformationGroups.SmoothBundles.StratumPrincipalBundle

/-!
# Chapter I, Section 9: differentiable `G`-vector bundles and classifying spaces

Statements without number of Section 9 of Chapter I of T. tom Dieck, *Transformation Groups*: those
in the category of smooth manifolds, and those about the classifying spaces of complex `G`-vector
bundles. `G` is a compact Lie group and `M` is a differentiable `G`-manifold.

* `tangentBundle_I_9` (p. 67): the tangent bundle of `M` is a differentiable `G`-vector bundle;
* `inverseTangentBundle_I_9` (p. 69): the normal bundle of a `G`-embedding of `M` into a
  representation `V` is inverse to the tangent bundle of `M`;
* `homogeneousBundle_I_9_smooth` (p. 70): a differentiable `G`-vector bundle over `G/H` with fibre
  `V` over `eH` is `G ×_H V`;
* `normalBundle_orbit_I_9_smooth` (p. 70): the normal bundle of the orbit of `x` is
  `G ×_{G_x} S_x`;
* `structureGroup_I_9_lieGroup` (p. 71): `NH/H` is a Lie group that acts smoothly on `G/H`;
* `principalBundle_I_9_smooth` (p. 71): over a stratum `M_α`, `α = [H, V]`, the set of the points
  with isotropy group `H` is a smooth principal `NH/H`-bundle over `M_α/G`;
* `associatedBundle_I_9_smooth` (p. 71): `G/H ×_{NH/H} M_H ≅ M_(H)` is a diffeomorphism over each
  stratum.

The classifying space for `n`-dimensional complex `G`-vector bundles is the base `B` of a universal
`(G, U(n))`-bundle, and `γ_n(G)` is the associated vector bundle with fibre `ℂⁿ`. `H` is a closed
subgroup of `G`:

* `classifyingSpace_I_9` (p. 69): `γ_n(G)` is universal for numerable `n`-dimensional complex
  `G`-vector bundles;
* `fixedPointComponents_I_9` (p. 70): the path components of `B^H` correspond to the isomorphism
  classes of `n`-dimensional complex `H`-modules, by means of the fibres of `γ_n(G)`;
* `restrictedUniversalBundle_I_9` (p. 70): for `H` normal in `G`, the restriction of `γ_n(G)` to
  `B^H` is universal for the bundles with trivial `H`-action on the base;
* `fixedPointPartition_I_9` (p. 70): the partition of `B^H` into the `G`-subspaces `X_j`;
* `fixedPointSplitting_I_9` (p. 70): `X_j` is `G`-homotopy equivalent to a product, whose first
  factor classifies the `j₀`-dimensional bundles with trivial `H`-action.

A differentiable `G`-vector bundle is a smooth vector bundle with a smooth action of `G` on the
total space by linear maps between the fibres, `TopComb.IsSmoothEquivariantVectorBundle`.
-/

public section

noncomputable section

open Bundle Set Topology MulAction TopComb Manifold Module TauCeti TwistedProduct

open scoped ContDiff Manifold

namespace TomDieck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]
  [T2Space G] [CompactSpace G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [T2Space M] [SecondCountableTopology M] [MulAction G M] [ContMDiffSMul I IM ∞ G M]

/-! ### The tangent bundle -/

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space G] [CompactSpace G]
  [FiniteDimensional ℝ EM] [IM.Boundaryless] [T2Space M] [SecondCountableTopology M] in
/-- **The tangent bundle of a `G`-manifold** (p. 67). Let `g ∈ G` act on `TM` by the differential of
the left translation `l_g : M → M`. With this action `TM` is a differentiable `G`-vector bundle. -/
theorem tangentBundle_I_9 :
    haveI := contMDiffConstSMul_of_contMDiffSMul I G IM M
    IsSmoothEquivariantVectorBundle I IM EM (TangentSpace IM (M := M)) G ∧
      ∀ (g : G) (v : TangentBundle IM M), g • v = tangentMap IM IM (fun x : M ↦ g • x) v :=
  haveI := contMDiffConstSMul_of_contMDiffSMul I G IM M
  ⟨isSmoothEquivariantVectorBundle_tangent I IM G M, TangentBundle.smul_eq_tangentMap⟩

omit [I.Boundaryless] [T2Space G] [T2Space M] [SecondCountableTopology M] in
/-- **The normal bundle is inverse to the tangent bundle** (p. 69). Let the `G`-manifold `M` be
embedded in the finite-dimensional real representation `V` of `G` by the equivariant smooth
embedding `f`, and let `N` be the normal bundle of `f`, with the fibres `V / df(T_x M)`. The normal
bundle and the Whitney sum `TM ⊕ N` are differentiable `G`-vector bundles, and `TM ⊕ N` is
isomorphic to the trivial bundle `M × V`: there is an equivariant diffeomorphism
`Φ(x, z) = (x, L_x(z))` with linear isomorphisms `L_x : T_x M ⊕ N_x ≅ V`. On `T_x M` the map `L_x`
is the differential of `f`, and `L_x(0, w)` is a representative of the normal class `w`. -/
theorem inverseTangentBundle_I_9 {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V]
    [ContinuousSMul G V] (f : SmoothEmbedding IM 𝓘(ℝ, V) ∞ M V)
    (hf : ∀ (g : G) (x : M), f (g • x) = g • f x) :
    haveI := contMDiffConstSMul_of_contMDiffSMul I G IM M
    haveI := contMDiffSMul_of_continuousSMul I G V
    haveI := contMDiffConstSMul_of_contMDiffSMul I G 𝓘(ℝ, V) V
    letI := normalFiberBundle f
    letI := normalBundleAction f hf
    letI := tangentNormalAction I f hf
    IsSmoothEquivariantVectorBundle I IM (NormalModelSpace EM V) (EmbeddingNormalSpace f) G ∧
    IsSmoothEquivariantVectorBundle I IM (EM × NormalModelSpace EM V)
      (TangentSpace IM (M := M) ×ᵇ EmbeddingNormalSpace f) G ∧
    ∃ (Φ : TotalSpace (EM × NormalModelSpace EM V)
        (TangentSpace IM (M := M) ×ᵇ EmbeddingNormalSpace f)
        ≃ₘ^∞⟮IM.prod 𝓘(ℝ, EM × NormalModelSpace EM V), IM.prod 𝓘(ℝ, V)⟯ M × V)
      (L : ∀ x : M, (TangentSpace IM x × EmbeddingNormalSpace f x) ≃ₗ[ℝ] V),
      (∀ p, Φ p = (p.proj, L p.proj p.2)) ∧
      (∀ (g : G) (p), Φ (g • p) = (g • (Φ p).1, g • (Φ p).2)) ∧
      (∀ (x : M) (u : TangentSpace IM x), L x (u, 0) = mfderiv IM 𝓘(ℝ, V) f x u) ∧
      ∀ (x : M) (w : EmbeddingNormalSpace f x), f.normalClass x (by simp) (L x (0, w)) = w :=
  haveI := contMDiffConstSMul_of_contMDiffSMul I G IM M
  haveI := contMDiffSMul_of_continuousSMul I G V
  haveI := contMDiffConstSMul_of_contMDiffSMul I G 𝓘(ℝ, V) V
  ⟨isSmoothEquivariantVectorBundle_normal I f hf,
    isSmoothEquivariantVectorBundle_tangentNormal I f hf,
    exists_tangent_whitneySum_normal I f hf⟩

/-! ### Bundles over orbits -/

/-- **Differentiable `G`-vector bundles over `G/H`** (p. 70). Let `H` be a closed subgroup of the
compact Lie group `G`, and let `ξ` be a differentiable `G`-vector bundle over `G/H` whose fibre
over `eH` is isomorphic to the representation `V` of `H` by `L`. Then `[g, v] ↦ g L(v)` is an
equivariant diffeomorphism of `G ×_H V` with the total space of `ξ` over `G/H`. -/
theorem homogeneousBundle_I_9_smooth {H : Subgroup G} (hH : IsClosed (H : Set G))
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction H V] (hV : IsSmoothSubgroupAction I 𝓘(ℝ, V) V hH)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ξ : G ⧸ H → Type*}
    [TopologicalSpace (TotalSpace F ξ)] [∀ x, AddCommGroup (ξ x)] [∀ x, Module ℝ (ξ x)]
    [∀ x, TopologicalSpace (ξ x)] [FiberBundle F ξ] [VectorBundle ℝ F ξ]
    [MulAction G (TotalSpace F ξ)] :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
    letI := smoothChartedSpace I hV
    ∀ [ContMDiffVectorBundle ∞ F ξ 𝓘(ℝ, Subgroup.QuotientModelSpace I H)],
      IsSmoothEquivariantVectorBundle I 𝓘(ℝ, Subgroup.QuotientModelSpace I H) F ξ G →
      ∀ L : V ≃ₗ[ℝ] ξ ((1 : G) : G ⧸ H),
        (∀ (h : H) (v : V), (⟨((1 : G) : G ⧸ H), L (h • v)⟩ : TotalSpace F ξ) =
          (h : G) • ⟨((1 : G) : G ⧸ H), L v⟩) →
        ∃ Φ : TwistedProduct H V ≃ₘ^∞⟮𝓘(ℝ, SmoothModelSpace I H V),
            𝓘(ℝ, Subgroup.QuotientModelSpace I H).prod 𝓘(ℝ, F)⟯ TotalSpace F ξ,
          (∀ (g : G) (z), Φ (g • z) = g • Φ z) ∧ (∀ z, (Φ z).proj = twistedProj z) ∧
          ∀ (g : G) (v : V), Φ (TwistedProduct.mk g v) = g • ⟨((1 : G) : G ⧸ H), L v⟩ := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hH
  let _ := smoothChartedSpace I hV
  intro _ hξ L hL
  refine ⟨fibreExtensionDiffeomorph L hL hV hξ (fun _ ↦ mem_of_smul_coset_one_eq)
    exists_smul_coset_one_eq (isSubmersion_smul_coset_one I hH),
    fibreExtension_smul L hL, fun z ↦ ?_, fibreExtension_mk L hL⟩
  obtain ⟨g, v, rfl⟩ := mk_surjective z
  refine (proj_fibreExtension_mk L hL hξ g v).trans ?_
  rw [TwistedProduct.twistedProj_mk]
  exact congrArg QuotientGroup.mk (mul_one g)

/-! ### The normal bundle of an orbit -/

/-- **The normal bundle of an orbit** (p. 70), smooth version. Let `x ∈ M` and let
`S_x = T_x M / T_x(Gx)` be the slice representation of `G_x`. The normal bundle `ν` of the smooth
embedding `G/G_x → M`, `g G_x ↦ g x`, is a differentiable `G`-vector bundle, where `g ∈ G` acts by
the differential of the left translation of `M`. The representation `S_x` is isomorphic to an
orthogonal representation on some `ℝᵐ` by a linear map `e`, and `[g, v] ↦ g e(v)` is an equivariant
diffeomorphism of `G ×_{G_x} ℝᵐ` with the total space of `ν` over `G/G_x`. -/
theorem normalBundle_orbit_I_9_smooth (x : M) :
    letI := orbitChartedSpace I IM (G := G) x
    letI := orbitNormalFiberBundle I IM (G := G) x
    letI := orbitNormalAction I IM (G := G) x
    IsSmoothEquivariantVectorBundle I 𝓘(ℝ, Subgroup.QuotientModelSpace I (stabilizer G x))
        (NormalModelSpace (Subgroup.QuotientModelSpace I (stabilizer G x)) EM)
        (EmbeddingNormalSpace (orbitEmbedding I IM (G := G) x)) G ∧
    ∃ (m : ℕ) (ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin m) ℝ) (hρ : Continuous ρ)
      (e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] OrbitNormalSpace I IM G x),
      (∀ (h : stabilizer G x) (v), e (orthogonalOp ρ h v) = h • e v) ∧
      letI := orthogonalDistribMulAction ρ
      letI := smoothChartedSpace I (isSmoothSubgroupAction_orthogonal I
        (isClosed_stabilizer_of_contMDiffSMul I IM (G := G) x) ρ hρ)
      ∃ Φ : TwistedProduct (stabilizer G x) (EuclideanSpace ℝ (Fin m))
          ≃ₘ^∞⟮𝓘(ℝ, SmoothModelSpace I (stabilizer G x) (EuclideanSpace ℝ (Fin m))),
            𝓘(ℝ, Subgroup.QuotientModelSpace I (stabilizer G x)).prod
              𝓘(ℝ, NormalModelSpace (Subgroup.QuotientModelSpace I (stabilizer G x)) EM)⟯
          EmbeddingNormalBundle (orbitEmbedding I IM (G := G) x),
        (∀ (g : G) (z), Φ (g • z) = g • Φ z) ∧ (∀ z, (Φ z).proj = twistedProj z) ∧
        ∀ (g : G) (v), Φ (TwistedProduct.mk g v) =
          g • ⟨((1 : G) : G ⧸ stabilizer G x), orbitNormalSpaceEquiv I IM x (e v)⟩ :=
  ⟨isSmoothEquivariantVectorBundle_orbitNormal I IM x, exists_diffeomorph_orbitNormal I IM x⟩

/-! ### The structure group and the principal bundle of `M_(H) → M_(H)/G` -/

/-- **The structure group `NH/H`** (p. 71). For a closed subgroup `H` of `G` the quotient `NH/H` of
the Lie group `NH` is a Lie group. It acts smoothly on `G/H` by `(n H, g H) ↦ g n⁻¹ H`, and
`n H ↦ n H` is a smooth embedding `NH/H → G/H`. -/
theorem structureGroup_I_9_lieGroup {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    letI := normalizerQuotientChartedSpace I hH
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
    LieGroup 𝓘(ℝ, NormalizerQuotientModelSpace I H hH) ∞ (NormalizerQuotient H) ∧
      ContMDiffSMul 𝓘(ℝ, NormalizerQuotientModelSpace I H hH)
        𝓘(ℝ, Subgroup.QuotientModelSpace I H) ∞ (NormalizerQuotient H) (G ⧸ H) ∧
      (∀ (n : Subgroup.normalizer (H : Set G)) (g : G),
        (n : NormalizerQuotient H) • (g : G ⧸ H) = ((g * (n : G)⁻¹ : G) : G ⧸ H)) ∧
      IsSmoothEmbedding 𝓘(ℝ, NormalizerQuotientModelSpace I H hH)
        𝓘(ℝ, Subgroup.QuotientModelSpace I H) ∞ (normalizerQuotientToCoset (H := H)) :=
  ⟨lieGroup_normalizerQuotient I hH, contMDiffSMul_normalizerQuotient_coset I hH,
    normalizerQuotient_smul_mk, isSmoothEmbedding_normalizerQuotientToCoset I hH⟩

variable (M) {H : Subgroup G} (hH : IsClosed (H : Set G)) (V : Type*) [AddCommGroup V] [Module ℝ V]
  [DistribMulAction H V]

/-- **The principal bundle of the stratum `M_α`** (p. 71), smooth version. Let `α = [H, V]` and let
`P_α` be the set of the points of `M_α` fixed by `H`; these are the points of `M_α` with isotropy
group `H`. Then `P_α` is a submanifold of `M`, the Lie group `NH/H` acts smoothly on `P_α`, and
`P_α → B_α = M_α/G` is a smooth principal `NH/H`-bundle: every `b ∈ B_α` has an open neighbourhood
`W` with an `NH/H`-equivariant diffeomorphism from the part of `P_α` over `W` to `W × NH/H` over
`W`. -/
theorem principalBundle_I_9_smooth :
    letI Mα : SubMulAction G M := normalStratum I IM H V
    letI h := isCosetAtlas_normalStratum I IM M hH V
    letI := normalizerQuotientChartedSpace I hH
    letI := h.fixedPointChartedSpace
    letI := normalStratumOrbitChartedSpace I IM M hH V
    letI J := 𝓘(ℝ, NormalizerQuotientModelSpace I H hH).prod
      𝓘(ℝ, StratumModelSpace (EM := EM) I H V)
    (∀ x : Mα, x ∈ fixedSubMulAction H Mα ↔ stabilizer G (x : M) = H) ∧
      IsSmoothEmbedding J IM ∞ (fun x : fixedSubMulAction H Mα ↦ ((x : Mα) : M)) ∧
      ContMDiffSMul 𝓘(ℝ, NormalizerQuotientModelSpace I H hH) J ∞ (NormalizerQuotient H)
        (fixedSubMulAction H Mα) ∧
      ∃ hπ : Continuous (fun x : fixedSubMulAction H Mα ↦ orbitProjection Mα x),
        ∀ b : orbitImage Mα, ∃ (W : TopologicalSpace.Opens (orbitImage Mα)) (_ : b ∈ W)
          (Φ : W.comap ⟨fun x : fixedSubMulAction H Mα ↦ orbitProjection Mα x, hπ⟩
            ≃ₘ^∞⟮J, 𝓘(ℝ, StratumModelSpace (EM := EM) I H V).prod
              𝓘(ℝ, NormalizerQuotientModelSpace I H hH)⟯ (W × NormalizerQuotient H)),
          (∀ y, ((Φ y).1 : orbitImage Mα) = orbitProjection Mα (y : fixedSubMulAction H Mα)) ∧
            ∀ (k : NormalizerQuotient H)
              (y y' : W.comap ⟨fun x : fixedSubMulAction H Mα ↦ orbitProjection Mα x, hπ⟩),
              (y' : fixedSubMulAction H Mα) = k • (y : fixedSubMulAction H Mα) →
                (Φ y').2 = k * (Φ y).2 :=
  have h := isCosetAtlas_normalStratum I IM M hH V
  have hq := isOrbitProjection_normalStratum I IM M V
  ⟨mem_fixedSubMulAction_normalStratum_iff I IM hH,
    isSmoothEmbedding_fixedPoint_normalStratum I IM M hH V, h.contMDiffSMul_fixedPoint,
    (h.isOrbitProjection_fixedPoint hq).isOpenQuotientMap.continuous,
    h.exists_trivialization_fixedPoint hq⟩

/-- **`G/H ×_{NH/H} M_H ≅ M_(H)`** (p. 71), smooth version. The manifold `M_(H)` is the disjoint
union of its open and closed submanifolds `M_α`, `α = [H, V]`. Over `M_α` the space `G/H ×_{NH/H}
P_α`, where `P_α` is the set of the points of `M_α` with isotropy group `H`, is a smooth manifold
for which the projection from `G/H × P_α` is a submersion, and `[g H, x] ↦ g x` is an equivariant
diffeomorphism onto `M_α`. -/
theorem associatedBundle_I_9_smooth :
    letI Mα : SubMulAction G M := normalStratum I IM H V
    letI h := isCosetAtlas_normalStratum I IM M hH V
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
    letI := h.fixedPointChartedSpace
    letI := h.balancedChartedSpace
    letI := normalStratumChartedSpace I IM M hH V
    letI := balancedProductSMulLeft (NormalizerQuotient H) (G ⧸ H) (fixedSubMulAction H Mα) G
    letI B := StratumModelSpace (EM := EM) I H V
    IsManifold 𝓘(ℝ, BalancedModelSpace hH B I) ∞
        (BalancedProduct (NormalizerQuotient H) (G ⧸ H) (fixedSubMulAction H Mα)) ∧
      IsSubmersion (𝓘(ℝ, Subgroup.QuotientModelSpace I H).prod
          (𝓘(ℝ, NormalizerQuotientModelSpace I H hH).prod 𝓘(ℝ, B)))
        𝓘(ℝ, BalancedModelSpace hH B I) ∞
        (Quotient.mk (orbitRel (NormalizerQuotient H) ((G ⧸ H) × fixedSubMulAction H Mα))) ∧
      ∃ D : BalancedProduct (NormalizerQuotient H) (G ⧸ H) (fixedSubMulAction H Mα)
          ≃ₘ^∞⟮𝓘(ℝ, BalancedModelSpace hH B I),
            𝓘(ℝ, Subgroup.QuotientModelSpace I H).prod 𝓘(ℝ, B)⟯ Mα,
        (∀ (g : G) (x : fixedSubMulAction H Mα),
          D (BalancedProduct.mk _ (g : G ⧸ H) x) = g • (x : Mα)) ∧
          ∀ (g : G) (z), D (g • z) = g • D z :=
  have h := isCosetAtlas_normalStratum I IM M hH V
  ⟨h.isManifold_balanced, h.isSubmersion_balanced_mk,
    exists_diffeomorph_balanced_normalStratum I IM M hH V⟩

section ClassifyingSpaces

universe u v t

open EquivariantVectorBundle TwistedBundle

variable {G : Type t} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {n : ℕ} {P B : Type t} [TopologicalSpace P]
  [MulAction (Matrix.unitaryGroup (Fin n) ℂ) P] [MulAction G P] [TopologicalSpace B] [MulAction G B]
  [ContinuousSMul G B] {p : P → B}
  {h : IsTwistedBundle (1 : G →* MulAut (Matrix.unitaryGroup (Fin n) ℂ)) p} (hu : h.IsUniversal)

include hG hu

/-- **The classifying space for complex `G`-vector bundles** (p. 69). Let `P → B` be a universal
`(G, U(n))`-bundle and `γ = P ×_{U(n)} ℂⁿ`. Every numerable `n`-dimensional complex `G`-vector
bundle `E` over a `G`-space `X` is isomorphic to `f^*γ` for a `G`-map `f : X → B`, and `f` is unique
up to `G`-homotopy. The bundle `γ` is itself numerable of dimension `n`. -/
theorem classifyingSpace_I_9 :
    h.unitaryBundle.IsNumerable ∧ (∀ b, finrank ℂ (h.unitaryBundle.Fiber b) = n) ∧
      ∀ {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
        (E : EquivariantVectorBundle.{u, t, 0, t} ℂ G X), E.IsNumerable →
          (∀ x, finrank ℂ (E.Fiber x) = n) →
            (∃ f : EquivariantMap G X B, Nonempty (E ≅ h.unitaryBundle.induced f)) ∧
              ∀ f f' : EquivariantMap G X B, Nonempty (E ≅ h.unitaryBundle.induced f) →
                Nonempty (E ≅ h.unitaryBundle.induced f') → EquivariantHomotopic f f' := by
  refine ⟨hu.isNumerable.vectorBundle _ _, h.finrank_unitaryBundle, fun E hn hE => ⟨?_, ?_⟩⟩
  · obtain ⟨f, T, hT⟩ := hu.exists_isBundleMap hG hn hE
    exact ⟨f, hT.nonempty_iso⟩
  · rintro f f' ⟨i⟩ ⟨i'⟩
    exact hu.homotopic_of_isBundleMap hG hn (isBundleMap_of_iso i) (isBundleMap_of_iso i')

omit [ContinuousSMul G B] in
/-- **The components of the fixed point set** (p. 70). Let `H` be a closed subgroup of `G`. The path
components of `B^H` correspond bijectively to the isomorphism classes of `n`-dimensional complex
`H`-modules: the fibres of `γ` over `b, c ∈ B^H` are isomorphic `H`-modules if and only if `b` and
`c` belong to the same component, and each `n`-dimensional `H`-module is isomorphic to a fibre. -/
theorem fixedPointComponents_I_9 {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    (∃ Φ : ZerothHomotopy {b : B // ∀ a : H, a • b = b} ≃ Quotient (continuousRepSetoid H n),
      ∀ b τ, Φ (Quotient.mk _ b) = Quotient.mk _ τ ↔
        Nonempty ((h.unitaryBundle.fiberRep H.subtype b.1 b.2).Equiv τ.1)) ∧
      (∀ b c : {b : B // ∀ a : H, a • b = b},
        Nonempty ((h.unitaryBundle.fiberRep H.subtype b.1 b.2).Equiv
          (h.unitaryBundle.fiberRep H.subtype c.1 c.2)) ↔ Joined b c) ∧
      ∀ {V : Type v} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
        [ContinuousSMul ℂ V] [T2Space V] [FiniteDimensional ℂ V] (τ : Representation ℂ H V),
          finrank ℂ V = n → (Continuous fun q : H × V => τ q.1 q.2) →
            ∃ b : {b : B // ∀ a : H, a • b = b},
              Nonempty ((h.unitaryBundle.fiberRep H.subtype b.1 b.2).Equiv τ) :=
  ⟨hu.exists_componentsEquiv_representations hG hH,
    fun b c => (hu.joined_iff_fiberRep hG hH b c).symm,
    fun τ hV hτ => hu.exists_fiberRep_equiv hG hH hV τ hτ⟩

/-- **The restriction to the fixed point set** (p. 70). Let `H` be a normal subgroup of `G`. Then
`B^H` is a `G`-subspace of `B`, and the restriction `ρ` of `γ` to `B^H` is universal for the
numerable `n`-dimensional complex `G`-vector bundles with trivial `H`-action on the base. -/
theorem restrictedUniversalBundle_I_9 {H : Subgroup G} [H.Normal] :
    letI ρ := h.unitaryBundle.restrict (normalFixedSubspace H B)
    ρ.IsNumerable ∧ ∀ {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
      (E : EquivariantVectorBundle.{u, t, 0, t} ℂ G X), (∀ a ∈ H, ∀ x : X, a • x = x) →
        E.IsNumerable → (∀ x, finrank ℂ (E.Fiber x) = n) →
          (∃ f : EquivariantMap G X (normalFixedSubspace H B), Nonempty (E ≅ ρ.induced f)) ∧
            ∀ f f' : EquivariantMap G X (normalFixedSubspace H B), Nonempty (E ≅ ρ.induced f) →
              Nonempty (E ≅ ρ.induced f') → EquivariantHomotopic f f' := by
  refine ⟨hu.isNumerable_normalFixedSubspace, fun E hX hn hE => ⟨?_, ?_⟩⟩
  · obtain ⟨f, T, hT⟩ := hu.exists_isBundleMap_normalFixedSubspace hG hX hn hE
    exact ⟨f, hT.nonempty_iso⟩
  · rintro f f' ⟨i⟩ ⟨i'⟩
    exact hu.homotopic_of_isBundleMap_normalFixedSubspace hG hX hn (isBundleMap_of_iso i)
      (isBundleMap_of_iso i')

omit [ContinuousSMul G B] in
/-- **The partition of the fixed point set** (p. 70). Let `H` be a closed normal subgroup of `G`.
For an `n`-dimensional complex `H`-module `τ` let `X_τ ⊆ B^H` be the set of the points whose fibre
is isomorphic to a conjugate `a ↦ τ(g a g⁻¹)` of `τ`. The sets `X_τ` are `G`-subspaces of `B`, open
and closed in `B^H`; they cover `B^H`, and two of them are equal or disjoint. -/
theorem fixedPointPartition_I_9 {H : Subgroup G} [H.Normal] (hH : IsClosed (H : Set G)) :
    letI X (τ : Representation ℂ H (Fin n → ℂ)) : SubMulAction G B :=
      classSubspace h.unitaryBundle (conjugateClass τ)
    (∀ τ, IsClopen {b : {b : B // ∀ a : H, a • b = b} | b.1 ∈ X τ}) ∧
      (∀ b : {b : B // ∀ a : H, a • b = b}, ∃ τ : Representation ℂ H (Fin n → ℂ),
        (Continuous fun q : H × (Fin n → ℂ) => τ q.1 q.2) ∧ b.1 ∈ X τ) ∧
      ∀ τ τ', X τ = X τ' ∨ Disjoint (X τ : Set B) (X τ') := by
  refine ⟨fun τ => hu.isClopen_classSubspace hG hH, fun b => ?_, fun τ τ' => ?_⟩
  · obtain ⟨Φ, hΦ⟩ := hu.exists_componentsEquiv_representations hG hH
    obtain ⟨τ, hτ⟩ := Quotient.exists_rep (Φ (Quotient.mk _ b))
    refine ⟨τ.1, τ.2, b.2, 1, ?_⟩
    rw [conjRep_one]
    exact (hΦ b τ).1 hτ.symm
  · by_cases hd : Disjoint (classSubspace h.unitaryBundle (conjugateClass τ) : Set B)
      (classSubspace h.unitaryBundle (conjugateClass τ'))
    · exact .inr hd
    · obtain ⟨b, ⟨_, h1⟩, ⟨_, h2⟩⟩ := Set.not_disjoint_iff.1 hd
      refine .inl (SetLike.ext fun c => ?_)
      rw [mem_classSubspace, mem_classSubspace]
      exact ⟨fun ⟨hc, h3⟩ => ⟨hc, mem_conjugateClass_of_mem h1 h2 h3⟩,
        fun ⟨hc, h3⟩ => ⟨hc, mem_conjugateClass_of_mem h2 h1 h3⟩⟩

/-- **The splitting of the fixed point set** (p. 70), with the action of `G` on the first factor.
Let `H` be a closed normal subgroup of `G`, `τ` an `n`-dimensional complex `H`-module, `j₀` the
dimension of its trivial summand and `j₀ + l = n`; let `B₁` and `B₂` be classifying spaces for
complex `G`-vector bundles of dimension `j₀` and `l`. The `G`-space `X_τ ⊆ B^H` has the `G`-homotopy
type of `Z × Y`. Here `Z ⊆ B₁^H` consists of the points over which `H` acts trivially on the fibres;
it classifies the `j₀`-dimensional numerable `G`-vector bundles with trivial `H`-action on the total
space. The space `Y ⊆ B₂^H` belongs to the complements of the trivial summand in the conjugates of
`τ`. In the book the first factor is written as `BU(j₀)` with trivial action; for `H = {e}` the
space `X_τ` is `B(G, U(n))`, and so the action of `G` on the first factor is retained here. -/
theorem fixedPointSplitting_I_9 {H : Subgroup G} [H.Normal] (hH : IsClosed (H : Set G)) {j₀ l : ℕ}
    {P₁ B₁ P₂ B₂ : Type t} [TopologicalSpace P₁] [MulAction (Matrix.unitaryGroup (Fin j₀) ℂ) P₁]
    [MulAction G P₁] [TopologicalSpace B₁] [MulAction G B₁] [ContinuousSMul G B₁] {p₁ : P₁ → B₁}
    {h₁ : IsTwistedBundle (1 : G →* MulAut (Matrix.unitaryGroup (Fin j₀) ℂ)) p₁}
    [TopologicalSpace P₂] [MulAction (Matrix.unitaryGroup (Fin l) ℂ) P₂] [MulAction G P₂]
    [TopologicalSpace B₂] [MulAction G B₂] [ContinuousSMul G B₂] {p₂ : P₂ → B₂}
    {h₂ : IsTwistedBundle (1 : G →* MulAut (Matrix.unitaryGroup (Fin l) ℂ)) p₂}
    (hu₁ : h₁.IsUniversal) (hu₂ : h₂.IsUniversal) (τ : Representation ℂ H (Fin n → ℂ))
    (hτ : finrank ℂ τ.invariants = j₀) (hl : j₀ + l = n) :
    letI Z := classSubspace h₁.unitaryBundle (trivialClass H)
    Nonempty (EquivariantHomotopyEquiv G (classSubspace h.unitaryBundle (conjugateClass τ))
      (Z × classSubspace h₂.unitaryBundle (complementClass j₀ τ))) ∧
      ∀ {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
        (E : EquivariantVectorBundle.{u, t, 0, t} ℂ G X), (∀ a ∈ H, ∀ e : E.Total, a • e = e) →
          E.IsNumerable → (∀ x, finrank ℂ (E.Fiber x) = j₀) →
            (∃ f : EquivariantMap G X Z,
              Nonempty (E ≅ (h₁.unitaryBundle.restrict Z).induced f)) ∧
              ∀ f f' : EquivariantMap G X Z,
                Nonempty (E ≅ (h₁.unitaryBundle.restrict Z).induced f) →
                  Nonempty (E ≅ (h₁.unitaryBundle.restrict Z).induced f') →
                    EquivariantHomotopic f f' := by
  refine ⟨hu.nonempty_classSubspace_equiv_prod hu₁ hu₂ hG hH τ hτ hl,
    fun {X} _ _ _ E hE hn hd => ?_⟩
  have hX (a : H) (x : X) : H.subtype a • x = x := by
    have h1 := congrArg TotalSpace.proj (hE a a.2 ⟨x, 0⟩)
    rwa [E.proj_smul] at h1
  constructor
  · obtain ⟨f, T, hT⟩ := hu₁.exists_isBundleMap_classSubspace (𝒞 := trivialClass H) hG hX hn hd
      fun x a => LinearMap.ext fun v => TotalSpace.mk_injective (F := Unit) x
        ((mk_fiberRep ..).trans (hE a a.2 _))
    obtain ⟨T', hT', -⟩ := hT.exists_factor
    exact ⟨f, hT'.nonempty_iso⟩
  · rintro f f' ⟨i⟩ ⟨i'⟩
    have hi := isBundleMap_inducedTo (E' := h₁.unitaryBundle)
      (subspaceInclusion (classSubspace h₁.unitaryBundle (trivialClass H)))
    exact hu₁.homotopic_classSubspace hG hH hX hn (hi.comp (isBundleMap_of_iso i))
      (hi.comp (isBundleMap_of_iso i'))

end ClassifyingSpaces

end TomDieck
