module

public import TauCeti.Topology.Algebra.ProperAction.Basic
public import TopComb.TransformationGroups.SmoothActions.NormalStrata
public import TopComb.TransformationGroups.VectorBundle.LocalObject

/-!
# Chapter I, Section 9: normal orbit types and strata

Statements of Section 9 of Chapter I of T. tom Dieck, *Transformation Groups* (pp. 70–71), about the
slice and normal representations of a differentiable `G`-manifold `M`, `G` a compact Lie group, and
the strata `M_α` of the normal orbit types `α`, with Proposition (9.9).

* The slice representation at `x` is `S_x = T_x M / T_x(G x)`, `Manifold.OrbitNormalSpace I IM G x`,
  with the action of `G_x` by differentials; the normal representation is `V_x = S_x / F_x`,
  `TopComb.NormalRepresentation I IM G x`, where `F_x` is the subspace of the fixed vectors.
* Two pairs `(H, V)` and `(K, W)` of a closed subgroup and a representation of it are equivalent,
  `TopComb.IsConjugatePair H V K W`, if there are `a` and `L` as in (9.8); `normalOrbitType_I_9`
  says that this holds exactly when `G ×_H V` and `G ×_K W` are isomorphic as `G`-bundles, which is
  the definition of the book.
* The stratum `M_α` of the normal orbit type `α = [H, V]` is the invariant subset
  `TopComb.normalStratum I IM H V`, and `B_α ⊆ M/G` is `TopComb.orbitImage`, with the map
  `π_α : M_α → B_α`, `TopComb.orbitProjection`.

The model with corners `I` of `G`, and `IM` of `M`, have no boundary, and `M` is Hausdorff and
second countable.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TopComb Manifold Module

open scoped ContDiff Manifold

namespace TomDieck

section Pairs

open TopComb.EquivariantVectorBundle

universe v

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {H K : Subgroup G}
  {V W : Type v} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] [DistribMulAction H V]
  [SMulCommClass H ℝ V] [ContinuousSMul H V] [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
  [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [T2Space W] [FiniteDimensional ℝ W]
  [DistribMulAction K W] [SMulCommClass K ℝ W] [ContinuousSMul K W]
  (hH : TwistedProduct.HasLocalSection H) (hK : TwistedProduct.HasLocalSection K)

/-- **Normal orbit types** (pp. 70–71). The pairs `(H, V)` and `(K, W)` are equivalent, that is,
there are `a ∈ G` and a linear isomorphism `L : V → W` with `a⁻¹ H a = K` and
`L(h v) = (a⁻¹ h a) L(v)`, exactly when `G ×_H V` and `G ×_K W` are isomorphic as `G`-bundles. -/
theorem normalOrbitType_I_9 :
    IsConjugatePair H V K W ↔
      ∃ φ : TwistedProduct H V ≃ₜ TwistedProduct K W, IsLocalObjectIso ℝ hH hK φ := by
  constructor
  · rintro ⟨a, h, L, hL⟩
    obtain ⟨φ, hφ, -⟩ := exists_isLocalObjectIso hH hK a L h hL
    exact ⟨φ, hφ⟩
  · rintro ⟨φ, hφ⟩
    obtain ⟨-, a, L, hL⟩ := (isLocalObjectIso_iff_exists hH hK φ).1 hφ
    obtain ⟨-, -, h, hc⟩ := hφ.conj hH hK hL
    exact ⟨a, h, L, hc⟩

end Pairs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]
  [T2Space G] [CompactSpace G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [T2Space M] [SecondCountableTopology M] [MulAction G M] [ContMDiffSMul I IM ∞ G M]

/-- **The normal representation** (p. 70). The representation `V_x = S_x / F_x` of `G_x` satisfies
`V_x^{G_x} = {0}`, so `(G_x, V_x)` is one of the pairs considered on p. 71. -/
theorem normalRepresentation_I_9 (x : M) (v : NormalRepresentation I IM G x)
    (hv : ∀ h : stabilizer G x, h • v = v) : v = 0 :=
  (Submodule.eq_bot_iff _).1 (fixedVectorSubspace_normalRepresentation I IM x) v hv

omit [I.Boundaryless] [T2Space G] [CompactSpace G] [IM.Boundaryless] [T2Space M]
  [SecondCountableTopology M] in
/-- **Normal orbit types of a `G`-manifold** (p. 71). The pairs `(G_x, V_x)` and
`(G_{g x}, V_{g x})` define the same normal orbit type. -/
theorem normalOrbitType_I_9_smul (g : G) (x : M) :
    IsConjugatePair (stabilizer G x) (NormalRepresentation I IM G x)
      (stabilizer G (g • x)) (NormalRepresentation I IM G (g • x)) :=
  isConjugatePair_normalRepresentation_smul I IM g x

variable {H : Subgroup G} (hH : IsClosed (H : Set G)) (V : Type*) [AddCommGroup V] [Module ℝ V]
  [DistribMulAction H V]

/-- **Proposition I.(9.9)** (p. 71). Let `α = [H, V]` be a normal orbit type. The stratum `M_α` and
its image `B_α` in `M/G` are smooth manifolds and `π_α : M_α → B_α` is a smooth fibre bundle.

In detail: `M_α` has a smooth structure for which the inclusion `M_α → M` is a smooth embedding and
`G` acts smoothly; `B_α ⊆ M/G` has a smooth structure for which `π_α` is smooth; both spaces are
Hausdorff and second countable; and every point of `B_α` has an open neighbourhood `W` with a
diffeomorphism `Φ : π_α⁻¹(W) → W × G/H` over `W`, which is moreover equivariant. -/
theorem proposition_I_9_9 :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
    letI := normalStratumChartedSpace I IM M hH V
    letI := normalStratumOrbitChartedSpace I IM M hH V
    letI J := 𝓘(ℝ, Subgroup.QuotientModelSpace I H).prod
      𝓘(ℝ, StratumModelSpace (EM := EM) I H V)
    letI Mα : SubMulAction G M := normalStratum I IM H V
    IsManifold J ∞ Mα ∧ IsSmoothEmbedding J IM ∞ (Subtype.val : Mα → M) ∧
      ContMDiffSMul I J ∞ G Mα ∧ T2Space Mα ∧ SecondCountableTopology Mα ∧
      IsManifold 𝓘(ℝ, StratumModelSpace (EM := EM) I H V) ∞ (orbitImage Mα) ∧
      T2Space (orbitImage Mα) ∧ SecondCountableTopology (orbitImage Mα) ∧
      ∃ hπ : ContMDiff J 𝓘(ℝ, StratumModelSpace (EM := EM) I H V) ∞ (orbitProjection Mα),
        ∀ b : orbitImage Mα, ∃ (W : TopologicalSpace.Opens (orbitImage Mα)) (_ : b ∈ W)
          (Φ : W.comap ⟨orbitProjection Mα, hπ.continuous⟩ ≃ₘ^∞⟮J,
            𝓘(ℝ, StratumModelSpace (EM := EM) I H V).prod
              𝓘(ℝ, Subgroup.QuotientModelSpace I H)⟯ (W × (G ⧸ H))),
          (∀ y, ((Φ y).1 : orbitImage Mα) = orbitProjection Mα y) ∧
            ∀ (g : G) (y y' : W.comap ⟨orbitProjection Mα, hπ.continuous⟩),
              (y' : Mα) = g • (y : Mα) → (Φ y').2 = g • (Φ y).2 := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hH
  have := Subgroup.isManifold_quotientOfIsClosed (I := I) hH
  have := Subgroup.contMDiffSMul_quotientOfIsClosed (I := I) hH
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := IM) ∞
  have : ProperSMul G M := TauCeti.properSMul_of_compactSpace G M
  have : T2Space (orbitRel.Quotient G M) := t2Space_quotient_mulAction_of_properSMul
  have : SecondCountableTopology (orbitRel.Quotient G M) :=
    ContinuousConstSMul.secondCountableTopology (Γ := G) (T := M)
  have h := isOrbitAtlas_normalStratum I IM M hH V
  have hq := isOrbitProjection_normalStratum I IM M (G := G) (H := H) V
  exact ⟨h.isManifold_total, isSmoothEmbedding_subtype_val_of_orbitCharts I hH IM _
      (exists_isOrbitChart_normalStratum hH finrank_euclideanSpace_fin),
    h.contMDiffSMul_total, IsEmbedding.subtypeVal.t2Space,
    IsEmbedding.subtypeVal.secondCountableTopology, h.isManifold_base hq _,
    IsEmbedding.subtypeVal.t2Space, IsEmbedding.subtypeVal.secondCountableTopology,
    h.contMDiff_proj hq _, h.exists_trivialization hq _⟩

omit hH in
/-- **Proposition I.(9.9)** (p. 71), the dimensions. If the stratum `M_α` of `α = [H, V]` is not
empty, then `dim M_α = dim M - dim V` and `dim B_α = dim M - dim V - dim G/H`. -/
theorem proposition_I_9_9_finrank
    (h : ((normalStratum I IM H V : SubMulAction G M) : Set M).Nonempty) :
    finrank ℝ (Subgroup.QuotientModelSpace I H × StratumModelSpace (EM := EM) I H V) +
        finrank ℝ V = finrank ℝ EM ∧
      finrank ℝ (StratumModelSpace (EM := EM) I H V) + finrank ℝ V +
        finrank ℝ (Subgroup.QuotientModelSpace I H) = finrank ℝ EM := by
  obtain ⟨x, hx⟩ := h
  have h1 := finrank_add_le_of_mem_normalStratum hx
  have h2 : finrank ℝ (StratumModelSpace (EM := EM) I H V) = _ := finrank_euclideanSpace_fin
  have h3 : finrank ℝ (Subgroup.QuotientModelSpace I H × StratumModelSpace (EM := EM) I H V) = _ :=
    finrank_prod
  omega

/-- **Proof of Proposition I.(9.9)** (p. 71). `M_(H)` is the disjoint union of the open and closed
subsets `M_α`, where `α` runs through the normal orbit types `[H, V]`: each `M_α` is contained in
`M_(H)`, and is open and closed in it; and every `x ∈ M_(H)` belongs to the stratum of
`[G_x, V_x]`. -/
theorem proposition_I_9_9_isClopen :
    ((normalStratum I IM H V : SubMulAction G M) : Set M) ⊆ pointsOfType G H ∧
      IsClopen {y : (pointsOfType G H : Set M) |
        (y : M) ∈ (normalStratum I IM H V : SubMulAction G M)} ∧
      ∀ x : M, x ∈ (normalStratum I IM (stabilizer G x) (NormalRepresentation I IM G x) :
        SubMulAction G M) :=
  ⟨fun _ ↦ mem_pointsOfType_of_mem_normalStratum, isClopen_normalStratum H V,
    fun _ ↦ isConjugatePair_of_equiv (LinearEquiv.refl ℝ _) fun _ _ ↦ rfl⟩

end TomDieck
