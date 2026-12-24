module

public import TomDieck.ChapterI.Section9Strata
public import TopComb.TransformationGroups.SmoothNormalBundles.NormalOrbitTypeOrder
public import TopComb.TransformationGroups.SmoothNormalBundles.OrbitNormalBundle
public import TopComb.TransformationGroups.SmoothNormalBundles.StratumNormalBundle
public import TopComb.TransformationGroups.SmoothNormalBundles.StratumStructureGroup

/-!
# Chapter I, Section 9: normal bundles of orbits and strata, and the order on `Norm(G)`

Statements without number of Section 9 of Chapter I of T. tom Dieck, *Transformation Groups*
(pp. 70–71). `G` is a compact Lie group and `M` is a differentiable `G`-manifold.

* `normalBundle_orbit_I_9` (p. 70): the normal bundle of the orbit of `x` is `G ×_{G_x} S_x`;
* `structureGroup_I_9`, `structureGroup_I_9_smooth` (p. 71, proof of (9.9)): `M_(H) → M_(H)/G` is a
  bundle with typical fibre `G/H` and structure group `NH/H`;
* `normalBundle_stratum_I_9_local`, `normalBundle_stratum_I_9_fibre`,
  `normalBundle_stratum_I_9_partition`, `normalBundle_stratum_I_9_types` (p. 71): the equivariant
  normal bundle `ν(M_(H), M)`, its local form, its fibres, and the strata `M_α`;
* `normalOrbitTypes_I_9_order` (p. 71): the partial ordering of `Norm(G)`.

A `G`-vector bundle over a `G`-space is a `TopComb.EquivariantVectorBundle`; `G ×_H V` as a
`G`-vector bundle over `G/H` is `TopComb.EquivariantVectorBundle.localObject`. The normal bundle of
a submanifold `A ⊆ M` has the fibres `T_x M / T_x A`, `TopComb.equivariantNormalBundle`.
-/

public section

noncomputable section

open Set Topology MulAction TopComb Manifold Module TauCeti

open TopComb.LinearBundle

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

/-! ### The normal bundle of an orbit -/

/-- **The normal bundle of an orbit** (p. 70). Let `x ∈ M` and let `S_x = T_x M / T_x(Gx)` be the
slice representation of `G_x`. The normal bundle of the orbit `Gx` in `M`, as a bundle over `G/G_x`
through the homeomorphism `G/G_x ≅ Gx`, is isomorphic as a `G`-vector bundle to `G ×_{G_x} S_x`.
On total spaces the isomorphism is the equivariant homeomorphism `[g, u] ↦ g u`. -/
theorem normalBundle_orbit_I_9 (x : M) :
    haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    haveI : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := IM) ∞
    Nonempty (EquivariantVectorBundle.localObject ℝ (OrbitNormalSpace I IM G x)
        (hasLocalSection_of_lieGroup I (isClosed_stabilizer_of_contMDiffSMul I IM x)) ≅
      (orbitNormalBundle I IM x).induced
        (EquivariantVectorBundle.cosetsToSpace (smul_orbitPoint (G := G) x))) ∧
    IsHomeomorph (EquivariantVectorBundle.cosetsToSpace (smul_orbitPoint (G := G) x)) ∧
    ∃ Φ : TwistedProduct (stabilizer G x) (OrbitNormalSpace I IM G x) ≃ₜ
        (orbitNormalBundle I IM (G := G) x).Total,
      (∀ (g : G) (z), Φ (g • z) = g • Φ z) ∧
      (∀ (g : G) (z), Φ (TwistedProduct.mk g z) =
        g • ⟨orbitPoint G x, orbitNormalFibreEquiv I IM x z⟩) ∧
      ∀ z, (Φ z).proj = EquivariantVectorBundle.cosetsToSpace (smul_orbitPoint (G := G) x)
        (TwistedProduct.twistedProj z) :=
  haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  haveI : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := IM) ∞
  ⟨⟨orbitNormalBundleIso I IM x⟩, isHomeomorph_cosetsToSpace_orbitPoint x,
    exists_homeomorph_orbitNormalBundle I IM x⟩

/-! ### The structure group of `M_(H) → M_(H)/G` -/

variable (M) in
include I IM in
omit [I.Boundaryless] [T2Space G] [IM.Boundaryless] [IsManifold IM ∞ M]
  [SecondCountableTopology M] in
/-- **The structure group of `M_(H) → M_(H)/G`** (p. 71, proof of (9.9)). The orbit map
`M_(H) → M_(H)/G` is a bundle with typical fibre `G/H` and structure group `NH/H`. Its principal
bundle is `M_H → M_(H)/G`, where `M_H` is the set of the points of `M_(H)` fixed by `H`, that is, of
the points with isotropy group `H`: this is a principal `NH/H`-bundle, and `[g H, x] ↦ g x` is a
homeomorphism `G/H ×_{NH/H} M_H ≅ M_(H)`. -/
theorem structureGroup_I_9 (H : Subgroup G) :
    letI MH : SubMulAction G M := pointsOfTypeSubMulAction G H
    IsStructureBundle (fun (q : G ⧸ H) (k : NormalizerQuotient H) ↦ rightTranslate k q)
        (Quotient.mk (orbitRel G MH)) (orbitCharts G MH H) ∧
      (∀ x : MH, x ∈ fixedSubMulAction H MH ↔ stabilizer G (x : M) = H) ∧
      HasEquivariantCharts (NormalizerQuotient H)
        (fun x : fixedSubMulAction H MH ↦ Quotient.mk (orbitRel G MH) x) ∧
      ∃ Φ : BalancedProduct (NormalizerQuotient H) (G ⧸ H) (fixedSubMulAction H MH) ≃ₜ MH,
        ∀ (g : G) (x), Φ (BalancedProduct.mk _ (g : G ⧸ H) x) = g • (x : _) :=
  ⟨isStructureBundle_pointsOfType M I IM H, mem_fixedSubMulAction_pointsOfType_iff I IM,
    hasEquivariantCharts_pointsOfType M I IM H, exists_homeomorph_pointsOfType M I IM H⟩

/-- **Smooth transition functions with values in `NH/H`** (p. 71, proof of (9.9)). Let
`α = [H, V]`. Any two of the equivariant smooth trivializations `π_α⁻¹(W) ≅ W × G/H` of
Proposition (9.9) differ by a map `θ : W₁ ∩ W₂ → NH/H`, which acts on `G/H` by right translation,
and `θ` is smooth as a map into `G/H`, which contains `NH/H` as the closed subset of the cosets
fixed by `H`. -/
theorem structureGroup_I_9_smooth {H : Subgroup G} (hH : IsClosed (H : Set G)) (V : Type*)
    [AddCommGroup V] [Module ℝ V] [DistribMulAction H V] :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
    letI := normalStratumChartedSpace I IM M hH V
    letI := normalStratumOrbitChartedSpace I IM M hH V
    letI J := 𝓘(ℝ, Subgroup.QuotientModelSpace I H).prod
      𝓘(ℝ, StratumModelSpace (EM := EM) I H V)
    letI Mα : SubMulAction G M := normalStratum I IM H V
    ∀ (hπ : Continuous (orbitProjection Mα)) (W₁ W₂ : TopologicalSpace.Opens (orbitImage Mα))
      (Φ₁ : W₁.comap ⟨orbitProjection Mα, hπ⟩ ≃ₘ^∞⟮J,
        𝓘(ℝ, StratumModelSpace (EM := EM) I H V).prod
          𝓘(ℝ, Subgroup.QuotientModelSpace I H)⟯ (W₁ × (G ⧸ H)))
      (Φ₂ : W₂.comap ⟨orbitProjection Mα, hπ⟩ ≃ₘ^∞⟮J,
        𝓘(ℝ, StratumModelSpace (EM := EM) I H V).prod
          𝓘(ℝ, Subgroup.QuotientModelSpace I H)⟯ (W₂ × (G ⧸ H))),
      (∀ y, ((Φ₁ y).1 : orbitImage Mα) = orbitProjection Mα y) →
      (∀ (g : G) (y y' : W₁.comap ⟨orbitProjection Mα, hπ⟩),
        (y' : Mα) = g • (y : Mα) → (Φ₁ y').2 = g • (Φ₁ y).2) →
      (∀ (g : G) (y y' : W₂.comap ⟨orbitProjection Mα, hπ⟩),
        (y' : Mα) = g • (y : Mα) → (Φ₂ y').2 = g • (Φ₂ y).2) →
      ∃ θ : C(↥(W₁ ⊓ W₂), NormalizerQuotient H),
        ContMDiff 𝓘(ℝ, StratumModelSpace (EM := EM) I H V) 𝓘(ℝ, Subgroup.QuotientModelSpace I H) ∞
          (fun b ↦ normalizerQuotientToCoset (θ b)) ∧
        ∀ (y : Mα) (hy₁ : orbitProjection Mα y ∈ W₁) (hy₂ : orbitProjection Mα y ∈ W₂),
          (Φ₂ ⟨y, hy₂⟩).2 =
            rightTranslate (θ ⟨orbitProjection Mα y, hy₁, hy₂⟩) (Φ₁ ⟨y, hy₁⟩).2 := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hH
  let _ := normalStratumChartedSpace I IM M hH V
  let _ := normalStratumOrbitChartedSpace I IM M hH V
  intro hπ W₁ W₂ Φ₁ Φ₂ h₁ hG₁ hG₂
  refine exists_smooth_transition I hH ⟨orbitProjection (normalStratum I IM H V), hπ⟩
    (fun g y ↦ ?_) Φ₁ Φ₂ h₁ hG₁ hG₂
  exact Subtype.ext (Quotient.sound ⟨g, rfl⟩)

/-! ### The normal bundle of `M_(H)` -/

variable {IM} in
/-- **The local form of `ν(M_(H), M)`** (p. 71). Let `φ : G ×_{G_x} S → M` be an equivariant
diffeomorphism onto an open subset, as in Theorem (5.6), and let `H = G_x`. The preimage of `M_(H)`
is the submanifold `A = G ×_H S^H`, and over the image of `φ` the normal bundle `ν(M_(H), M)` is
isomorphic to the normal bundle of `G ×_H S^H ⊆ G ×_H S`: the differential of `φ` defines an
equivariant open embedding of the total spaces over `φ`, linear and bijective on fibres. -/
theorem normalBundle_stratum_I_9_local {x : M} {hx : IsClosed (stabilizer G x : Set G)}
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [DistribMulAction (stabilizer G x) S] [SMulCommClass (stabilizer G x) ℝ S]
    [ContinuousSMul (stabilizer G x) S] {hS : IsSmoothSubgroupAction I 𝓘(ℝ, S) S hx}
    {φ : TwistedProduct (stabilizer G x) S → M} (hφ : IsSmoothTube I IM hS φ) :
    letI := TwistedProduct.smoothChartedSpace I hS
    haveI := TwistedProduct.isManifold_smooth I hS
    haveI := TwistedProduct.contMDiffSMul_smooth I hS
    ∃ A : SubMulAction G (TwistedProduct (stabilizer G x) S),
      (∀ g s, TwistedProduct.mk g s ∈ A ↔ s ∈ fixedVectorSubspace (stabilizer G x) S) ∧
      (∀ z, z ∈ A ↔ φ z ∈ pointsOfType G (stabilizer G x)) ∧
      ∃ (hA : IsSmoothSubmanifold 𝓘(ℝ, TwistedProduct.SmoothModelSpace I (stabilizer G x) S)
          (A : Set (TwistedProduct (stabilizer G x) S)))
        (Φ : (equivariantNormalBundle I hA).Total →
          (stratumNormalBundle I IM M (stabilizer G x)).Total),
        IsOpenEmbedding Φ ∧ (∀ (g : G) (e), Φ (g • e) = g • Φ e) ∧
          ∀ z : A, ∃ y : (pointsOfTypeSubMulAction G (stabilizer G x) : SubMulAction G M),
            (y : M) = φ z ∧ LinearEquivAt ℝ Φ z y :=
  hφ.exists_stratumNormalMap

/-- **The fibres of `ν(M_(H), M)`** (p. 71). The fibre of `ν(M_(H), M)` over `x ∈ M_(H)` is the
`G_x`-module `V_x`. -/
theorem normalBundle_stratum_I_9_fibre {H : Subgroup G}
    (x : (pointsOfTypeSubMulAction G H : SubMulAction G M)) :
    ∃ e : StratumNormalFibre I IM x ≃ₗ[ℝ] NormalRepresentation I IM G (x : M),
      ∀ (h : stabilizer G (x : M)) (u : StratumNormalFibre I IM x), e (h • u) = h • e u :=
  exists_equiv_stratumNormalFibre I IM x

/-- **The partition of `M_(H)`** (p. 71). A point `x ∈ M_(H)` belongs to `M_α`, for `α = [H, V]`,
exactly when the fibre of `ν(M_(H), M)` over `x`, a module over `G_x`, forms together with `G_x` a
pair equivalent to `(H, V)`. -/
theorem normalBundle_stratum_I_9_partition {H : Subgroup G} {V : Type*} [AddCommGroup V]
    [Module ℝ V] [DistribMulAction H V]
    (x : (pointsOfTypeSubMulAction G H : SubMulAction G M)) :
    IsConjugatePair H V (stabilizer G (x : M)) (StratumNormalFibre I IM x) ↔
      (x : M) ∈ (normalStratum I IM H V : SubMulAction G M) :=
  isConjugatePair_stratumNormalFibre_iff I IM x

/-- **Isomorphism types of `H`-modules and normal orbit types** (p. 71). For two `H`-modules `V` and
`W`, `[H, V] = [H, W]` holds exactly when `W` is isomorphic to `V` twisted by the conjugation with
an element `n` of the normalizer `NH`. So the partition of `M_(H)` into the `M_α` corresponds to the
isomorphism types of `H`-modules up to this twisting. -/
theorem normalBundle_stratum_I_9_types {G : Type*} [Group G] {H : Subgroup G} {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [DistribMulAction H V] [AddCommGroup W] [Module ℝ W]
    [DistribMulAction H W] :
    IsConjugatePair H V H W ↔ ∃ (n : Subgroup.normalizer (H : Set G)) (L : V ≃ₗ[ℝ] W),
      ∀ (h : H) (v : V), L (h • v) =
        (⟨(n : G)⁻¹ * h * n, (Subgroup.mem_normalizer_iff''.1 n.2 h).1 h.2⟩ : H) • L v :=
  isConjugatePair_same_group_iff

/-! ### The partial ordering of `Norm(G)` -/

variable (G) in
/-- **The partial ordering of `Norm(G)`** (p. 71). There is a partial order `≤` on the set
`Norm(G)` of the normal orbit types of `G` such that `[H, V] ≤ [K, W]` if and only if the
`G`-manifold `G ×_H V` contains an orbit of type `[K, W]`. Here `H` and `K` are closed subgroups of
`G` and `V` and `W` are representations with `V^H = {0}` and `W^K = {0}`; `[H, V] = [K, W]` if
and only if `(H, V)` and `(K, W)` are equivalent. The relation written `<` in the book contains the
case of equality, since `G ×_H V` contains the orbit `G ×_H {0}` of type `[H, V]`. -/
theorem normalOrbitTypes_I_9_order :
    haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    ∃ P : PartialOrder (NormalOrbitType G), ∀ {H K : Subgroup G} (hH : IsClosed (H : Set G))
      (hK : IsClosed (K : Set G)) {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
      [FiniteDimensional ℝ V] [DistribMulAction H V] [SMulCommClass H ℝ V] [ContinuousSMul H V]
      [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [DistribMulAction K W]
      [SMulCommClass K ℝ W] [ContinuousSMul K W] (hV : fixedVectorSubspace H V = ⊥)
      (hW : fixedVectorSubspace K W = ⊥),
      (P.le (NormalOrbitType.mk hH hV) (NormalOrbitType.mk hK hW) ↔
        letI := TwistedProduct.smoothChartedSpace I (isSmoothSubgroupAction_linear I hH V)
        haveI := TwistedProduct.isManifold_smooth I (isSmoothSubgroupAction_linear I hH V)
        haveI := TwistedProduct.contMDiffSMul_smooth I (isSmoothSubgroupAction_linear I hH V)
        ∃ z : TwistedProduct H V, IsConjugatePair K W (stabilizer G z)
          (NormalRepresentation I 𝓘(ℝ, TwistedProduct.SmoothModelSpace I H V) G z)) ∧
      (NormalOrbitType.mk hH hV = NormalOrbitType.mk hK hW ↔ IsConjugatePair H V K W) :=
  haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  ⟨normalOrbitTypePartialOrder I, fun hH hK _ _ _ _ _ _ _ _ _ _ _ _ _ _ hV hW ↦
    ⟨normalOrbitType_mk_le_mk_iff I hH hK hV hW, NormalOrbitType.mk_eq_mk_iff hH hV hK hW⟩⟩

end TomDieck
