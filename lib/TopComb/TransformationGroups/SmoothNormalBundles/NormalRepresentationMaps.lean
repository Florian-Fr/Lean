module

public import TopComb.TransformationGroups.SmoothNormalBundles.StratumNormalBundle

/-!
# Normal representations and equivariant submersions

Let the compact Lie group `G` act smoothly on `M` and `N`, and let `p : M → N` be a smooth
equivariant map. If `p` preserves the isotropy group of `x`, its differential at `x` is surjective,
and the vectors of its kernel are fixed by `G_x` modulo the tangent space of the orbit, then `p`
induces an isomorphism of the normal representations `V_x → V_{p(x)}`. This is used to compare the
normal orbit types (T. tom Dieck, *Transformation Groups*, p. 71) of `G ×_H S` and
`G ×_H (S / S^H)`.

* `isConjugatePair_normalRepresentation_of_map`: the comparison of normal representations;
* `TwistedProduct.pairMap`: the map `G ×_H S → G ×_K W`, `[g, s] ↦ [g a, l(s)]`, for `a ∈ G` with
  `a⁻¹ H a = K` and a linear map `l : S → W` with `l(h s) = (a⁻¹ h a) l(s)`;
* `eq_zero_of_mfderiv_mk'_eq_zero`: the maps `S → G ×_H S`, `s ↦ [g, s]`, are immersions;
* `mem_normalStratum_pairMap_iff`: if `l` is surjective with the kernel `S^H`, then this map
  preserves normal orbit types.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function Manifold Module Filter TauCeti

open scoped ContDiff Manifold

namespace TopComb

open TwistedProduct

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### Comparison of normal representations -/

section Comparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] {I : ModelWithCorners ℝ E HG} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  [SecondCountableTopology M] [MulAction G M] [ContMDiffSMul I IM ∞ G M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  [MulAction G N] [ContMDiffSMul I IN ∞ G N]

/-- **Normal representations and equivariant submersions.** Let `p : M → N` be a smooth equivariant
map and `x ∈ M`. Suppose that every element fixing `p(x)` fixes `x`, that the differential of `p` at
`x` is surjective, and that the classes in `T_x M / T_x(Gx)` of the vectors of its kernel are fixed
by `G_x`. Then the pairs `(G_x, V_x)` and `(G_{p(x)}, V_{p(x)})` are equivalent. -/
theorem isConjugatePair_normalRepresentation_of_map {p : M → N} (hp : ContMDiff IM IN ∞ p)
    (hG : ∀ (g : G) (y : M), p (g • y) = g • p y) (x : M)
    (hst : stabilizer G (p x) ≤ stabilizer G x) (hsurj : Surjective (mfderiv IM IN p x))
    (hker : ∀ v : TangentSpace IM x, (mfderiv IM IN p x v : EN) = 0 →
      mkOrbitNormal I IM G x v ∈
        fixedVectorSubspace (stabilizer G x) (OrbitNormalSpace I IM G x)) :
    IsConjugatePair (stabilizer G x) (NormalRepresentation I IM G x)
      (stabilizer G (p x)) (NormalRepresentation I IN G (p x)) := by
  have hle : stabilizer G x ≤ stabilizer G (p x) := fun g hg ↦ by
    rw [mem_stabilizer_iff, ← hG, mem_stabilizer_iff.1 hg]
  have hpd (y : M) : MDifferentiableAt IM IN p y := hp.mdifferentiable (by simp) y
  let D : EM →ₗ[ℝ] EN := (mfderiv IM IN p x).toLinearMap
  let QM : EM →ₗ[ℝ] NormalRepresentation I IM G x := mkNormalRepresentation I IM x
  let QN : EN →ₗ[ℝ] NormalRepresentation I IN G (p x) := mkNormalRepresentation I IN (p x)
  let dM (g : G) : EM →ₗ[ℝ] EM := (mfderiv IM IM (fun y : M ↦ g • y) x).toLinearMap
  let dN (g : G) : EN →ₗ[ℝ] EN := (mfderiv IN IN (fun y : N ↦ g • y) (p x)).toLinearMap
  have hsM (g : G) (y : M) : MDifferentiableAt IM IM (fun y : M ↦ g • y) y :=
    mdifferentiable_translation I g y
  have hsN (g : G) (y : N) : MDifferentiableAt IN IN (fun y : N ↦ g • y) y :=
    mdifferentiable_translation I g y
  -- The differential of `p` is equivariant for the isotropy group.
  have hDd (g : G) (hg : g • x = x) (v : EM) : D (dM g v) = dN g (D v) := by
    have h1 := mfderiv_comp_apply_of_eq (y := x) x (hpd x) (hsM g x) hg v
    have h2 := mfderiv_comp_apply x (hsN g (p x)) (hpd x) v
    refine h1.symm.trans (Eq.trans ?_ h2)
    exact congrArg (fun f : M → N ↦ (mfderiv IM IN f x v : EN)) (funext fun y ↦ hG g y)
  -- It maps the tangent space of the orbit onto the tangent space of the orbit.
  let TM : Submodule ℝ EM := orbitTangentSubspace I IM G x
  let TN : Submodule ℝ EN := orbitTangentSubspace I IN G (p x)
  have horb (ξ : GroupLieAlgebra I G) :
      D (fundamentalVectorField IM ξ x) = fundamentalVectorField IN ξ (p x) := by
    have h0 : ContMDiff I IM ∞ (fun g : G ↦ g • x) := ContMDiffSMul.contMDiff_smul_const x
    have h1 := mfderiv_comp_apply_of_eq (y := x) (1 : G) (hpd x)
      (h0.mdifferentiable (by simp) 1) (one_smul G x) ξ
    rw [fundamentalVectorField_apply, fundamentalVectorField_apply]
    refine h1.symm.trans ?_
    exact congrArg (fun f : G → N ↦ (mfderiv I IN f 1 ξ : EN)) (funext fun g ↦ hG g x)
  have hDT (v : EM) (hv : v ∈ TM) : D v ∈ TN := by
    obtain ⟨ξ, rfl⟩ := (mem_orbitTangentSubspace_iff I IM G).1 hv
    exact (mem_orbitTangentSubspace_iff I IN G).2 ⟨ξ, (horb ξ).symm⟩
  have hTD (w : EN) (hw : w ∈ TN) : ∃ v ∈ TM, D v = w := by
    obtain ⟨ξ, rfl⟩ := (mem_orbitTangentSubspace_iff I IN G).1 hw
    exact ⟨_, (mem_orbitTangentSubspace_iff I IM G).2 ⟨ξ, rfl⟩, horb ξ⟩
  -- The kernels of the projections to the normal representations.
  have hQM (v : EM) : QM v = 0 ↔ ∀ g ∈ stabilizer G x, dM g v - v ∈ TM := by
    refine mkNormalQuotient_eq_zero_iff.trans ⟨fun h g hg ↦ ?_, fun h g ↦ ?_⟩
    · have h1 := h ⟨g, hg⟩
      erw [smul_mkOrbitNormal, mkOrbitNormal_eq_iff,
        isotropyTangentRepresentation_apply_eq_mfderiv] at h1
      exact h1
    · erw [smul_mkOrbitNormal, mkOrbitNormal_eq_iff,
        isotropyTangentRepresentation_apply_eq_mfderiv]
      exact h g g.2
  have hQN (w : EN) : QN w = 0 ↔ ∀ g ∈ stabilizer G (p x), dN g w - w ∈ TN := by
    refine mkNormalQuotient_eq_zero_iff.trans ⟨fun h g hg ↦ ?_, fun h g ↦ ?_⟩
    · have h1 := h ⟨g, hg⟩
      erw [smul_mkOrbitNormal, mkOrbitNormal_eq_iff,
        isotropyTangentRepresentation_apply_eq_mfderiv] at h1
      exact h1
    · erw [smul_mkOrbitNormal, mkOrbitNormal_eq_iff,
        isotropyTangentRepresentation_apply_eq_mfderiv]
      exact h g g.2
  have hkerD (v : EM) (hv : D v = 0) : QM v = 0 := mkNormalQuotient_eq_zero_iff.2 (hker v hv)
  have hkerT (v : EM) (hv : v ∈ TM) : QM v = 0 := by
    have h1 : mkOrbitNormal I IM G x v = 0 := (mkOrbitNormal_eq_zero_iff I IM G).2 hv
    exact (congrArg (mkNormalQuotient _ _) h1).trans (map_zero _)
  have hsmulM (g : stabilizer G x) (v : EM) : g • QM v = QM (dM g v) := by
    refine (smul_mkNormalQuotient _ _ g _).trans (congrArg (mkNormalQuotient _ _) ?_)
    refine (smul_mkOrbitNormal I IM G x g v).trans (congrArg (mkOrbitNormal I IM G x) ?_)
    exact isotropyTangentRepresentation_apply_eq_mfderiv I IM G x g v
  have hsmulN (g : stabilizer G (p x)) (w : EN) : g • QN w = QN (dN g w) := by
    refine (smul_mkNormalQuotient _ _ g _).trans (congrArg (mkNormalQuotient _ _) ?_)
    refine (smul_mkOrbitNormal I IN G (p x) g w).trans (congrArg (mkOrbitNormal I IN G (p x)) ?_)
    exact isotropyTangentRepresentation_apply_eq_mfderiv I IN G (p x) g w
  have hkey (v : EM) : QM v = 0 ↔ QN (D v) = 0 := by
    constructor
    · intro h
      refine (hQN _).2 fun g hg ↦ ?_
      have h1 := hDT _ ((hQM v).1 h g (hst hg))
      rwa [map_sub, hDd g (hst hg)] at h1
    · intro h
      -- The class of `v` in `V_x` is fixed by `G_x`.
      have hfix : QM v ∈ fixedVectorSubspace (stabilizer G x) (NormalRepresentation I IM G x) := by
        intro g
        obtain ⟨t, ht, hDt⟩ := hTD _ ((hQN _).1 h g (hle g.2))
        have h2 : D (dM g v - v - t) = 0 := by
          rw [map_sub, map_sub, hDd g g.2, hDt, sub_self]
        have h3 := hkerD _ h2
        rw [map_sub, map_sub, hkerT t ht, sub_zero, sub_eq_zero] at h3
        rw [hsmulM, h3]
      rw [fixedVectorSubspace_normalRepresentation I IM x] at hfix
      exact (Submodule.mem_bot ℝ).1 hfix
  have hQMs : Surjective QM :=
    (mkNormalQuotient_surjective _ _).comp (mkOrbitNormal_surjective I IM G x)
  have hQNs : Surjective (QN ∘ₗ D) :=
    ((mkNormalQuotient_surjective _ _).comp (mkOrbitNormal_surjective I IN G (p x))).comp hsurj
  let L₁ := QM.quotKerEquivOfSurjective hQMs
  let L₂ := (QN ∘ₗ D).quotKerEquivOfSurjective hQNs
  have hkers : QM.ker = (QN ∘ₗ D).ker := by
    ext v
    exact hkey v
  let L := L₁.symm.trans ((Submodule.quotEquivOfEq _ _ hkers).trans L₂)
  have hL (v : EM) : L (QM v) = QN (D v) := by
    have h1 : L₁.symm (QM v) = Submodule.Quotient.mk v := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    change L₂ (Submodule.quotEquivOfEq _ _ hkers (L₁.symm (QM v))) = _
    rw [h1]
    rfl
  have hiff : ∀ g : G, g ∈ stabilizer G x ↔ (1 : G)⁻¹ * g * 1 ∈ stabilizer G (p x) := fun g ↦ by
    rw [inv_one, one_mul, mul_one]
    exact ⟨fun h ↦ hle h, fun h ↦ hst h⟩
  refine ⟨1, hiff, L, fun g u ↦ ?_⟩
  obtain ⟨v, rfl⟩ := hQMs u
  rw [hsmulM, hL, hL, hDd g g.2, ← hsmulN ⟨g, hle g.2⟩]
  exact congrArg (· • QN (D v)) (Subtype.ext (by simp))

/-- A smooth equivariant map `p : M → N` as in `isConjugatePair_normalRepresentation_of_map`
maps `x` to a point of the same normal orbit type. -/
theorem mem_normalStratum_iff_of_map {p : M → N} (hp : ContMDiff IM IN ∞ p)
    (hG : ∀ (g : G) (y : M), p (g • y) = g • p y) (x : M)
    (hst : stabilizer G (p x) ≤ stabilizer G x) (hsurj : Surjective (mfderiv IM IN p x))
    (hker : ∀ v : TangentSpace IM x, (mfderiv IM IN p x v : EN) = 0 →
      mkOrbitNormal I IM G x v ∈
        fixedVectorSubspace (stabilizer G x) (OrbitNormalSpace I IM G x))
    {K : Subgroup G} {W : Type*} [AddCommGroup W] [Module ℝ W] [DistribMulAction K W] :
    p x ∈ (normalStratum I IN K W : SubMulAction G N) ↔
      x ∈ (normalStratum I IM K W : SubMulAction G M) := by
  have h := isConjugatePair_normalRepresentation_of_map hp hG x hst hsurj hker
  exact ⟨fun h' ↦ IsConjugatePair.trans h' h.symm, fun h' ↦ IsConjugatePair.trans h' h⟩

/-- An injective equivariant local diffeomorphism preserves normal orbit types. -/
theorem mem_normalStratum_iff_of_isLocalDiffeomorph {p : M → N} (hp : IsLocalDiffeomorph IM IN ∞ p)
    (hinj : Injective p) (hG : ∀ (g : G) (y : M), p (g • y) = g • p y) (x : M)
    {K : Subgroup G} {W : Type*} [AddCommGroup W] [Module ℝ W] [DistribMulAction K W] :
    p x ∈ (normalStratum I IN K W : SubMulAction G N) ↔
      x ∈ (normalStratum I IM K W : SubMulAction G M) := by
  have hinv := (hp x).isInvertible_mfderiv (by simp)
  refine mem_normalStratum_iff_of_map hp.contMDiff hG x (fun g hg ↦ hinj ?_) hinv.surjective ?_
  · rw [hG]
    exact hg
  · intro v hv
    have h1 : v = 0 := hinv.injective (hv.trans (map_zero _).symm)
    rw [h1, map_zero]
    exact Submodule.zero_mem _

end Comparison

/-! ### Maps of twisted products induced by maps of pairs -/

section Pairs

variable {G : Type*} [Group G] {H K : Subgroup G} {S W : Type*} [AddCommGroup S] [Module ℝ S]
  [DistribMulAction H S] [AddCommGroup W] [Module ℝ W] [DistribMulAction K W]

/-- The map `G ×_H S → G ×_K W`, `[g, s] ↦ [g a, l(s)]`, for `a ∈ G` with `a⁻¹ H a = K` and a linear
map `l : S → W` with `l(h s) = (a⁻¹ h a) l(s)`. -/
def TwistedProduct.pairMap (a : G) (ha : ∀ g : G, g ∈ H ↔ a⁻¹ * g * a ∈ K) (l : S →ₗ[ℝ] W)
    (hl : ∀ (h : H) (s : S), l (h • s) = (⟨a⁻¹ * h * a, (ha h).1 h.2⟩ : K) • l s) :
    TwistedProduct H S → TwistedProduct K W :=
  lift (fun g s ↦ TwistedProduct.mk (g * a) (l s)) fun g h s ↦ by
    rw [hl, ← mk_mul_smul]
    congr 1
    simp [mul_assoc]

variable (a : G) (ha : ∀ g : G, g ∈ H ↔ a⁻¹ * g * a ∈ K) (l : S →ₗ[ℝ] W)
  (hl : ∀ (h : H) (s : S), l (h • s) = (⟨a⁻¹ * h * a, (ha h).1 h.2⟩ : K) • l s)

@[simp]
theorem TwistedProduct.pairMap_mk (g : G) (s : S) :
    pairMap a ha l hl (TwistedProduct.mk g s) = TwistedProduct.mk (g * a) (l s) :=
  lift_mk _ _ _ _

/-- The map `[g, s] ↦ [g a, l(s)]` is equivariant. -/
theorem TwistedProduct.pairMap_smul (g : G) (z : TwistedProduct H S) :
    pairMap a ha l hl (g • z) = g • pairMap a ha l hl z := by
  obtain ⟨g', s, rfl⟩ := mk_surjective z
  rw [smul_mk, pairMap_mk, pairMap_mk, smul_mk, mul_assoc]

/-- If `l` is surjective, then so is `[g, s] ↦ [g a, l(s)]`. -/
theorem TwistedProduct.pairMap_surjective (hls : Surjective l) :
    Surjective (pairMap a ha l hl) := by
  intro z
  obtain ⟨g, w, rfl⟩ := mk_surjective z
  obtain ⟨s, rfl⟩ := hls w
  exact ⟨TwistedProduct.mk (g * a⁻¹) s, by rw [pairMap_mk, inv_mul_cancel_right]⟩

end Pairs

section SmoothPairs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G]

include I in
omit [I.Boundaryless] [T2Space G] in
/-- For a compact Lie group `G` the space `G ×_H S` is second countable if `S` is. -/
theorem secondCountableTopology_twistedProduct (H : Subgroup G) (S : Type*) [TopologicalSpace S]
    [SecondCountableTopology S] [MulAction H S] [ContinuousSMul H S] :
    SecondCountableTopology (TwistedProduct H S) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have := I.secondCountableTopology
  have : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact HG G
  exact ContinuousConstSMul.secondCountableTopology (Γ := H) (T := G × S)

omit [I.Boundaryless] [CompactSpace G] in
/-- The isotropy groups of the points of an orbit have the same dimension. -/
theorem finrank_subgroupModelSpace_stabilizer_smul {EM : Type*} [NormedAddCommGroup EM]
    [NormedSpace ℝ EM] [FiniteDimensional ℝ EM] {HM : Type*} [TopologicalSpace HM]
    (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless] {M : Type*} [TopologicalSpace M]
    [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M] [MulAction G M] [ContMDiffSMul I IM ∞ G M]
    (g : G) (x : M) :
    finrank ℝ (SubgroupModelSpace I (stabilizer G (g • x))) =
      finrank ℝ (SubgroupModelSpace I (stabilizer G x)) := by
  have h1 := finrank_orbitTangent_add_finrank_stabilizer I IM (G := G) x
  have h2 := finrank_orbitTangent_add_finrank_stabilizer I IM (G := G) (g • x)
  have h3 := finrank_orbitTangent_fundamental_smul (I := I) (I' := IM) g x
  change _ + finrank ℝ (SubgroupModelSpace I (stabilizer G x)) = _ at h1
  change _ + finrank ℝ (SubgroupModelSpace I (stabilizer G (g • x))) = _ at h2
  omega

omit [CompactSpace G] in
/-- Conjugate closed subgroups of a compact Lie group have the same dimension. -/
theorem finrank_subgroupModelSpace_of_conj {H K : Subgroup G} (hK : IsClosed (K : Set G)) (a : G)
    (ha : ∀ g : G, g ∈ H ↔ a⁻¹ * g * a ∈ K) :
    finrank ℝ (SubgroupModelSpace I H) = finrank ℝ (SubgroupModelSpace I K) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hK
  have := Subgroup.isManifold_quotientOfIsClosed (I := I) hK
  have := Subgroup.contMDiffSMul_quotientOfIsClosed (I := I) hK
  have : IsClosed (K : Set G) := hK
  have h := finrank_subgroupModelSpace_stabilizer_smul I
    𝓘(ℝ, Subgroup.QuotientModelSpace I K) a ((1 : G) : G ⧸ K)
  have h1 : stabilizer G ((1 : G) : G ⧸ K) = K := stabilizer_quotient K
  have h2 : stabilizer G (a • ((1 : G) : G ⧸ K)) = H := by
    ext g
    rw [mem_stabilizer_iff, ha, MulAction.Quotient.smul_coe, MulAction.Quotient.smul_coe, eq_comm,
      QuotientGroup.eq, smul_eq_mul, smul_eq_mul, mul_one, mul_assoc]
  rwa [h1, h2] at h

variable {H K : Subgroup G} {hH : IsClosed (H : Set G)} {hK : IsClosed (K : Set G)}
  {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [DistribMulAction H S] [SMulCommClass H ℝ S] [ContinuousSMul H S]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [DistribMulAction K W] [SMulCommClass K ℝ W] [ContinuousSMul K W]
  (hS : IsSmoothSubgroupAction I 𝓘(ℝ, S) S hH) (hW : IsSmoothSubgroupAction I 𝓘(ℝ, W) W hK)
  (a : G) (ha : ∀ g : G, g ∈ H ↔ a⁻¹ * g * a ∈ K) (l : S →ₗ[ℝ] W)
  (hl : ∀ (h : H) (s : S), l (h • s) = (⟨a⁻¹ * h * a, (ha h).1 h.2⟩ : K) • l s)

omit [SMulCommClass H ℝ S] [ContinuousSMul H S] [SMulCommClass K ℝ W] [ContinuousSMul K W] in
/-- The map `G ×_H S → G ×_K W`, `[g, s] ↦ [g a, l(s)]`, is smooth. -/
theorem contMDiff_pairMap :
    letI := smoothChartedSpace I hS
    letI := smoothChartedSpace I hW
    ContMDiff 𝓘(ℝ, SmoothModelSpace I H S) 𝓘(ℝ, SmoothModelSpace I K W) ∞ (pairMap a ha l hl) := by
  let _ := smoothChartedSpace I hS
  let _ := smoothChartedSpace I hW
  refine (contMDiff_iff_comp_mk' I hS).2 ?_
  have h1 : ContMDiff (I.prod 𝓘(ℝ, S)) (I.prod 𝓘(ℝ, W)) ∞ (fun p : G × S ↦ (p.1 * a, l p.2)) :=
    (contMDiff_fst.mul contMDiff_const).prodMk
      (l.toContinuousLinearMap.contDiff.contMDiff.comp contMDiff_snd)
  exact ((contMDiff_mk' I hW).comp h1).congr fun p ↦ pairMap_mk a ha l hl p.1 p.2

omit [SMulCommClass H ℝ S] [ContinuousSMul H S] [SMulCommClass K ℝ W] [ContinuousSMul K W] in
/-- If `l` is surjective, then the differentials of `[g, s] ↦ [g a, l(s)]` are surjective. -/
theorem surjective_mfderiv_pairMap (hls : Surjective l) (z : TwistedProduct H S) :
    letI := smoothChartedSpace I hS
    letI := smoothChartedSpace I hW
    Surjective (mfderiv 𝓘(ℝ, SmoothModelSpace I H S) 𝓘(ℝ, SmoothModelSpace I K W)
      (pairMap a ha l hl) z) := by
  let _ := smoothChartedSpace I hS
  let _ := smoothChartedSpace I hW
  have hP := contMDiff_pairMap I hS hW a ha l hl
  obtain ⟨⟨g, s⟩, rfl⟩ := mk'_surjective z
  let F : G × S → G × W := fun p ↦ (p.1 * a, l p.2)
  let r : G → G := fun g ↦ g * a
  have hr : ContMDiff I I ∞ r := contMDiff_id.mul contMDiff_const
  have hlc : ContMDiff 𝓘(ℝ, S) 𝓘(ℝ, W) ∞ l := l.toContinuousLinearMap.contDiff.contMDiff
  have hF : ContMDiff (I.prod 𝓘(ℝ, S)) (I.prod 𝓘(ℝ, W)) ∞ F :=
    (hr.comp contMDiff_fst).prodMk (hlc.comp contMDiff_snd)
  have hcomp : pairMap a ha l hl ∘ (mk' : G × S → TwistedProduct H S) = mk' ∘ F :=
    funext fun p ↦ pairMap_mk a ha l hl p.1 p.2
  -- The differential of the right translation is surjective.
  have hrs (u : E) : ∃ v : E, (mfderiv I I r g v : E) = u := by
    have hr' : ContMDiff I I ∞ (fun g : G ↦ g * a⁻¹) := contMDiff_id.mul contMDiff_const
    refine ⟨(mfderiv I I (fun g : G ↦ g * a⁻¹) (r g) u : E), ?_⟩
    refine (mfderiv_comp_apply_of_eq (y := g) (r g) (hr.mdifferentiable (by simp) g)
      (hr'.mdifferentiable (by simp) (r g)) (mul_inv_cancel_right g a) u).symm.trans ?_
    have h2 : r ∘ (fun g : G ↦ g * a⁻¹) = id := funext fun g ↦ inv_mul_cancel_right g a
    exact (congrArg (fun f : G → G ↦ (mfderiv I I f (r g) u : E)) h2).trans
      (congrArg (fun T : E →L[ℝ] E ↦ T u) (mfderiv_id (I := I) (x := r g)))
  intro w
  obtain ⟨⟨u, u'⟩, hu⟩ := (isSubmersion_mk' I hW).surjective_mfderiv (by simp) (F (g, s)) w
  obtain ⟨v, hv⟩ := hrs u
  obtain ⟨v', hv'⟩ := hls u'
  have h1 : (mfderiv (I.prod 𝓘(ℝ, S)) (I.prod 𝓘(ℝ, W)) F (g, s) (v, v') : E × W) = (u, u') := by
    have h4 := (hr.mdifferentiable (by simp) g).hasMFDerivAt.prodMap (p := (g, s))
      (hlc.mdifferentiable (by simp) s).hasMFDerivAt
    have h5 : (mfderiv 𝓘(ℝ, S) 𝓘(ℝ, W) l s v' : W) = u' := by
      rw [mfderiv_eq_fderiv]
      exact (congrArg (fun T : S →L[ℝ] W ↦ T v')
        l.toContinuousLinearMap.hasFDerivAt.fderiv).trans hv'
    refine (congrArg (fun T : E × S →L[ℝ] E × W ↦ T (v, v')) h4.mfderiv).trans ?_
    exact Prod.ext hv h5
  refine ⟨mfderiv (I.prod 𝓘(ℝ, S)) 𝓘(ℝ, SmoothModelSpace I H S)
    (mk' : G × S → TwistedProduct H S) (g, s) (v, v'), ?_⟩
  have h2 := mfderiv_comp_apply (g, s) (hP.mdifferentiable (by simp) _)
    ((contMDiff_mk' I hS).mdifferentiable (by simp) (g, s)) (v, v')
  have h3 := mfderiv_comp_apply (g, s) ((contMDiff_mk' I hW).mdifferentiable (by simp) _)
    (hF.mdifferentiable (by simp) (g, s)) (v, v')
  rw [hcomp] at h2
  refine h2.symm.trans (h3.trans ?_)
  exact (congrArg (fun q : E × W ↦ (mfderiv (I.prod 𝓘(ℝ, W)) 𝓘(ℝ, SmoothModelSpace I K W)
    (mk' : G × W → TwistedProduct K W) (F (g, s)) q : SmoothModelSpace I K W)) h1).trans hu

omit [SMulCommClass H ℝ S] [ContinuousSMul H S] in
/-- The map `S → G ×_H S`, `s ↦ [g, s]`, has injective differentials: if the differential of
`(g, s) ↦ [g, s]` maps the vector `(0, v)` to `0`, then `v = 0`. -/
theorem eq_zero_of_mfderiv_mk'_eq_zero (g : G) (s v : S)
    (h : letI := smoothChartedSpace I hS
      (mfderiv (I.prod 𝓘(ℝ, S)) 𝓘(ℝ, SmoothModelSpace I H S)
        (mk' : G × S → TwistedProduct H S) (g, s) ((0 : E), v) : SmoothModelSpace I H S) = 0) :
    v = 0 := by
  let _ := smoothChartedSpace I hS
  let _ := subgroupChartedSpace I hH
  have := lieGroup_subgroupChartedSpace I hH
  have : ContMDiffSMul 𝓘(ℝ, SubgroupModelSpace I H) 𝓘(ℝ, S) ∞ H S := hS
  -- The orbit map of `(g, s)` for the action of `H`.
  let J := 𝓘(ℝ, SubgroupModelSpace I H)
  let o₁ : H → G := fun h ↦ g * h
  let o₂ : H → S := fun h ↦ h⁻¹ • s
  have h1 : ContMDiff J I ∞ o₁ := contMDiff_const.mul (contMDiff_subgroup_val I hH)
  have h2 : ContMDiff J 𝓘(ℝ, S) ∞ o₂ := (contMDiff_inv J ∞).smul contMDiff_const
  let D₁ : SubgroupModelSpace I H →ₗ[ℝ] E := (mfderiv J I o₁ 1).toLinearMap
  let D₂ : SubgroupModelSpace I H →ₗ[ℝ] S := (mfderiv J 𝓘(ℝ, S) o₂ 1).toLinearMap
  have hinj : Injective D₁ := by
    have h3 : ContMDiff I I ∞ (fun x : G ↦ g⁻¹ * x) := contMDiff_const.mul contMDiff_id
    have h4 := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hH).injective_mfderiv_subtypeVal 1
    intro u u' huu
    refine h4 ?_
    have h5 (w : SubgroupModelSpace I H) :=
      mfderiv_comp_apply (1 : H) (h3.mdifferentiable (by simp) (o₁ 1))
        (h1.mdifferentiable (by simp) 1) w
    have h6 : (fun x : G ↦ g⁻¹ * x) ∘ o₁ = (Subtype.val : H → G) :=
      funext fun x ↦ inv_mul_cancel_left g (x : G)
    rw [h6] at h5
    exact (h5 u).trans ((congrArg (fun w : E ↦ (mfderiv I I (fun x : G ↦ g⁻¹ * x) (o₁ 1) w : E))
      huu).trans (h5 u').symm)
  let P : E × S →ₗ[ℝ] SmoothModelSpace I H S :=
    (mfderiv (I.prod 𝓘(ℝ, S)) 𝓘(ℝ, SmoothModelSpace I H S)
      (mk' : G × S → TwistedProduct H S) (g, s)).toLinearMap
  have hPs : Surjective P := (isSubmersion_mk' I hS).surjective_mfderiv (by simp) (g, s)
  have hle : LinearMap.range (D₁.prod D₂) ≤ LinearMap.ker P := by
    rintro _ ⟨u, rfl⟩
    have h7 := mfderiv_comp_apply_of_eq (y := (g, s)) (1 : H)
      ((contMDiff_mk' I hS).mdifferentiable (by simp) (g, s))
      ((h1.prodMk h2).mdifferentiable (by simp) 1)
      (Prod.ext (mul_one g) (by simp [o₂])) u
    have h8 : (mk' : G × S → TwistedProduct H S) ∘ (fun x : H ↦ (o₁ x, o₂ x)) =
        fun _ ↦ mk' (g, s) := funext fun x ↦ by
      change TwistedProduct.mk (g * x) (x⁻¹ • s) = TwistedProduct.mk g s
      rw [mk_mul_smul, smul_inv_smul]
    rw [h8, mfderiv_const] at h7
    have h9 : (mfderiv J (I.prod 𝓘(ℝ, S)) (fun x : H ↦ (o₁ x, o₂ x)) 1 u : E × S) =
        (D₁ u, D₂ u) :=
      congrArg (fun T : SubgroupModelSpace I H →L[ℝ] E × S ↦ T u)
        (mfderiv_prodMk (h1.mdifferentiable (by simp) 1) (h2.mdifferentiable (by simp) 1))
    exact (congrArg P h9).symm.trans h7.symm
  have hdim : finrank ℝ (LinearMap.ker P) = finrank ℝ (LinearMap.range (D₁.prod D₂)) := by
    have h10 := P.finrank_range_add_finrank_ker
    have h12 : finrank ℝ (E × S) = finrank ℝ E + finrank ℝ S := finrank_prod
    rw [LinearMap.range_eq_top.2 hPs, finrank_top] at h10
    have h11 := finrank_smoothModelSpace_add I (ES := S) hH
    rw [LinearMap.finrank_range_of_inj fun u u' hu ↦ hinj (congrArg Prod.fst hu)]
    omega
  have hker := Submodule.eq_of_le_of_finrank_eq hle hdim.symm
  obtain ⟨u, hu⟩ : ((0 : E), v) ∈ LinearMap.range (D₁.prod D₂) := hker ▸ h
  have hu0 : u = 0 := hinj ((congrArg Prod.fst hu).trans (map_zero D₁).symm)
  rw [hu0, map_zero] at hu
  exact (congrArg Prod.snd hu).symm

/-- Let the compact group `L` act continuously and linearly on `S`. If the difference `k s - s` is
fixed by `k ∈ L`, then `s` is fixed by `k`: the points `k^n s = s + n (k s - s)` are bounded. -/
theorem smul_eq_self_of_smul_sub_eq {L : Type*} [Group L] [TopologicalSpace L]
    [CompactSpace L] {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [DistribMulAction L S]
    [ContinuousSMul L S] {k : L} {s : S} (h : k • (k • s - s) = k • s - s) : k • s = s := by
  have hpow (n : ℕ) : k ^ n • s = s + n • (k • s - s) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_smul, ih, smul_add, smul_comm k n, h, succ_nsmul]
      abel
  obtain ⟨C, hC⟩ := (isCompact_range
    (continuous_id.smul continuous_const : Continuous fun x : L ↦ x • s)).isBounded.exists_norm_le
  by_contra hne
  have hpos : 0 < ‖k • s - s‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨n, hn⟩ := exists_nat_gt ((C + ‖s‖) / ‖k • s - s‖)
  rw [div_lt_iff₀ hpos] at hn
  have h1 : ‖(n : ℕ) • (k • s - s)‖ ≤ C + ‖s‖ := by
    have h2 : (n : ℕ) • (k • s - s) = k ^ n • s - s := by rw [hpow]; abel
    rw [h2]
    exact (norm_sub_le _ _).trans (by gcongr; exact hC _ ⟨k ^ n, rfl⟩)
  rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast] at h1
  linarith

omit [SMulCommClass K ℝ W] [ContinuousSMul K W] in
/-- **Normal orbit types of `G ×_H S` and `G ×_K W`.** Let `l : S → W` be a surjective linear map
with `l(h s) = (a⁻¹ h a) l(s)`, where `a⁻¹ H a = K`, whose kernel consists of vectors fixed by `H`.
Then the point `[g, s]` of `G ×_H S` and the point `[g a, l(s)]` of `G ×_K W` have the same normal
orbit type. -/
theorem mem_normalStratum_pairMap_iff (hls : Surjective l)
    (hlk : ∀ s, l s = 0 → s ∈ fixedVectorSubspace H S)
    {P : Subgroup G} {U : Type*} [AddCommGroup U] [Module ℝ U] [DistribMulAction P U]
    (z : TwistedProduct H S) :
    letI := smoothChartedSpace I hS
    letI := smoothChartedSpace I hW
    haveI := isManifold_smooth I hS
    haveI := isManifold_smooth I hW
    haveI := contMDiffSMul_smooth I hS
    haveI := contMDiffSMul_smooth I hW
    pairMap a ha l hl z ∈ (normalStratum I 𝓘(ℝ, SmoothModelSpace I K W) P U :
        SubMulAction G (TwistedProduct K W)) ↔
      z ∈ (normalStratum I 𝓘(ℝ, SmoothModelSpace I H S) P U :
        SubMulAction G (TwistedProduct H S)) := by
  let _ := smoothChartedSpace I hS
  let _ := smoothChartedSpace I hW
  have := isManifold_smooth I hS
  have := isManifold_smooth I hW
  have := contMDiffSMul_smooth I hS
  have := contMDiffSMul_smooth I hW
  have := t2Space_smooth I hS
  have := I.secondCountableTopology
  have := secondCountableTopology_twistedProduct I H S
  have : CompactSpace H := isCompact_iff_compactSpace.1 hH.isCompact
  have hP := contMDiff_pairMap I hS hW a ha l hl
  have hsurj := surjective_mfderiv_pairMap I hS hW a ha l hl hls z
  have hdimHK := finrank_subgroupModelSpace_of_conj I hK a ha
  obtain ⟨⟨g, s⟩, rfl⟩ := mk'_surjective z
  -- An element `g'` fixing `[g a, l(s)]` satisfies `g' g h = g` with an `h ∈ H` fixing `s`.
  have key (g' : G) (hg' : g' ∈ stabilizer G (pairMap a ha l hl (mk' (g, s)))) :
      ∃ h : H, g = g' * g * h ∧ h • s = s := by
    have h1 : TwistedProduct.mk (g' * (g * a)) (l s) =
        (TwistedProduct.mk (g * a) (l s) : TwistedProduct K W) := by
      have h2 := mem_stabilizer_iff.1 hg'
      change g' • pairMap a ha l hl (TwistedProduct.mk g s) =
        pairMap a ha l hl (TwistedProduct.mk g s) at h2
      rwa [pairMap_mk, smul_mk] at h2
    obtain ⟨k, hk, hks⟩ := mk_eq_mk_iff.1 h1
    have hkH : a * k * a⁻¹ ∈ H := (ha _).2 (by simp [mul_assoc])
    have hhs : l ((⟨a * k * a⁻¹, hkH⟩ : H) • s) = l s := by
      rw [hl]
      refine Eq.trans ?_ hks.symm
      exact congrArg (· • l s) (Subtype.ext (by simp [mul_assoc]))
    refine ⟨⟨a * k * a⁻¹, hkH⟩, ?_, smul_eq_self_of_smul_sub_eq (hlk _ ?_ _)⟩
    · have h3 := congrArg (· * a⁻¹) hk
      simpa [mul_assoc] using h3
    · rw [map_sub, hhs, sub_self]
  refine mem_normalStratum_iff_of_map hP (pairMap_smul a ha l hl) _ ?_ hsurj ?_
  · intro g' hg'
    obtain ⟨h, hgh, hhs⟩ := key g' hg'
    rw [mem_stabilizer_iff]
    change g' • TwistedProduct.mk g s = (TwistedProduct.mk g s : TwistedProduct H S)
    rw [smul_mk]
    refine mk_eq_mk_iff.2 ⟨h, hgh, hhs.symm⟩
  · -- The kernel of the differential consists of the images of the vectors `(0, f)`, `l(f) = 0`.
    let Q : E × S →ₗ[ℝ] SmoothModelSpace I H S :=
      (mfderiv (I.prod 𝓘(ℝ, S)) 𝓘(ℝ, SmoothModelSpace I H S)
        (mk' : G × S → TwistedProduct H S) (g, s)).toLinearMap
    let R : SmoothModelSpace I H S →ₗ[ℝ] SmoothModelSpace I K W :=
      (mfderiv 𝓘(ℝ, SmoothModelSpace I H S) 𝓘(ℝ, SmoothModelSpace I K W)
        (pairMap a ha l hl) (mk' (g, s))).toLinearMap
    let A : LinearMap.ker l →ₗ[ℝ] SmoothModelSpace I H S :=
      Q ∘ₗ LinearMap.inr ℝ E S ∘ₗ (LinearMap.ker l).subtype
    have hAinj : Injective A := by
      refine (injective_iff_map_eq_zero A).2 fun f hf ↦ Subtype.ext ?_
      exact eq_zero_of_mfderiv_mk'_eq_zero I hS g s f hf
    let c : LinearMap.ker l → G × S := fun f ↦ (g, s + f)
    have hc : ContMDiff 𝓘(ℝ, LinearMap.ker l) (I.prod 𝓘(ℝ, S)) ∞ c :=
      contMDiff_const.prodMk (contDiff_const.add
        (LinearMap.ker l).subtypeL.contDiff).contMDiff
    have hc0 : c 0 = (g, s) := Prod.ext rfl (add_zero s)
    have hcd (f : LinearMap.ker l) :
        (mfderiv 𝓘(ℝ, LinearMap.ker l) (I.prod 𝓘(ℝ, S)) c 0 f : E × S) = (0, (f : S)) := by
      have h1 : HasFDerivAt (fun f : LinearMap.ker l ↦ s + (f : S))
          (LinearMap.ker l).subtypeL 0 :=
        (LinearMap.ker l).subtypeL.hasFDerivAt.const_add s
      have h2 := (hasMFDerivAt_const (I := 𝓘(ℝ, LinearMap.ker l)) (I' := I) g
        (0 : LinearMap.ker l)).prodMk h1.hasMFDerivAt
      exact congrArg (fun T : LinearMap.ker l →L[ℝ] E × S ↦ T f) h2.mfderiv
    have hAd (f : LinearMap.ker l) : (mfderiv 𝓘(ℝ, LinearMap.ker l)
        𝓘(ℝ, SmoothModelSpace I H S) (mk' ∘ c : LinearMap.ker l → TwistedProduct H S) 0 f :
          SmoothModelSpace I H S) = A f := by
      refine (mfderiv_comp_apply_of_eq (y := (g, s)) (0 : LinearMap.ker l)
        ((contMDiff_mk' I hS).mdifferentiable (by simp) (g, s))
        (hc.mdifferentiable (by simp) 0) hc0 f).trans ?_
      exact congrArg Q (hcd f)
    have hcM : ContMDiff 𝓘(ℝ, LinearMap.ker l) 𝓘(ℝ, SmoothModelSpace I H S) ∞
        (mk' ∘ c : LinearMap.ker l → TwistedProduct H S) := (contMDiff_mk' I hS).comp hc
    have hle : LinearMap.range A ≤ LinearMap.ker R := by
      rintro _ ⟨f, rfl⟩
      have h1 := mfderiv_comp_apply_of_eq (y := mk' (g, s)) (0 : LinearMap.ker l)
        (hP.mdifferentiable (by simp) _) (hcM.mdifferentiable (by simp) 0)
        (congrArg mk' hc0) f
      have h2 : pairMap a ha l hl ∘ (mk' ∘ c : LinearMap.ker l → TwistedProduct H S) =
          fun _ ↦ TwistedProduct.mk (g * a) (l s) := funext fun f ↦ by
        change pairMap a ha l hl (TwistedProduct.mk g (s + f)) = _
        rw [pairMap_mk, map_add, LinearMap.mem_ker.1 f.2, add_zero]
      rw [h2, mfderiv_const] at h1
      exact (congrArg R (hAd f)).symm.trans h1.symm
    have hdim : finrank ℝ (LinearMap.range A) = finrank ℝ (LinearMap.ker R) := by
      have h1 := R.finrank_range_add_finrank_ker
      have h2 := l.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.2 hls, finrank_top] at h2
      have hRs : LinearMap.range R = ⊤ := LinearMap.range_eq_top.2 hsurj
      rw [hRs, finrank_top] at h1
      have h3 := finrank_smoothModelSpace_add I (ES := S) hH
      have h4 := finrank_smoothModelSpace_add I (ES := W) hK
      rw [LinearMap.finrank_range_of_inj hAinj]
      omega
    have hker := Submodule.eq_of_le_of_finrank_eq hle hdim
    intro v hv g'
    obtain ⟨f, hf⟩ : (v : SmoothModelSpace I H S) ∈ LinearMap.range A := hker ▸ hv
    have hg0 : (g' : G) • (mk' (g, s) : TwistedProduct H S) = mk' (g, s) := g'.2
    obtain ⟨h, hgh, hhs⟩ := key g' (by
      rw [mem_stabilizer_iff, ← pairMap_smul, hg0])
    have h1 : (fun z : TwistedProduct H S ↦ (g' : G) • z) ∘ (mk' ∘ c) = mk' ∘ c :=
      funext fun x ↦ by
        change (g' : G) • TwistedProduct.mk g (s + x) =
          (TwistedProduct.mk g (s + x) : TwistedProduct H S)
        rw [smul_mk]
        refine mk_eq_mk_iff.2 ⟨h, hgh, ?_⟩
        rw [smul_add, hhs, hlk x x.2 h]
    have h2 := mfderiv_comp_apply_of_eq (y := mk' (g, s)) (0 : LinearMap.ker l)
      (mdifferentiable_translation (IM := 𝓘(ℝ, SmoothModelSpace I H S)) I (g' : G) (mk' (g, s)))
      (hcM.mdifferentiable (by simp) 0) (congrArg mk' hc0) f
    rw [h1] at h2
    have h3 : (mfderiv 𝓘(ℝ, LinearMap.ker l) 𝓘(ℝ, SmoothModelSpace I H S)
        (mk' ∘ c : LinearMap.ker l → TwistedProduct H S) 0 f : SmoothModelSpace I H S) = v :=
      (hAd f).trans hf
    let T : SmoothModelSpace I H S →L[ℝ] SmoothModelSpace I H S :=
      mfderiv 𝓘(ℝ, SmoothModelSpace I H S) 𝓘(ℝ, SmoothModelSpace I H S)
        (fun z : TwistedProduct H S ↦ (g' : G) • z) (mk' (g, s))
    have h4 : T v = v := (congrArg T h3).symm.trans (h2.symm.trans h3)
    refine (smul_mkOrbitNormal I 𝓘(ℝ, SmoothModelSpace I H S) G (mk' (g, s)) g' v).trans
      (congrArg (mkOrbitNormal I 𝓘(ℝ, SmoothModelSpace I H S) G (mk' (g, s))) ?_)
    exact (isotropyTangentRepresentation_apply_eq_mfderiv I 𝓘(ℝ, SmoothModelSpace I H S) G
      (mk' (g, s)) g' v).trans h4

end SmoothPairs

end TopComb
