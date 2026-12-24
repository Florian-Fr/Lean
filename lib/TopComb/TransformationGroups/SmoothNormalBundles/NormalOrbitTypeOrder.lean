module

public import TopComb.TransformationGroups.SmoothNormalBundles.NormalRepresentationMaps

/-!
# The partial order on the normal orbit types of a compact Lie group

Let `G` be a compact Lie group. A normal orbit type is the equivalence class `[H, V]` of a pair of
a closed subgroup `H` of `G` and a finite-dimensional real representation `V` of `H` with
`V^H = {0}`. T. tom Dieck, *Transformation Groups*, p. 71, orders the set `Norm(G)` of the normal
orbit types: `[H, V]` is below `[K, W]` if and only if the `G`-manifold `G ×_H V` contains an orbit
of type `[K, W]`. This file proves that this is a partial order.

* `NormalPair G`: the pairs `(H, V)`, where `V` is `ℝᵐ` with an orthogonal representation; every
  pair with a finite-dimensional continuous representation is equivalent to one of these
  (`exists_normalPair`);
* `NormalOrbitType G`: the set `Norm(G)`;
* `NormalOrbitType.mk hH hV`: the class `[H, V]`;
* `IsNormalTypeLE I hH V K W`: the `G`-manifold `G ×_H V` contains an orbit of type `[K, W]`;
* `IsNormalTypeLE.exists_mem_normalStratum`: a `G`-manifold with an orbit of type `[H, V]`
  has orbits of every type above `[H, V]`;
* `isNormalTypeLE_refl`, `IsNormalTypeLE.trans`, `IsNormalTypeLE.antisymm`: the axioms;
* `normalOrbitTypePartialOrder I`: the partial order on `Norm(G)`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function Manifold Module TauCeti

open scoped ContDiff Manifold

namespace TopComb

open TwistedProduct

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### The order for pairs -/

section Pairs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G]
  {H K : Subgroup G} (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
  (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction H V] [SMulCommClass H ℝ V] [ContinuousSMul H V]
  (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [DistribMulAction K W] [SMulCommClass K ℝ W] [ContinuousSMul K W]

/-- **The relation of the normal orbit types** (T. tom Dieck, *Transformation Groups*, p. 71): the
`G`-manifold `G ×_H V` contains an orbit of type `[K, W]`, that is, a point `z` whose pair
`(G_z, V_z)` is equivalent to `(K, W)`. -/
def IsNormalTypeLE (K : Subgroup G) (W : Type*) [AddCommGroup W] [Module ℝ W]
    [DistribMulAction K W] : Prop :=
  letI := smoothChartedSpace I (isSmoothSubgroupAction_linear I hH V)
  haveI := isManifold_smooth I (isSmoothSubgroupAction_linear I hH V)
  haveI := contMDiffSMul_smooth I (isSmoothSubgroupAction_linear I hH V)
  ∃ z : TwistedProduct H V, z ∈ (normalStratum I 𝓘(ℝ, SmoothModelSpace I H V) K W :
    SubMulAction G (TwistedProduct H V))

variable {V} in
/-- If `V^H = {0}`, then the class of the point `[g, 0]` of `G ×_H V` is `[H, V]`. -/
theorem mk_zero_mem_normalStratum (hV : fixedVectorSubspace H V = ⊥) (g : G) :
    letI := smoothChartedSpace I (isSmoothSubgroupAction_linear I hH V)
    haveI := isManifold_smooth I (isSmoothSubgroupAction_linear I hH V)
    haveI := contMDiffSMul_smooth I (isSmoothSubgroupAction_linear I hH V)
    TwistedProduct.mk g 0 ∈ (normalStratum I 𝓘(ℝ, SmoothModelSpace I H V) H V :
      SubMulAction G (TwistedProduct H V)) := by
  let hS := isSmoothSubgroupAction_linear I hH V
  let _ := smoothChartedSpace I hS
  have := isManifold_smooth I hS
  have := contMDiffSMul_smooth I hS
  have := t2Space_smooth I hS
  have htube : IsSmoothTube I 𝓘(ℝ, SmoothModelSpace I H V) hS
      (id : TwistedProduct H V → TwistedProduct H V) :=
    ⟨fun _ _ ↦ rfl, injective_id, (Diffeomorph.refl _ _ _).isLocalDiffeomorph⟩
  have h1 := (htube.isConjugatePair_apply_mk g (Submodule.zero_mem _)).normalQuotient
  let q := LinearEquiv.ofBijective (mkNormalQuotient H V)
    ⟨(injective_iff_map_eq_zero _).2 fun v hv ↦ by
      have h2 := mkNormalQuotient_eq_zero_iff.1 hv
      rwa [hV, Submodule.mem_bot] at h2, mkNormalQuotient_surjective H V⟩
  exact (isConjugatePair_of_equiv q fun h v ↦ (smul_mkNormalQuotient H V h v).symm).trans h1

/-- The relation of the normal orbit types is reflexive. -/
theorem isNormalTypeLE_refl (hV : fixedVectorSubspace H V = ⊥) : IsNormalTypeLE I hH V H V :=
  ⟨TwistedProduct.mk 1 0, mk_zero_mem_normalStratum I hH hV 1⟩

variable {I hH hK V W}

/-- **Orbits of larger types.** Let `M` be a `G`-manifold with a point whose pair `(G_x, V_x)` is
equivalent to `(H, V)`. If `[H, V]` is below `[K, W]`, then `M` contains an orbit of type
`[K, W]`. -/
theorem IsNormalTypeLE.exists_mem_normalStratum {EM : Type*} [NormedAddCommGroup EM]
    [NormedSpace ℝ EM] [FiniteDimensional ℝ EM] {HM : Type*} [TopologicalSpace HM]
    {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless] {M : Type*} [TopologicalSpace M]
    [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M] [SecondCountableTopology M]
    [MulAction G M] [ContMDiffSMul I IM ∞ G M] {P : Subgroup G} {U : Type*} [AddCommGroup U]
    [Module ℝ U] [DistribMulAction P U] (h : IsNormalTypeLE I hH V P U) {x : M}
    (hx : x ∈ (normalStratum I IM H V : SubMulAction G M)) :
    ∃ y : M, y ∈ (normalStratum I IM P U : SubMulAction G M) := by
  let hW := isSmoothSubgroupAction_linear I hH V
  let _ := smoothChartedSpace I hW
  have := isManifold_smooth I hW
  have := contMDiffSMul_smooth I hW
  obtain ⟨z, hz⟩ := h
  obtain ⟨m, ρ, hρ, φ, hφ, h0⟩ := exists_isSmoothTube I IM (G := G) x
  let _ := orthogonalDistribMulAction ρ
  have := smulCommClass_orthogonalDistribMulAction ρ
  have : ContinuousSMul (stabilizer G x) (EuclideanSpace ℝ (Fin m)) :=
    continuousSMul_orthogonalMulAction ρ hρ
  let hS := isSmoothSubgroupAction_orthogonal I (isClosed_stabilizer_of_contMDiffSMul I IM x) ρ hρ
  let _ := smoothChartedSpace I hS
  have := isManifold_smooth I hS
  have := contMDiffSMul_smooth I hS
  have := t2Space_smooth I hS
  have := I.secondCountableTopology
  have := secondCountableTopology_twistedProduct I (stabilizer G x) (EuclideanSpace ℝ (Fin m))
  -- The pair `(G_x, S / S^{G_x})` of the tube is equivalent to `(H, V)`.
  obtain ⟨a, ha, L, hL⟩ :=
    (hφ.isConjugatePair_orbitNormalSpace h0).normalQuotient.trans (IsConjugatePair.symm hx)
  let l : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] V :=
    L.toLinearMap ∘ₗ mkNormalQuotient (stabilizer G x) (EuclideanSpace ℝ (Fin m))
  have hl (h : stabilizer G x) (s : EuclideanSpace ℝ (Fin m)) :
      l (h • s) = (⟨a⁻¹ * h * a, (ha h).1 h.2⟩ : H) • l s :=
    (congrArg L (smul_mkNormalQuotient (stabilizer G x) (EuclideanSpace ℝ (Fin m)) h s)).symm.trans
      (hL h _)
  have hls : Surjective l := L.surjective.comp (mkNormalQuotient_surjective _ _)
  obtain ⟨z', rfl⟩ := pairMap_surjective a ha l hl hls z
  have h1 := (mem_normalStratum_pairMap_iff I hS hW a ha l hl hls (fun s hs ↦
    mkNormalQuotient_eq_zero_iff.1 (L.map_eq_zero_iff.1 hs)) z').1 hz
  exact ⟨φ z', (mem_normalStratum_iff_of_isLocalDiffeomorph hφ.isLocalDiffeomorph hφ.injective
    hφ.equivariant z').2 h1⟩

/-- The relation of the normal orbit types is transitive. -/
theorem IsNormalTypeLE.trans {P : Subgroup G} {U : Type*} [AddCommGroup U] [Module ℝ U]
    [DistribMulAction P U] (h : IsNormalTypeLE I hH V K W) (h' : IsNormalTypeLE I hK W P U) :
    IsNormalTypeLE I hH V P U := by
  let hS := isSmoothSubgroupAction_linear I hH V
  let _ := smoothChartedSpace I hS
  have := isManifold_smooth I hS
  have := contMDiffSMul_smooth I hS
  have := t2Space_smooth I hS
  have := I.secondCountableTopology
  have := secondCountableTopology_twistedProduct I H V
  obtain ⟨z, hz⟩ := h
  exact h'.exists_mem_normalStratum hz

/-- The relation of the normal orbit types depends only on the class of the second pair. -/
theorem IsNormalTypeLE.of_isConjugatePair_right {W : Type*} [AddCommGroup W] [Module ℝ W]
    [DistribMulAction K W] {P : Subgroup G} {U : Type*} [AddCommGroup U] [Module ℝ U]
    [DistribMulAction P U] (h : IsNormalTypeLE I hH V K W) (h' : IsConjugatePair K W P U) :
    IsNormalTypeLE I hH V P U := by
  obtain ⟨z, hz⟩ := h
  exact ⟨z, h'.symm.trans hz⟩

/-- Equivalent pairs `(H, V)` and `(K, W)` with `V^H = {0}` are related. -/
theorem isNormalTypeLE_of_isConjugatePair {W : Type*} [AddCommGroup W] [Module ℝ W]
    [DistribMulAction K W] (hV : fixedVectorSubspace H V = ⊥)
    (h : IsConjugatePair H V K W) : IsNormalTypeLE I hH V K W :=
  (isNormalTypeLE_refl I hH V hV).of_isConjugatePair_right h

/-- If `[H, V]` is below `[K, W]`, then `K` is conjugate to the isotropy group `H_v` of a point
`v ∈ V`, and `[K, W] = [H, V]` if `H_v = H` and `V^H = {0}`. -/
theorem IsNormalTypeLE.exists_isotropy {W : Type*} [AddCommGroup W] [Module ℝ W]
    [DistribMulAction K W] (h : IsNormalTypeLE I hH V K W) :
    ∃ v : V, (∃ a : G, K.map (MulAut.conj a).toMonoidHom = (stabilizer H v).map H.subtype) ∧
      (fixedVectorSubspace H V = ⊥ → stabilizer H v = ⊤ → IsConjugatePair H V K W) := by
  let hS := isSmoothSubgroupAction_linear I hH V
  let _ := smoothChartedSpace I hS
  have := isManifold_smooth I hS
  have := contMDiffSMul_smooth I hS
  have := t2Space_smooth I hS
  obtain ⟨z, hz⟩ := h
  obtain ⟨g, v, rfl⟩ := mk_surjective z
  have hz1 : TwistedProduct.mk 1 v ∈ (normalStratum I 𝓘(ℝ, SmoothModelSpace I H V) K W :
      SubMulAction G (TwistedProduct H V)) := by
    have h1 := (normalStratum I 𝓘(ℝ, SmoothModelSpace I H V) K W :
      SubMulAction G (TwistedProduct H V)).smul_mem g⁻¹ hz
    rwa [smul_mk, inv_mul_cancel] at h1
  refine ⟨v, ?_, fun hV hv ↦ ?_⟩
  · rw [← stabilizer_mk_one]
    exact IsConjugatePair.exists_map_conj_eq hz1.symm
  · have h2 : v ∈ fixedVectorSubspace H V := fun h ↦ by
      have h3 : h ∈ stabilizer H v := hv ▸ Subgroup.mem_top h
      exact h3
    rw [hV, Submodule.mem_bot] at h2
    subst h2
    exact IsConjugatePair.trans (mk_zero_mem_normalStratum I hH hV 1) hz1.symm

/-- The relation of the normal orbit types is antisymmetric: if each of `[H, V]` and `[K, W]` is
below the other, then `(H, V)` and `(K, W)` are equivalent. -/
theorem IsNormalTypeLE.antisymm (hV : fixedVectorSubspace H V = ⊥)
    (h : IsNormalTypeLE I hH V K W) (h' : IsNormalTypeLE I hK W H V) :
    IsConjugatePair H V K W := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨v, ⟨a, ha⟩, hc⟩ := h.exists_isotropy
  obtain ⟨w, ⟨b, hb⟩, -⟩ := h'.exists_isotropy
  refine hc hV ?_
  have hle : (stabilizer H v).map H.subtype ≤ H := Subgroup.map_subtype_le _
  have hle' : (stabilizer K w).map K.subtype ≤ K := Subgroup.map_subtype_le _
  -- `a b H b⁻¹ a⁻¹ ≤ a K a⁻¹ = H_v ≤ H`.
  have h1 : H.map (MulAut.conj (a * b)).toMonoidHom ≤ (stabilizer H v).map H.subtype := by
    rw [← ha, map_mul]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨b * x * b⁻¹, hle' (hb ▸ ⟨x, hx, rfl⟩), rfl⟩
  have hcl : IsClosed ((H.map (MulAut.conj (a * b)).toMonoidHom : Subgroup G) : Set G) := by
    have h2 : IsClosedMap (MulAut.conj (a * b) : G → G) :=
      (show Continuous fun x : G ↦ a * b * x * (a * b)⁻¹ by fun_prop).isClosedMap
    exact h2 _ hH
  have h3 := eq_of_le_of_map_conj_eq hcl (h1.trans hle) rfl
  have h4 : H ≤ (stabilizer H v).map H.subtype := h3.le.trans h1
  refine (Subgroup.eq_top_iff' _).2 fun x ↦ ?_
  obtain ⟨y, hy, hyx⟩ := h4 x.2
  rwa [← Subtype.ext hyx]

end Pairs

/-! ### The set of the normal orbit types -/

section Types

universe u

/-- A pair `(H, V)` of a closed subgroup `H` of `G` and a representation `V` of `H` with
`V^H = {0}`, where `V` is `ℝᵐ` with an orthogonal representation
(T. tom Dieck, *Transformation Groups*, p. 70). -/
structure NormalPair (G : Type u) [Group G] [TopologicalSpace G] : Type u where
  /-- The subgroup `H`. -/
  group : Subgroup G
  /-- The subgroup is closed. -/
  isClosed_group : IsClosed (group : Set G)
  /-- The dimension of `V`. -/
  dim : ℕ
  /-- The representation `H → O(m)`. -/
  rep : group →* Matrix.orthogonalGroup (Fin dim) ℝ
  /-- The representation is continuous. -/
  continuous_rep : Continuous rep
  /-- The representation has no fixed vectors other than `0`. -/
  orthogonalFixedVectors_eq_bot : orthogonalFixedVectors rep = ⊥

variable {G : Type u} [Group G] [TopologicalSpace G]

namespace NormalPair

/-- The representation space `V` of a pair `(H, V)`. -/
def Space (p : NormalPair G) : Type := EuclideanSpace ℝ (Fin p.dim)

/-- The representation space is a normed group. -/
instance (p : NormalPair G) : NormedAddCommGroup p.Space :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin p.dim)))

/-- The representation space is a normed space. -/
instance (p : NormalPair G) : NormedSpace ℝ p.Space :=
  inferInstanceAs (NormedSpace ℝ (EuclideanSpace ℝ (Fin p.dim)))

/-- The representation space is finite-dimensional. -/
instance (p : NormalPair G) : FiniteDimensional ℝ p.Space :=
  inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin p.dim)))

/-- The action of `H` on the representation space. -/
instance (p : NormalPair G) : DistribMulAction p.group p.Space :=
  orthogonalDistribMulAction p.rep

/-- The action of `H` on the representation space is linear. -/
instance (p : NormalPair G) : SMulCommClass p.group ℝ p.Space :=
  smulCommClass_orthogonalDistribMulAction p.rep

/-- The action of `H` on the representation space is continuous. -/
instance (p : NormalPair G) : ContinuousSMul p.group p.Space :=
  continuousSMul_orthogonalMulAction p.rep p.continuous_rep

/-- The representation space of a pair has no fixed vectors other than `0`. -/
theorem fixedVectorSubspace_eq_bot (p : NormalPair G) :
    fixedVectorSubspace p.group p.Space = ⊥ :=
  p.orthogonalFixedVectors_eq_bot

end NormalPair

/-- Every pair `(H, V)` of a closed subgroup of the compact group `G` and a finite-dimensional
continuous representation with `V^H = {0}` is equivalent to a pair with an orthogonal
representation. -/
theorem exists_normalPair [IsTopologicalGroup G] [CompactSpace G] {H : Subgroup G}
    (hH : IsClosed (H : Set G)) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction H V] [SMulCommClass H ℝ V] [ContinuousSMul H V]
    (hV : fixedVectorSubspace H V = ⊥) :
    ∃ p : NormalPair G, p.group = H ∧ IsConjugatePair H V p.group p.Space := by
  have : CompactSpace H := isCompact_iff_compactSpace.1 hH.isCompact
  let L : H →* (V →L[ℝ] V) :=
    { toFun h := ⟨DistribSMul.toLinearMap ℝ V h, continuous_const_smul h⟩
      map_one' := by ext v; exact one_smul H v
      map_mul' h k := by ext v; exact mul_smul h k v }
  let π : ContRepresentation ℝ H V := .ofMonoidHom L
  have hπ : Continuous π := by
    refine continuous_clm_apply.2 fun v ↦ ?_
    exact (continuous_id.smul continuous_const : Continuous fun h : H ↦ h • v)
  obtain ⟨m, ρ, e, hρ, he⟩ := exists_orthogonalOp_of_contRepresentation π hπ
  let _ := orthogonalDistribMulAction ρ
  have := smulCommClass_orthogonalDistribMulAction ρ
  have hc : IsConjugatePair H V H (EuclideanSpace ℝ (Fin m)) :=
    isConjugatePair_of_equiv e.toLinearEquiv fun h v ↦ he h v
  exact ⟨⟨H, hH, m, ρ, hρ, hc.fixedVectorSubspace_eq_bot hV⟩, rfl, hc⟩

/-- The equivalence of pairs `(H, V)`. -/
instance normalPairSetoid (G : Type u) [Group G] [TopologicalSpace G] : Setoid (NormalPair G) where
  r p q := IsConjugatePair p.group p.Space q.group q.Space
  iseqv := ⟨fun p ↦ isConjugatePair_of_equiv (.refl ℝ p.Space) fun _ _ ↦ rfl,
    IsConjugatePair.symm, IsConjugatePair.trans⟩

/-- **The set `Norm(G)` of the normal orbit types of `G`**
(T. tom Dieck, *Transformation Groups*, p. 71). -/
def NormalOrbitType (G : Type u) [Group G] [TopologicalSpace G] : Type u :=
  Quotient (normalPairSetoid G)

namespace NormalOrbitType

section Class

variable [IsTopologicalGroup G] [CompactSpace G] {H : Subgroup G} (hH : IsClosed (H : Set G))
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction H V] [SMulCommClass H ℝ V] [ContinuousSMul H V]
  (hV : fixedVectorSubspace H V = ⊥)

/-- **The normal orbit type `[H, V]`** of a closed subgroup `H` of the compact group `G` and a
finite-dimensional representation `V` of `H` with `V^H = {0}`. -/
def mk : NormalOrbitType G :=
  Quotient.mk _ (exists_normalPair hH hV).choose

/-- Every normal orbit type is the class of a pair. -/
theorem mk_group_space (p : NormalPair G) :
    mk p.isClosed_group p.fixedVectorSubspace_eq_bot = Quotient.mk _ p :=
  Quotient.sound (IsConjugatePair.symm (exists_normalPair p.isClosed_group
    p.fixedVectorSubspace_eq_bot).choose_spec.2)

/-- The classes `[H, V]` and `[K, W]` are equal exactly when the pairs are equivalent. -/
theorem mk_eq_mk_iff {K : Subgroup G} (hK : IsClosed (K : Set G)) {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [DistribMulAction K W]
    [SMulCommClass K ℝ W] [ContinuousSMul K W] (hW : fixedVectorSubspace K W = ⊥) :
    mk hH hV = mk hK hW ↔ IsConjugatePair H V K W := by
  have h1 := (exists_normalPair hH hV).choose_spec.2
  have h2 := (exists_normalPair hK hW).choose_spec.2
  refine Quotient.eq.trans ⟨fun h ↦ (h1.trans h).trans h2.symm, fun h ↦ (h1.symm.trans h).trans h2⟩

end Class

end NormalOrbitType

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG) [I.Boundaryless]
  [ChartedSpace HG G] [LieGroup I ∞ G] [T2Space G] [CompactSpace G]

/-- **The partial order on `Norm(G)`** (T. tom Dieck, *Transformation Groups*, p. 71), for a compact
Lie group `G`: `[H, V] ≤ [K, W]` if and only if the `G`-manifold `G ×_H V` contains an orbit of type
`[K, W]`. -/
@[instance_reducible]
def normalOrbitTypePartialOrder : PartialOrder (NormalOrbitType G) where
  le := Quotient.lift₂
    (fun p q ↦ IsNormalTypeLE I p.isClosed_group p.Space q.group q.Space) fun p q p' q' hp hq ↦
      propext ⟨fun h ↦ (isNormalTypeLE_of_isConjugatePair (hH := p'.isClosed_group)
          p'.fixedVectorSubspace_eq_bot (IsConjugatePair.symm hp)).trans
            (h.of_isConjugatePair_right hq),
        fun h ↦ (isNormalTypeLE_of_isConjugatePair (hH := p.isClosed_group)
          p.fixedVectorSubspace_eq_bot hp).trans
            (h.of_isConjugatePair_right (IsConjugatePair.symm hq))⟩
  le_refl := Quotient.ind fun p ↦ isNormalTypeLE_refl I _ _ p.fixedVectorSubspace_eq_bot
  le_trans := fun α β γ ↦ Quotient.inductionOn₃ α β γ fun _ _ _ h h' ↦ h.trans h'
  le_antisymm := fun α β ↦ Quotient.inductionOn₂ α β fun p _ h h' ↦
    Quotient.sound (h.antisymm p.fixedVectorSubspace_eq_bot h')

/-- `[H, V] ≤ [K, W]` if and only if the `G`-manifold `G ×_H V` contains an orbit of type
`[K, W]`. -/
theorem normalOrbitType_mk_le_mk_iff [IsTopologicalGroup G] {H K : Subgroup G}
    (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G)) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [DistribMulAction H V] [SMulCommClass H ℝ V]
    [ContinuousSMul H V] (hV : fixedVectorSubspace H V = ⊥) {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] [DistribMulAction K W] [SMulCommClass K ℝ W]
    [ContinuousSMul K W] (hW : fixedVectorSubspace K W = ⊥) :
    letI := normalOrbitTypePartialOrder I (G := G)
    NormalOrbitType.mk hH hV ≤ NormalOrbitType.mk hK hW ↔ IsNormalTypeLE I hH V K W := by
  have h1 := (exists_normalPair hH hV).choose_spec.2
  have h2 := (exists_normalPair hK hW).choose_spec.2
  constructor
  · intro h
    exact (isNormalTypeLE_of_isConjugatePair (I := I) (hH := hH) hV h1).trans
        (IsNormalTypeLE.of_isConjugatePair_right h h2.symm)
  · intro h
    exact (isNormalTypeLE_of_isConjugatePair (I := I)
      (hH := (exists_normalPair hH hV).choose.isClosed_group)
      (exists_normalPair hH hV).choose.fixedVectorSubspace_eq_bot h1.symm).trans
        (h.of_isConjugatePair_right h2)

end Types

end TopComb
