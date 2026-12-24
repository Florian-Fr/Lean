module

public import TopComb.TransformationGroups.SmoothNormalBundles.NormalOrbitTypeOrder

/-!
# The closures of the strata of normal orbit types

Let `G` be a compact Lie group and `M` a smooth `G`-manifold. For a normal orbit type `α = [H, V]`
let `M_α` be the set of the points `x` of `M` for which the pair `(G_x, V_x)` of the isotropy group
and the normal representation is of type `α`. We determine the closure of `M_α`
(T. tom Dieck, *Transformation Groups*, Exercise I.(9.10) 5, p. 72): it is the union of the `M_β`
with `β ≤ α`, for the partial order in which `[H, V] ≤ [K, W]` means that `G ×_H V` contains an
orbit of type `[K, W]`.

* `normalTypeStratum I IM α`: the stratum `M_α` of an element `α` of `Norm(G)`;
* `exists_mem_normalTypeStratum`, `mem_normalTypeStratum_unique`: every point belongs to exactly
  one stratum;
* `mk_mem_normalStratum_smul_iff`: in `G ×_H S` the points `[g, s]` and `[g, t s]`, `t ≠ 0`, have
  the same normal orbit type;
* `mem_closure_normalStratum_iff`: a point `x` of type `[H, V]` is in the closure of the stratum of
  `[P, U]` if and only if `[H, V] ≤ [P, U]`;
* `closure_normalTypeStratum`: the closure of `M_α` is the union of the `M_β` with `β ≤ α`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function Manifold Module TauCeti Filter

open scoped ContDiff Manifold

namespace TopComb

open TwistedProduct

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### Every representation without fixed vectors is one of the pairs of `Norm(G)` -/

/-- Every pair `(H, V)` of a closed subgroup of the compact group `G` and a finite-dimensional
continuous representation with `V^H = {0}`, on a Hausdorff topological vector space `V`, is
equivalent to a pair with an orthogonal representation. -/
theorem exists_normalPair_isConjugatePair {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {H : Subgroup G} (hH : IsClosed (H : Set G))
    {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] [DistribMulAction H V]
    [SMulCommClass H ℝ V] [ContinuousSMul H V] (hV : fixedVectorSubspace H V = ⊥) :
    ∃ p : NormalPair G, IsConjugatePair p.group p.Space H V := by
  let F := EuclideanSpace ℝ (Fin (finrank ℝ V))
  let e : V ≃L[ℝ] F := ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let _ : DistribMulAction H F :=
    { smul h u := e (h • e.symm u)
      one_smul u := by
        change e ((1 : H) • e.symm u) = u
        rw [one_smul, e.apply_symm_apply]
      mul_smul h k u := by
        change e ((h * k) • e.symm u) = e (h • e.symm (e (k • e.symm u)))
        rw [e.symm_apply_apply, mul_smul]
      smul_zero h := by
        change e (h • e.symm 0) = 0
        rw [map_zero, smul_zero, map_zero]
      smul_add h u v := by
        change e (h • e.symm (u + v)) = e (h • e.symm u) + e (h • e.symm v)
        rw [map_add, smul_add, map_add] }
  have hdef (h : H) (u : F) : h • u = e (h • e.symm u) := rfl
  have : SMulCommClass H ℝ F := ⟨fun h c u ↦ by
    rw [hdef, hdef, e.symm.map_smul, smul_comm, e.map_smul]⟩
  have : ContinuousSMul H F := ⟨by
    change Continuous fun p : H × F ↦ e (p.1 • e.symm p.2)
    fun_prop⟩
  have hc : IsConjugatePair H V H F := isConjugatePair_of_equiv e.toLinearEquiv fun h v ↦ by
    change e (h • v) = h • e v
    rw [hdef, e.symm_apply_apply]
  obtain ⟨p, -, hp⟩ := exists_normalPair hH (hc.fixedVectorSubspace_eq_bot hV)
  exact ⟨p, (hc.trans hp).symm⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]

/-! ### The scaling of `G ×_H S` -/

section Scaling

variable [I.Boundaryless] [T2Space G] [CompactSpace G] {H : Subgroup G} (hH : IsClosed (H : Set G))
  (S : Type*) [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [DistribMulAction H S] [SMulCommClass H ℝ S] [ContinuousSMul H S]

/-- In `G ×_H S` the points `[g, s]` and `[g, t s]`, `t ≠ 0`, have the same normal orbit type. -/
theorem mk_mem_normalStratum_smul_iff {P : Subgroup G} {U : Type*} [AddCommGroup U] [Module ℝ U]
    [DistribMulAction P U] {t : ℝ} (ht : t ≠ 0) (g : G) (s : S)
    (hS : IsSmoothSubgroupAction I 𝓘(ℝ, S) S hH) :
    letI := smoothChartedSpace I hS
    haveI := isManifold_smooth I hS
    haveI := contMDiffSMul_smooth I hS
    TwistedProduct.mk g (t • s) ∈ (normalStratum I 𝓘(ℝ, SmoothModelSpace I H S) P U :
        SubMulAction G (TwistedProduct H S)) ↔
      TwistedProduct.mk g s ∈ (normalStratum I 𝓘(ℝ, SmoothModelSpace I H S) P U :
        SubMulAction G (TwistedProduct H S)) := by
  let l : S →ₗ[ℝ] S := t • LinearMap.id
  have hl0 (s : S) : l s = t • s := rfl
  have ha (g : G) : g ∈ H ↔ (1 : G)⁻¹ * g * 1 ∈ H := by simp
  have hl (h : H) (s : S) : l (h • s) = (⟨(1 : G)⁻¹ * h * 1, (ha h).1 h.2⟩ : H) • l s := by
    rw [hl0, hl0, (smul_comm h t s).symm]
    exact congrArg (· • t • s) (Subtype.ext (by simp))
  have h := mem_normalStratum_pairMap_iff I hS hS 1 ha l hl
    (fun s ↦ ⟨t⁻¹ • s, by rw [hl0, smul_inv_smul₀ ht]⟩)
    (fun s hs ↦ by
      have h0 : s = 0 := (smul_eq_zero_iff_right ht).1 hs
      rw [h0]
      exact Submodule.zero_mem _) (P := P) (U := U) (TwistedProduct.mk g s)
  rwa [pairMap_mk, mul_one] at h

end Scaling

/-! ### The closure of a stratum -/

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [MulAction G M] [ContMDiffSMul I IM ∞ G M]

section Closure

variable [I.Boundaryless] [T2Space G] [CompactSpace G] [IM.Boundaryless] [T2Space M]
  [SecondCountableTopology M]
  {H : Subgroup G} (hH : IsClosed (H : Set G))
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction H V] [SMulCommClass H ℝ V] [ContinuousSMul H V]

variable {I IM} in
/-- **The closure of a stratum.** Let `x` be a point of normal orbit type `[H, V]`. Then `x` is in
the closure of the stratum of `[P, U]` if and only if `[H, V] ≤ [P, U]`, that is, the `G`-manifold
`G ×_H V` contains an orbit of type `[P, U]`. -/
theorem mem_closure_normalStratum_iff {P : Subgroup G} {U : Type*} [AddCommGroup U] [Module ℝ U]
    [DistribMulAction P U] {x : M} (hx : x ∈ (normalStratum I IM H V : SubMulAction G M)) :
    x ∈ closure ((normalStratum I IM P U : SubMulAction G M) : Set M) ↔
      IsNormalTypeLE I hH V P U := by
  let hW := isSmoothSubgroupAction_linear I hH V
  let _ := smoothChartedSpace I hW
  have := isManifold_smooth I hW
  have := contMDiffSMul_smooth I hW
  obtain ⟨m, ρ, hρ, φ, hφ, h0⟩ := exists_isSmoothTube I IM (G := G) x
  let _ := orthogonalDistribMulAction ρ
  have := smulCommClass_orthogonalDistribMulAction ρ
  have : ContinuousSMul (stabilizer G x) (EuclideanSpace ℝ (Fin m)) :=
    continuousSMul_orthogonalMulAction ρ hρ
  have hHx := isClosed_stabilizer_of_contMDiffSMul I IM (G := G) x
  let hS := isSmoothSubgroupAction_orthogonal I hHx ρ hρ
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
  -- The points of type `[P, U]` in the tube, in `G ×_{G_x} S` and in `G ×_H V` correspond.
  have hdiff (z : TwistedProduct (stabilizer G x) (EuclideanSpace ℝ (Fin m))) :=
    mem_normalStratum_iff_of_isLocalDiffeomorph (I := I) (K := P) (W := U) hφ.isLocalDiffeomorph
      hφ.injective hφ.equivariant z
  have hpair (z : TwistedProduct (stabilizer G x) (EuclideanSpace ℝ (Fin m))) :=
    mem_normalStratum_pairMap_iff (P := P) (U := U) I hS hW a ha l hl hls (fun s hs ↦
      mkNormalQuotient_eq_zero_iff.1 (L.map_eq_zero_iff.1 hs)) z
  constructor
  · intro h
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := mem_closure_iff.1 h _ hφ.isOpenEmbedding.isOpen_range ⟨_, h0⟩
    exact ⟨_, (hpair z).2 ((hdiff z).1 hz)⟩
  · rintro ⟨z, hz⟩
    obtain ⟨z', rfl⟩ := pairMap_surjective a ha l hl hls z
    have h1 := (hpair z').1 hz
    obtain ⟨g, s, rfl⟩ := mk_surjective z'
    -- The points `φ[e, t s]`, `t > 0`, are of type `[P, U]` and tend to `x`.
    have h2 : TwistedProduct.mk 1 s ∈
        (normalStratum I 𝓘(ℝ, SmoothModelSpace I (stabilizer G x) (EuclideanSpace ℝ (Fin m)))
          P U : SubMulAction G (TwistedProduct (stabilizer G x) (EuclideanSpace ℝ (Fin m)))) := by
      have h3 := (normalStratum I
        𝓘(ℝ, SmoothModelSpace I (stabilizer G x) (EuclideanSpace ℝ (Fin m))) P U :
          SubMulAction G (TwistedProduct (stabilizer G x) (EuclideanSpace ℝ (Fin m)))).smul_mem
            g⁻¹ h1
      rwa [smul_mk, inv_mul_cancel] at h3
    have hcont : Continuous fun t : ℝ ↦
        φ (TwistedProduct.mk 1 (t • s) : TwistedProduct (stabilizer G x) _) :=
      hφ.contMDiff.continuous.comp ((contMDiff_mk' I hS).continuous.comp
        (continuous_const.prodMk (continuous_id.smul continuous_const)))
    have hlim : Tendsto (fun t : ℝ ↦
        φ (TwistedProduct.mk 1 (t • s) : TwistedProduct (stabilizer G x) _)) (𝓝[>] 0) (𝓝 x) := by
      have h4 := hcont.tendsto 0
      rw [zero_smul, h0] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hdiff _).2 ((mk_mem_normalStratum_smul_iff I hHx _ (ne_of_gt ht) 1 s hS).2 h2)

end Closure

/-! ### The strata of the elements of `Norm(G)` -/

variable {I IM} in
/-- The strata of equivalent pairs `(H, V)` and `(K, W)` agree. -/
theorem normalStratum_eq_of_isConjugatePair {H K : Subgroup G} {V W : Type*} [AddCommGroup V]
    [Module ℝ V] [DistribMulAction H V] [AddCommGroup W] [Module ℝ W] [DistribMulAction K W]
    (h : IsConjugatePair H V K W) :
    (normalStratum I IM H V : SubMulAction G M) = normalStratum I IM K W :=
  SetLike.ext fun _ ↦ ⟨fun h' ↦ h.symm.trans h', fun h' ↦ h.trans h'⟩

/-- **The stratum `M_α`** of a normal orbit type `α` (T. tom Dieck, *Transformation Groups*, p. 71):
the invariant subset of the points `x` of `M` with `[G_x, V_x] = α`. -/
def normalTypeStratum (α : NormalOrbitType G) : SubMulAction G M :=
  Quotient.lift (fun p : NormalPair G ↦ normalStratum I IM p.group p.Space)
    (fun _ _ h ↦ normalStratum_eq_of_isConjugatePair h) α

/-- The stratum of `[H, V]` is the stratum of the pair `(H, V)`. -/
theorem normalTypeStratum_mk [IsTopologicalGroup G] [CompactSpace G] {H : Subgroup G}
    (hH : IsClosed (H : Set G)) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction H V] [SMulCommClass H ℝ V] [ContinuousSMul H V]
    (hV : fixedVectorSubspace H V = ⊥) :
    (normalTypeStratum I IM (NormalOrbitType.mk hH hV) : SubMulAction G M) =
      normalStratum I IM H V :=
  normalStratum_eq_of_isConjugatePair (exists_normalPair hH hV).choose_spec.2.symm

variable {I IM} in
/-- A point of `M` belongs to at most one stratum. -/
theorem mem_normalTypeStratum_unique {α β : NormalOrbitType G} {x : M}
    (hα : x ∈ (normalTypeStratum I IM α : SubMulAction G M))
    (hβ : x ∈ (normalTypeStratum I IM β : SubMulAction G M)) : α = β := by
  induction α using Quotient.ind with | _ p
  induction β using Quotient.ind with | _ q
  exact Quotient.sound (IsConjugatePair.trans hα (IsConjugatePair.symm hβ))

variable [I.Boundaryless] [T2Space G] [CompactSpace G] [IM.Boundaryless] [T2Space M]
  [SecondCountableTopology M]

/-- Every point of `M` belongs to a stratum: `M` is the disjoint union of the strata `M_α`. -/
theorem exists_mem_normalTypeStratum (x : M) :
    ∃ α : NormalOrbitType G, x ∈ (normalTypeStratum I IM α : SubMulAction G M) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨p, hp⟩ := exists_normalPair_isConjugatePair
    (isClosed_stabilizer_of_contMDiffSMul I IM (G := G) x)
    (fixedVectorSubspace_normalRepresentation I IM (G := G) x)
  exact ⟨Quotient.mk _ p, hp⟩

variable {I IM} in
/-- A point of `M_β` is in the closure of `M_α` if and only if `β ≤ α`. -/
theorem mem_closure_normalTypeStratum_iff {α β : NormalOrbitType G} {x : M}
    (hx : x ∈ (normalTypeStratum I IM β : SubMulAction G M)) :
    letI := normalOrbitTypePartialOrder I (G := G)
    x ∈ closure ((normalTypeStratum I IM α : SubMulAction G M) : Set M) ↔ β ≤ α := by
  induction α using Quotient.ind with | _ p
  induction β using Quotient.ind with | _ q
  exact mem_closure_normalStratum_iff q.isClosed_group hx

/-- **The closure of a stratum** (T. tom Dieck, *Transformation Groups*, Exercise I.(9.10) 5,
p. 72). The closure of `M_α` is the union of the `M_β` with `β ≤ α`. -/
theorem closure_normalTypeStratum (α : NormalOrbitType G) :
    letI := normalOrbitTypePartialOrder I (G := G)
    closure ((normalTypeStratum I IM α : SubMulAction G M) : Set M) =
      ⋃ β ≤ α, ((normalTypeStratum I IM β : SubMulAction G M) : Set M) := by
  let _ := normalOrbitTypePartialOrder I (G := G)
  ext x
  rw [mem_iUnion₂]
  constructor
  · intro h
    obtain ⟨β, hβ⟩ := exists_mem_normalTypeStratum I IM (G := G) x
    exact ⟨β, (mem_closure_normalTypeStratum_iff hβ).1 h, hβ⟩
  · rintro ⟨β, hle, hβ⟩
    exact (mem_closure_normalTypeStratum_iff hβ).2 hle

end TopComb
