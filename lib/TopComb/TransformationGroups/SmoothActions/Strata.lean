module

public import TopComb.TransformationGroups.SmoothActions.SliceRepresentation
public import TopComb.TransformationGroups.SmoothActions.Submanifold
public import TopComb.TransformationGroups.StrataDimension

/-!
# The strata of a smooth action are submanifolds

Let a compact Lie group `G` act smoothly on `M`. For a subgroup `H` the set `M_(H)` of the points
whose isotropy group is conjugate to `H` is a submanifold of `M`, which may have components of
different dimension: in a smooth tube `G ×_K V` about the orbit of a point `x` of `M_(H)`, with
`K = G_x`, it is `G ×_K V^K` (T. tom Dieck, *Transformation Groups*, Proposition I.5.13, p. 42).

* `fixedVectorSubspace L V`: the subspace `V^L` of a representation;
* `IsSmoothTube.exists_isLocalDiffeomorphAt_prod`: near `x`, `M` is the product of `G ⧸ G_x` and the
  slice representation;
* `IsSmoothTube.apply_mk_mem_pointsOfType_iff`: in a tube about `x` the points of the orbit type of
  `x` are the `[g, v]` with `v` fixed by `G_x`;
* `IsSmoothTube.isSubmanifoldAt_pointsOfType`: the dimension of the stratum at `x`;
* `isSmoothSubmanifold_pointsOfType`: the strata are submanifolds;
* `isSmoothSubmanifold_fixedPoints`, `isClosed_fixedPoints_of_contMDiffSMul`: the fixed point set
  `M^G` is a closed submanifold.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function Manifold Module Filter TauCeti

open scoped ContDiff Manifold

namespace TopComb

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

open TwistedProduct

/-- The subspace `V^L` of the vectors fixed by the group `L` in a representation `V` of `L`. -/
def fixedVectorSubspace (L V : Type*) [Group L] [AddCommGroup V] [Module ℝ V] [DistribMulAction L V]
    [SMulCommClass L ℝ V] : Submodule ℝ V where
  carrier := {v | ∀ h : L, h • v = v}
  add_mem' ha hb h := by rw [smul_add, ha h, hb h]
  zero_mem' h := smul_zero h
  smul_mem' c v hv h := by rw [smul_comm, hv h]

/-- A vector belongs to `V^L` exactly when it is fixed by all elements of `L`. -/
@[simp]
theorem mem_fixedVectorSubspace {L V : Type*} [Group L] [AddCommGroup V] [Module ℝ V]
    [DistribMulAction L V] [SMulCommClass L ℝ V] {v : V} :
    v ∈ fixedVectorSubspace L V ↔ ∀ h : L, h • v = v :=
  Iff.rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] {I : ModelWithCorners ℝ E HG} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  [MulAction G M] [ContMDiffSMul I IM ∞ G M]

namespace IsSmoothTube

variable {x : M} {hx : IsClosed (stabilizer G x : Set G)}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction (stabilizer G x) V] [SMulCommClass (stabilizer G x) ℝ V]
  [ContinuousSMul (stabilizer G x) V] {hV : IsSmoothSubgroupAction I 𝓘(ℝ, V) V hx}
  {φ : TwistedProduct (stabilizer G x) V → M}

omit [SMulCommClass (stabilizer G x) ℝ V] [ContinuousSMul (stabilizer G x) V] in
/-- **Local product structure of a smooth tube.** Let `φ : G ×_{G_x} V → M` be a smooth tube with
`φ[e, 0] = x`, and let `s` be a smooth section of `G → G ⧸ G_x` near the base point, with value `e`
there. Then `(q, v) ↦ s(q) φ[e, v]` is a local diffeomorphism `(G ⧸ G_x) × V → M` at the base
point. -/
theorem exists_isLocalDiffeomorphAt_prod (hφ : IsSmoothTube I IM hV φ)
    (h0 : φ (TwistedProduct.mk 1 0) = x) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hx
    ∃ s : G ⧸ stabilizer G x → G, s (1 : G) = 1 ∧
      IsLocalDiffeomorphAt (𝓘(ℝ, Subgroup.QuotientModelSpace I (stabilizer G x)).prod 𝓘(ℝ, V))
        IM ∞ (fun p : (G ⧸ stabilizer G x) × V ↦ s p.1 • φ (TwistedProduct.mk 1 p.2))
        (((1 : G) : G ⧸ stabilizer G x), 0) := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hx
  have := Subgroup.isManifold_quotientOfIsClosed (I := I) hx
  have hπ := Subgroup.isSubmersion_quotientMk (I := I) hx
  obtain ⟨U, hU, h1U, s, hs1, hs, hsec⟩ := hπ.exists_contMDiffOn_section (1 : G)
  refine ⟨s, hs1, ?_⟩
  set Q := Subgroup.QuotientModelSpace I (stabilizer G x)
  set q₀ : G ⧸ stabilizer G x := ((1 : G) : G ⧸ stabilizer G x)
  set σ : V → M := fun v ↦ φ (TwistedProduct.mk 1 v)
  have hσ : ContMDiff 𝓘(ℝ, V) IM ∞ σ := hφ.contMDiff_mk_one
  have hσ0 : σ 0 = x := h0
  set Θ : (G ⧸ stabilizer G x) × V → M := fun p ↦ s p.1 • σ p.2
  have hΘ : ContMDiffOn (𝓘(ℝ, Q).prod 𝓘(ℝ, V)) IM ∞ Θ (U ×ˢ univ) :=
    ContMDiffOn.smul (hs.comp contMDiffOn_fst fun p hp ↦ hp.1)
      (hσ.comp contMDiff_snd).contMDiffOn
  have hΘd : MDifferentiableAt (𝓘(ℝ, Q).prod 𝓘(ℝ, V)) IM Θ (q₀, 0) :=
    (hΘ.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨h1U, mem_univ _⟩)).mdifferentiableAt (by simp)
  have hsurj : Surjective (mfderiv (𝓘(ℝ, Q).prod 𝓘(ℝ, V)) IM Θ (q₀, 0)) := by
    intro w
    obtain ⟨p, hp⟩ := hφ.surjective_mfderiv_smul (1, 0) w
    have hF : ContMDiff (I.prod 𝓘(ℝ, V)) IM ∞ (fun p : G × V ↦ p.1 • σ p.2) :=
      contMDiff_fst.smul (hσ.comp contMDiff_snd)
    have hadd := (mfderiv_prod_eq_add_apply (v := p)
      (hF.mdifferentiable (by simp) (1, 0))).symm.trans hp
    -- The orbit map factors through `α : G ⧸ G_x → M`, and `s(q) x = α(q)` near the base point.
    set α : G ⧸ stabilizer G x → M := ofQuotientStabilizer G x
    have hα : ContMDiff 𝓘(ℝ, Q) IM ∞ α := (isImmersion_ofQuotientStabilizer I IM x).contMDiff
    have horb : (fun g : G ↦ g • σ 0) = α ∘ (QuotientGroup.mk : G → G ⧸ stabilizer G x) := by
      rw [hσ0]
      rfl
    have hsα : (fun q ↦ s q • σ 0) =ᶠ[𝓝 q₀] α := by
      filter_upwards [hU.mem_nhds h1U] with q hq
      have h : α ((s q : G) : G ⧸ stabilizer G x) = s q • x := rfl
      rw [hσ0, ← h, hsec q hq]
    let q' : TangentSpace 𝓘(ℝ, Q) q₀ :=
      mfderiv I 𝓘(ℝ, Q) (QuotientGroup.mk : G → G ⧸ stabilizer G x) 1 p.1
    have h1 : (mfderiv I IM (fun g : G ↦ g • σ 0) 1 p.1 : EM) = mfderiv 𝓘(ℝ, Q) IM α q₀ q' :=
      (congrArg (fun f : G → M ↦ (mfderiv I IM f 1 p.1 : EM)) horb).trans
        (mfderiv_comp_apply (1 : G) (hα.mdifferentiable (by simp) _)
          (hπ.contMDiff.mdifferentiable (by simp) 1) p.1)
    have h2 : (mfderiv 𝓘(ℝ, Q) IM (fun q ↦ s q • σ 0) q₀ q' : EM) =
        mfderiv 𝓘(ℝ, Q) IM α q₀ q' :=
      congrArg (fun L : Q →L[ℝ] EM ↦ L q') hsα.mfderiv_eq
    have h3 : (mfderiv 𝓘(ℝ, V) IM (fun v : V ↦ s q₀ • σ v) 0 p.2 : EM) =
        mfderiv 𝓘(ℝ, V) IM (fun v : V ↦ (1 : G) • σ v) 0 p.2 :=
      congrArg (fun g : G ↦ (mfderiv 𝓘(ℝ, V) IM (fun v : V ↦ g • σ v) 0 p.2 : EM)) hs1
    exact ⟨(q', p.2), (mfderiv_prod_eq_add_apply hΘd).trans
      ((congrArg₂ (fun a b : EM ↦ a + b) (h2.trans h1.symm) h3).trans hadd)⟩
  have hdim : finrank ℝ (Q × V) = finrank ℝ EM := by
    have h1 := hφ.finrank_add 0
    have h2 := Subgroup.finrank_quotientModelSpace_add_finrank_lieSubalgebraOfSubgroup I
      (stabilizer G x) hx
    rw [finrank_prod]
    change finrank ℝ Q + finrank ℝ (SubgroupModelSpace I (stabilizer G x)) = _ at h2
    omega
  exact isLocalDiffeomorphAt_of_injective_mfderiv hΘ (hU.prod isOpen_univ) ⟨h1U, mem_univ _⟩
    BoundarylessManifold.isInteriorPoint (by simp)
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (mfderiv (𝓘(ℝ, Q).prod 𝓘(ℝ, V)) IM Θ (q₀, 0)).toLinearMap) hdim).2 hsurj) hdim

omit [IM.Boundaryless] [T2Space M] [IsManifold IM ∞ M] [ContMDiffSMul I IM ∞ G M]
  [FiniteDimensional ℝ EM] in
/-- In a smooth tube `G ×_{G_x} V → M` about the orbit of `x`, the points whose isotropy group is
conjugate to `G_x` are the points `[g, v]` for which `v` is fixed by `G_x`. -/
theorem apply_mk_mem_pointsOfType_iff (hφ : IsSmoothTube I IM hV φ) (g : G) (v : V) :
    φ (TwistedProduct.mk g v) ∈ pointsOfType G (stabilizer G x) ↔
      v ∈ fixedVectorSubspace (stabilizer G x) V := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hst : stabilizer G (φ (TwistedProduct.mk 1 v)) =
      (stabilizer (stabilizer G x) v).map (stabilizer G x).subtype := hφ.stabilizer_apply_mk_one v
  have hle : stabilizer G (φ (TwistedProduct.mk 1 v)) ≤ stabilizer G x := by
    rw [hst]
    exact Subgroup.map_subtype_le _
  have hcl : IsClosed (stabilizer G (φ (TwistedProduct.mk 1 v)) : Set G) := by
    rw [hst, Subgroup.coe_map]
    exact hx.isClosedMap_subtype_val _
      (isClosed_stabilizer (continuous_id.smul continuous_const))
  have key : orbitTypeOf G (φ (TwistedProduct.mk g v)) = OrbitType.mk (stabilizer G x) ↔
      stabilizer G (φ (TwistedProduct.mk 1 v)) = stabilizer G x := by
    rw [hφ.apply_mk, orbitTypeOf_smul]
    refine ⟨fun h ↦ ?_, fun h ↦ congrArg OrbitType.mk h⟩
    obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 h.symm
    exact (eq_of_le_of_map_conj_eq hcl hle ha).symm
  refine key.trans ⟨fun h k ↦ ?_, fun h ↦ le_antisymm hle fun k hk ↦ ?_⟩
  · have hk : (k : G) ∈ stabilizer G (φ (TwistedProduct.mk 1 v)) := by
      rw [h]
      exact k.2
    rw [hst] at hk
    obtain ⟨k', hk', hkk⟩ := hk
    exact Subtype.ext hkk ▸ hk'
  · rw [hst]
    exact ⟨⟨k, hk⟩, h ⟨k, hk⟩, rfl⟩

/-- **The strata are submanifolds: the dimension.** If `φ : G ×_{G_x} V → M` is a smooth tube with
`φ[e, 0] = x`, then the set of the points whose isotropy group is conjugate to `G_x` is a
submanifold near `x`, of dimension `dim G ⧸ G_x + dim V^{G_x}`. -/
theorem isSubmanifoldAt_pointsOfType (hφ : IsSmoothTube I IM hV φ)
    (h0 : φ (TwistedProduct.mk 1 0) = x) :
    IsSubmanifoldAt IM (pointsOfType G (stabilizer G x)) x
      (finrank ℝ (Subgroup.QuotientModelSpace I (stabilizer G x)) +
        finrank ℝ (fixedVectorSubspace (stabilizer G x) V)) := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hx
  have := Subgroup.isManifold_quotientOfIsClosed (I := I) hx
  obtain ⟨s, hs, hΘ⟩ := hφ.exists_isLocalDiffeomorphAt_prod h0
  have h := (isSubmanifoldAt_prod (IN := 𝓘(ℝ, Subgroup.QuotientModelSpace I (stabilizer G x)))
    (fixedVectorSubspace (stabilizer G x) V)
    (((1 : G) : G ⧸ stabilizer G x), (0 : V))).of_isLocalDiffeomorphAt
      (A := pointsOfType G (stabilizer G x)) hΘ (.of_forall fun p ↦ by
        rw [← hφ.apply_mk]
        exact (hφ.apply_mk_mem_pointsOfType_iff _ _).symm)
  rwa [hs, one_smul, h0] at h

end IsSmoothTube

variable (I IM) [SecondCountableTopology M]

include I

/-- **The strata of a smooth action are submanifolds** (T. tom Dieck, *Transformation Groups*,
Proposition I.5.13). Let the compact Lie group `G` act smoothly on `M` and let `H` be a subgroup of
`G`. The set `M_(H)` of the points whose isotropy group is conjugate to `H` is a submanifold of `M`
(which may have components of different dimension). -/
theorem isSmoothSubmanifold_pointsOfType (H : Subgroup G) :
    IsSmoothSubmanifold IM (pointsOfType G H : Set M) := by
  intro x hx
  obtain ⟨m, ρ, hρ, φ, hφ, h0⟩ := exists_isSmoothTube I IM (G := G) x
  let _ := orthogonalDistribMulAction ρ
  have := smulCommClass_orthogonalDistribMulAction ρ
  have : ContinuousSMul (stabilizer G x) (EuclideanSpace ℝ (Fin m)) :=
    continuousSMul_orthogonalMulAction ρ hρ
  rw [pointsOfType_eq_of_mem hx]
  exact ⟨_, hφ.isSubmanifoldAt_pointsOfType h0⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space G] [CompactSpace G]
  [FiniteDimensional ℝ EM] [IM.Boundaryless] [IsManifold IM ∞ M] [SecondCountableTopology M]
  [LieGroup I ∞ G] in
include IM in
/-- The fixed point set of a smooth action is closed. -/
theorem isClosed_fixedPoints_of_contMDiffSMul : IsClosed (fixedPoints G M) := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := IM) ∞
  have h : fixedPoints G M = ⋂ g : G, {x : M | g • x = x} := by
    ext x
    simp
  rw [h]
  exact isClosed_iInter fun g ↦ isClosed_eq (continuous_const_smul g) continuous_id

/-- **The fixed point set of a smooth action is a submanifold** (T. tom Dieck, *Transformation
Groups*, p. 42, after Proposition I.5.13). -/
theorem isSmoothSubmanifold_fixedPoints : IsSmoothSubmanifold IM (fixedPoints G M) := by
  have h : fixedPoints G M = pointsOfType G (⊤ : Subgroup G) := by
    ext x
    rw [MulAction.mem_fixedPoints]
    constructor
    · intro hx
      exact congrArg OrbitType.mk ((Subgroup.eq_top_iff' _).2 hx)
    · intro hx g
      obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 hx.symm
      have ht : stabilizer G x = ⊤ := by
        rw [← ha, ← MonoidHom.range_eq_map]
        exact MonoidHom.range_eq_top.2 (MulAut.conj a).surjective
      exact mem_stabilizer_iff.1 (ht ▸ Subgroup.mem_top g)
  rw [h]
  exact isSmoothSubmanifold_pointsOfType I IM ⊤

end TopComb
