module

public import TauCeti.Geometry.Lie.Subgroup.Quotient
public import TauCeti.Geometry.Lie.FundamentalVectorField.OrbitMap
public import TauCeti.Geometry.Manifold.Submersion.Basic
public import TauCeti.Geometry.Manifold.Immersion.Differential
public import TauCeti.Geometry.Lie.Subgroup.Stabilizer
public import TauCeti.Topology.Algebra.ConstMulAction
public import TopComb.TransformationGroups.Homogeneous

/-!
# Orbits of smooth actions of compact Lie groups are embedded submanifolds

Let a Lie group `G` act smoothly on a boundaryless Hausdorff manifold `M`, and let `x : M`. The
isotropy group `G_x` is closed, so `G ⧸ G_x` is a smooth manifold with a submersion from `G`
(`Subgroup.quotientChartedSpaceOfIsClosed`), and the orbit map `g ↦ g x` induces an injective
immersion `G ⧸ G_x → M`, `g G_x ↦ g x` (`isImmersion_ofQuotientStabilizer`): its differential is
injective, because the kernel of the differential of `G → M` at `g` contains the kernel of the
differential of `G → G ⧸ G_x`, and both have the dimension of `G_x`. For compact `G` it is a
smooth embedding (`isSmoothEmbedding_ofQuotientStabilizer`). This is Proposition I.5.4 of T. tom
Dieck, *Transformation Groups* (de Gruyter, 1987).

* `finrank_lieSubalgebraOfSubgroup_stabilizer`: the dimension of `G_x` is the dimension of the
  isotropy algebra of `x`;
* `finrank_orbitTangent_add_finrank_stabilizer`: `dim T_x(G x) + dim G_x = dim G`;
* `finrank_quotientModelSpace_stabilizer`: `dim G ⧸ G_x = dim T_x(G x)`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function Manifold Module TauCeti

open scoped ContDiff Manifold

namespace TopComb

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- The map `G ⧸ G_x → X`, `g G_x ↦ g x`, is equivariant with image the orbit of `x`. -/
theorem ofQuotientStabilizer_smul_and_range {G X : Type*} [Group G] [MulAction G X] (x : X) :
    (∀ (g : G) (q : G ⧸ stabilizer G x),
      ofQuotientStabilizer G x (g • q) = g • ofQuotientStabilizer G x q) ∧
      range (ofQuotientStabilizer G x) = orbit G x := by
  refine ⟨fun g q ↦ ofQuotientStabilizer_smul G x g q, ?_⟩
  ext y
  constructor
  · rintro ⟨q, rfl⟩
    exact ofQuotientStabilizer_mem_orbit G x q
  · rintro ⟨g, rfl⟩
    exact ⟨QuotientGroup.mk g, rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  [MulAction G M] [ContMDiffSMul I IM ∞ G M]

include I IM

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] [FiniteDimensional ℝ EM] [IM.Boundaryless]
  [IsManifold IM ∞ M] in
/-- The isotropy groups of a smooth action on a Hausdorff manifold are closed. -/
theorem isClosed_stabilizer_of_contMDiffSMul (x : M) :
    IsClosed (stabilizer G x : Set G) := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := IM) ∞
  exact isClosed_stabilizer (continuous_id.smul continuous_const)

/-- The Lie algebra of the isotropy group `G_x` has the dimension of the isotropy algebra of `x`,
the space of the `ξ` in the Lie algebra of `G` whose fundamental vector field vanishes at `x`. -/
theorem finrank_lieSubalgebraOfSubgroup_stabilizer (x : M) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    finrank ℝ (Lie.lieSubalgebraOfSubgroup (I := I) (stabilizer G x)).toSubmodule =
      finrank ℝ ((InfinitesimalAction.fundamental I G IM M).isotropy x) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have h := Lie.lieSubalgebraOfSubgroup_stabilizer (I := I) (I' := IM) (G := G) (M := M)
    BoundarylessManifold.isInteriorPoint x
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  have h' : (Lie.lieSubalgebraOfSubgroup (I := I) (stabilizer G x)).toSubmodule =
      ((InfinitesimalAction.fundamental I G IM M).isotropy x).toSubmodule.comap
        (e.toLinearEquiv : LeftInvariantDerivation I G →ₗ[ℝ] GroupLieAlgebra I G) := by
    rw [h]
    rfl
  rw [h', ← LinearEquiv.finrank_map_eq e.toLinearEquiv, Submodule.map_comap_eq_of_surjective]
  · rfl
  · exact e.toLinearEquiv.surjective

/-- The orbit tangent space at `x` and the isotropy group `G_x` have dimensions adding up to the
dimension of `G`. -/
theorem finrank_orbitTangent_add_finrank_stabilizer (x : M) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    finrank ℝ ((InfinitesimalAction.fundamental I G IM M).orbitTangent x) +
      finrank ℝ (Lie.lieSubalgebraOfSubgroup (I := I) (stabilizer G x)).toSubmodule =
        finrank ℝ E := by
  rw [finrank_lieSubalgebraOfSubgroup_stabilizer I IM x]
  exact InfinitesimalAction.finrank_orbitTangent_add_finrank_isotropy _ x

/-- The homogeneous space `G ⧸ G_x` has the dimension of the orbit tangent space at `x`. -/
theorem finrank_quotientModelSpace_stabilizer [I.Boundaryless] (x : M) :
    finrank ℝ (Subgroup.QuotientModelSpace I (stabilizer G x)) =
      finrank ℝ ((InfinitesimalAction.fundamental I G IM M).orbitTangent x) := by
  have h1 := finrank_orbitTangent_add_finrank_stabilizer I IM (G := G) x
  have h2 := Subgroup.finrank_quotientModelSpace_add_finrank_lieSubalgebraOfSubgroup I
    (stabilizer G x) (isClosed_stabilizer_of_contMDiffSMul I IM x)
  omega

variable [I.Boundaryless]

/-- **Orbits are immersed.** The map `G ⧸ G_x → M`, `g G_x ↦ g x`, is an immersion. -/
theorem isImmersion_ofQuotientStabilizer (x : M) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I
      (isClosed_stabilizer_of_contMDiffSMul I IM (G := G) x)
    IsImmersion 𝓘(ℝ, Subgroup.QuotientModelSpace I (stabilizer G x)) IM ∞
      (ofQuotientStabilizer G x) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have hcl := isClosed_stabilizer_of_contMDiffSMul I IM (G := G) x
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hcl
  have := Subgroup.isManifold_quotientOfIsClosed (I := I) hcl
  have hπ := Subgroup.isSubmersion_quotientMk (I := I) hcl
  have hcomp : ofQuotientStabilizer G x ∘ (QuotientGroup.mk : G → G ⧸ stabilizer G x) =
      fun g : G ↦ g • x := rfl
  have horb : ContMDiff I IM ∞ (fun g : G ↦ g • x) := ContMDiffSMul.contMDiff_smul_const x
  have hmap : ContMDiff 𝓘(ℝ, Subgroup.QuotientModelSpace I (stabilizer G x)) IM ∞
      (ofQuotientStabilizer G x) :=
    (hπ.contMDiff_comp_iff QuotientGroup.mk_surjective le_rfl).1 (hcomp ▸ horb)
  have hchain (g : G) (u : TangentSpace I g) : mfderiv I IM (fun g : G ↦ g • x) g u =
      mfderiv 𝓘(ℝ, Subgroup.QuotientModelSpace I (stabilizer G x)) IM (ofQuotientStabilizer G x)
        (g : G ⧸ stabilizer G x) (mfderiv I 𝓘(ℝ, Subgroup.QuotientModelSpace I (stabilizer G x))
          (QuotientGroup.mk : G → G ⧸ stabilizer G x) g u) :=
    mfderiv_comp_apply g (hmap.mdifferentiable (by simp) _)
      (hπ.contMDiff.mdifferentiable (by simp) g) u
  -- It suffices that the differentials at `g` of `G → M` and `G → G ⧸ G_x` have the same kernel.
  suffices hker : ∀ g : G, (mfderiv I IM (fun g : G ↦ g • x) g).ker =
      (mfderiv I 𝓘(ℝ, Subgroup.QuotientModelSpace I (stabilizer G x))
        (QuotientGroup.mk : G → G ⧸ stabilizer G x) g).ker by
    refine hmap.isImmersion_of_injective_mfderiv (by simp) fun q ↦ ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    obtain ⟨u, rfl⟩ := hπ.surjective_mfderiv (by simp) g v
    have hu : u ∈ (mfderiv I IM (fun g : G ↦ g • x) g).ker := (hchain g u).trans hv
    exact LinearMap.mem_ker.1 (hker g ▸ hu)
  intro g
  -- The kernel for `G → G ⧸ G_x` is contained in the kernel for `G → M`.
  have hle : (mfderiv I 𝓘(ℝ, Subgroup.QuotientModelSpace I (stabilizer G x))
      (QuotientGroup.mk : G → G ⧸ stabilizer G x) g).ker ≤
        (mfderiv I IM (fun g : G ↦ g • x) g).ker := by
    intro v hv
    exact (hchain g v).trans ((congrArg _ (LinearMap.mem_ker.1 hv)).trans (map_zero _))
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  -- Both kernels have the dimension of `G_x`.
  have h1 := LinearMap.finrank_range_add_finrank_ker
    (mfderiv I 𝓘(ℝ, Subgroup.QuotientModelSpace I (stabilizer G x))
      (QuotientGroup.mk : G → G ⧸ stabilizer G x) g).toLinearMap
  rw [LinearMap.range_eq_top.2 (hπ.surjective_mfderiv (by simp) g), finrank_top] at h1
  have h2 := LinearMap.finrank_range_add_finrank_ker
    (mfderiv I IM (fun g : G ↦ g • x) g).toLinearMap
  rw [finrank_range_mfderiv_smul_const] at h2
  have h3 := finrank_quotientModelSpace_stabilizer I IM (G := G) x
  have h4 : finrank ℝ (TangentSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I (stabilizer G x))
      (QuotientGroup.mk g : G ⧸ stabilizer G x)) =
        finrank ℝ (Subgroup.QuotientModelSpace I (stabilizer G x)) := rfl
  exact Nat.add_left_cancel (h1.trans h2.symm |>.trans (by rw [h4, h3]))

/-- **Orbits are embedded submanifolds** (T. tom Dieck, *Transformation Groups*, Proposition
I.5.4). For a smooth action of a compact Lie group `G` on a Hausdorff manifold `M`, the map
`G ⧸ G_x → M`, `g G_x ↦ g x`, is a smooth embedding. -/
theorem isSmoothEmbedding_ofQuotientStabilizer [CompactSpace G] (x : M) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I
      (isClosed_stabilizer_of_contMDiffSMul I IM (G := G) x)
    IsSmoothEmbedding 𝓘(ℝ, Subgroup.QuotientModelSpace I (stabilizer G x)) IM ∞
      (ofQuotientStabilizer G x) := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I
    (isClosed_stabilizer_of_contMDiffSMul I IM (G := G) x)
  have himm := isImmersion_ofQuotientStabilizer I IM (G := G) x
  exact ⟨himm, (himm.contMDiff.continuous.isClosedEmbedding
    (injective_ofQuotientStabilizer G x)).isEmbedding⟩

end TopComb
