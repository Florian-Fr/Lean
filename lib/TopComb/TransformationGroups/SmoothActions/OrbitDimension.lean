module

public import TopComb.TransformationGroups.SmoothActions.TwistedManifold
public import TopComb.TransformationGroups.SmoothActions.Orbits
public import TopComb.TransformationGroups.PrincipalOrbit

/-!
# Dimensions of orbits

For a smooth action of a compact Lie group `G` with connected orbit space, an orbit is singular if
its dimension is smaller than the dimension of the principal orbits (T. tom Dieck, *Transformation
Groups*, p. 43). The library's `IsSingularOrbit` asks instead that a principal isotropy group `P`
contained in `G_x` has infinite index in `G_x`. This file shows that the two notions agree.

* `finrank_eq_of_continuousMulEquiv`: isomorphic Lie groups have the same dimension;
* `finiteIndex_iff_finrank_quotientModelSpace_eq_zero`: a closed subgroup `P` of a compact Lie group
  `K` has finite index exactly when `dim K ⧸ P = 0`;
* `finiteIndex_subgroupOf_iff_finrank_eq`: closed subgroups `P ≤ K` of a compact Lie group have the
  same dimension exactly when `P` has finite index in `K`;
* `isSingularOrbit_iff_finrank_lt`: the orbit of `x` is singular exactly when
  `dim G ⧸ G_x < dim G ⧸ G_y` for a principal orbit `G y`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function Manifold Module TauCeti

open scoped ContDiff Manifold

namespace TopComb

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

section Groups

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G] [T2Space G]

include I in
omit [T2Space G] in
/-- Lie groups that are isomorphic as topological groups have the same dimension, since continuous
homomorphisms of Lie groups are smooth. -/
theorem finrank_eq_of_continuousMulEquiv {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {HG' : Type*} [TopologicalSpace HG'] (I' : ModelWithCorners ℝ E' HG')
    {G' : Type*} [TopologicalSpace G'] [ChartedSpace HG' G'] [Group G'] [LieGroup I' ∞ G']
    (e : G ≃ₜ* G') : finrank ℝ E = finrank ℝ E' := by
  let Φ : G ≃ₘ^∞⟮I, I'⟯ G' :=
    { toEquiv := e.toEquiv
      contMDiff_toFun := Lie.contMDiff_of_continuous_monoidHom (I := I) (I' := I')
        (e : G →* G') e.continuous
      contMDiff_invFun := Lie.contMDiff_of_continuous_monoidHom (I := I') (I' := I)
        (e.symm : G' →* G) e.symm.continuous }
  exact ((Φ.isLocalDiffeomorph 1).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv.finrank_eq

variable [I.Boundaryless] [CompactSpace G]

omit [T2Space G] in
/-- A closed subgroup `P` of a compact Lie group `K` has finite index exactly when the homogeneous
space `K ⧸ P` has dimension `0`. -/
theorem finiteIndex_iff_finrank_quotientModelSpace_eq_zero {P : Subgroup G}
    (hP : IsClosed (P : Set G)) :
    P.FiniteIndex ↔ finrank ℝ (Subgroup.QuotientModelSpace I P) = 0 := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hP
  have hπ := Subgroup.isSubmersion_quotientMk (I := I) hP
  constructor
  · intro _
    have hopen : IsOpen (P : Set G) := P.isOpen_of_isClosed_of_finiteIndex hP
    -- `G → G ⧸ P` is constant near `1`, so its surjective differential there vanishes.
    have hconst : (QuotientGroup.mk : G → G ⧸ P) =ᶠ[𝓝 1] fun _ ↦ ((1 : G) : G ⧸ P) := by
      filter_upwards [hopen.mem_nhds P.one_mem] with g hg
      exact QuotientGroup.eq.2 (by simpa using P.inv_mem hg)
    have hs := hπ.surjective_mfderiv (by simp) 1
    have h0 : mfderiv I 𝓘(ℝ, Subgroup.QuotientModelSpace I P) (QuotientGroup.mk : G → G ⧸ P) 1 =
        (0 : E →L[ℝ] Subgroup.QuotientModelSpace I P) := by
      rw [hconst.mfderiv_eq, mfderiv_const]
      rfl
    have : Subsingleton (Subgroup.QuotientModelSpace I P) := ⟨fun v w ↦ by
      obtain ⟨a, ha⟩ := hs v
      obtain ⟨b, hb⟩ := hs w
      rw [h0] at ha hb
      exact ha.symm.trans hb⟩
    exact finrank_zero_of_subsingleton
  · intro h
    have : Subsingleton (Subgroup.QuotientModelSpace I P) := finrank_zero_iff.1 h
    have : DiscreteTopology (G ⧸ P) :=
      ChartedSpace.discreteTopology (Subgroup.QuotientModelSpace I P) (G ⧸ P)
    have : Finite (G ⧸ P) := finite_of_compact_of_discrete
    exact Subgroup.finiteIndex_of_finite_quotient

omit [I.Boundaryless] in
/-- **Dimensions of closed subgroups.** Let `P ≤ K` be closed subgroups of a compact Lie group. Then
`dim P ≤ dim K`, with equality exactly when `P` has finite index in `K`. -/
theorem finiteIndex_subgroupOf_iff_finrank_eq {P K : Subgroup G} (hP : IsClosed (P : Set G))
    (hK : IsClosed (K : Set G)) (hle : P ≤ K) :
    finrank ℝ (SubgroupModelSpace I P) ≤ finrank ℝ (SubgroupModelSpace I K) ∧
      ((P.subgroupOf K).FiniteIndex ↔
        finrank ℝ (SubgroupModelSpace I P) = finrank ℝ (SubgroupModelSpace I K)) := by
  let _ := subgroupChartedSpace I hK
  have := lieGroup_subgroupChartedSpace I hK
  let _ := subgroupChartedSpace I hP
  have := lieGroup_subgroupChartedSpace I hP
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.isCompact
  have hP' : IsClosed (P.subgroupOf K : Set K) := hP.preimage continuous_subtype_val
  let _ := subgroupChartedSpace 𝓘(ℝ, SubgroupModelSpace I K) hP'
  have := lieGroup_subgroupChartedSpace 𝓘(ℝ, SubgroupModelSpace I K) hP'
  let e : P.subgroupOf K ≃ₜ* P :=
    { Subgroup.subgroupOfEquivOfLe hle with
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have h1 := finrank_eq_of_continuousMulEquiv
    𝓘(ℝ, SubgroupModelSpace 𝓘(ℝ, SubgroupModelSpace I K) (P.subgroupOf K))
    𝓘(ℝ, SubgroupModelSpace I P) e
  have h2 : finrank ℝ (Subgroup.QuotientModelSpace 𝓘(ℝ, SubgroupModelSpace I K) (P.subgroupOf K)) +
      finrank ℝ (SubgroupModelSpace 𝓘(ℝ, SubgroupModelSpace I K) (P.subgroupOf K)) =
        finrank ℝ (SubgroupModelSpace I K) :=
    Subgroup.finrank_quotientModelSpace_add_finrank_lieSubalgebraOfSubgroup
      𝓘(ℝ, SubgroupModelSpace I K) (P.subgroupOf K) hP'
  refine ⟨by omega, ?_⟩
  rw [finiteIndex_iff_finrank_quotientModelSpace_eq_zero 𝓘(ℝ, SubgroupModelSpace I K) hP']
  omega

end Groups

section Orbits

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  [MulAction G M] [ContMDiffSMul I IM ∞ G M]

include IM

/-- **Singular orbits have smaller dimension.** Let the orbit of `y` be a principal orbit of the
smooth action of the compact Lie group `G` on `M`. The orbit of `x` is singular exactly when its
dimension `dim G ⧸ G_x` is smaller than the dimension `dim G ⧸ G_y` of the principal orbit
(T. tom Dieck, *Transformation Groups*, p. 43, uses this as the definition). -/
theorem isSingularOrbit_iff_finrank_lt {x y : M} (hy : IsPrincipalOrbit G y) :
    IsSingularOrbit G x ↔ finrank ℝ (Subgroup.QuotientModelSpace I (stabilizer G x)) <
      finrank ℝ (Subgroup.QuotientModelSpace I (stabilizer G y)) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hG : TopologicalGroup.IsFiniteDimRealLieGroup G := isFiniteDimRealLieGroup_of_lieGroup I G
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := IM) ∞
  -- A translate `g y` has its isotropy group in `G_x`.
  obtain ⟨g, hg⟩ : ∃ g : G, stabilizer G (g • y) ≤ stabilizer G x := by
    obtain ⟨g, hg⟩ := orbitType_mk_le_mk_iff.1 ((isPrincipalIsotropy_iff.1 hy).2 x)
    exact ⟨g, by rwa [stabilizer_smul_eq_stabilizer_map_conj]⟩
  have hgy : IsPrincipalIsotropy G M (stabilizer G (g • y)) :=
    (isPrincipalOrbit_iff_mem_pointsOfType hy).2 (orbitTypeOf_smul G g y)
  have hdim : finrank ℝ (Subgroup.QuotientModelSpace I (stabilizer G (g • y))) =
      finrank ℝ (Subgroup.QuotientModelSpace I (stabilizer G y)) := by
    rw [finrank_quotientModelSpace_stabilizer I IM, finrank_quotientModelSpace_stabilizer I IM,
      finrank_orbitTangent_fundamental_smul]
  have hcx := isClosed_stabilizer_of_contMDiffSMul I IM (G := G) x
  have hcy := isClosed_stabilizer_of_contMDiffSMul I IM (G := G) (g • y)
  obtain ⟨h1, h2⟩ := finiteIndex_subgroupOf_iff_finrank_eq I hcy hcx hg
  have h3 := Subgroup.finrank_quotientModelSpace_add_finrank_lieSubalgebraOfSubgroup I
    (stabilizer G x) hcx
  have h4 := Subgroup.finrank_quotientModelSpace_add_finrank_lieSubalgebraOfSubgroup I
    (stabilizer G (g • y)) hcy
  change _ + finrank ℝ (SubgroupModelSpace I (stabilizer G x)) = _ at h3
  change _ + finrank ℝ (SubgroupModelSpace I (stabilizer G (g • y))) = _ at h4
  rw [isSingularOrbit_iff hG hgy hg, h2, ← hdim]
  omega

include I

/-- Whether the orbit of `x` is singular depends only on the conjugacy class of `G_x`. -/
theorem IsSingularOrbit.of_mem_pointsOfType {x y : M} (hy : IsSingularOrbit G y)
    (hx : x ∈ pointsOfType G (stabilizer G y)) : IsSingularOrbit G x := by
  obtain ⟨z, hz⟩ : ∃ z : M, IsPrincipalOrbit G z := by
    obtain ⟨P, hP, -, -⟩ := hy
    obtain ⟨z, rfl⟩ := (isPrincipalIsotropy_iff.1 hP).1
    exact ⟨z, hP⟩
  obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.1 (hx : OrbitType.mk (stabilizer G x) = _)
  have hst : stabilizer G (g • x) = stabilizer G y := by
    rw [stabilizer_smul_eq_stabilizer_map_conj]
    exact hg
  rw [isSingularOrbit_iff_finrank_lt I IM hz] at hy ⊢
  rwa [← hst, finrank_quotientModelSpace_stabilizer I IM, finrank_orbitTangent_fundamental_smul,
    ← finrank_quotientModelSpace_stabilizer I IM] at hy

end Orbits

end TopComb
