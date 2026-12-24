module

public import TauCeti.Geometry.Lie.Subgroup.Quotient
public import TauCeti.Geometry.Lie.AutomaticSmoothness
public import TauCeti.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import TauCeti.Geometry.Manifold.Submersion.Basic
public import TauCeti.Geometry.Manifold.Submersion.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.Submersion.Split
public import TauCeti.Topology.Algebra.ProperAction.Basic
public import TopComb.TransformationGroups.InductionFormulas

/-!
# The smooth structure on a twisted product `G ×_H S`

Let `H` be a closed subgroup of a compact Lie group `G`, and let `H` act smoothly on a boundaryless
Hausdorff manifold `S`. The action of `H` on `G × S` is free, proper and smooth, so by the quotient
manifold theorem (`ProperSMul.orbitRelQuotientChartedSpace`) `G ×_H S` is a smooth manifold of
dimension `dim G + dim S - dim H` for which `G × S → G ×_H S` is a submersion (T. tom Dieck,
*Transformation Groups*, p. 40, after Proposition I.5.2).

* `subgroupChartedSpace`: the charts of a closed subgroup, from the closed-subgroup theorem;
* `IsSmoothSubgroupAction`: a closed subgroup acts smoothly on a manifold;
  `isSmoothSubgroupAction_linear`: representations are smooth;
  `isSmoothSubgroupAction_restrict`: so are restrictions of smooth actions of `G`;
* `TwistedProduct.smoothChartedSpace`, `TwistedProduct.isManifold_smooth`: the smooth structure;
* `TwistedProduct.isSubmersion_mk'`, `TwistedProduct.contMDiff_iff_comp_mk'`: the class map is a
  submersion, and smoothness of maps out of `G ×_H S` is tested on `G × S`;
* `TwistedProduct.contMDiffSMul_smooth`: the action of `G` on `G ×_H S` is smooth;
* `TwistedProduct.isSubmersion_twistedProj`: the projection
  `G ×_H S → G ⧸ H` is a smooth submersion;
* `TwistedProduct.finrank_smoothModelSpace_add`: the dimension.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function Manifold Module TauCeti

open scoped ContDiff Manifold

namespace TopComb

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G] [T2Space G]
  {H : Subgroup G}

/-! ### Smooth actions of closed subgroups -/

section Subgroup

variable (H) in
/-- The model space of a closed subgroup `H` of the Lie group `G`: the Lie algebra of `H`, a
subspace of the Lie algebra of `G`. -/
abbrev SubgroupModelSpace : Type _ := (Lie.lieSubalgebraOfSubgroup (I := I) H).toSubmodule

/-- The charts of a closed subgroup of a Lie group, chosen by the closed-subgroup theorem. -/
@[instance_reducible]
def subgroupChartedSpace (hH : IsClosed (H : Set G)) :
    ChartedSpace (SubgroupModelSpace I H) H :=
  (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hH).chartedSpace

/-- A closed subgroup is a Lie group for the charts `subgroupChartedSpace`. -/
theorem lieGroup_subgroupChartedSpace (hH : IsClosed (H : Set G)) :
    letI := subgroupChartedSpace I hH
    LieGroup 𝓘(ℝ, SubgroupModelSpace I H) ∞ H :=
  (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hH).lieGroup

/-- The inclusion of a closed subgroup is smooth. -/
theorem contMDiff_subgroup_val (hH : IsClosed (H : Set G)) :
    letI := subgroupChartedSpace I hH
    ContMDiff 𝓘(ℝ, SubgroupModelSpace I H) I ∞ (fun h : H ↦ (h : G)) :=
  (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hH).contMDiff_subtypeVal

variable {ES : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES]
  {HS : Type*} [TopologicalSpace HS] (IS : ModelWithCorners ℝ ES HS)
  (S : Type*) [TopologicalSpace S] [ChartedSpace HS S] [MulAction H S]

/-- The closed subgroup `H` of the Lie group `G` acts smoothly on the manifold `S`, for the smooth
structure of `H` as a closed subgroup. -/
def IsSmoothSubgroupAction (hH : IsClosed (H : Set G)) : Prop :=
  letI := subgroupChartedSpace I hH
  ContMDiffSMul 𝓘(ℝ, SubgroupModelSpace I H) IS ∞ H S

variable {IS S}

/-- A smooth action of `G`, restricted to a closed subgroup, is smooth. -/
theorem isSmoothSubgroupAction_restrict (hH : IsClosed (H : Set G)) {M : Type*}
    [TopologicalSpace M] [ChartedSpace HS M] [MulAction G M] [ContMDiffSMul I IS ∞ G M] :
    IsSmoothSubgroupAction I IS M hH :=
  letI := subgroupChartedSpace I hH
  { contMDiff_smul := (ContMDiffSMul.contMDiff_smul (I := I) (I' := IS) (G := G) (n := ∞)).comp
      (((contMDiff_subgroup_val I hH).comp contMDiff_fst).prodMk contMDiff_snd) }

/-- A finite-dimensional representation of a closed subgroup is a smooth action. -/
theorem isSmoothSubgroupAction_linear (hH : IsClosed (H : Set G)) (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [DistribMulAction H V]
    [SMulCommClass H ℝ V] [ContinuousSMul H V] :
    IsSmoothSubgroupAction I 𝓘(ℝ, V) V hH := by
  let _ := subgroupChartedSpace I hH
  have := lieGroup_subgroupChartedSpace I hH
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  -- The representation `H → GL(V)`, a continuous homomorphism of Lie groups.
  let L : H →* (V →L[ℝ] V) :=
    { toFun h := ⟨DistribSMul.toLinearMap ℝ V h, continuous_const_smul h⟩
      map_one' := by ext v; exact one_smul H v
      map_mul' h k := by ext v; exact mul_smul h k v }
  have hL : Continuous L := continuous_clm_apply.2 fun v ↦ continuous_id.smul continuous_const
  let U : H →* (V →L[ℝ] V)ˣ := L.toHomUnits
  have hU : Continuous U := by
    refine Units.continuous_iff.2 ⟨hL, ?_⟩
    have : (fun h ↦ ((U h)⁻¹ : (V →L[ℝ] V)ˣ).val) = fun h : H ↦ L h⁻¹ := by
      funext h
      rw [← map_inv]
      rfl
    exact this ▸ hL.comp continuous_inv
  have hs : ContMDiff 𝓘(ℝ, SubgroupModelSpace I H) 𝓘(ℝ, V →L[ℝ] V) ∞ L :=
    Units.contMDiff_val.comp (Lie.contMDiff_of_continuous_monoidHom (I' := 𝓘(ℝ, V →L[ℝ] V)) U hU)
  exact ⟨(hs.comp contMDiff_fst).clm_apply contMDiff_snd⟩

end Subgroup

/-! ### The smooth structure -/

namespace TwistedProduct

variable [I.Boundaryless] [CompactSpace G]
  {ES : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [FiniteDimensional ℝ ES]
  {HS : Type*} [TopologicalSpace HS] {IS : ModelWithCorners ℝ ES HS} [IS.Boundaryless]
  {S : Type*} [TopologicalSpace S] [ChartedSpace HS S] [IsManifold IS ∞ S] [T2Space S]
  [MulAction H S] {hH : IsClosed (H : Set G)}

variable (H ES) in
/-- The model space `ℝ^d` of `G ×_H S`, where `d = dim G + dim S - dim H`. -/
abbrev SmoothModelSpace : Type :=
  ProperSMul.QuotientModelSpace (SubgroupModelSpace I H) (E × ES)

omit [I.Boundaryless] [CompactSpace G] [IS.Boundaryless] [FiniteDimensional ℝ ES] [T2Space S]
  [IsManifold IS ∞ S] in
/-- The action of `H` on `G × S` with orbit space `G ×_H S` is smooth. -/
theorem contMDiffSMul_prod (hS : IsSmoothSubgroupAction I IS S hH) :
    letI := subgroupChartedSpace I hH
    ContMDiffSMul 𝓘(ℝ, SubgroupModelSpace I H) (I.prod IS) ∞ H (G × S) := by
  let _ := subgroupChartedSpace I hH
  have : ContMDiffSMul 𝓘(ℝ, SubgroupModelSpace I H) IS ∞ H S := hS
  exact ⟨(((contMDiff_subgroup_val I hH).comp contMDiff_fst).mul
    (contMDiff_fst.comp contMDiff_snd)).prodMk
      ((ContMDiffSMul.contMDiff_smul (I := 𝓘(ℝ, SubgroupModelSpace I H)) (I' := IS) (n := ∞)).comp
        (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd)))⟩

omit [IS.Boundaryless] [FiniteDimensional ℝ ES] [IsManifold IS ∞ S] [I.Boundaryless] in
/-- The action of `H` on `G × S` with orbit space `G ×_H S` is proper. -/
theorem properSMul_prod (hS : IsSmoothSubgroupAction I IS S hH) :
    ProperSMul H (G × S) := by
  let _ := subgroupChartedSpace I hH
  have := contMDiffSMul_prod I hS
  have : ContinuousSMul H (G × S) :=
    ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, SubgroupModelSpace I H)) (I' := I.prod IS) ∞
  have : CompactSpace H := isCompact_iff_compactSpace.1 hH.isCompact
  exact properSMul_of_compactSpace H (G × S)

/-- The action of `H` on `G × S` with orbit space `G ×_H S` is free. -/
instance isCancelSMul_prod : IsCancelSMul H (G × S) :=
  ⟨fun _ _ _ hx ↦ Subtype.ext (mul_right_cancel (congrArg Prod.fst hx))⟩

/-- **The smooth structure of `G ×_H S`** for a smooth action of the closed subgroup `H` of a
compact Lie group `G` on a boundaryless Hausdorff manifold `S`: the charts of the quotient manifold
theorem for the free proper smooth action of `H` on `G × S`. -/
@[instance_reducible]
def smoothChartedSpace (hS : IsSmoothSubgroupAction I IS S hH) :
    ChartedSpace (SmoothModelSpace I H ES) (TwistedProduct H S) :=
  letI := subgroupChartedSpace I hH
  haveI := lieGroup_subgroupChartedSpace I hH
  haveI := contMDiffSMul_prod I hS
  haveI := properSMul_prod I hS
  ProperSMul.orbitRelQuotientChartedSpace 𝓘(ℝ, SubgroupModelSpace I H) H (I.prod IS) (G × S)

/-- `G ×_H S` is a smooth manifold. -/
theorem isManifold_smooth (hS : IsSmoothSubgroupAction I IS S hH) :
    letI := smoothChartedSpace I hS
    IsManifold 𝓘(ℝ, SmoothModelSpace I H ES) ∞ (TwistedProduct H S) :=
  letI := subgroupChartedSpace I hH
  haveI := lieGroup_subgroupChartedSpace I hH
  haveI := contMDiffSMul_prod I hS
  haveI := properSMul_prod I hS
  letI := ProperSMul.orbitRelQuotientChartedSpace 𝓘(ℝ, SubgroupModelSpace I H) H (I.prod IS)
    (G × S)
  ProperSMul.instIsManifoldOrbitRelQuotient (I := 𝓘(ℝ, SubgroupModelSpace I H)) (G := H)
    (I' := I.prod IS) (M := G × S)

omit [IS.Boundaryless] [FiniteDimensional ℝ ES] [IsManifold IS ∞ S] [I.Boundaryless] in
/-- `G ×_H S` is Hausdorff. -/
theorem t2Space_smooth (hS : IsSmoothSubgroupAction I IS S hH) : T2Space (TwistedProduct H S) :=
  haveI := properSMul_prod I hS
  inferInstanceAs (T2Space (Quotient (orbitRel H (G × S))))

/-- The class map `G × S → G ×_H S`, `(g, s) ↦ [g, s]`, is a submersion. -/
theorem isSubmersion_mk' (hS : IsSmoothSubgroupAction I IS S hH) :
    letI := smoothChartedSpace I hS
    IsSubmersion (I.prod IS) 𝓘(ℝ, SmoothModelSpace I H ES) ∞
      (mk' : G × S → TwistedProduct H S) := by
  let _ := subgroupChartedSpace I hH
  have := lieGroup_subgroupChartedSpace I hH
  have := contMDiffSMul_prod I hS
  have := properSMul_prod I hS
  let _ := smoothChartedSpace I hS
  have := isManifold_smooth I hS
  let q : G × S → TwistedProduct H S := Quotient.mk (orbitRel H (G × S))
  have hq : IsSubmersion (I.prod IS) 𝓘(ℝ, SmoothModelSpace I H ES) ∞ q :=
    ProperSMul.isSubmersion_quotientMk (I := 𝓘(ℝ, SubgroupModelSpace I H)) (G := H)
      (I' := I.prod IS) (M := G × S)
  let e : (G × S) ≃ₘ^∞⟮I.prod IS, I.prod IS⟯ (G × S) :=
    (Lie.invDiffeomorph I ∞ G).prodCongr (Diffeomorph.refl IS S ∞)
  have hmk : (mk' : G × S → TwistedProduct H S) = q ∘ e := by
    funext p
    change mk p.1 p.2 = q (Lie.invDiffeomorph I ∞ G p.1, p.2)
    rw [Lie.invDiffeomorph_apply]
    rfl
  rw [hmk]
  exact (isSubmersionOfComplement_iff.2 fun p ↦
    (e.isLocalDiffeomorph p).isSubmersionAtOfComplement_comp
      (isSubmersionOfComplement_iff.1 hq.isSubmersionOfComplement_complement _)).isSubmersion

/-- The class map `G × S → G ×_H S` is smooth. -/
theorem contMDiff_mk' (hS : IsSmoothSubgroupAction I IS S hH) :
    letI := smoothChartedSpace I hS
    ContMDiff (I.prod IS) 𝓘(ℝ, SmoothModelSpace I H ES) ∞ (mk' : G × S → TwistedProduct H S) :=
  letI := smoothChartedSpace I hS
  (isSubmersion_mk' I hS).contMDiff

omit [IS.Boundaryless] [FiniteDimensional ℝ ES] [IsManifold IS ∞ S] [T2Space S] [CompactSpace G]
  [I.Boundaryless] [LieGroup I ∞ G] [T2Space G] [FiniteDimensional ℝ E] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [TopologicalSpace HG] [ChartedSpace HG G] [NormedAddCommGroup ES]
  [NormedSpace ℝ ES] [TopologicalSpace HS] [ChartedSpace HS S] [TopologicalSpace S]
  [TopologicalSpace G] in
/-- The class map `G × S → G ×_H S` is surjective. -/
theorem mk'_surjective : Surjective (mk' : G × S → TwistedProduct H S) := fun z ↦ by
  obtain ⟨g, s, rfl⟩ := mk_surjective z
  exact ⟨(g, s), rfl⟩

section MapsOut

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

/-- A map out of `G ×_H S` is smooth exactly when its composite with `G × S → G ×_H S` is. -/
theorem contMDiff_iff_comp_mk' (hS : IsSmoothSubgroupAction I IS S hH)
    {f : TwistedProduct H S → N} :
    letI := smoothChartedSpace I hS
    ContMDiff 𝓘(ℝ, SmoothModelSpace I H ES) IN ∞ f ↔
      ContMDiff (I.prod IS) IN ∞ (fun p : G × S ↦ f (mk p.1 p.2)) := by
  let _ := smoothChartedSpace I hS
  have := isManifold_smooth I hS
  exact ((isSubmersion_mk' I hS).contMDiff_comp_iff mk'_surjective le_rfl).symm

end MapsOut

/-- **`G` acts smoothly on `G ×_H S`** by `g [g', s] = [g g', s]`. -/
theorem contMDiffSMul_smooth (hS : IsSmoothSubgroupAction I IS S hH) :
    letI := smoothChartedSpace I hS
    ContMDiffSMul I 𝓘(ℝ, SmoothModelSpace I H ES) ∞ G (TwistedProduct H S) := by
  let _ := smoothChartedSpace I hS
  have := isManifold_smooth I hS
  have hπ := isSubmersion_mk' I hS
  refine ⟨((IsSubmersion.id.prodMap hπ).contMDiff_comp_iff
    (surjective_id.prodMap mk'_surjective) le_rfl).1 ?_⟩
  have hcomp : (fun p : G × TwistedProduct H S ↦ p.1 • p.2) ∘ Prod.map id mk' =
      (mk' : G × S → TwistedProduct H S) ∘ fun p : G × (G × S) ↦ (p.1 * p.2.1, p.2.2) := by
    funext p
    exact smul_mk p.1 p.2.1 p.2.2
  rw [hcomp]
  exact hπ.contMDiff.comp ((contMDiff_fst.mul (contMDiff_fst.comp contMDiff_snd)).prodMk
    (contMDiff_snd.comp contMDiff_snd))

omit [I.Boundaryless] [CompactSpace G] in
/-- The dimension of `G ×_H S`: `dim (G ×_H S) + dim H = dim G + dim S`. -/
theorem finrank_smoothModelSpace_add (hH : IsClosed (H : Set G)) :
    finrank ℝ (SmoothModelSpace I H ES) + finrank ℝ (SubgroupModelSpace I H) =
      finrank ℝ E + finrank ℝ ES := by
  have hle : finrank ℝ (SubgroupModelSpace I H) ≤ finrank ℝ E := by
    let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hH
    let _ := d.chartedSpace
    exact LinearMap.finrank_le_finrank_of_injective (f := (mfderiv 𝓘(ℝ, SubgroupModelSpace I H) I
      (fun h : H ↦ (h : G)) 1).toLinearMap) (d.injective_mfderiv_subtypeVal 1)
  rw [finrank_euclideanSpace_fin, finrank_prod]
  omega

/-! ### The projection onto the homogeneous space, and equivariant maps -/

/-- **The projection `G ×_H S → G ⧸ H` is a smooth submersion.** -/
theorem isSubmersion_twistedProj (hS : IsSmoothSubgroupAction I IS S hH) :
    letI := smoothChartedSpace I hS
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
    IsSubmersion 𝓘(ℝ, SmoothModelSpace I H ES) 𝓘(ℝ, Subgroup.QuotientModelSpace I H) ∞
      (twistedProj : TwistedProduct H S → G ⧸ H) := by
  let _ := smoothChartedSpace I hS
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hH
  have := isManifold_smooth I hS
  have := Subgroup.isManifold_quotientOfIsClosed (I := I) hH
  have hπ := Subgroup.isSubmersion_quotientMk (I := I) hH
  have hcomp : twistedProj ∘ (mk' : G × S → TwistedProduct H S) =
      (QuotientGroup.mk : G → G ⧸ H) ∘ Prod.fst :=
    funext fun p ↦ twistedProj_mk p.1 p.2
  have hsm : ContMDiff 𝓘(ℝ, SmoothModelSpace I H ES) 𝓘(ℝ, Subgroup.QuotientModelSpace I H) ∞
      (twistedProj : TwistedProduct H S → G ⧸ H) := by
    refine (contMDiff_iff_comp_mk' I hS).2 ?_
    simp only [twistedProj_mk]
    exact hπ.contMDiff.comp contMDiff_fst
  refine (hsm.isSubmersionOfComplement_of_surjective_mfderiv (by simp) fun z ↦ ?_).isSubmersion
  obtain ⟨p, rfl⟩ := mk'_surjective z
  intro w
  obtain ⟨v, hv⟩ := hπ.surjective_mfderiv (by simp) p.1 w
  refine ⟨mfderiv (I.prod IS) 𝓘(ℝ, SmoothModelSpace I H ES) mk' p (v, 0), ?_⟩
  have h1 := mfderiv_comp_apply p (hsm.mdifferentiable (by simp) _)
    ((contMDiff_mk' I hS).mdifferentiable (by simp) p) (v, 0)
  have h2 := mfderiv_comp_apply p (hπ.contMDiff.mdifferentiable (by simp) _)
    (mdifferentiableAt_fst (I := I) (I' := IS)) (v, 0)
  rw [hcomp] at h1
  rw [mfderiv_fst] at h2
  exact h1.symm.trans (h2.trans hv)

section Map

variable {ET : Type*} [NormedAddCommGroup ET] [NormedSpace ℝ ET] [FiniteDimensional ℝ ET]
  {HT : Type*} [TopologicalSpace HT] {IT : ModelWithCorners ℝ ET HT} [IT.Boundaryless]
  {T : Type*} [TopologicalSpace T] [ChartedSpace HT T] [IsManifold IT ∞ T] [T2Space T]
  [MulAction H T]

/-- An equivariant smooth map `S → T` induces a smooth map `G ×_H S → G ×_H T`. -/
theorem contMDiff_map (hS : IsSmoothSubgroupAction I IS S hH)
    (hT : IsSmoothSubgroupAction I IT T hH) {f : S → T} (hf : ContMDiff IS IT ∞ f)
    (hequi : ∀ (h : H) (s : S), f (h • s) = h • f s) :
    letI := smoothChartedSpace I hS
    letI := smoothChartedSpace I hT
    ContMDiff 𝓘(ℝ, SmoothModelSpace I H ES) 𝓘(ℝ, SmoothModelSpace I H ET) ∞
      (map f hequi : TwistedProduct H S → TwistedProduct H T) := by
  let _ := smoothChartedSpace I hS
  let _ := smoothChartedSpace I hT
  refine (contMDiff_iff_comp_mk' I hS).2 ?_
  simp only [map_mk]
  exact (contMDiff_mk' I hT).comp (contMDiff_fst.prodMk (hf.comp contMDiff_snd))

end Map

end TwistedProduct

end TopComb
