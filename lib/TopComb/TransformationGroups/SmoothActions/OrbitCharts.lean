module

public import TauCeti.Geometry.Manifold.Immersion.Differential
public import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
public import TopComb.TransformationGroups.SmoothActions.OrbitBundle
public import TopComb.TransformationGroups.SmoothActions.Strata

/-!
# Orbit charts of invariant subsets

Let the compact Lie group `G` act smoothly on `M`, let `A` be an invariant subset of `M`, let `H` be
a closed subgroup of `G`, and `F` a vector space. An *orbit chart* of `A` is an equivariant map
`G ⧸ H × F → A`, `G` acting trivially on `F`, that is an open embedding into the space `A` and an
immersion into the manifold `M`. If orbit charts cover `A`, then `A` is a submanifold of `M`, the
space `A/G` is a smooth manifold and `A → A/G` is a smooth fibre bundle with fibre `G ⧸ H`.

* `IsOrbitChart I IM hH F A ψ`: orbit charts;
* `isOrbitAtlas_orbitCharts`: if the orbit charts cover `A`, then they form an atlas in the sense of
  `IsOrbitAtlas`; `isSmoothEmbedding_subtype_val_of_orbitCharts`: the inclusion of `A` with this
  smooth structure into `M` is a smooth embedding;
* `orbitImage A`, `orbitProjection A`: the image of `A` in the orbit space `M/G` and the restriction
  of `M → M/G`; `isOrbitProjection_orbitProjection`;
* `TwistedProduct.fixedInclusion`: for a representation `V` of `H` the map
  `(G ⧸ H) × F → G ×_H V`, `(g H, v) ↦ [g, L v]`, where `L` identifies `F` with `V^H`; its
  composition with a smooth tube is an embedding and an immersion
  (`IsSmoothTube.isEmbedding_comp_fixedInclusion`, `IsSmoothTube.isImmersion_comp_fixedInclusion`).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function Manifold Module TauCeti

open scoped ContDiff Manifold

namespace TopComb

open TwistedProduct

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]
  {H : Subgroup G}

/-! ### Orbit charts -/

section Charts

variable [I.Boundaryless] (hH : IsClosed (H : Set G))
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [MulAction G M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An orbit chart of the invariant subset `A` of `M`: an equivariant map `ψ : G ⧸ H × F → A` that
is an open embedding into `A` and an immersion into `M`. -/
structure IsOrbitChart (A : SubMulAction G M) (ψ : (G ⧸ H) × F → A) : Prop where
  /-- The map is equivariant. -/
  apply_smul (g : G) (n : G ⧸ H) (v : F) : ψ (g • n, v) = g • ψ (n, v)
  /-- The map is an open embedding. -/
  isOpenEmbedding : IsOpenEmbedding ψ
  /-- The map is an immersion into `M`. -/
  isImmersion :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
    IsImmersion (𝓘(ℝ, Subgroup.QuotientModelSpace I H).prod 𝓘(ℝ, F)) IM ∞
      (Subtype.val ∘ ψ : (G ⧸ H) × F → M)

variable {A : SubMulAction G M}

/-- **The atlas of the orbit charts.** If the orbit charts cover `A`, then they form an atlas of an
orbit bundle: the changes of coordinates are smooth. -/
theorem isOrbitAtlas_orbitCharts
    (hA : ∀ a : A, ∃ ψ, IsOrbitChart I hH IM F A ψ ∧ a ∈ range ψ) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
    IsOrbitAtlas 𝓘(ℝ, Subgroup.QuotientModelSpace I H) G
      (fun j : {ψ // IsOrbitChart I hH IM F A ψ} ↦ j.1) :=
  letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
  { isOpenEmbedding := fun j ↦ j.2.isOpenEmbedding
    apply_smul := fun j ↦ j.2.apply_smul
    cover := fun a ↦ by
      obtain ⟨ψ, hψ, p, hp⟩ := hA a
      exact ⟨⟨ψ, hψ⟩, p, hp⟩
    exists_transition := exists_contMDiffAt_transition_of_isImmersion
      (φ := fun j : {ψ // IsOrbitChart I hH IM F A ψ} ↦ j.1)
      (fun j ↦ j.2.isOpenEmbedding) fun j ↦ j.2.isImmersion }

/-- If the orbit charts cover `A`, then the inclusion of `A`, with the smooth structure given by
these charts, into `M` is a smooth embedding: `A` is a submanifold of `M`. -/
theorem isSmoothEmbedding_subtype_val_of_orbitCharts [FiniteDimensional ℝ EM]
    (hA : ∀ a : A, ∃ ψ, IsOrbitChart I hH IM F A ψ ∧ a ∈ range ψ) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
    letI := (isOrbitAtlas_orbitCharts I hH IM F hA).totalChartedSpace
    IsSmoothEmbedding (𝓘(ℝ, Subgroup.QuotientModelSpace I H).prod 𝓘(ℝ, F)) IM ∞
      (Subtype.val : A → M) := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hH
  have := Subgroup.isManifold_quotientOfIsClosed (I := I) hH
  have h := isOrbitAtlas_orbitCharts I hH IM F hA
  let _ := h.totalChartedSpace
  have := h.isManifold_total
  refine ⟨TauCeti.isImmersion_iff_forall_isImmersionAt.2 fun a ↦ ?_, IsEmbedding.subtypeVal⟩
  obtain ⟨j, p, rfl⟩ := h.cover a
  exact (isImmersionAt_comp_isLocalDiffeomorphAt_iff (h.isLocalDiffeomorph_total j p)).1
    (j.2.isImmersion.isImmersionAt p)

end Charts

/-! ### Orbit spaces of invariant subsets -/

section OrbitSpace

variable {G' M : Type*} [Group G'] [TopologicalSpace M] [MulAction G' M] (A : SubMulAction G' M)

/-- The image of the invariant subset `A` of `M` in the orbit space `M/G`. -/
def orbitImage : Set (orbitRel.Quotient G' M) :=
  Quotient.mk (orbitRel G' M) '' (A : Set M)

/-- The restriction `A → A/G ⊆ M/G` of the orbit map of `M`. -/
def orbitProjection (a : A) : orbitImage A :=
  ⟨Quotient.mk (orbitRel G' M) a, mem_image_of_mem _ a.2⟩

/-- The restriction of the orbit map of `M` to an invariant subset is the orbit map of this
subset. -/
theorem isOrbitProjection_orbitProjection [ContinuousConstSMul G' M] :
    IsOrbitProjection G' (orbitProjection A) := by
  have heq (a b : A) : orbitProjection A a = orbitProjection A b ↔ ∃ g : G', g • a = b := by
    rw [eq_comm]
    refine Subtype.ext_iff.trans (Quotient.eq.trans (orbitRel_apply.trans ?_))
    exact exists_congr fun g ↦ (Subtype.ext_iff (a1 := g • a) (a2 := b)).symm
  refine ⟨⟨?_, ?_, fun U hU ↦ ?_⟩, heq⟩
  · rintro ⟨_, a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩
  · exact (continuous_quotient_mk'.comp continuous_subtype_val).subtype_mk _
  · obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hU
    refine isOpen_induced_iff.2 ⟨Quotient.mk (orbitRel G' M) '' O,
      isOpenMap_quotient_mk'_mul O hO, ?_⟩
    ext b
    constructor
    · rintro ⟨o, ho, hob⟩
      obtain ⟨_, a, ha, rfl⟩ := b
      obtain ⟨g, hg⟩ := orbitRel_apply.1 (Quotient.exact hob)
      have hoA : o ∈ A := hg ▸ A.smul_mem g ha
      exact ⟨⟨o, hoA⟩, ho, Subtype.ext hob⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, ha, rfl⟩

end OrbitSpace

/-! ### The fixed vectors in a tube -/

section Tubes

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [DistribMulAction H V] [SMulCommClass H ℝ V]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : F ≃L[ℝ] fixedVectorSubspace H V)

/-- For a representation `V` of the subgroup `H` of `G` and an identification `L` of `F` with the
subspace `V^H` of the fixed vectors, the map `(G ⧸ H) × F → G ×_H V`, `(g H, v) ↦ [g, L v]`. -/
def TwistedProduct.fixedInclusion (p : (G ⧸ H) × F) : TwistedProduct H V :=
  mk p.1.out (L p.2)

omit [TopologicalSpace G] in
/-- The map `(G ⧸ H) × F → G ×_H V` sends `(g H, v)` to `[g, L v]`. -/
theorem TwistedProduct.fixedInclusion_mk (g : G) (v : F) :
    fixedInclusion L ((g : G ⧸ H), v) = mk g (L v : V) := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H g
  exact mk_eq_mk_iff.2 ⟨h⁻¹, by rw [hh]; simp, ((L v).2 _).symm⟩

omit [TopologicalSpace G] in
/-- The map `(G ⧸ H) × F → G ×_H V` is equivariant. -/
theorem TwistedProduct.fixedInclusion_smul (g : G) (n : G ⧸ H) (v : F) :
    (fixedInclusion L (g • n, v) : TwistedProduct H V) = g • fixedInclusion L (n, v) := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective n
  rw [fixedInclusion_mk, smul_mk]
  exact fixedInclusion_mk L (g * a) v

variable (P : V →L[ℝ] fixedVectorSubspace H V) (hP : ∀ v : fixedVectorSubspace H V, P v = v)
  (hPH : ∀ (h : H) (v : V), P (h • v) = P v)

/-- For an invariant projection `P` of `V` onto `V^H`, the map `G ×_H V → (G ⧸ H) × F`,
`[g, v] ↦ (g H, L⁻¹ P v)`. -/
def TwistedProduct.fixedRetraction (z : TwistedProduct H V) : (G ⧸ H) × F :=
  (twistedProj z, L.symm (lift (fun _ v ↦ P v) (fun _ h v ↦ (hPH h v).symm) z))

omit [TopologicalSpace G] in
include hP in
/-- The map `G ×_H V → (G ⧸ H) × F` is a left inverse of `(G ⧸ H) × F → G ×_H V`. -/
theorem TwistedProduct.leftInverse_fixedRetraction :
    LeftInverse (fixedRetraction (G := G) L P hPH) (fixedInclusion L) := by
  rintro ⟨n, v⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective n
  rw [fixedInclusion_mk]
  refine Prod.ext (twistedProj_mk g _) ?_
  refine (congrArg L.symm ((lift_mk _ _ g _).trans (hP (L v)))).trans (L.symm_apply_apply v)

variable [I.Boundaryless] [T2Space G] [CompactSpace G]
  [FiniteDimensional ℝ V]
  {hH : IsClosed (H : Set G)} (hV : IsSmoothSubgroupAction I 𝓘(ℝ, V) V hH)

/-- The map `(G ⧸ H) × F → G ×_H V`, `(g H, v) ↦ [g, L v]`, is smooth. -/
theorem TwistedProduct.contMDiff_fixedInclusion :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
    letI := smoothChartedSpace I hV
    ContMDiff (𝓘(ℝ, Subgroup.QuotientModelSpace I H).prod 𝓘(ℝ, F))
      𝓘(ℝ, SmoothModelSpace I H V) ∞ (fixedInclusion L : (G ⧸ H) × F → TwistedProduct H V) := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hH
  let _ := smoothChartedSpace I hV
  rintro ⟨n, v⟩
  obtain ⟨U, hU, hnU, s, hs, hsec⟩ :=
    (Subgroup.isSubmersion_quotientMk (I := I) hH).exists_contMDiffOn_section_of_surjective
      QuotientGroup.mk_surjective n
  have hL : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ (fun v : F ↦ (L v : V)) :=
    ((fixedVectorSubspace H V).subtypeL.comp (L : F →L[ℝ] fixedVectorSubspace H V)).contMDiff
  have h1 : ContMDiffOn (𝓘(ℝ, Subgroup.QuotientModelSpace I H).prod 𝓘(ℝ, F))
      𝓘(ℝ, SmoothModelSpace I H V) ∞
      (fun p : (G ⧸ H) × F ↦ (mk (s p.1) (L p.2 : V) : TwistedProduct H V)) (U ×ˢ univ) :=
    (contMDiff_mk' I hV).comp_contMDiffOn
      ((hs.comp contMDiffOn_fst fun _ h ↦ (mem_prod.1 h).1).prodMk
        (hL.comp contMDiff_snd).contMDiffOn)
  have hmem : U ×ˢ univ ∈ 𝓝 (n, v) := (hU.prod isOpen_univ).mem_nhds ⟨hnU, mem_univ _⟩
  refine (h1.contMDiffAt hmem).congr_of_eventuallyEq ?_
  filter_upwards [hmem] with p hp
  have h2 := fixedInclusion_mk (V := V) L (s p.1) p.2
  rwa [hsec p.1 hp.1] at h2

/-- The map `G ×_H V → (G ⧸ H) × F`, `[g, v] ↦ (g H, L⁻¹ P v)`, is smooth. -/
theorem TwistedProduct.contMDiff_fixedRetraction :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
    letI := smoothChartedSpace I hV
    ContMDiff 𝓘(ℝ, SmoothModelSpace I H V)
      (𝓘(ℝ, Subgroup.QuotientModelSpace I H).prod 𝓘(ℝ, F)) ∞
      (fixedRetraction (G := G) L P hPH) := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hH
  let _ := smoothChartedSpace I hV
  refine (isSubmersion_twistedProj I hV).contMDiff.prodMk ((contMDiff_iff_comp_mk' I hV).2 ?_)
  simp only [lift_mk]
  exact ((L.symm : fixedVectorSubspace H V →L[ℝ] F).comp P).contMDiff.comp contMDiff_snd

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [MulAction G M]
  {I hV} {φ : TwistedProduct H V → M}

include hP hPH

omit [FiniteDimensional ℝ EM] [IM.Boundaryless] [IsManifold IM ∞ M] in
/-- The composition of a smooth tube with `(g H, v) ↦ [g, L v]` is a topological embedding. -/
theorem IsSmoothTube.isEmbedding_comp_fixedInclusion (hφ : IsSmoothTube I IM hV φ) :
    IsEmbedding (φ ∘ fixedInclusion L) :=
  letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
  letI := smoothChartedSpace I hV
  hφ.isOpenEmbedding.isEmbedding.comp ((leftInverse_fixedRetraction L P hP hPH).isEmbedding
    (contMDiff_fixedRetraction I L P hPH hV).continuous
    (contMDiff_fixedInclusion I L hV).continuous)

/-- The composition of a smooth tube with `(g H, v) ↦ [g, L v]` is an immersion. -/
theorem IsSmoothTube.isImmersion_comp_fixedInclusion (hφ : IsSmoothTube I IM hV φ) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
    IsImmersion (𝓘(ℝ, Subgroup.QuotientModelSpace I H).prod 𝓘(ℝ, F)) IM ∞
      (φ ∘ fixedInclusion L) := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hH
  have := Subgroup.isManifold_quotientOfIsClosed (I := I) hH
  let _ := smoothChartedSpace I hV
  have hι := contMDiff_fixedInclusion I L hV
  refine TauCeti.isImmersion_iff_forall_isImmersionAt.2 fun p ↦ ?_
  have hp := hφ.isLocalDiffeomorph (fixedInclusion L p)
  refine (hφ.contMDiff.comp hι).contMDiffOn.isImmersionAt_of_comp_eventuallyEq_id isOpen_univ
    (mem_univ p) (g := fixedRetraction L P hPH ∘ hp.localInverse) (by simp) ?_ ?_
  · exact ((contMDiff_fixedRetraction I L P hPH hV _).comp _
      hp.contMDiffAt_localInverse).mdifferentiableAt (by simp)
  · filter_upwards [hι.continuous.continuousAt.eventually
      hp.localInverse_eventuallyEq_left] with u hu
    have hu' : hp.localInverse (φ (fixedInclusion L u)) = fixedInclusion L u := hu
    exact (congrArg (fixedRetraction L P hPH) hu').trans
      (leftInverse_fixedRetraction L P hP hPH u)

end Tubes

end TopComb
