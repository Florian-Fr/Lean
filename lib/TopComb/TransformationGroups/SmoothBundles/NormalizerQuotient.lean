module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.Extension
public import TopComb.LieGroups.Finiteness.QuotientLieGroup
public import TopComb.TransformationGroups.SmoothActions.TwistedManifold
public import TopComb.TransformationGroups.SmoothNormalBundles.StratumStructureGroup

/-!
# The Lie group `N(H)/H`

Let `H` be a closed subgroup of the compact Lie group `G`. The quotient `N(H)/H` of the normalizer
is a Lie group, and it acts smoothly on `G/H` by right translation (T. tom Dieck, *Transformation
Groups*, p. 71, where it is the structure group of the bundle of the points of one orbit type).

* `normalizerQuotientChartedSpace I hH`, `lieGroup_normalizerQuotient`: the Lie group `N(H)/H`, a
  case of `lieGroup_quotientOfIsClosed`;
* `contMDiffSMul_normalizerQuotient_coset`: `N(H)/H` acts smoothly on `G/H`;
* `isSmoothEmbedding_normalizerQuotientToCoset`: the inclusion `N(H)/H → G/H` is a smooth embedding.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function Manifold TauCeti Filter

open scoped ContDiff Manifold

namespace TopComb

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]

/-! ### Closed subgroups -/

/-- A closed subgroup of a Lie group is a smooth retract of a neighbourhood of each of its
points. -/
theorem exists_contMDiffAt_retraction_subgroup [I.Boundaryless] [T2Space G] {K : Subgroup G}
    (hK : IsClosed (K : Set G)) (k : K) :
    letI := subgroupChartedSpace I hK
    ∃ r : G → K, ContMDiffAt I 𝓘(ℝ, SubgroupModelSpace I K) ∞ r (k : G) ∧
      ∀ᶠ g in 𝓝 (k : G), ∀ k' : K, (k' : G) = g → r g = k' := by
  let _ := subgroupChartedSpace I hK
  have hemb : IsSmoothEmbedding 𝓘(ℝ, SubgroupModelSpace I K) I ∞ (fun n : K ↦ (n : G)) :=
    (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hK).isSmoothEmbedding_subtypeVal
  obtain ⟨V, hV, hkV, r, hr, hrk⟩ :=
    (hemb.isImmersion.isImmersionAt k).exists_contMDiffOn_retraction hemb.isEmbedding
  refine ⟨r, hr.contMDiffAt (hV.mem_nhds hkV), ?_⟩
  filter_upwards [hV.mem_nhds hkV] with g hg k' hk'
  subst hk'
  exact hrk k' hg

/-! ### The group `N(H)/H` -/

section Normalizer

variable [T2Space G] {H : Subgroup G}

include I in
omit [FiniteDimensional ℝ E] [T2Space G] in
/-- The normalizer of a closed subgroup of a Lie group is closed. -/
theorem isClosed_normalizer_of_lieGroup (hH : IsClosed (H : Set G)) :
    IsClosed (Subgroup.normalizer (H : Set G) : Set G) :=
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  Subgroup.isClosed_normalizer hH

omit [T2Space G] [ChartedSpace HG G] [LieGroup I ∞ G] [FiniteDimensional ℝ E] in
/-- A closed subgroup is a closed subgroup of its normalizer. -/
theorem isClosed_subgroupOf_normalizer (hH : IsClosed (H : Set G)) :
    IsClosed (H.subgroupOf (Subgroup.normalizer (H : Set G)) :
      Set (Subgroup.normalizer (H : Set G))) :=
  hH.preimage continuous_subtype_val

variable (H) in
/-- The model space of the Lie group `N(H)/H`. -/
abbrev NormalizerQuotientModelSpace (hH : IsClosed (H : Set G)) : Type :=
  letI := subgroupChartedSpace I (isClosed_normalizer_of_lieGroup I hH)
  haveI := lieGroup_subgroupChartedSpace I (isClosed_normalizer_of_lieGroup I hH)
  Subgroup.QuotientModelSpace 𝓘(ℝ, SubgroupModelSpace I (Subgroup.normalizer (H : Set G)))
    (H.subgroupOf (Subgroup.normalizer (H : Set G)))

/-- The smooth structure of `N(H)/H`, as the quotient of the Lie group `N(H)` by the closed normal
subgroup `H`. -/
@[instance_reducible]
def normalizerQuotientChartedSpace (hH : IsClosed (H : Set G)) :
    ChartedSpace (NormalizerQuotientModelSpace I H hH) (NormalizerQuotient H) :=
  letI := subgroupChartedSpace I (isClosed_normalizer_of_lieGroup I hH)
  haveI := lieGroup_subgroupChartedSpace I (isClosed_normalizer_of_lieGroup I hH)
  Subgroup.quotientChartedSpaceOfIsClosed
    𝓘(ℝ, SubgroupModelSpace I (Subgroup.normalizer (H : Set G)))
    (isClosed_subgroupOf_normalizer hH)

/-- **`N(H)/H` is a Lie group.** -/
theorem lieGroup_normalizerQuotient (hH : IsClosed (H : Set G)) :
    letI := normalizerQuotientChartedSpace I hH
    LieGroup 𝓘(ℝ, NormalizerQuotientModelSpace I H hH) ∞ (NormalizerQuotient H) :=
  letI := subgroupChartedSpace I (isClosed_normalizer_of_lieGroup I hH)
  haveI := lieGroup_subgroupChartedSpace I (isClosed_normalizer_of_lieGroup I hH)
  lieGroup_quotientOfIsClosed 𝓘(ℝ, SubgroupModelSpace I (Subgroup.normalizer (H : Set G)))
    (isClosed_subgroupOf_normalizer hH)

/-- The projection `N(H) → N(H)/H` is a submersion. -/
theorem isSubmersion_normalizerQuotient_mk (hH : IsClosed (H : Set G)) :
    letI := subgroupChartedSpace I (isClosed_normalizer_of_lieGroup I hH)
    letI := normalizerQuotientChartedSpace I hH
    IsSubmersion 𝓘(ℝ, SubgroupModelSpace I (Subgroup.normalizer (H : Set G)))
      𝓘(ℝ, NormalizerQuotientModelSpace I H hH) ∞
      (QuotientGroup.mk : Subgroup.normalizer (H : Set G) → NormalizerQuotient H) :=
  letI := subgroupChartedSpace I (isClosed_normalizer_of_lieGroup I hH)
  haveI := lieGroup_subgroupChartedSpace I (isClosed_normalizer_of_lieGroup I hH)
  Subgroup.isSubmersion_quotientMk (isClosed_subgroupOf_normalizer hH)

variable [I.Boundaryless]

/-- **`N(H)/H` acts smoothly on `G/H`** by right translation. -/
theorem contMDiffSMul_normalizerQuotient_coset (hH : IsClosed (H : Set G)) :
    letI := normalizerQuotientChartedSpace I hH
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
    ContMDiffSMul 𝓘(ℝ, NormalizerQuotientModelSpace I H hH) 𝓘(ℝ, Subgroup.QuotientModelSpace I H) ∞
      (NormalizerQuotient H) (G ⧸ H) := by
  let _ := subgroupChartedSpace I (isClosed_normalizer_of_lieGroup I hH)
  have := lieGroup_subgroupChartedSpace I (isClosed_normalizer_of_lieGroup I hH)
  let _ := normalizerQuotientChartedSpace I hH
  have := lieGroup_normalizerQuotient I hH
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hH
  have := Subgroup.isManifold_quotientOfIsClosed (I := I) hH
  have h1 := isSubmersion_normalizerQuotient_mk I hH
  have h2 := Subgroup.isSubmersion_quotientMk (I := I) hH
  refine ⟨((h1.prodMap h2).contMDiff_comp_iff
    (QuotientGroup.mk_surjective.prodMap QuotientGroup.mk_surjective) le_rfl).1 ?_⟩
  have h3 : ContMDiff (𝓘(ℝ, SubgroupModelSpace I (Subgroup.normalizer (H : Set G))).prod I) I ∞
      fun p : Subgroup.normalizer (H : Set G) × G ↦ p.2 * (p.1 : G)⁻¹ :=
    contMDiff_snd.mul ((contMDiff_subgroup_val I
      (isClosed_normalizer_of_lieGroup I hH)).comp contMDiff_fst).inv
  exact h2.contMDiff.comp h3

/-- The inclusion `N(H)/H → G/H` is smooth. -/
theorem contMDiff_normalizerQuotientToCoset (hH : IsClosed (H : Set G)) :
    letI := normalizerQuotientChartedSpace I hH
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
    ContMDiff 𝓘(ℝ, NormalizerQuotientModelSpace I H hH) 𝓘(ℝ, Subgroup.QuotientModelSpace I H) ∞
      (normalizerQuotientToCoset (H := H)) := by
  let _ := subgroupChartedSpace I (isClosed_normalizer_of_lieGroup I hH)
  have := lieGroup_subgroupChartedSpace I (isClosed_normalizer_of_lieGroup I hH)
  let _ := normalizerQuotientChartedSpace I hH
  have := lieGroup_normalizerQuotient I hH
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hH
  refine ((isSubmersion_normalizerQuotient_mk I hH).contMDiff_comp_iff
    QuotientGroup.mk_surjective le_rfl).1 ?_
  refine ((Subgroup.contMDiff_quotientMk (I := I) hH).comp
    (contMDiff_subgroup_val I (isClosed_normalizer_of_lieGroup I hH))).congr fun n ↦ ?_
  exact normalizerQuotientToCoset_mk n

omit [T2Space G] [I.Boundaryless] [FiniteDimensional ℝ E] [LieGroup I ∞ G] [ChartedSpace HG G]
  [TopologicalSpace G] in
/-- If `g H = k` for an element `k` of `N(H)/H`, then `g` belongs to `N(H)` and represents `k`. -/
theorem exists_normalizer_eq_of_mk_eq {k : NormalizerQuotient H} {g : G}
    (hg : (g : G ⧸ H) = normalizerQuotientToCoset k) :
    ∃ n : Subgroup.normalizer (H : Set G), (n : G) = g ∧ (n : NormalizerQuotient H) = k := by
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective k
  rw [normalizerQuotientToCoset_mk, eq_comm, QuotientGroup.eq] at hg
  refine ⟨n * ⟨_, Subgroup.le_normalizer hg⟩, mul_inv_cancel_left _ _, ?_⟩
  exact QuotientGroup.mk_mul_of_mem n (Subgroup.mem_subgroupOf.2 hg)

/-- Near every point the inclusion `N(H)/H → G/H` has a smooth left inverse. -/
theorem exists_contMDiffAt_leftInverse_normalizerQuotientToCoset (hH : IsClosed (H : Set G))
    (k : NormalizerQuotient H) :
    letI := normalizerQuotientChartedSpace I hH
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
    ∃ ρ : G ⧸ H → NormalizerQuotient H,
      ContMDiffAt 𝓘(ℝ, Subgroup.QuotientModelSpace I H) 𝓘(ℝ, NormalizerQuotientModelSpace I H hH) ∞
        ρ (normalizerQuotientToCoset k) ∧
      ∀ᶠ k' in 𝓝 k, ρ (normalizerQuotientToCoset k') = k' := by
  have hN := isClosed_normalizer_of_lieGroup I hH
  let _ := subgroupChartedSpace I hN
  have := lieGroup_subgroupChartedSpace I hN
  let _ := normalizerQuotientChartedSpace I hH
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hH
  have hι := (contMDiff_normalizerQuotientToCoset I hH).continuous
  -- A smooth local section `s` of `G → G/H`, and a smooth local retraction `r` of `G` to `N(H)`.
  obtain ⟨U, hU, hkU, s, hs, hsec⟩ :=
    (Subgroup.isSubmersion_quotientMk (I := I) hH).exists_contMDiffOn_section_of_surjective
      QuotientGroup.mk_surjective (normalizerQuotientToCoset k)
  obtain ⟨n₀, hn₀, -⟩ := exists_normalizer_eq_of_mk_eq (hsec _ hkU)
  have hret : ∃ r : G → Subgroup.normalizer (H : Set G),
      ContMDiffAt I 𝓘(ℝ, SubgroupModelSpace I (Subgroup.normalizer (H : Set G))) ∞ r (n₀ : G) ∧
        ∀ᶠ g in 𝓝 (n₀ : G), ∀ n : Subgroup.normalizer (H : Set G), (n : G) = g → r g = n :=
    exists_contMDiffAt_retraction_subgroup I hN n₀
  obtain ⟨r, hr, hrn⟩ := hret
  rw [hn₀] at hr hrn
  have hsU := hs.contMDiffAt (hU.mem_nhds hkU)
  have hmk : ContMDiff 𝓘(ℝ, SubgroupModelSpace I (Subgroup.normalizer (H : Set G)))
      𝓘(ℝ, NormalizerQuotientModelSpace I H hH) ∞
      (QuotientGroup.mk : Subgroup.normalizer (H : Set G) → NormalizerQuotient H) :=
    (isSubmersion_normalizerQuotient_mk I hH).contMDiff
  refine ⟨QuotientGroup.mk ∘ r ∘ s, (hmk _).comp _ (hr.comp _ hsU), ?_⟩
  have h1 : ∀ᶠ k' in 𝓝 k, normalizerQuotientToCoset k' ∈ U :=
    hι.continuousAt.eventually (hU.mem_nhds hkU)
  have h2 := (hsU.continuousAt.comp (f := normalizerQuotientToCoset) hι.continuousAt).eventually hrn
  filter_upwards [h1, h2] with k' hk' hk''
  obtain ⟨n, hn, hnk⟩ := exists_normalizer_eq_of_mk_eq (hsec _ hk')
  exact (congrArg QuotientGroup.mk (hk'' n hn)).trans hnk

/-- The inclusion `N(H)/H → G/H` is an immersion. -/
theorem isImmersion_normalizerQuotientToCoset (hH : IsClosed (H : Set G)) :
    letI := normalizerQuotientChartedSpace I hH
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
    IsImmersion 𝓘(ℝ, NormalizerQuotientModelSpace I H hH) 𝓘(ℝ, Subgroup.QuotientModelSpace I H) ∞
      (normalizerQuotientToCoset (H := H)) := by
  let _ := normalizerQuotientChartedSpace I hH
  have := lieGroup_normalizerQuotient I hH
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hH
  have := Subgroup.isManifold_quotientOfIsClosed (I := I) hH
  refine TauCeti.isImmersion_iff_forall_isImmersionAt.2 fun k ↦ ?_
  obtain ⟨ρ, hρ, hρk⟩ := exists_contMDiffAt_leftInverse_normalizerQuotientToCoset I hH k
  exact (contMDiff_normalizerQuotientToCoset I hH).contMDiffOn.isImmersionAt_of_comp_eventuallyEq_id
    isOpen_univ (mem_univ k) (g := ρ) (by simp) (hρ.mdifferentiableAt (by simp)) hρk

/-- **The inclusion `N(H)/H → G/H` is a smooth embedding** for a closed subgroup `H` of a compact
Lie group. -/
theorem isSmoothEmbedding_normalizerQuotientToCoset [CompactSpace G] (hH : IsClosed (H : Set G)) :
    letI := normalizerQuotientChartedSpace I hH
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
    IsSmoothEmbedding 𝓘(ℝ, NormalizerQuotientModelSpace I H hH)
      𝓘(ℝ, Subgroup.QuotientModelSpace I H) ∞ (normalizerQuotientToCoset (H := H)) :=
  letI := normalizerQuotientChartedSpace I hH
  letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  ⟨isImmersion_normalizerQuotientToCoset I hH,
    (isClosedEmbedding_normalizerQuotientToCoset hH).isEmbedding⟩

end Normalizer

end TopComb
