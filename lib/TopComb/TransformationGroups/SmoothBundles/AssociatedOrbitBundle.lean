module

public import TopComb.TransformationGroups.SmoothBundles.FixedPointBundle

/-!
# An orbit bundle as an associated bundle

Let `G` be a compact Lie group, `H` a closed subgroup, and `A` the total space of a smooth orbit
bundle with fibre `G/H`. The Lie group `N(H)/H` acts freely on `G/H × A^H`, and the orbit space
`G/H ×_{N(H)/H} A^H` is a smooth manifold. The map `[g H, a] ↦ g a` is an equivariant diffeomorphism
onto `A` (T. tom Dieck, *Transformation Groups*, p. 71, `G/H ×_{NH/H} M_H ≅ M_(H)`).

* `IsCosetAtlas.isOrbitOfType_orbit`: all orbits of `A` have type `G/H`;
* `IsCosetAtlas.balancedChartedSpace`, `isManifold_balanced`, `contMDiff_balanced_mk`: the smooth
  manifold `G/H ×_{N(H)/H} A^H`;
* `IsCosetAtlas.balancedDiffeomorph`: the diffeomorphism `[g H, a] ↦ g a`, with
  `balancedDiffeomorph_mk`, `balancedDiffeomorph_smul`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function Manifold TauCeti Filter

open scoped ContDiff Manifold

namespace TopComb

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] {I : ModelWithCorners ℝ E HG} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G] {H : Subgroup G} {hH : IsClosed (H : Set G)}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {A : Type*} [TopologicalSpace A] [MulAction G A] {J : Type*} {φ : J → (G ⧸ H) × F → A}

omit [TopologicalSpace G] [T2Space G] [CompactSpace G] in
/-- `N(H)/H` acts freely on `G/H`. -/
theorem normalizerQuotient_smul_coset_cancel {k k' : NormalizerQuotient H} {q : G ⧸ H}
    (h : k • q = k' • q) : k = k' := by
  induction k using QuotientGroup.induction_on with | H n =>
  induction k' using QuotientGroup.induction_on with | H n' =>
  induction q using QuotientGroup.induction_on with | H g =>
  rw [normalizerQuotient_smul_mk, normalizerQuotient_smul_mk, QuotientGroup.eq] at h
  have h1 : (n : G) * (n' : G)⁻¹ ∈ H := by simpa [mul_assoc] using h
  have h2 : (n' : G)⁻¹ * (n : G) ∈ H := by
    have := conj_mem_of_mem_normalizer H (Subgroup.inv_mem _ n'.2) _ h1
    simpa [mul_assoc] using this
  refine (QuotientGroup.eq.2 ?_).symm
  exact Subgroup.mem_subgroupOf.2 h2

/-- `N(H)/H` acts freely on `G/H × X`. -/
instance isCancelSMul_normalizerQuotient_prod (X : Type*) [MulAction (NormalizerQuotient H) X] :
    IsCancelSMul (NormalizerQuotient H) ((G ⧸ H) × X) :=
  ⟨fun _ _ _ hx ↦ normalizerQuotient_smul_coset_cancel (congrArg Prod.fst hx)⟩

namespace IsCosetAtlas

variable (h : IsCosetAtlas I hH φ)

omit [T2Space G] [CompactSpace G] [FiniteDimensional ℝ F] in
include h in
/-- All orbits of an orbit bundle with fibre `G/H` have type `G/H`. -/
theorem isOrbitOfType_orbit (a : A) : IsOrbitOfType (orbit G a) H := by
  obtain ⟨j, q, v, rfl⟩ := h.exists_apply_eq a
  induction q using QuotientGroup.induction_on with | H g =>
  have hs : stabilizer G (φ j (((1 : G) : G ⧸ H), v)) = H := by
    ext k
    rw [mem_stabilizer_iff, ← h.map_smul, (h.isOpenEmbedding_apply j).injective.eq_iff,
      Prod.mk_left_inj, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one, eq_comm,
      QuotientGroup.eq, inv_one, one_mul]
  refine ⟨φ j (((1 : G) : G ⧸ H), v), ?_, 1, ?_⟩
  · refine (orbit_eq_iff.2 ⟨g, ?_⟩)
    change g • φ j (((1 : G) : G ⧸ H), v) = _
    rw [← h.map_smul, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
  · rw [hs]
    ext
    simp

/-! ### The manifold `G/H ×_{N(H)/H} A^H` -/

variable [T2Space A]

omit [T2Space A] in
/-- `N(H)/H` acts smoothly on `G/H × A^H`. -/
theorem contMDiffSMul_coset_prod :
    letI := normalizerQuotientChartedSpace I hH
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
    letI := h.fixedPointChartedSpace
    ContMDiffSMul 𝓘(ℝ, NormalizerQuotientModelSpace I H hH)
      (𝓘(ℝ, Subgroup.QuotientModelSpace I H).prod
        (𝓘(ℝ, NormalizerQuotientModelSpace I H hH).prod 𝓘(ℝ, F))) ∞ (NormalizerQuotient H)
      ((G ⧸ H) × fixedSubMulAction H A) :=
  letI := normalizerQuotientChartedSpace I hH
  letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
  letI := h.fixedPointChartedSpace
  haveI := contMDiffSMul_normalizerQuotient_coset I hH
  haveI := h.contMDiffSMul_fixedPoint
  inferInstance

include h in
/-- The action of `N(H)/H` on `G/H × A^H` is proper. -/
theorem properSMul_coset_prod :
    ProperSMul (NormalizerQuotient H) ((G ⧸ H) × fixedSubMulAction H A) := by
  let _ := normalizerQuotientChartedSpace I hH
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hH
  let _ := h.fixedPointChartedSpace
  have := h.contMDiffSMul_coset_prod
  have : ContinuousSMul (NormalizerQuotient H) ((G ⧸ H) × fixedSubMulAction H A) :=
    ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, NormalizerQuotientModelSpace I H hH))
      (I' := 𝓘(ℝ, Subgroup.QuotientModelSpace I H).prod
        (𝓘(ℝ, NormalizerQuotientModelSpace I H hH).prod 𝓘(ℝ, F))) ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : IsClosed (H : Set G) := hH
  have : CompactSpace (Subgroup.normalizer (H : Set G)) :=
    isCompact_iff_compactSpace.1 (isClosed_normalizer_of_lieGroup I hH).isCompact
  exact properSMul_of_compactSpace _ _

variable (hH F) in
/-- The model space of `G/H ×_{N(H)/H} A^H`. -/
abbrev _root_.TopComb.BalancedModelSpace (I : ModelWithCorners ℝ E HG) [LieGroup I ∞ G]
    [I.Boundaryless] : Type :=
  ProperSMul.QuotientModelSpace (NormalizerQuotientModelSpace I H hH)
    (Subgroup.QuotientModelSpace I H × (NormalizerQuotientModelSpace I H hH × F))

/-- **The smooth structure of `G/H ×_{N(H)/H} A^H`**: the charts of the quotient manifold theorem
for the free smooth action of the compact Lie group `N(H)/H` on `G/H × A^H`. -/
@[instance_reducible]
def balancedChartedSpace : ChartedSpace (BalancedModelSpace hH F I)
    (BalancedProduct (NormalizerQuotient H) (G ⧸ H) (fixedSubMulAction H A)) :=
  letI := normalizerQuotientChartedSpace I hH
  haveI := lieGroup_normalizerQuotient I hH
  letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
  haveI := Subgroup.isManifold_quotientOfIsClosed (I := I) hH
  letI := h.fixedPointChartedSpace
  haveI := h.isManifold_fixedPoint
  haveI := h.contMDiffSMul_coset_prod
  haveI := h.properSMul_coset_prod
  ProperSMul.orbitRelQuotientChartedSpace 𝓘(ℝ, NormalizerQuotientModelSpace I H hH)
    (NormalizerQuotient H) (𝓘(ℝ, Subgroup.QuotientModelSpace I H).prod
      (𝓘(ℝ, NormalizerQuotientModelSpace I H hH).prod 𝓘(ℝ, F)))
    ((G ⧸ H) × fixedSubMulAction H A)

/-- `G/H ×_{N(H)/H} A^H` is a smooth manifold. -/
theorem isManifold_balanced :
    letI := h.balancedChartedSpace
    IsManifold 𝓘(ℝ, BalancedModelSpace hH F I) ∞
      (BalancedProduct (NormalizerQuotient H) (G ⧸ H) (fixedSubMulAction H A)) :=
  letI := normalizerQuotientChartedSpace I hH
  haveI := lieGroup_normalizerQuotient I hH
  letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
  haveI := Subgroup.isManifold_quotientOfIsClosed (I := I) hH
  letI := h.fixedPointChartedSpace
  haveI := h.isManifold_fixedPoint
  haveI := h.contMDiffSMul_coset_prod
  haveI := h.properSMul_coset_prod
  ProperSMul.instIsManifoldOrbitRelQuotient (I := 𝓘(ℝ, NormalizerQuotientModelSpace I H hH))
    (G := NormalizerQuotient H) (I' := 𝓘(ℝ, Subgroup.QuotientModelSpace I H).prod
      (𝓘(ℝ, NormalizerQuotientModelSpace I H hH).prod 𝓘(ℝ, F)))
    (M := (G ⧸ H) × fixedSubMulAction H A)

/-- The projection `G/H × A^H → G/H ×_{N(H)/H} A^H` is a submersion. -/
theorem isSubmersion_balanced_mk :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
    letI := h.fixedPointChartedSpace
    letI := h.balancedChartedSpace
    IsSubmersion (𝓘(ℝ, Subgroup.QuotientModelSpace I H).prod
      (𝓘(ℝ, NormalizerQuotientModelSpace I H hH).prod 𝓘(ℝ, F))) 𝓘(ℝ, BalancedModelSpace hH F I) ∞
      (Quotient.mk (orbitRel (NormalizerQuotient H) ((G ⧸ H) × fixedSubMulAction H A))) :=
  letI := normalizerQuotientChartedSpace I hH
  haveI := lieGroup_normalizerQuotient I hH
  letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
  haveI := Subgroup.isManifold_quotientOfIsClosed (I := I) hH
  letI := h.fixedPointChartedSpace
  haveI := h.isManifold_fixedPoint
  haveI := h.contMDiffSMul_coset_prod
  haveI := h.properSMul_coset_prod
  ProperSMul.isSubmersion_quotientMk (I := 𝓘(ℝ, NormalizerQuotientModelSpace I H hH))
    (G := NormalizerQuotient H) (I' := 𝓘(ℝ, Subgroup.QuotientModelSpace I H).prod
      (𝓘(ℝ, NormalizerQuotientModelSpace I H hH).prod 𝓘(ℝ, F)))
    (M := (G ⧸ H) × fixedSubMulAction H A)

/-! ### The diffeomorphism `G/H ×_{N(H)/H} A^H ≅ A` -/

include h in
omit [T2Space A] in
/-- The map `G/H × A^H → A`, `(g H, a) ↦ g a`, is smooth. -/
theorem contMDiff_cosetSMul :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
    letI := h.fixedPointChartedSpace
    letI := h.total
    ContMDiff (𝓘(ℝ, Subgroup.QuotientModelSpace I H).prod
      (𝓘(ℝ, NormalizerQuotientModelSpace I H hH).prod 𝓘(ℝ, F)))
      (𝓘(ℝ, Subgroup.QuotientModelSpace I H).prod 𝓘(ℝ, F)) ∞
      (fun p : (G ⧸ H) × fixedSubMulAction H A ↦ cosetSMul p.1 p.2) := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hH
  have := Subgroup.isManifold_quotientOfIsClosed (I := I) hH
  let _ := h.fixedPointChartedSpace
  have := h.isManifold_fixedPoint
  let _ := h.total
  have := Subgroup.contMDiffSMul_quotientOfIsClosed (I := I) hH
  have hA : ContMDiffSMul I (𝓘(ℝ, Subgroup.QuotientModelSpace I H).prod 𝓘(ℝ, F)) ∞ G A :=
    IsOrbitAtlas.contMDiffSMul_total h
  have hπ := Subgroup.isSubmersion_quotientMk (I := I) hH
  refine ((hπ.prodMap IsSubmersion.id).contMDiff_comp_iff
    (QuotientGroup.mk_surjective.prodMap surjective_id) le_rfl).1 ?_
  exact hA.contMDiff_smul.comp
    (contMDiff_fst.prodMk (h.isSmoothEmbedding_fixedPoint_val.contMDiff.comp contMDiff_snd))

variable [ContinuousSMul G A]

omit [T2Space G] [FiniteDimensional ℝ F] in
include h in
/-- The inverse of `[g H, a] ↦ g a` in the coordinates `φ_j` is `(q, v) ↦ [q, φ_j(1, v)]`. -/
theorem fixedBalancedHomeomorph_symm_apply [IsTopologicalGroup G] (j : J) (q : G ⧸ H) (v : F) :
    (fixedBalancedHomeomorph h.isOrbitOfType_orbit).symm (φ j (q, v)) =
      BalancedProduct.mk _ q (h.fixedOrbitChart j (1, v)) := by
  rw [Homeomorph.symm_apply_eq]
  induction q using QuotientGroup.induction_on with | H g =>
  rw [fixedBalancedHomeomorph_mk]
  change φ j ((g : G ⧸ H), v) = g • φ j (normalizerQuotientToCoset 1, v)
  rw [← h.map_smul]
  refine congrArg (fun q ↦ φ j (q, v)) ?_
  refine Eq.trans ?_ (congrArg (g • ·) (normalizerQuotientToCoset_mk (H := H) 1)).symm
  rw [Subgroup.coe_one, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]

/-- **An orbit bundle is an associated bundle**: the diffeomorphism
`G/H ×_{N(H)/H} A^H → A`, `[g H, a] ↦ g a` (T. tom Dieck, *Transformation Groups*, p. 71). -/
def balancedDiffeomorph :
    letI := h.balancedChartedSpace
    letI := h.total
    BalancedProduct (NormalizerQuotient H) (G ⧸ H) (fixedSubMulAction H A)
      ≃ₘ^∞⟮𝓘(ℝ, BalancedModelSpace hH F I), 𝓘(ℝ, Subgroup.QuotientModelSpace I H).prod 𝓘(ℝ, F)⟯ A :=
  haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  letI := h.balancedChartedSpace
  letI := h.total
  { toEquiv := (fixedBalancedHomeomorph h.isOrbitOfType_orbit).toEquiv
    contMDiff_toFun := by
      let _ := Subgroup.quotientChartedSpaceOfIsClosed I hH
      have := Subgroup.isManifold_quotientOfIsClosed (I := I) hH
      let _ := h.fixedPointChartedSpace
      have := h.isManifold_fixedPoint
      exact (h.isSubmersion_balanced_mk.contMDiff_comp_iff Quotient.mk_surjective le_rfl).1
        h.contMDiff_cosetSMul
    contMDiff_invFun := by
      let _ := normalizerQuotientChartedSpace I hH
      let _ := Subgroup.quotientChartedSpaceOfIsClosed I hH
      have := Subgroup.isManifold_quotientOfIsClosed (I := I) hH
      have := lieGroup_normalizerQuotient I hH
      let _ := h.fixedPointChartedSpace
      refine (IsOrbitAtlas.contMDiff_total_iff h).2 fun j ↦ ?_
      have h1 : ContMDiff (𝓘(ℝ, Subgroup.QuotientModelSpace I H).prod 𝓘(ℝ, F))
          (𝓘(ℝ, Subgroup.QuotientModelSpace I H).prod
            (𝓘(ℝ, NormalizerQuotientModelSpace I H hH).prod 𝓘(ℝ, F))) ∞
          (fun p : (G ⧸ H) × F ↦ (p.1, h.fixedOrbitChart j (1, p.2))) :=
        contMDiff_fst.prodMk ((h.isOrbitAtlas_fixedOrbitChart.isLocalDiffeomorph_total
          j).contMDiff.comp (contMDiff_const.prodMk contMDiff_snd))
      exact (h.isSubmersion_balanced_mk.contMDiff.comp h1).congr fun p ↦
        h.fixedBalancedHomeomorph_symm_apply j p.1 p.2 }

/-- The diffeomorphism `G/H ×_{N(H)/H} A^H → A` sends `[g H, a]` to `g a`. -/
theorem balancedDiffeomorph_mk (g : G) (a : fixedSubMulAction H A) :
    letI := h.balancedChartedSpace
    letI := h.total
    h.balancedDiffeomorph (BalancedProduct.mk _ (g : G ⧸ H) a) = g • (a : A) :=
  rfl

/-- The diffeomorphism `G/H ×_{N(H)/H} A^H → A` is equivariant for the action of `G` on `G/H`. -/
theorem balancedDiffeomorph_smul (g : G)
    (z : BalancedProduct (NormalizerQuotient H) (G ⧸ H) (fixedSubMulAction H A)) :
    letI := h.balancedChartedSpace
    letI := h.total
    letI := balancedProductSMulLeft (NormalizerQuotient H) (G ⧸ H) (fixedSubMulAction H A) G
    h.balancedDiffeomorph (g • z) = g • h.balancedDiffeomorph z :=
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  fixedBalancedHomeomorph_smul h.isOrbitOfType_orbit g z

end IsCosetAtlas

end TopComb
