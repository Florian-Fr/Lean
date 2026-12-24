module

public import TopComb.TransformationGroups.SmoothActions.NormalRepresentation
public import TopComb.TransformationGroups.SmoothActions.OrbitCharts

/-!
# Strata of normal orbit types

Let the compact Lie group `G` act smoothly on `M`, and let `V` be a representation of the closed
subgroup `H` of `G`. The stratum `M_α`, `α = [H, V]`, consists of the points `x` of `M` for which
the pair `(G_x, V_x)` of the isotropy group and the normal representation is equivalent to `(H, V)`
(T. tom Dieck, *Transformation Groups*, p. 71). We show that `M_α` is a smooth submanifold of `M`
of dimension `dim M - dim V`, that `M_α/G` is a smooth manifold of dimension
`dim M - dim G ⧸ H - dim V`, and that `M_α → M_α/G` is a smooth fibre bundle with fibre `G ⧸ H`
(Proposition I.9.9 there).

* `normalStratum I IM H V`: the stratum, as an invariant subset of `M`;
* `mem_pointsOfType_of_mem_normalStratum`: the stratum is contained in `M_(H)`;
* `IsSmoothTube.apply_mk_mem_normalStratum_iff`: in a smooth tube `G ×_H W → M` whose base point
  belongs to `M_α`, the points of `M_α` are the points `[g, w]` with `w` fixed by `H`;
* `eventually_isConjugatePair_normalRepresentation`, `isClopen_normalStratum`: the pair
  `(G_x, V_x)` is locally constant on `M_(H)`, so `M_(H)` is the disjoint union of the open and
  closed subsets `M_α`;
* `fixedVectorSubspace_normalRepresentation`: the normal representation has no fixed vectors
  except `0`;
* `exists_isOrbitChart_normalStratum`: orbit charts cover the stratum;
* `normalStratumChartedSpace`, `normalStratumOrbitChartedSpace`: the smooth structures on `M_α` and
  on its image `B_α` in `M/G`.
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
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [MulAction G M] [ContMDiffSMul I IM ∞ G M]

/-- **Strata of normal orbit types** (T. tom Dieck, *Transformation Groups*, p. 71). For a subgroup
`H` of `G` and a representation `V` of `H`, the invariant subset of the points `x` of `M` for which
the pair of the isotropy group `G_x` and the normal representation `V_x` is equivalent to
`(H, V)`. -/
def normalStratum (H : Subgroup G) (V : Type*) [AddCommGroup V] [Module ℝ V]
    [DistribMulAction H V] : SubMulAction G M where
  carrier := {x | IsConjugatePair H V (stabilizer G x) (NormalRepresentation I IM G x)}
  smul_mem' g x hx := hx.trans (isConjugatePair_normalRepresentation_smul I IM g x)

variable {I IM}

/-- A point `x` belongs to the stratum of `[H, V]` exactly when `(G_x, V_x)` is equivalent to `(H,
V)`. -/
theorem mem_normalStratum_iff {H : Subgroup G} {V : Type*} [AddCommGroup V] [Module ℝ V]
    [DistribMulAction H V] {x : M} : x ∈ (normalStratum I IM H V : SubMulAction G M) ↔
      IsConjugatePair H V (stabilizer G x) (NormalRepresentation I IM G x) :=
  Iff.rfl

omit [TopologicalSpace G] [ChartedSpace HG G] [LieGroup I ∞ G] in
/-- For equivalent pairs `(H, V)` and `(K, W)` the subgroup `H` is conjugate to `K`. -/
theorem IsConjugatePair.exists_map_conj_eq {H K : Subgroup G} {V W : Type*} [AddCommGroup V]
    [Module ℝ V] [DistribMulAction H V] [AddCommGroup W] [Module ℝ W] [DistribMulAction K W]
    (h : IsConjugatePair H V K W) : ∃ a : G, K.map (MulAut.conj a).toMonoidHom = H := by
  obtain ⟨a, ha, -⟩ := h
  refine ⟨a, Subgroup.ext fun g ↦ ⟨?_, fun hg ↦ ⟨a⁻¹ * g * a, (ha g).1 hg, ?_⟩⟩⟩
  · rintro ⟨k, hk, rfl⟩
    refine (ha _).2 ?_
    simpa [mul_assoc] using hk
  · simp [mul_assoc]

/-- The stratum of the normal orbit type `[H, V]` is contained in `M_(H)`. -/
theorem mem_pointsOfType_of_mem_normalStratum {H : Subgroup G} {V : Type*} [AddCommGroup V]
    [Module ℝ V] [DistribMulAction H V] {x : M}
    (hx : x ∈ (normalStratum I IM H V : SubMulAction G M)) : x ∈ pointsOfType G H :=
  orbitType_mk_eq_mk_iff.2 (IsConjugatePair.exists_map_conj_eq hx)

variable [I.Boundaryless] [T2Space G] [CompactSpace G] [IM.Boundaryless] [T2Space M]

section Tube

variable {x : M} {hx : IsClosed (stabilizer G x : Set G)}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [DistribMulAction (stabilizer G x) W] [SMulCommClass (stabilizer G x) ℝ W]
  [ContinuousSMul (stabilizer G x) W] {hW : IsSmoothSubgroupAction I 𝓘(ℝ, W) W hx}
  {φ : TwistedProduct (stabilizer G x) W → M}

/-- In a smooth tube `φ : G ×_{G_x} W → M` with `φ[e, 0] = x`, the pairs `(G_y, V_y)` at the points
`y = φ[g, w]` with `w` fixed by `G_x` are equivalent to `(G_x, V_x)`. -/
theorem IsSmoothTube.isConjugatePair_normalRepresentation (hφ : IsSmoothTube I IM hW φ)
    (h0 : φ (TwistedProduct.mk 1 0) = x) (g : G) {w : W}
    (hw : w ∈ fixedVectorSubspace (stabilizer G x) W) :
    IsConjugatePair (stabilizer G x) (NormalRepresentation I IM G x)
      (stabilizer G (φ (TwistedProduct.mk g w)))
      (NormalRepresentation I IM G (φ (TwistedProduct.mk g w))) :=
  (hφ.isConjugatePair_orbitNormalSpace h0).normalQuotient.symm.trans
    (hφ.isConjugatePair_apply_mk g hw).normalQuotient

/-- **The stratum in a tube.** Let `φ : G ×_{G_x} W → M` be a smooth tube with `φ[e, 0] = x`, where
`x` belongs to the stratum `M_α`. Then `φ[g, w]` belongs to `M_α` exactly when `w` is fixed by
`G_x`. -/
theorem IsSmoothTube.apply_mk_mem_normalStratum_iff (hφ : IsSmoothTube I IM hW φ)
    (h0 : φ (TwistedProduct.mk 1 0) = x) {H : Subgroup G} {V : Type*} [AddCommGroup V]
    [Module ℝ V] [DistribMulAction H V] (hxV : x ∈ (normalStratum I IM H V : SubMulAction G M))
    (g : G) (w : W) :
    φ (TwistedProduct.mk g w) ∈ (normalStratum I IM H V : SubMulAction G M) ↔
      w ∈ fixedVectorSubspace (stabilizer G x) W := by
  refine ⟨fun h ↦ (hφ.apply_mk_mem_pointsOfType_iff g w).1 ?_, fun h ↦
    IsConjugatePair.trans hxV (hφ.isConjugatePair_normalRepresentation h0 g h)⟩
  rw [← pointsOfType_eq_of_mem (mem_pointsOfType_of_mem_normalStratum hxV)]
  exact mem_pointsOfType_of_mem_normalStratum h

end Tube

variable [SecondCountableTopology M]

variable (I IM) in
/-- **Normal orbit types are locally constant on `M_(H)`.** Near a point `x` of `M`, the points `y`
whose isotropy group is conjugate to `G_x` have a pair `(G_y, V_y)` equivalent to
`(G_x, V_x)`. -/
theorem eventually_isConjugatePair_normalRepresentation (x : M) :
    ∀ᶠ y in 𝓝 x, y ∈ pointsOfType G (stabilizer G x) →
      IsConjugatePair (stabilizer G x) (NormalRepresentation I IM G x)
        (stabilizer G y) (NormalRepresentation I IM G y) := by
  obtain ⟨m, ρ, hρ, φ, hφ, h0⟩ := exists_isSmoothTube I IM (G := G) x
  let _ := orthogonalDistribMulAction ρ
  have := smulCommClass_orthogonalDistribMulAction ρ
  have : ContinuousSMul (stabilizer G x) (EuclideanSpace ℝ (Fin m)) :=
    continuousSMul_orthogonalMulAction ρ hρ
  have hnhds : range φ ∈ 𝓝 x := hφ.isOpenEmbedding.isOpen_range.mem_nhds ⟨_, h0⟩
  filter_upwards [hnhds]
  rintro _ ⟨z, rfl⟩ hz
  obtain ⟨g, w, rfl⟩ := mk_surjective z
  exact hφ.isConjugatePair_normalRepresentation h0 g ((hφ.apply_mk_mem_pointsOfType_iff g w).1 hz)

variable (I IM) in
/-- The normal representation `V_x` has no fixed vectors other than `0`. -/
theorem fixedVectorSubspace_normalRepresentation (x : M) :
    fixedVectorSubspace (stabilizer G x) (NormalRepresentation I IM G x) = ⊥ := by
  obtain ⟨m, ρ, hρ, φ, hφ, h0⟩ := exists_isSmoothTube I IM (G := G) x
  let _ := orthogonalDistribMulAction ρ
  have := smulCommClass_orthogonalDistribMulAction ρ
  have : ContinuousSMul (stabilizer G x) (EuclideanSpace ℝ (Fin m)) :=
    continuousSMul_orthogonalMulAction ρ hρ
  exact (hφ.isConjugatePair_orbitNormalSpace h0).normalQuotient.fixedVectorSubspace_eq_bot
    (fixedVectorSubspace_normalQuotient_orthogonal ρ)

/-- **The strata are open and closed in `M_(H)`** (T. tom Dieck, *Transformation Groups*, p. 71,
proof of Proposition I.9.9): `M_(H)` is the disjoint union of its open and closed subsets `M_α`,
where `α = [H, V]` for some `V`. -/
theorem isClopen_normalStratum (H : Subgroup G) (V : Type*) [AddCommGroup V] [Module ℝ V]
    [DistribMulAction H V] :
    IsClopen {y : (pointsOfType G H : Set M) |
      (y : M) ∈ (normalStratum I IM H V : SubMulAction G M)} := by
  -- Membership in the stratum is locally constant.
  have key (y : (pointsOfType G H : Set M)) : ∀ᶠ z : (pointsOfType G H : Set M) in 𝓝 y,
      IsConjugatePair (stabilizer G (y : M)) (NormalRepresentation I IM G (y : M))
        (stabilizer G (z : M)) (NormalRepresentation I IM G (z : M)) := by
    filter_upwards [(continuous_subtype_val.tendsto y).eventually
      (eventually_isConjugatePair_normalRepresentation I IM (G := G) (y : M))] with z hz
    have h : (y : M) ∈ pointsOfType G H := y.2
    exact hz (pointsOfType_eq_of_mem h ▸ z.2)
  refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y hy ↦ ?_),
    isOpen_iff_mem_nhds.2 fun y hy ↦ ?_⟩
  · filter_upwards [key y] with z hz hzV using hy (IsConjugatePair.trans hzV hz.symm)
  · filter_upwards [key y] with z hz using IsConjugatePair.trans hy hz

omit [SecondCountableTopology M] in
/-- In a smooth tube `φ : G ×_{G_y} W → M` with `φ[e, 0] = y`, where `y` belongs to the stratum of
`[G_y, V]`, the dimensions of `W^{G_y}`, `G ⧸ G_y` and `V` add up to the dimension of `M`. -/
theorem IsSmoothTube.finrank_fixedVectorSubspace_add {y : M}
    {hy : IsClosed (stabilizer G y : Set G)}
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [DistribMulAction (stabilizer G y) W] [SMulCommClass (stabilizer G y) ℝ W]
    [ContinuousSMul (stabilizer G y) W] {hW : IsSmoothSubgroupAction I 𝓘(ℝ, W) W hy}
    {φ : TwistedProduct (stabilizer G y) W → M} (hφ : IsSmoothTube I IM hW φ)
    (h0 : φ (TwistedProduct.mk 1 0) = y) {V : Type*} [AddCommGroup V] [Module ℝ V]
    [DistribMulAction (stabilizer G y) V]
    (hyV : y ∈ (normalStratum I IM (stabilizer G y) V : SubMulAction G M)) :
    finrank ℝ (fixedVectorSubspace (stabilizer G y) W) +
      finrank ℝ (Subgroup.QuotientModelSpace I (stabilizer G y)) + finrank ℝ V =
        finrank ℝ EM := by
  have h1 := hφ.finrank_add 0
  have h2 := Subgroup.finrank_quotientModelSpace_add_finrank_lieSubalgebraOfSubgroup I
    (stabilizer G y) hy
  change _ + finrank ℝ (SubgroupModelSpace I (stabilizer G y)) = _ at h2
  have h3 := finrank_normalQuotient_add (stabilizer G y) W
  have h4 := (IsConjugatePair.trans hyV
    (hφ.isConjugatePair_orbitNormalSpace h0).normalQuotient.symm).finrank_eq
  omega

omit [I.Boundaryless] [T2Space G] [CompactSpace G] [IM.Boundaryless] [T2Space M]
  [SecondCountableTopology M] in
/-- Every point of the stratum of `[H, V]` is `g y` for a point `y` of the stratum with isotropy
group `H`. -/
private theorem exists_smul_eq_of_mem {H : Subgroup G} {V : Type*} [AddCommGroup V] [Module ℝ V]
    [DistribMulAction H V] {x : M} (hxV : x ∈ (normalStratum I IM H V : SubMulAction G M)) :
    ∃ (a : G) (y : M), stabilizer G y = H ∧
      y ∈ (normalStratum I IM H V : SubMulAction G M) ∧ x = a • y := by
  obtain ⟨a, ha⟩ := IsConjugatePair.exists_map_conj_eq hxV
  exact ⟨a⁻¹, a • x, by rw [stabilizer_smul_eq_stabilizer_map_conj, ha],
    SubMulAction.smul_mem _ a hxV, (inv_smul_smul a x).symm⟩

/-- If the stratum of `[H, V]` is not empty, then `dim G ⧸ H + dim V ≤ dim M`. -/
theorem finrank_add_le_of_mem_normalStratum {H : Subgroup G} {V : Type*} [AddCommGroup V]
    [Module ℝ V] [DistribMulAction H V] {x : M}
    (hx : x ∈ (normalStratum I IM H V : SubMulAction G M)) :
    finrank ℝ (Subgroup.QuotientModelSpace I H) + finrank ℝ V ≤ finrank ℝ EM := by
  obtain ⟨a, y, rfl, hyV, -⟩ := exists_smul_eq_of_mem hx
  obtain ⟨m, ρ, hρ, φ, hφ, h0⟩ := exists_isSmoothTube I IM (G := G) y
  let _ := orthogonalDistribMulAction ρ
  have := smulCommClass_orthogonalDistribMulAction ρ
  have : ContinuousSMul (stabilizer G y) (EuclideanSpace ℝ (Fin m)) :=
    continuousSMul_orthogonalMulAction ρ hρ
  have := hφ.finrank_fixedVectorSubspace_add h0 hyV
  omega

/-- **Orbit charts of a stratum.** Let `V` be a representation of the closed subgroup `H` and
`α = [H, V]`. The stratum `M_α` is covered by orbit charts `G ⧸ H × F → M_α`, where `F` has
dimension `dim M - dim G ⧸ H - dim V`. -/
theorem exists_isOrbitChart_normalStratum {H : Subgroup G} (hH : IsClosed (H : Set G)) {V : Type*}
    [AddCommGroup V] [Module ℝ V] [DistribMulAction H V] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hF : finrank ℝ F = finrank ℝ EM - finrank ℝ (Subgroup.QuotientModelSpace I H) - finrank ℝ V)
    (x : (normalStratum I IM H V : SubMulAction G M)) :
    ∃ ψ, IsOrbitChart I hH IM F (normalStratum I IM H V : SubMulAction G M) ψ ∧ x ∈ range ψ := by
  obtain ⟨x, hxV⟩ := x
  obtain ⟨a, y, rfl, hyV, rfl⟩ := exists_smul_eq_of_mem hxV
  obtain ⟨m, ρ, hρ, φ, hφ, h0⟩ := exists_isSmoothTube I IM (G := G) y
  let _ := orthogonalDistribMulAction ρ
  have := smulCommClass_orthogonalDistribMulAction ρ
  have : ContinuousSMul (stabilizer G y) (EuclideanSpace ℝ (Fin m)) :=
    continuousSMul_orthogonalMulAction ρ hρ
  have hdim : finrank ℝ F =
      finrank ℝ (fixedVectorSubspace (stabilizer G y) (EuclideanSpace ℝ (Fin m))) := by
    have := hφ.finrank_fixedVectorSubspace_add h0 hyV
    omega
  let L := ContinuousLinearEquiv.ofFinrankEq hdim
  have hP := fixedProjection_coe ρ
  have hPH := fixedProjection_smul ρ
  have hmem (p : (G ⧸ stabilizer G y) × F) : φ (fixedInclusion L p) ∈
      (normalStratum I IM (stabilizer G y) V : SubMulAction G M) :=
    (hφ.apply_mk_mem_normalStratum_iff h0 hyV _ _).2 (L p.2).2
  let ψ : (G ⧸ stabilizer G y) × F →
      (normalStratum I IM (stabilizer G y) V : SubMulAction G M) :=
    fun p ↦ ⟨φ (fixedInclusion L p), hmem p⟩
  have hemb : IsEmbedding ψ :=
    (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).1
      (hφ.isEmbedding_comp_fixedInclusion L (fixedProjection ρ) hP hPH)
  have hrange : range ψ = Subtype.val ⁻¹' range φ := by
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨u, hu⟩
      obtain ⟨g, w, rfl⟩ := mk_surjective u
      have hw := (hφ.apply_mk_mem_normalStratum_iff h0 hyV g w).1 (hu ▸ z.2)
      refine ⟨((g : G ⧸ stabilizer G y), L.symm ⟨w, hw⟩), Subtype.ext ?_⟩
      refine (congrArg φ ((fixedInclusion_mk L g _).trans ?_)).trans hu
      rw [L.apply_symm_apply]
  refine ⟨ψ, ⟨fun g n v ↦ Subtype.ext ?_, ⟨hemb, ?_⟩,
    hφ.isImmersion_comp_fixedInclusion L (fixedProjection ρ) hP hPH⟩,
      (((a : G) : G ⧸ stabilizer G y), 0), Subtype.ext ?_⟩
  · exact (congrArg φ (fixedInclusion_smul L g n v)).trans (hφ.equivariant g _)
  · rw [hrange]
    exact hφ.isOpenEmbedding.isOpen_range.preimage continuous_subtype_val
  · refine (congrArg φ (fixedInclusion_mk L a 0)).trans ?_
    rw [map_zero, hφ.apply_mk]
    exact congrArg (a • ·) h0

/-! ### The smooth structures -/

section Structures

variable (I IM M) {H : Subgroup G} (hH : IsClosed (H : Set G)) (V : Type*) [AddCommGroup V]
  [Module ℝ V] [DistribMulAction H V]

/-- The model space `ℝᶜ`, `c = dim M - dim G ⧸ H - dim V`, of the orbit space of the stratum of
`[H, V]`. -/
abbrev StratumModelSpace (H : Subgroup G) (V : Type*) [AddCommGroup V] [Module ℝ V] : Type :=
  EuclideanSpace ℝ
    (Fin (finrank ℝ EM - finrank ℝ (Subgroup.QuotientModelSpace I H) - finrank ℝ V))

/-- The orbit charts of the stratum of `[H, V]` form an atlas of an orbit bundle. -/
theorem isOrbitAtlas_normalStratum :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
    IsOrbitAtlas 𝓘(ℝ, Subgroup.QuotientModelSpace I H) G
      (fun j : {ψ // IsOrbitChart I hH IM (StratumModelSpace (EM := EM) I H V)
        (normalStratum I IM H V : SubMulAction G M) ψ} ↦ j.1) :=
  isOrbitAtlas_orbitCharts I hH IM _
    (exists_isOrbitChart_normalStratum hH finrank_euclideanSpace_fin)

/-- The smooth structure on the stratum `M_α`, `α = [H, V]`, given by the orbit charts. -/
@[instance_reducible]
def normalStratumChartedSpace :
    ChartedSpace (ModelProd (Subgroup.QuotientModelSpace I H) (StratumModelSpace (EM := EM) I H V))
      (normalStratum I IM H V : SubMulAction G M) :=
  letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
  (isOrbitAtlas_normalStratum I IM M hH V).totalChartedSpace

omit [I.Boundaryless] [T2Space G] [CompactSpace G] [IM.Boundaryless] [T2Space M]
  [SecondCountableTopology M] in
/-- The orbit space `M_α/G ⊆ M/G` of a stratum is the orbit space of `M_α`. -/
theorem isOrbitProjection_normalStratum :
    IsOrbitProjection G (orbitProjection (normalStratum I IM H V : SubMulAction G M)) :=
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := IM) ∞
  isOrbitProjection_orbitProjection _

/-- The smooth structure on the orbit space `B_α ⊆ M/G` of the stratum `M_α`, `α = [H, V]`. -/
@[instance_reducible]
def normalStratumOrbitChartedSpace :
    ChartedSpace (StratumModelSpace (EM := EM) I H V)
      (orbitImage (normalStratum I IM H V : SubMulAction G M)) :=
  letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
  (isOrbitAtlas_normalStratum I IM M hH V).baseChartedSpace
    (isOrbitProjection_normalStratum I IM M V) ((1 : G) : G ⧸ H)

end Structures

end TopComb
