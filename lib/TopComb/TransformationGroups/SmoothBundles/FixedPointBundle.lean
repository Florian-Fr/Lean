module

public import TauCeti.Geometry.Manifold.Gluing.Basic
public import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
public import TopComb.TransformationGroups.SmoothActions.OrbitBundle
public import TopComb.TransformationGroups.SmoothBundles.NormalizerQuotient

/-!
# The smooth principal bundle of an orbit bundle

Let `G` be a compact Lie group, let `H` be a closed subgroup, and let `A` be the total space of an
orbit bundle with fibre `G/H`: a `G`-space with an atlas of equivariant coordinates
`φ_j : G/H × F → A` whose changes of coordinates are smooth (`IsOrbitAtlas`). The fixed set `A^H` is
a smooth manifold on which the Lie group `N(H)/H` acts smoothly and freely; it is the principal
bundle of `A → A/G`, and `A` is the associated bundle `G/H ×_{N(H)/H} A^H` (T. tom Dieck,
*Transformation Groups*, p. 71).

* `fixedOrbitChart h j`: the coordinates `N(H)/H × F → A^H`, `(n H, v) ↦ φ_j(n H, v)`;
  `isOrbitAtlas_fixedOrbitChart`: they form an atlas of an orbit bundle with the group `N(H)/H`;
* `fixedPointChartedSpace h`, `isSmoothEmbedding_fixedPoint_val`: `A^H` is a submanifold of `A`;
* `contMDiffSMul_fixedPoint`: `N(H)/H` acts smoothly on `A^H`;
* `exists_trivialization_fixedPoint`: `A^H → A/G` is a smooth principal `N(H)/H`-bundle;
* `cosetBalancedChartedSpace`, `cosetBalancedDiffeomorph`: the smooth manifold
  `G/H ×_{N(H)/H} A^H` and the equivariant diffeomorphism `[g H, a] ↦ g a` onto `A`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function Manifold TauCeti Filter

open scoped ContDiff Manifold

namespace TopComb

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- The local trivializations of an orbit bundle, for a smooth structure of the orbit space that
agrees with the one given by the orbit charts. -/
theorem IsOrbitAtlas.exists_trivialization_of_eq {EN : Type*} [NormedAddCommGroup EN]
    [NormedSpace ℝ EN] {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
    {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [Group G] [MulAction G N]
    [IsPretransitive G N] {A : Type*} [TopologicalSpace A] [MulAction G A] {J : Type*}
    {φ : J → N × F → A} (h : IsOrbitAtlas IN G φ) {B : Type*} [TopologicalSpace B] {q : A → B}
    (hq : IsOrbitProjection G q) (n₀ : N) (cs : ChartedSpace F B)
    (hcs : h.baseChartedSpace hq n₀ = cs) (b : B) :
    letI := h.totalChartedSpace
    ∃ (W : TopologicalSpace.Opens B) (_ : b ∈ W)
      (Φ : W.comap ⟨q, hq.isOpenQuotientMap.continuous⟩ ≃ₘ^∞⟮IN.prod 𝓘(ℝ, F),
        𝓘(ℝ, F).prod IN⟯ (W × N)),
      (∀ y, ((Φ y).1 : B) = q y) ∧
        ∀ (g : G) (y y' : W.comap ⟨q, hq.isOpenQuotientMap.continuous⟩), (y' : A) = g • (y : A) →
          (Φ y').2 = g • (Φ y).2 := by
  subst hcs
  exact h.exists_trivialization hq n₀ b

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G] {H : Subgroup G} (hH : IsClosed (H : Set G))
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {A : Type*} [TopologicalSpace A] [MulAction G A] {J : Type*} {φ : J → (G ⧸ H) × F → A}

/-- An atlas of orbit charts `φ_j : G/H × F → A` for the closed subgroup `H` of the Lie group `G`,
with the smooth structure of the homogeneous space `G/H`. -/
abbrev IsCosetAtlas (φ : J → (G ⧸ H) × F → A) : Prop :=
  letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
  IsOrbitAtlas 𝓘(ℝ, Subgroup.QuotientModelSpace I H) G φ

namespace IsCosetAtlas

variable {I hH} (h : IsCosetAtlas I hH φ)

/-- The smooth structure of `A` given by the orbit charts. -/
@[instance_reducible]
def total : ChartedSpace (ModelProd (Subgroup.QuotientModelSpace I H) F) A :=
  letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
  IsOrbitAtlas.totalChartedSpace h

include h in
omit [T2Space G] [CompactSpace G] [FiniteDimensional ℝ F] in
/-- The orbit charts are open embeddings. -/
theorem isOpenEmbedding_apply (j : J) : IsOpenEmbedding (φ j) :=
  letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
  IsOrbitAtlas.isOpenEmbedding h j

include h in
omit [T2Space G] [CompactSpace G] [FiniteDimensional ℝ F] in
/-- The orbit charts are equivariant. -/
theorem map_smul (j : J) (g : G) (q : G ⧸ H) (v : F) : φ j (g • q, v) = g • φ j (q, v) :=
  letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
  IsOrbitAtlas.apply_smul h j g q v

include h in
omit [T2Space G] [CompactSpace G] [FiniteDimensional ℝ F] in
/-- The orbit charts cover `A`. -/
theorem exists_apply_eq (a : A) : ∃ j q v, φ j (q, v) = a := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hH
  obtain ⟨j, p, hp⟩ := IsOrbitAtlas.cover h a
  exact ⟨j, p.1, p.2, hp⟩

/-! ### The atlas of the fixed set -/

include h in
omit [T2Space G] [CompactSpace G] in
omit [FiniteDimensional ℝ F] in
/-- A point `φ_j(k, v)` with `k` in `N(H)/H` is fixed by `H`. -/
theorem apply_mem_fixed (j : J) (k : NormalizerQuotient H) (v : F) :
    φ j (normalizerQuotientToCoset k, v) ∈ fixedSubMulAction H A := fun g hg ↦ by
  rw [← h.map_smul, smul_normalizerQuotientToCoset k hg]

include h in
omit [T2Space G] in
omit [FiniteDimensional ℝ F] in
/-- A point `φ_j(q, v)` is fixed by `H` only when `q` belongs to `N(H)/H`. -/
theorem exists_eq_of_apply_mem_fixed {j : J} {q : G ⧸ H} {v : F}
    (hq : φ j (q, v) ∈ fixedSubMulAction H A) :
    ∃ k : NormalizerQuotient H, normalizerQuotientToCoset k = q := by
  refine exists_normalizerQuotientToCoset_eq I hH fun g hg ↦ ?_
  have h1 : φ j (g • q, v) = φ j (q, v) := (h.map_smul j g q v).trans (hq g hg)
  exact congrArg Prod.fst ((h.isOpenEmbedding_apply j).injective h1)

/-- The coordinates `N(H)/H × F → A^H`, `(n H, v) ↦ φ_j(n H, v)`, of the fixed set. -/
def fixedOrbitChart (j : J) (p : NormalizerQuotient H × F) : fixedSubMulAction H A :=
  ⟨φ j (normalizerQuotientToCoset p.1, p.2), h.apply_mem_fixed j p.1 p.2⟩

omit [T2Space G] in
omit [FiniteDimensional ℝ F] in
/-- The coordinates of the fixed set are open embeddings. -/
theorem isOpenEmbedding_fixedOrbitChart (j : J) : IsOpenEmbedding (h.fixedOrbitChart j) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  refine ⟨(IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).1
    ((h.isOpenEmbedding_apply j).isEmbedding.comp
      ((isClosedEmbedding_normalizerQuotientToCoset hH).isEmbedding.prodMap IsEmbedding.id)), ?_⟩
  have h1 : range (h.fixedOrbitChart j) = Subtype.val ⁻¹' range (φ j) := by
    ext a
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨⟨q, v⟩, hq⟩
      obtain ⟨k, rfl⟩ := h.exists_eq_of_apply_mem_fixed (j := j) (q := q) (v := v) (hq ▸ a.2)
      exact ⟨(k, v), Subtype.ext hq⟩
  rw [h1]
  exact (h.isOpenEmbedding_apply j).isOpen_range.preimage continuous_subtype_val

omit [T2Space G] [CompactSpace G] [FiniteDimensional ℝ F] in
/-- The coordinates of the fixed set are equivariant. -/
theorem fixedOrbitChart_smul (j : J) (k k' : NormalizerQuotient H) (v : F) :
    h.fixedOrbitChart j (k * k', v) = k • h.fixedOrbitChart j (k', v) := by
  induction k using QuotientGroup.induction_on with | H n =>
  refine Subtype.ext ?_
  refine Eq.trans ?_ (h.map_smul j (n : G) (normalizerQuotientToCoset k') v)
  exact congrArg (fun q ↦ φ j (q, v)) (normalizerQuotientToCoset_mk_mul n k')

omit [CompactSpace G] in
/-- The coordinates of the fixed set are immersions into `A`. -/
theorem isImmersion_val_fixedOrbitChart (j : J) :
    letI := normalizerQuotientChartedSpace I hH
    letI := h.total
    IsImmersion (𝓘(ℝ, NormalizerQuotientModelSpace I H hH).prod 𝓘(ℝ, F))
      (𝓘(ℝ, Subgroup.QuotientModelSpace I H).prod 𝓘(ℝ, F)) ∞
      (Subtype.val ∘ h.fixedOrbitChart j) := by
  let _ := normalizerQuotientChartedSpace I hH
  have := lieGroup_normalizerQuotient I hH
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hH
  have := Subgroup.isManifold_quotientOfIsClosed (I := I) hH
  let _ := h.total
  have : IsManifold (𝓘(ℝ, Subgroup.QuotientModelSpace I H).prod 𝓘(ℝ, F)) ∞ A :=
    IsOrbitAtlas.isManifold_total h
  have h1 : IsImmersion (𝓘(ℝ, NormalizerQuotientModelSpace I H hH).prod 𝓘(ℝ, F))
      (𝓘(ℝ, Subgroup.QuotientModelSpace I H).prod 𝓘(ℝ, F)) ∞
      (Prod.map (normalizerQuotientToCoset (H := H)) (id : F → F)) :=
    (isImmersion_normalizerQuotientToCoset I hH).prodMap IsImmersion.id
  refine TauCeti.isImmersion_iff_forall_isImmersionAt.2 fun p ↦ ?_
  have h2 : IsImmersionAt (𝓘(ℝ, NormalizerQuotientModelSpace I H hH).prod 𝓘(ℝ, F))
      (𝓘(ℝ, Subgroup.QuotientModelSpace I H).prod 𝓘(ℝ, F)) ∞
      (φ j ∘ Prod.map (normalizerQuotientToCoset (H := H)) (id : F → F)) p :=
    isImmersionAt_isLocalDiffeomorphAt_comp
      (IsOrbitAtlas.isLocalDiffeomorph_total h j _) (h1.isImmersionAt p)
  exact h2

/-- **The atlas of the fixed set.** The coordinates `N(H)/H × F → A^H` form an atlas of an orbit
bundle for the group `N(H)/H`. -/
theorem isOrbitAtlas_fixedOrbitChart :
    letI := normalizerQuotientChartedSpace I hH
    IsOrbitAtlas 𝓘(ℝ, NormalizerQuotientModelSpace I H hH) (NormalizerQuotient H)
      h.fixedOrbitChart := by
  let _ := normalizerQuotientChartedSpace I hH
  have := lieGroup_normalizerQuotient I hH
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hH
  have := Subgroup.isManifold_quotientOfIsClosed (I := I) hH
  let _ := h.total
  have : IsManifold (𝓘(ℝ, Subgroup.QuotientModelSpace I H).prod 𝓘(ℝ, F)) ∞ A :=
    IsOrbitAtlas.isManifold_total h
  refine
    { isOpenEmbedding := h.isOpenEmbedding_fixedOrbitChart
      apply_smul := h.fixedOrbitChart_smul
      cover := fun a ↦ ?_
      exists_transition := exists_contMDiffAt_transition_of_isImmersion
        h.isOpenEmbedding_fixedOrbitChart h.isImmersion_val_fixedOrbitChart }
  obtain ⟨j, q, v, hq⟩ := h.exists_apply_eq (a : A)
  obtain ⟨k, rfl⟩ := h.exists_eq_of_apply_mem_fixed (j := j) (q := q) (v := v) (hq ▸ a.2)
  exact ⟨j, (k, v), Subtype.ext hq⟩

/-! ### The manifold `A^H` -/

/-- The smooth structure of the fixed set `A^H`. -/
@[instance_reducible]
def fixedPointChartedSpace :
    ChartedSpace (ModelProd (NormalizerQuotientModelSpace I H hH) F) (fixedSubMulAction H A) :=
  letI := normalizerQuotientChartedSpace I hH
  h.isOrbitAtlas_fixedOrbitChart.totalChartedSpace

/-- The fixed set `A^H` is a smooth manifold. -/
theorem isManifold_fixedPoint :
    letI := h.fixedPointChartedSpace
    IsManifold (𝓘(ℝ, NormalizerQuotientModelSpace I H hH).prod 𝓘(ℝ, F)) ∞
      (fixedSubMulAction H A) :=
  letI := normalizerQuotientChartedSpace I hH
  haveI := lieGroup_normalizerQuotient I hH
  h.isOrbitAtlas_fixedOrbitChart.isManifold_total

/-- **The fixed set `A^H` is a submanifold of `A`.** -/
theorem isSmoothEmbedding_fixedPoint_val :
    letI := h.fixedPointChartedSpace
    letI := h.total
    IsSmoothEmbedding (𝓘(ℝ, NormalizerQuotientModelSpace I H hH).prod 𝓘(ℝ, F))
      (𝓘(ℝ, Subgroup.QuotientModelSpace I H).prod 𝓘(ℝ, F)) ∞
      (Subtype.val : fixedSubMulAction H A → A) := by
  let _ := normalizerQuotientChartedSpace I hH
  have := lieGroup_normalizerQuotient I hH
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hH
  have := Subgroup.isManifold_quotientOfIsClosed (I := I) hH
  let _ := h.fixedPointChartedSpace
  have := h.isManifold_fixedPoint
  let _ := h.total
  have h1 := h.isOrbitAtlas_fixedOrbitChart
  refine ⟨TauCeti.isImmersion_iff_forall_isImmersionAt.2 fun a ↦ ?_, IsEmbedding.subtypeVal⟩
  obtain ⟨j, p, rfl⟩ := h1.cover a
  exact (isImmersionAt_comp_isLocalDiffeomorphAt_iff (h1.isLocalDiffeomorph_total j p)).1
    ((h.isImmersion_val_fixedOrbitChart j).isImmersionAt p)

/-- **`N(H)/H` acts smoothly on `A^H`.** -/
theorem contMDiffSMul_fixedPoint :
    letI := normalizerQuotientChartedSpace I hH
    letI := h.fixedPointChartedSpace
    ContMDiffSMul 𝓘(ℝ, NormalizerQuotientModelSpace I H hH)
      (𝓘(ℝ, NormalizerQuotientModelSpace I H hH).prod 𝓘(ℝ, F)) ∞ (NormalizerQuotient H)
      (fixedSubMulAction H A) :=
  letI := normalizerQuotientChartedSpace I hH
  haveI := lieGroup_normalizerQuotient I hH
  h.isOrbitAtlas_fixedOrbitChart.contMDiffSMul_total

/-! ### The principal bundle `A^H → A/G` -/

section Projection

variable {B : Type*} [TopologicalSpace B] {q : A → B} (hq : IsOrbitProjection G q)

/-- The smooth structure of the orbit space `B = A/G` given by the orbit charts. -/
@[instance_reducible]
def base : ChartedSpace F B :=
  letI := Subgroup.quotientChartedSpaceOfIsClosed I hH
  IsOrbitAtlas.baseChartedSpace h hq ((1 : G) : G ⧸ H)

include h hq in
omit [T2Space G] [FiniteDimensional ℝ F] in
/-- The restriction to `A^H` of the orbit map of `A` is the orbit map of the action of `N(H)/H` on
`A^H`. -/
theorem isOrbitProjection_fixedPoint :
    IsOrbitProjection (NormalizerQuotient H) (fun a : fixedSubMulAction H A ↦ q (a : A)) := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hH
  have heq (a b : fixedSubMulAction H A) :
      q (a : A) = q (b : A) ↔ ∃ k : NormalizerQuotient H, k • a = b := by
    refine (hq.apply_eq_iff _ _).trans ⟨?_, ?_⟩
    · rintro ⟨g, hg⟩
      obtain ⟨j, c, v, hc⟩ := h.exists_apply_eq (a : A)
      obtain ⟨k, rfl⟩ := h.exists_eq_of_apply_mem_fixed (j := j) (q := c) (v := v) (hc ▸ a.2)
      have hb : φ j (g • normalizerQuotientToCoset k, v) = b := by rw [h.map_smul, hc, hg]
      obtain ⟨k', hk'⟩ := h.exists_eq_of_apply_mem_fixed (j := j) (hb ▸ b.2)
      refine ⟨k' * k⁻¹, ?_⟩
      have ha : a = h.fixedOrbitChart j (k, v) := Subtype.ext hc.symm
      have hb' : b = h.fixedOrbitChart j (k', v) :=
        Subtype.ext (hb.symm.trans (congrArg (fun q ↦ φ j (q, v)) hk'.symm))
      rw [ha, hb', ← h.fixedOrbitChart_smul, inv_mul_cancel_right]
    · rintro ⟨k, rfl⟩
      induction k using QuotientGroup.induction_on with | H n =>
      exact ⟨n, rfl⟩
  refine ⟨⟨fun b ↦ ?_, hq.isOpenQuotientMap.continuous.comp continuous_subtype_val, ?_⟩, heq⟩
  · obtain ⟨a, rfl⟩ := hq.isOpenQuotientMap.surjective b
    obtain ⟨j, c, v, rfl⟩ := h.exists_apply_eq a
    refine ⟨h.fixedOrbitChart j (1, v), ?_⟩
    exact (IsOrbitAtlas.proj_apply_eq_iff h hq j _ (c, v)).2 rfl
  · refine IsOpenMap.of_nhds_le fun a ↦ ?_
    obtain ⟨j, c, v, hc⟩ := h.exists_apply_eq (a : A)
    obtain ⟨k, rfl⟩ := h.exists_eq_of_apply_mem_fixed (j := j) (q := c) (v := v) (hc ▸ a.2)
    obtain rfl : h.fixedOrbitChart j (k, v) = a := Subtype.ext hc
    rw [← (h.isOpenEmbedding_fixedOrbitChart j).map_nhds_eq, Filter.map_map]
    have h1 : (fun a : fixedSubMulAction H A ↦ q (a : A)) ∘ h.fixedOrbitChart j =
        (fun w : F ↦ q (φ j (((1 : G) : G ⧸ H), w))) ∘ Prod.snd :=
      funext fun p ↦ IsOrbitAtlas.proj_apply h hq ((1 : G) : G ⧸ H) j _
    have h2 : IsOpenMap ((fun w : F ↦ q (φ j (((1 : G) : G ⧸ H), w))) ∘
        (Prod.snd : NormalizerQuotient H × F → F)) :=
      (IsOrbitAtlas.isOpenEmbedding_base h hq ((1 : G) : G ⧸ H) j).isOpenMap.comp isOpenMap_snd
    rw [← h1] at h2
    exact h2.nhds_le (k, v)

/-- The smooth structure of `B = A/G` as the orbit space of `A` agrees with the one as the orbit
space of `A^H`. -/
theorem baseChartedSpace_fixedPoint :
    letI := normalizerQuotientChartedSpace I hH
    h.isOrbitAtlas_fixedOrbitChart.baseChartedSpace (h.isOrbitProjection_fixedPoint hq)
      (1 : NormalizerQuotient H) = h.base hq := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hH
  have key (n₀ : G ⧸ H) (hn₀ : n₀ = ((1 : G) : G ⧸ H)) :
      IsOrbitAtlas.baseChartedSpace h hq n₀ = h.base hq := by
    subst hn₀
    rfl
  exact key (normalizerQuotientToCoset 1) (normalizerQuotientToCoset_mk 1)

/-- **`A^H → A/G` is a smooth principal `N(H)/H`-bundle.** Every point of the orbit space `B = A/G`
has an open neighbourhood `W` with an `N(H)/H`-equivariant diffeomorphism from the part of `A^H`
over `W` to `W × N(H)/H` over `W`. -/
theorem exists_trivialization_fixedPoint (b : B) :
    letI := normalizerQuotientChartedSpace I hH
    letI := h.fixedPointChartedSpace
    letI := h.base hq
    ∃ (W : TopologicalSpace.Opens B) (_ : b ∈ W)
      (Φ : W.comap ⟨fun a : fixedSubMulAction H A ↦ q (a : A),
          (h.isOrbitProjection_fixedPoint hq).isOpenQuotientMap.continuous⟩
        ≃ₘ^∞⟮𝓘(ℝ, NormalizerQuotientModelSpace I H hH).prod 𝓘(ℝ, F),
          𝓘(ℝ, F).prod 𝓘(ℝ, NormalizerQuotientModelSpace I H hH)⟯ (W × NormalizerQuotient H)),
      (∀ y, ((Φ y).1 : B) = q ((y : fixedSubMulAction H A) : A)) ∧
        ∀ (k : NormalizerQuotient H) (y y' : W.comap ⟨fun a : fixedSubMulAction H A ↦ q (a : A),
          (h.isOrbitProjection_fixedPoint hq).isOpenQuotientMap.continuous⟩),
          (y' : fixedSubMulAction H A) = k • (y : fixedSubMulAction H A) →
            (Φ y').2 = k * (Φ y).2 := by
  let _ := normalizerQuotientChartedSpace I hH
  have := lieGroup_normalizerQuotient I hH
  exact h.isOrbitAtlas_fixedOrbitChart.exists_trivialization_of_eq
    (h.isOrbitProjection_fixedPoint hq) 1 _ (h.baseChartedSpace_fixedPoint hq) b

end Projection

end IsCosetAtlas

end TopComb
