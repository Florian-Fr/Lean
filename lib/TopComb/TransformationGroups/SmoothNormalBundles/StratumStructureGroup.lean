module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.HasGroupoid
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TopComb.TransformationGroups.FreeActionBundle
public import TopComb.TransformationGroups.SmoothActions.Strata

/-!
# The structure group of the bundle of the points of one orbit type

Let the compact Lie group `G` act smoothly on `M`, let `H` be a subgroup of `G`, let `M_(H)` be the
set of the points whose isotropy group is conjugate to `H`, and `M_H ⊆ M_(H)` the set of the points
with isotropy group `H`. The orbit map `M_(H) → M_(H)/G` is a bundle with fibre `G/H` and structure
group `N(H)/H`; its principal bundle is `M_H → M_(H)/G` (T. tom Dieck, *Transformation Groups*,
p. 71, proof of Proposition I.9.9).

* `hasEquivariantCharts_fixedSubMulAction`: for a `G`-space `X` with all orbits of type `G/H`, the
  map `X^H → X/G` is a principal `N(H)/H`-bundle;
* `isOrbitOfType_pointsOfTypeSubMulAction`, `mem_fixedSubMulAction_pointsOfType_iff`: all orbits of
  `M_(H)` have type `G/H`, and `(M_(H))^H = M_H`;
* `isStructureBundle_pointsOfType`, `hasEquivariantCharts_pointsOfType`: the bundle with the
  structure group `N(H)/H` and its principal bundle;
* `exists_smooth_transition`: the transition functions between smooth equivariant local
  trivializations of a map `A → B` with fibre `G/H` are smooth maps into `N(H)/H ⊆ G/H`, acting on
  `G/H` by right translation.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function Manifold TauCeti

open scoped ContDiff Manifold

namespace TopComb

/-! ### The principal bundle of a space with one orbit type -/

section OneOrbitType

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G] [CompactSpace G]
  {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [CompletelyRegularSpace X]
  [T2Space X] {H : Subgroup G}

omit [FiniteDimensional ℝ E] [ContinuousSMul G X] [CompletelyRegularSpace X] [T2Space X] in
include I in
/-- A coset `g H` that is fixed by `H` is the coset of an element of the normalizer. -/
theorem exists_normalizerQuotientToCoset_eq (hH : IsClosed (H : Set G)) {q : G ⧸ H}
    (hq : ∀ h ∈ H, h • q = q) : ∃ k : NormalizerQuotient H, normalizerQuotientToCoset k = q := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective q
  have hN : c⁻¹ ∈ Subgroup.normalizer (H : Set G) := by
    refine (mem_normalizer_iff_forall_conj_mem hH).2 fun h hh ↦ ?_
    have h1 := hq h hh
    rw [MulAction.Quotient.smul_coe, eq_comm, QuotientGroup.eq, smul_eq_mul, ← mul_assoc] at h1
    rwa [inv_inv]
  exact ⟨((⟨c, (Subgroup.inv_mem_iff _).1 hN⟩ : Subgroup.normalizer (H : Set G)) :
    NormalizerQuotient H), normalizerQuotientToCoset_mk _⟩

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] [ChartedSpace HG G] [CompactSpace G]
  [TopologicalSpace G] in
/-- The coset `n H` of an element of the normalizer is fixed by `H`. -/
theorem smul_normalizerQuotientToCoset (k : NormalizerQuotient H) {h : G} (hh : h ∈ H) :
    h • normalizerQuotientToCoset k = normalizerQuotientToCoset k := by
  rw [normalizerQuotientToCoset, ← rightTranslate_smul_comm]
  refine congrArg (rightTranslate k) ?_
  rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one, QuotientGroup.eq]
  simpa using hh

include I in
/-- **The principal bundle of a space with one orbit type.** Let the compact Lie group `G` act on
the completely regular Hausdorff space `X` with all orbits of type `G/H`. Then `X^H → X/G` is a
principal `N(H)/H`-bundle for the action of `N(H)/H` on `X^H`. -/
theorem hasEquivariantCharts_fixedSubMulAction (hX : ∀ x : X, IsOrbitOfType (orbit G x) H) :
    HasEquivariantCharts (NormalizerQuotient H)
      (fun x : fixedSubMulAction H X ↦ Quotient.mk (orbitRel G X) (x : X)) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  refine ⟨continuous_quotient_mk'.comp continuous_subtype_val, fun b ↦ ?_⟩
  obtain ⟨x₀, -⟩ := Quotient.exists_rep b
  have hH : IsClosed (H : Set G) := isClosed_of_isOrbitOfType hX x₀
  obtain ⟨φ, hφ, hb⟩ := (isStructureBundle_orbitMap_of_lieGroup I hX).exists_mem b
  let p : fixedSubMulAction H X → orbitRel.Quotient G X := fun x ↦ Quotient.mk _ (x : X)
  have hfix (z : NormalizerQuotient H × φ.base) :
      φ (normalizerQuotientToCoset z.1, z.2) ∈ fixedSubMulAction H X := fun h hh ↦ by
    rw [← hφ, smul_normalizerQuotientToCoset _ hh]
  let f : NormalizerQuotient H × φ.base → p ⁻¹' φ.base := fun z ↦
    ⟨⟨φ (normalizerQuotientToCoset z.1, z.2), hfix z⟩, by
      change Quotient.mk _ (φ (normalizerQuotientToCoset z.1, z.2)) ∈ φ.base
      rw [φ.proj_apply]
      exact z.2.2⟩
  have hf : IsEmbedding f := by
    refine (IsEmbedding.of_comp_iff (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)).1 ?_
    have h1 := (isClosedEmbedding_normalizerQuotientToCoset hH).isEmbedding.prodMap
      (IsEmbedding.id (X := φ.base))
    have h2 : IsEmbedding fun z : NormalizerQuotient H × φ.base ↦
        φ (normalizerQuotientToCoset z.1, z.2) :=
      IsEmbedding.subtypeVal.comp (φ.toHomeomorph.isEmbedding.comp h1)
    exact h2
  have hfs : Surjective f := by
    rintro ⟨⟨x, hx⟩, hxb⟩
    obtain ⟨⟨q, u⟩, hz⟩ := φ.exists_apply_eq x hxb
    have hq : ∀ h ∈ H, h • q = q := fun h hh ↦ by
      have h1 : φ (h • q, u) = φ (q, u) := by rw [hφ, hz, hx h hh]
      exact congrArg Prod.fst (φ.apply_injective h1)
    obtain ⟨k, rfl⟩ := exists_normalizerQuotientToCoset_eq I hH hq
    exact ⟨(k, u), Subtype.ext (Subtype.ext hz)⟩
  refine ⟨⟨φ.base, φ.isOpen_base, hf.toHomeomorphOfSurjective hfs, fun z ↦ φ.proj_apply _⟩,
    fun g k u ↦ Subtype.ext ?_, hb⟩
  induction g using QuotientGroup.induction_on with | H n =>
  change φ (normalizerQuotientToCoset ((n : NormalizerQuotient H) * k), u) =
    (n : G) • φ (normalizerQuotientToCoset k, u)
  rw [normalizerQuotientToCoset_mk_mul, hφ]

end OneOrbitType

/-! ### The points of one orbit type of a smooth action -/

section Stratum

/-- A locally compact Hausdorff space is completely regular, as a subspace of its one-point
compactification. -/
private theorem completelyRegularSpace_of_locallyCompact (X : Type*) [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] : CompletelyRegularSpace X :=
  have := (OnePoint.isOpenEmbedding_coe (X := X)).isEmbedding.t35Space
  inferInstance

variable {G : Type*} [Group G] {M : Type*} [MulAction G M]

variable (M) in
/-- All orbits of `M_(H)` have type `G/H`. -/
theorem isOrbitOfType_pointsOfTypeSubMulAction (H : Subgroup G)
    (x : (pointsOfTypeSubMulAction G H : SubMulAction G M)) : IsOrbitOfType (orbit G x) H := by
  refine orbitTypeOf_eq_mk_iff_isOrbitOfType.1 ?_
  rw [orbitTypeOf, SubMulAction.stabilizer_of_subMul]
  exact x.2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG)
  [TopologicalSpace G] [ChartedSpace HG G] [LieGroup I ∞ G] [CompactSpace G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
  [TopologicalSpace M] [ChartedSpace HM M] [T2Space M] [ContMDiffSMul I IM ∞ G M]

include I IM in
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ EM] in
/-- The fixed points of `H` in `M_(H)` are the points with isotropy group `H`. -/
theorem mem_fixedSubMulAction_pointsOfType_iff {H : Subgroup G}
    (x : (pointsOfTypeSubMulAction G H : SubMulAction G M)) :
    x ∈ fixedSubMulAction H (pointsOfTypeSubMulAction G H : SubMulAction G M) ↔
      stabilizer G (x : M) = H := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := IM) ∞
  rw [← SubMulAction.stabilizer_of_subMul]
  refine ⟨stabilizer_eq_of_mem_fixedSubMulAction (isOrbitOfType_pointsOfTypeSubMulAction M H),
    fun h k hk ↦ ?_⟩
  rw [← h] at hk
  exact hk

variable (M) in
include I IM in
/-- **The structure group of `M_(H) → M_(H)/G`** (T. tom Dieck, *Transformation Groups*, p. 71). Let
the compact Lie group `G` act smoothly on `M`. The equivariant charts make the orbit map
`M_(H) → M_(H)/G` a bundle with fibre `G/H` and structure group `N(H)/H`, acting on `G/H` by right
translation. -/
theorem isStructureBundle_pointsOfType (H : Subgroup G) :
    IsStructureBundle (fun (q : G ⧸ H) (k : NormalizerQuotient H) ↦ rightTranslate k q)
      (Quotient.mk (orbitRel G (pointsOfTypeSubMulAction G H : SubMulAction G M)))
      (orbitCharts G (pointsOfTypeSubMulAction G H : SubMulAction G M) H) := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := IM) ∞
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional IM
  have := completelyRegularSpace_of_locallyCompact M
  exact isStructureBundle_orbitMap_of_lieGroup I (isOrbitOfType_pointsOfTypeSubMulAction M H)

variable (M) in
include I IM in
/-- **The principal bundle of `M_(H) → M_(H)/G`** (T. tom Dieck, *Transformation Groups*, p. 71).
The map `M_H → M_(H)/G`, where `M_H` is the set of the points with isotropy group `H`, is a
principal `N(H)/H`-bundle. -/
theorem hasEquivariantCharts_pointsOfType (H : Subgroup G) :
    HasEquivariantCharts (NormalizerQuotient H)
      (fun x : fixedSubMulAction H (pointsOfTypeSubMulAction G H : SubMulAction G M) ↦
        Quotient.mk (orbitRel G (pointsOfTypeSubMulAction G H : SubMulAction G M)) x) := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := IM) ∞
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional IM
  have := completelyRegularSpace_of_locallyCompact M
  exact hasEquivariantCharts_fixedSubMulAction I (isOrbitOfType_pointsOfTypeSubMulAction M H)

variable (M) in
include I IM in
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ EM] in
/-- **`M_(H)` as an associated bundle** (T. tom Dieck, *Transformation Groups*, p. 71). The map
`[g H, x] ↦ g x` is an equivariant homeomorphism `G/H ×_{N(H)/H} M_H ≅ M_(H)`. -/
theorem exists_homeomorph_pointsOfType (H : Subgroup G) :
    ∃ Φ : BalancedProduct (NormalizerQuotient H) (G ⧸ H)
        (fixedSubMulAction H (pointsOfTypeSubMulAction G H : SubMulAction G M)) ≃ₜ
        (pointsOfTypeSubMulAction G H : SubMulAction G M),
      ∀ (g : G) (x), Φ (BalancedProduct.mk _ (g : G ⧸ H) x) = g • (x : _) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := IM) ∞
  exact ⟨fixedBalancedHomeomorph (isOrbitOfType_pointsOfTypeSubMulAction M H),
    fixedBalancedHomeomorph_mk (isOrbitOfType_pointsOfTypeSubMulAction M H)⟩

end Stratum

/-! ### Smooth transition functions -/

section Transition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G] [CompactSpace G]
  {H : Subgroup G}
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [ChartedSpace HN (G ⧸ H)]
  {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [MulAction G A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]

include I in
/-- **Smooth transition functions with values in `N(H)/H`** (T. tom Dieck, *Transformation Groups*,
p. 71, proof of Proposition I.9.9). Let `q : A → B` be an invariant map with two equivariant local
trivializations `Φ₁ : q⁻¹(W₁) → W₁ × G/H` and `Φ₂ : q⁻¹(W₂) → W₂ × G/H` over `W₁` and `W₂`, which
are diffeomorphisms. Then there is a continuous map `θ : W₁ ∩ W₂ → N(H)/H` such that
`Φ₂ Φ₁⁻¹(b, u) = (b, u θ(b))`, and `θ` is smooth as a map into `G/H ⊇ N(H)/H`. -/
theorem exists_smooth_transition (hH : IsClosed (H : Set G)) (q : C(A, B))
    (hq : ∀ (g : G) (y : A), q (g • y) = q y) {W₁ W₂ : TopologicalSpace.Opens B}
    (Φ₁ : W₁.comap q ≃ₘ^∞⟮IA, IB.prod IN⟯ (W₁ × (G ⧸ H)))
    (Φ₂ : W₂.comap q ≃ₘ^∞⟮IA, IB.prod IN⟯ (W₂ × (G ⧸ H)))
    (h₁ : ∀ y, ((Φ₁ y).1 : B) = q y)
    (hG₁ : ∀ (g : G) (y y' : W₁.comap q), (y' : A) = g • (y : A) → (Φ₁ y').2 = g • (Φ₁ y).2)
    (hG₂ : ∀ (g : G) (y y' : W₂.comap q), (y' : A) = g • (y : A) → (Φ₂ y').2 = g • (Φ₂ y).2) :
    ∃ θ : C(↥(W₁ ⊓ W₂), NormalizerQuotient H),
      ContMDiff IB IN ∞ (fun b ↦ normalizerQuotientToCoset (θ b)) ∧
        ∀ (y : A) (hy₁ : q y ∈ W₁) (hy₂ : q y ∈ W₂),
          (Φ₂ ⟨y, hy₂⟩).2 = rightTranslate (θ ⟨q y, hy₁, hy₂⟩) (Φ₁ ⟨y, hy₁⟩).2 := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let e₀ : G ⧸ H := ((1 : G) : G ⧸ H)
  -- The section `b ↦ Φ₁⁻¹(b, e H)` of `q` over `W₁ ∩ W₂`.
  let i₁ : ↥(W₁ ⊓ W₂) → W₁ := fun b ↦ ⟨b, b.2.1⟩
  let σ : ↥(W₁ ⊓ W₂) → W₁.comap q := fun b ↦ Φ₁.symm (i₁ b, e₀)
  have hΦσ (b) : Φ₁ (σ b) = (i₁ b, e₀) := Φ₁.apply_symm_apply _
  have hqσ (b) : q (σ b : A) = b := by
    rw [← h₁, hΦσ]
  have hσ : ContMDiff IB IA ∞ σ := Φ₁.symm.contMDiff.comp
    ((contMDiff_inclusion inf_le_left).prodMk contMDiff_const)
  let τ : ↥(W₁ ⊓ W₂) → W₂.comap q := fun b ↦ ⟨σ b, by
    change q (σ b : A) ∈ W₂
    rw [hqσ]
    exact b.2.2⟩
  have hτ : ContMDiff IB IA ∞ τ := by
    refine (ContMDiff.subtypeVal_comp_iff (W₂.comap q) τ).1 ?_
    exact (contMDiff_subtype_val (U := W₁.comap q)).comp hσ
  let ζ : ↥(W₁ ⊓ W₂) → G ⧸ H := fun b ↦ (Φ₂ (τ b)).2
  have hζ : ContMDiff IB IN ∞ ζ := contMDiff_snd.comp (Φ₂.contMDiff.comp hτ)
  -- The translates of the section.
  have hmove (g : G) (y : A) (hy₁ : q y ∈ W₁) (hy₂ : q y ∈ W₂)
      (hg : (Φ₁ ⟨y, hy₁⟩).2 = (g : G ⧸ H)) : y = g • (σ ⟨q y, hy₁, hy₂⟩ : A) := by
    have hmem : q (g • (σ ⟨q y, hy₁, hy₂⟩ : A)) ∈ W₁ := by
      rw [hq, hqσ]
      exact hy₁
    have h3 : Φ₁ ⟨y, hy₁⟩ = Φ₁ ⟨g • (σ ⟨q y, hy₁, hy₂⟩ : A), hmem⟩ := by
      refine Prod.ext (Subtype.ext ?_) ?_
      · rw [h₁, h₁]
        change q y = q (g • _)
        rw [hq, hqσ]
      · rw [hG₁ g (σ ⟨q y, hy₁, hy₂⟩) ⟨_, hmem⟩ rfl, hg, hΦσ]
        change _ = g • ((1 : G) : G ⧸ H)
        rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
    exact congrArg Subtype.val (Φ₁.injective h3)
  have hrange (b) : ζ b ∈ range (normalizerQuotientToCoset (H := H)) := by
    refine exists_normalizerQuotientToCoset_eq I hH fun h hh ↦ ?_
    have hb₁ : q (σ b : A) ∈ W₁ := (σ b).2
    have hb₂ : q (σ b : A) ∈ W₂ := (τ b).2
    have h3 := hmove h (σ b) hb₁ hb₂ (by
      refine (congrArg Prod.snd (hΦσ b)).trans ?_
      exact QuotientGroup.eq.2 (by simpa using hh))
    have h4 : (⟨q (σ b : A), hb₁, hb₂⟩ : ↥(W₁ ⊓ W₂)) = b := Subtype.ext (hqσ b)
    rw [h4] at h3
    exact (hG₂ h (τ b) (τ b) h3).symm
  obtain ⟨θ, hθ⟩ := exists_continuous_lift_of_isEmbedding
    (isClosedEmbedding_normalizerQuotientToCoset hH).isEmbedding hζ.continuous hrange
  refine ⟨θ, hζ.congr hθ, fun y hy₁ hy₂ ↦ ?_⟩
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (Φ₁ ⟨y, hy₁⟩).2
  have h3 := hmove g y hy₁ hy₂ hg.symm
  rw [← hg, rightTranslate_eq_smul, hθ]
  exact hG₂ g (τ ⟨q y, hy₁, hy₂⟩) ⟨y, hy₂⟩ h3

end Transition

end TopComb
