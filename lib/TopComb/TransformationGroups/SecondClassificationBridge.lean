module

public import TopComb.TransformationGroups.TubeTheoremAssembly
public import TopComb.TransformationGroups.ClosedSubgroupInduction

/-!
# The group `S = (N(H) ∩ N(K))/H` inside `N = N(H)/H`

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Sections
V.6 and V.7 (pp. 253–266) put `N = N(H)/H` and `S = (N(H) ∩ N(K))/H ⊆ N` for closed subgroups
`H ⊆ K` of a compact Lie group `G`. In Theorem V.3.2 the group `S` is a subgroup of
`N = TopComb.NormalizerQuotient H`, while the Tube Theorem V.4.2 produces principal bundles for the
group `S(π)`, the range of `TopComb.straighteningHom hHK` in `Homeo_I^G(M_π)`, `π : G/H → G/K` the
canonical projection. This file identifies the two.

* `TopComb.normalizerInfQuotient hHK`: the image `S` of `N(H) ∩ N(K)` in `N(H)/H`.
* `TopComb.normalizerInfQuotientEquiv hHK`: the isomorphism `S ≅ S(π)`, `n H ↦ R_n`; it is a
  homeomorphism for a compact Lie group `G` (`TopComb.isHomeomorph_normalizerInfQuotientEquiv`).
* The actions of `S` on `G/H` (right translation `g H ↦ g n⁻¹ H`, as a subgroup of `N`), on `G/K`
  and on `M_π` (`TopComb.SecondClassification.cylinderAction`, scoped instances) correspond to
  those of `S(π)` under this isomorphism (`TopComb.normalizerInfQuotientEquiv_smul_source`).
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction unitInterval TauCeti TauCeti.MappingCylinder

open scoped TopComb.CompactOpenHomeomorph TopComb.TubeTheorem Manifold ContDiff

namespace TopComb

open MappingCylinder

variable {G : Type*} [Group G] {H K : Subgroup G}

/-! ### The subgroup `S` of `N(H)/H` -/

/-- **The group `S = (N(H) ∩ N(K))/H`** (Bredon, *Introduction to Compact Transformation Groups*,
Section V.6, p. 254): the image of `N(H) ∩ N(K)` in `N(H)/H`, for subgroups `H ⊆ K`. -/
def normalizerInfQuotient (_hHK : H ≤ K) : Subgroup (NormalizerQuotient H) :=
  ((Subgroup.normalizer (K : Set G)).subgroupOf (Subgroup.normalizer (H : Set G))).map
    (QuotientGroup.mk' (H.subgroupOf (Subgroup.normalizer (H : Set G))))

variable (hHK : H ≤ K)

theorem mem_normalizerInfQuotient {x : NormalizerQuotient H} :
    x ∈ normalizerInfQuotient hHK ↔
      ∃ n : Subgroup.normalizer (H : Set G), (n : G) ∈ Subgroup.normalizer (K : Set G) ∧
        (n : NormalizerQuotient H) = x := by
  simp only [normalizerInfQuotient, Subgroup.mem_map, Subgroup.mem_subgroupOf,
    QuotientGroup.mk'_apply]

/-- The homomorphism `N(H) ∩ N(K) → N(H)/H`. -/
def normalizerInfToQuotient :
    ↥(Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G)) →*
      NormalizerQuotient H :=
  (QuotientGroup.mk' (H.subgroupOf (Subgroup.normalizer (H : Set G)))).comp
    (Subgroup.inclusion inf_le_left)

omit [Group G] in
theorem normalizerInfToQuotient_apply {G : Type*} [Group G] {H K : Subgroup G}
    (n : ↥(Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G))) :
    normalizerInfToQuotient (K := K) n =
      ((⟨n, (Subgroup.mem_inf.1 n.2).1⟩ : Subgroup.normalizer (H : Set G)) :
        NormalizerQuotient H) :=
  rfl

theorem range_normalizerInfToQuotient :
    (normalizerInfToQuotient (H := H) (K := K)).range = normalizerInfQuotient hHK := by
  ext x
  rw [MonoidHom.mem_range, mem_normalizerInfQuotient]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨_, (Subgroup.mem_inf.1 n.2).2, rfl⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨⟨n, Subgroup.mem_inf.2 ⟨n.2, hn⟩⟩, rfl⟩

theorem ker_normalizerInfToQuotient :
    (normalizerInfToQuotient (H := H) (K := K)).ker =
      H.subgroupOf (Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G)) := by
  ext n
  rw [MonoidHom.mem_ker, normalizerInfToQuotient_apply, QuotientGroup.eq_one_iff,
    Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]

/-- The element of `S` given by `n ∈ N(H) ∩ N(K)`. -/
def normalizerInfQuotientMk
    (n : ↥(Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G))) :
    normalizerInfQuotient hHK :=
  ⟨normalizerInfToQuotient n, (range_normalizerInfToQuotient hHK).le ⟨n, rfl⟩⟩

theorem coe_normalizerInfQuotientMk
    (n : ↥(Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G))) :
    (normalizerInfQuotientMk hHK n : NormalizerQuotient H) = normalizerInfToQuotient n :=
  rfl

theorem surjective_normalizerInfQuotientMk : Surjective (normalizerInfQuotientMk hHK) := by
  rintro ⟨x, hx⟩
  obtain ⟨n, rfl⟩ := (range_normalizerInfToQuotient hHK).ge hx
  exact ⟨n, rfl⟩

/-! ### The isomorphism `S ≅ S(π)` -/

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- **The isomorphism `S ≅ S(π)`** (Bredon, *Introduction to Compact Transformation Groups*,
p. 238 and Section V.6): the class of `n ∈ N(H) ∩ N(K)` in `N(H)/H` goes to the right translation
`R_n` of `M_π` (`TopComb.straighteningHom`); both groups are `(N(H) ∩ N(K))/H`. -/
def normalizerInfQuotientEquiv : normalizerInfQuotient hHK ≃* (straighteningHom hHK).range :=
  (MulEquiv.subgroupCongr (range_normalizerInfToQuotient hHK)).symm.trans <|
    (QuotientGroup.quotientKerEquivRange _).symm.trans <|
      (QuotientGroup.quotientMulEquivOfEq ((ker_normalizerInfToQuotient (K := K)).trans
        (straighteningHom_ker hHK).symm)).trans (QuotientGroup.quotientKerEquivRange _)

@[simp]
theorem normalizerInfQuotientEquiv_mk
    (n : ↥(Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G))) :
    normalizerInfQuotientEquiv hHK (normalizerInfQuotientMk hHK n) =
      ⟨straighteningHom hHK n, n, rfl⟩ := by
  have h : (QuotientGroup.quotientKerEquivRange normalizerInfToQuotient).symm
      ⟨normalizerInfToQuotient n, n, rfl⟩ = (n : _ ⧸ (normalizerInfToQuotient (K := K)).ker) :=
    (MulEquiv.symm_apply_eq _).2 rfl
  simp only [normalizerInfQuotientEquiv, MulEquiv.trans_apply]
  rw [show (MulEquiv.subgroupCongr (range_normalizerInfToQuotient hHK)).symm
      (normalizerInfQuotientMk hHK n) = ⟨normalizerInfToQuotient n, n, rfl⟩ from rfl, h]
  rfl

/-- **`S ≅ S(π)` is a homeomorphism** (Bredon, *Introduction to Compact Transformation Groups*,
p. 238): for a compact Lie group `G` and closed subgroups `H ⊆ K`, the isomorphism of `S`, with
the topology of a subspace of `N(H)/H`, onto the subgroup `S(π)` of `Homeo_I^G(M_π)` with the
compact-open topology is a homeomorphism. -/
theorem isHomeomorph_normalizerInfQuotientEquiv [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hH : IsClosed (H : Set G))
    (hK : IsClosed (K : Set G)) : IsHomeomorph (normalizerInfQuotientEquiv hHK) := by
  have := t2Space_straighteningGroup hHK hH hK
  have : T2Space G := hG.t2Space
  set P := Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G)
  have hPc : IsClosed (P : Set G) := (isClosed_normalizer hH).inter (isClosed_normalizer hK)
  have : CompactSpace P := isCompact_iff_compactSpace.1 hPc.isCompact
  have hmk : Continuous (normalizerInfQuotientMk hHK) :=
    (QuotientGroup.continuous_mk.comp
      (continuous_subtype_val.subtype_mk fun n : P => (Subgroup.mem_inf.1 n.2).1)).subtype_mk _
  have : CompactSpace (normalizerInfQuotient hHK) :=
    ⟨by simpa [(surjective_normalizerInfQuotientMk hHK).range_eq] using
      isCompact_univ.image hmk⟩
  have hq : IsQuotientMap (normalizerInfQuotientMk hHK) :=
    (hmk.isClosedMap).isQuotientMap hmk (surjective_normalizerInfQuotientMk hHK)
  have hc : Continuous (normalizerInfQuotientEquiv hHK) := by
    rw [hq.continuous_iff]
    refine ((continuous_straighteningHom hHK hG hH hK).subtype_mk
      (fun n => (⟨n, rfl⟩ : straighteningHom hHK n ∈ (straighteningHom hHK).range))).congr
      fun n => ?_
    simp only [comp_apply, normalizerInfQuotientEquiv_mk]
  exact (isHomeomorph_iff_continuous_bijective).2 ⟨hc, (normalizerInfQuotientEquiv hHK).bijective⟩

/-- The inverse of `S ≅ S(π)` is a homeomorphism as well. -/
theorem isHomeomorph_normalizerInfQuotientEquiv_symm [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hH : IsClosed (H : Set G))
    (hK : IsClosed (K : Set G)) : IsHomeomorph (normalizerInfQuotientEquiv hHK).symm := by
  have he := isHomeomorph_normalizerInfQuotientEquiv hHK hG hH hK
  have hfun : (⇑(he.homeomorph _).symm) = ⇑(normalizerInfQuotientEquiv hHK).symm :=
    funext fun x => (he.homeomorph _).symm_apply_eq.2
      ((normalizerInfQuotientEquiv hHK).apply_symm_apply x).symm
  rw [← hfun]
  exact (he.homeomorph _).symm.isHomeomorph

/-! ### The actions of `S` -/

namespace SecondClassification

set_option quotPrecheck false in
local notation "Mπ" => TauCeti.MappingCylinder (cosetProjection hHK).toContinuousMap

/-- **The action of `S` on `M_π`** through `S ≅ S(π)`: the class of `n ∈ N(H) ∩ N(K)` maps
`[t, g H]` to `[t, g n⁻¹ H]` and `g K` to `g n⁻¹ K`. -/
scoped instance cylinderAction : MulAction (normalizerInfQuotient hHK) Mπ :=
  MulAction.compHom _ (normalizerInfQuotientEquiv hHK).toMonoidHom

/-- **The action of `S` on `G/K`** through `S ≅ S(π)`: the class of `n ∈ N(H) ∩ N(K)` maps
`g K` to `g n⁻¹ K`. -/
scoped instance targetAction : MulAction (normalizerInfQuotient hHK) (G ⧸ K) :=
  MulAction.compHom _ (normalizerInfQuotientEquiv hHK).toMonoidHom

end SecondClassification

open scoped SecondClassification

set_option quotPrecheck false in
local notation "Mπ" => TauCeti.MappingCylinder (cosetProjection hHK).toContinuousMap

theorem normalizerInfQuotient_smul_cylinder (s : normalizerInfQuotient hHK) (m : Mπ) :
    s • m = normalizerInfQuotientEquiv hHK s • m :=
  rfl

theorem normalizerInfQuotient_smul_target (s : normalizerInfQuotient hHK) (y : G ⧸ K) :
    s • y = normalizerInfQuotientEquiv hHK s • y :=
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem normalizerInfQuotientMk_smul_source
    (n : ↥(Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G))) (g : G) :
    normalizerInfQuotientMk hHK n • (g : G ⧸ H) = ((g * (n : G)⁻¹ : G) : G ⧸ H) :=
  normalizerQuotient_smul_mk _ g

theorem normalizerInfQuotientMk_smul_mkCyl
    (n : ↥(Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G))) (t : I) (g : G) :
    normalizerInfQuotientMk hHK n • mkCyl (cosetProjection hHK).toContinuousMap (t, (g : G ⧸ H)) =
      mkCyl (cosetProjection hHK).toContinuousMap (t, ((g * (n : G)⁻¹ : G) : G ⧸ H)) := by
  rw [normalizerInfQuotient_smul_cylinder, normalizerInfQuotientEquiv_mk]
  exact straighteningHom_apply_mkCyl hHK n t g

theorem normalizerInfQuotientMk_smul_mkBase
    (n : ↥(Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G))) (g : G) :
    normalizerInfQuotientMk hHK n • mkBase (cosetProjection hHK).toContinuousMap (g : G ⧸ K) =
      mkBase (cosetProjection hHK).toContinuousMap ((g * (n : G)⁻¹ : G) : G ⧸ K) := by
  rw [normalizerInfQuotient_smul_cylinder, normalizerInfQuotientEquiv_mk]
  exact straighteningHom_apply_mkBase hHK n g

/-- **`S ≅ S(π)` intertwines the actions on `G/H`**: the right translations by `S ⊆ N(H)/H` and
by `S(π)` agree. -/
theorem normalizerInfQuotientEquiv_smul_source (s : normalizerInfQuotient hHK) (x : G ⧸ H) :
    normalizerInfQuotientEquiv hHK s • x = s • x := by
  obtain ⟨n, rfl⟩ := surjective_normalizerInfQuotientMk hHK s
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  refine mkCyl_zero_injective (f := (cosetProjection hHK).toContinuousMap) ?_
  have h := (preservesCylinder_range_straighteningHom hHK).smul_mkCyl
    (normalizerInfQuotientEquiv hHK (normalizerInfQuotientMk hHK n)) (0, (g : G ⧸ H))
  change mkCyl _ (0, _) = mkCyl _ (0, normalizerInfQuotientMk hHK n • (g : G ⧸ H))
  rw [normalizerInfQuotientMk_smul_source, ← normalizerInfQuotientMk_smul_mkCyl]
  exact h.symm

theorem normalizerInfQuotientMk_smul_target
    (n : ↥(Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G))) (g : G) :
    normalizerInfQuotientMk hHK n • (g : G ⧸ K) = ((g * (n : G)⁻¹ : G) : G ⧸ K) := by
  refine mkBase_injective (f := (cosetProjection hHK).toContinuousMap) ?_
  have h := (preservesCylinder_range_straighteningHom hHK).smul_mkBase
    (normalizerInfQuotientEquiv hHK (normalizerInfQuotientMk hHK n)) (g : G ⧸ K)
  rw [normalizerInfQuotient_smul_target, ← h, ← normalizerInfQuotientMk_smul_mkBase]
  rfl

/-- `S` acts on `M_π` by `[t, x] ↦ [t, s x]`. -/
theorem normalizerInfQuotient_smul_mkCyl (s : normalizerInfQuotient hHK) (q : I × G ⧸ H) :
    s • mkCyl (cosetProjection hHK).toContinuousMap q =
      mkCyl (cosetProjection hHK).toContinuousMap (q.1, s • q.2) := by
  rw [normalizerInfQuotient_smul_cylinder, ← normalizerInfQuotientEquiv_smul_source]
  exact (preservesCylinder_range_straighteningHom hHK).smul_mkCyl _ q

/-- `S` acts on `M_π` by `y ↦ s y` on the base. -/
theorem normalizerInfQuotient_smul_mkBase (s : normalizerInfQuotient hHK) (y : G ⧸ K) :
    s • mkBase (cosetProjection hHK).toContinuousMap y =
      mkBase (cosetProjection hHK).toContinuousMap (s • y) :=
  (preservesCylinder_range_straighteningHom hHK).smul_mkBase _ y

/-- **`π` is `S`-equivariant.** -/
theorem cosetProjection_normalizerInfQuotient_smul (s : normalizerInfQuotient hHK) (x : G ⧸ H) :
    cosetProjection hHK (s • x) = s • cosetProjection hHK x := by
  rw [← normalizerInfQuotientEquiv_smul_source, cosetProjection_range_smul]
  rfl

theorem smulCommClass_normalizerInfQuotient_cylinder :
    SMulCommClass G (normalizerInfQuotient hHK) Mπ :=
  have := smulCommClass_range_straighteningHom hHK
  ⟨fun g s m => smul_comm g (normalizerInfQuotientEquiv hHK s) m⟩

theorem smulCommClass_normalizerInfQuotient_target :
    SMulCommClass G (normalizerInfQuotient hHK) (G ⧸ K) :=
  have := smulCommClass_range_target hHK
  ⟨fun g s y => smul_comm g (normalizerInfQuotientEquiv hHK s) y⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem smulCommClass_normalizerInfQuotient_source :
    SMulCommClass G (normalizerInfQuotient hHK) (G ⧸ H) :=
  ⟨fun g s x => smul_comm g (s : NormalizerQuotient H) x⟩

namespace SecondClassification

attribute [scoped instance] smulCommClass_normalizerInfQuotient_cylinder
  smulCommClass_normalizerInfQuotient_target smulCommClass_normalizerInfQuotient_source

end SecondClassification

/-! ### Topology of `S` -/

section Topology

variable [CompactSpace G] (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
include hH

omit hHK [CompactSpace G] in
/-- `N(H)/H` is Hausdorff for a closed subgroup `H` of a compact group. -/
theorem t2Space_normalizerQuotient : T2Space (NormalizerQuotient H) := by
  have : IsClosed (H.subgroupOf (Subgroup.normalizer (H : Set G)) :
      Set (Subgroup.normalizer (H : Set G))) := hH.preimage continuous_subtype_val
  infer_instance

include hK in
/-- **`S` is compact.** -/
theorem compactSpace_normalizerInfQuotient : CompactSpace (normalizerInfQuotient hHK) := by
  set P := Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G)
  have hPc : IsClosed (P : Set G) := (isClosed_normalizer hH).inter (isClosed_normalizer hK)
  have : CompactSpace P := isCompact_iff_compactSpace.1 hPc.isCompact
  have hmk : Continuous (normalizerInfQuotientMk hHK) :=
    (QuotientGroup.continuous_mk.comp
      (continuous_subtype_val.subtype_mk fun n : P => (Subgroup.mem_inf.1 n.2).1)).subtype_mk _
  exact ⟨by simpa [(surjective_normalizerInfQuotientMk hHK).range_eq] using
    isCompact_univ.image hmk⟩

include hK in
/-- **`S` is closed in `N(H)/H`.** -/
theorem isClosed_normalizerInfQuotient :
    IsClosed (normalizerInfQuotient hHK : Set (NormalizerQuotient H)) := by
  have := t2Space_normalizerQuotient hH
  have := compactSpace_normalizerInfQuotient hHK hH hK
  have h := isCompact_univ.image (continuous_subtype_val (p := (· ∈ normalizerInfQuotient hHK)))
  rw [image_univ, Subtype.range_coe] at h
  exact h.isClosed

include hK in
/-- **`S` acts continuously on `M_π`.** -/
theorem continuousSMul_normalizerInfQuotient_cylinder
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    ContinuousSMul (normalizerInfQuotient hHK) Mπ := by
  have := MappingCylinder.compactSpace (cosetProjection hHK).toContinuousMap
  have hc := (isHomeomorph_normalizerInfQuotientEquiv hHK hG hH hK).continuous
  have : ContinuousSMul (Mπ ≃ₜ Mπ) Mπ := continuousSMul_homeomorph
  refine ⟨?_⟩
  have h1 : Continuous fun p : normalizerInfQuotient hHK × Mπ =>
      ((normalizerInfQuotientEquiv hHK p.1 : straighteningGroup hHK) : Mπ ≃ₜ Mπ) • p.2 :=
    ((continuous_subtype_val.comp (continuous_subtype_val.comp (hc.comp continuous_fst))).smul
      continuous_snd)
  exact h1

include hK in
/-- **`S` acts continuously on `G/K`.** -/
theorem continuousSMul_normalizerInfQuotient_target
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    ContinuousSMul (normalizerInfQuotient hHK) (G ⧸ K) := by
  have := continuousSMul_normalizerInfQuotient_cylinder hHK hH hK hG
  have := t2Space_cylinder (hHK := hHK) hH hK
  have he := isClosedEmbedding_mkBase (f := (cosetProjection hHK).toContinuousMap)
  refine ⟨he.isEmbedding.isInducing.continuous_iff.2 ?_⟩
  have : (mkBase (cosetProjection hHK).toContinuousMap ∘
      fun p : normalizerInfQuotient hHK × G ⧸ K => p.1 • p.2) =
      fun p => p.1 • mkBase (cosetProjection hHK).toContinuousMap p.2 := by
    funext p
    exact (normalizerInfQuotient_smul_mkBase hHK p.1 p.2).symm
  rw [this]
  exact continuous_fst.smul ((mkBase _).continuous.comp continuous_snd)

/-- The map `N(H) ⧸ (N(H) ∩ N(K)) → N ⧸ S`, `n (N(H) ∩ N(K)) ↦ (n H) S`. -/
def normalizerCosetMap :
    Subgroup.normalizer (H : Set G) ⧸
        (Subgroup.normalizer (K : Set G)).subgroupOf (Subgroup.normalizer (H : Set G)) →
      NormalizerQuotient H ⧸ normalizerInfQuotient hHK :=
  Quotient.lift (fun n : Subgroup.normalizer (H : Set G) =>
      ((n : NormalizerQuotient H) : NormalizerQuotient H ⧸ normalizerInfQuotient hHK))
    fun n n' h => by
      refine QuotientGroup.eq.2 ?_
      rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, mem_normalizerInfQuotient]
      exact ⟨_, Subgroup.mem_subgroupOf.1 (QuotientGroup.leftRel_apply.1 h), rfl⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] hH in
theorem normalizerCosetMap_mk (n : Subgroup.normalizer (H : Set G)) :
    normalizerCosetMap hHK (n : Subgroup.normalizer (H : Set G) ⧸
        (Subgroup.normalizer (K : Set G)).subgroupOf (Subgroup.normalizer (H : Set G))) =
      ((n : NormalizerQuotient H) : NormalizerQuotient H ⧸ normalizerInfQuotient hHK) :=
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] hH in
theorem bijective_normalizerCosetMap : Bijective (normalizerCosetMap hHK) := by
  refine ⟨fun x y hxy => ?_, fun q => ?_⟩
  · obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨n', rfl⟩ := QuotientGroup.mk_surjective y
    rw [normalizerCosetMap_mk, normalizerCosetMap_mk, QuotientGroup.eq, ← QuotientGroup.mk_inv,
      ← QuotientGroup.mk_mul, mem_normalizerInfQuotient] at hxy
    obtain ⟨m, hmK, hm⟩ := hxy
    have hh₀ := QuotientGroup.eq.1 hm
    refine QuotientGroup.eq.2 ?_
    rw [Subgroup.mem_subgroupOf] at hh₀ ⊢
    have hm' : n⁻¹ * n' = m * (m⁻¹ * (n⁻¹ * n')) := by group
    rw [hm', Subgroup.coe_mul]
    exact Subgroup.mul_mem _ hmK (Subgroup.le_normalizer (hHK hh₀))
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective x
    exact ⟨n, rfl⟩

omit [IsTopologicalGroup G] [CompactSpace G] hH in
theorem continuous_normalizerCosetMap : Continuous (normalizerCosetMap hHK) :=
  (QuotientGroup.continuous_mk.comp QuotientGroup.continuous_mk).quotient_lift _

omit [CompactSpace G] hH in
theorem isOpenMap_normalizerCosetMap : IsOpenMap (normalizerCosetMap hHK) := by
  intro U hU
  have h : normalizerCosetMap hHK '' U = (QuotientGroup.mk : NormalizerQuotient H → _) ''
      ((QuotientGroup.mk : Subgroup.normalizer (H : Set G) → NormalizerQuotient H) ''
        (QuotientGroup.mk ⁻¹' U)) := by
    ext q
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective x
      exact ⟨n, ⟨n, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
      exact ⟨_, hn, rfl⟩
  rw [h]
  exact QuotientGroup.isOpenMap_coe _ (QuotientGroup.isOpenMap_coe _
    (hU.preimage QuotientGroup.continuous_mk))

include hK in
/-- **`N → N ⧸ S` has local cross sections** (the hypothesis of Theorem V.3.1 for `S ⊆ N`), for a
compact Lie group `G` and closed subgroups `H ⊆ K`: they come from those of
`N(H) → N(H) ⧸ (N(H) ∩ N(K))`. -/
theorem exists_localSection_normalizerInfQuotient
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (q : NormalizerQuotient H ⧸
      normalizerInfQuotient hHK) :
    ∃ U : Set (NormalizerQuotient H ⧸ normalizerInfQuotient hHK), IsOpen U ∧ q ∈ U ∧
      ∃ τ : U → NormalizerQuotient H, Continuous τ ∧
        ∀ u, ((τ u : NormalizerQuotient H) : NormalizerQuotient H ⧸ normalizerInfQuotient hHK) =
          u := by
  set N' := Subgroup.normalizer (H : Set G)
  have hN' : IsClosed (N' : Set G) := isClosed_normalizer hH
  have : CompactSpace N' := isCompact_iff_compactSpace.1 hN'.isCompact
  obtain ⟨_, d, _, hL⟩ := isFiniteDimRealLieGroup_subgroup_of_isClosed hG N' hN'
  have : LieGroup (𝓡 d) ∞ N' := hL
  let θ : _ ≃ₜ NormalizerQuotient H ⧸ normalizerInfQuotient hHK :=
    (Equiv.ofBijective _ (bijective_normalizerCosetMap hHK)).toHomeomorphOfContinuousOpen
      (continuous_normalizerCosetMap hHK) (isOpenMap_normalizerCosetMap hHK)
  have hL' : IsClosed ((Subgroup.normalizer (K : Set G)).subgroupOf N' : Set N') :=
    (isClosed_normalizer hK).preimage continuous_subtype_val
  obtain ⟨U, hU, hqU, τ, hτ, hτq⟩ := exists_localSection_coset_of_lieGroup (𝓡 d) hL' (θ.symm q)
  refine ⟨θ.symm ⁻¹' U, hU.preimage θ.symm.continuous, hqU,
    fun v => ((τ ⟨θ.symm v, v.2⟩ : N') : NormalizerQuotient H), ?_, fun v => ?_⟩
  · exact QuotientGroup.continuous_mk.comp (hτ.comp ((θ.symm.continuous.comp
      continuous_subtype_val).subtype_mk _))
  · have h := congrArg θ (hτq ⟨θ.symm v, v.2⟩)
    rw [Homeomorph.apply_symm_apply] at h
    rw [← h]
    rfl

end Topology

/-! ### Transport of principal bundles along an isomorphism of groups -/

section Transport

variable {L₁ L₂ : Type*} [Group L₁] [Group L₂] [TopologicalSpace L₁] [TopologicalSpace L₂]

/-- A chart `L₂ × U ≅ p⁻¹(U)` composed with a homeomorphism `L₁ ≅ L₂`. -/
def BundleChart.transport {X B : Type*} [TopologicalSpace X] [TopologicalSpace B] {p : X → B}
    (e : L₁ ≃ₜ L₂) (φ : BundleChart L₂ p) : BundleChart L₁ p where
  base := φ.base
  isOpen_base := φ.isOpen_base
  toHomeomorph := (e.prodCongr (Homeomorph.refl _)).trans φ.toHomeomorph
  proj_toHomeomorph _ := φ.proj_toHomeomorph _

/-- **Transport of principal bundles.** Let `e : L₁ ≅ L₂` be an isomorphism of topological groups
and `X` a space with actions of `L₁` and `L₂` such that `e(k) x = k x`. If `p : X → B` is a
principal `L₂`-bundle, it is a principal `L₁`-bundle. -/
theorem HasEquivariantCharts.transport {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]
    [MulAction L₁ X] [MulAction L₂ X] {p : X → B} (e : L₁ ≃* L₂) (he : IsHomeomorph e)
    (hX : ∀ (k : L₁) (x : X), e k • x = k • x) (h : HasEquivariantCharts L₂ p) :
    HasEquivariantCharts L₁ p where
  continuous_proj := h.continuous_proj
  exists_chart b := by
    obtain ⟨φ, hφ, hb⟩ := h.exists_chart b
    refine ⟨BundleChart.transport he.homeomorph φ, fun g k u => ?_, hb⟩
    change φ (e (g * k), u) = g • φ (e k, u)
    rw [map_mul, ← hX]
    exact hφ (e g) (e k) u

/-- **Balanced products along an isomorphism of groups.** Let `e : L₁ ≅ L₂` be an isomorphism of
groups and `A`, `X` spaces with actions of `L₁` and `L₂` such that `e(k) a = k a` and
`e(k) x = k x`. Then `A ×_{L₁} X` and `A ×_{L₂} X` are the same quotient of `A × X`. -/
def balancedProductTransport {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    [MulAction L₁ A] [MulAction L₂ A] [MulAction L₁ X] [MulAction L₂ X] (e : L₁ ≃* L₂)
    (hA : ∀ (k : L₁) (a : A), e k • a = k • a) (hX : ∀ (k : L₁) (x : X), e k • x = k • x) :
    BalancedProduct L₁ A X ≃ₜ BalancedProduct L₂ A X where
  toFun := Quotient.map' id fun _ z' h => by
    obtain ⟨k, hk⟩ := h
    exact ⟨e k, by rw [← hk]; exact Prod.ext (hA k _) (hX k _)⟩
  invFun := Quotient.map' id fun _ z' h => by
    obtain ⟨k, hk⟩ := h
    refine ⟨e.symm k, ?_⟩
    rw [← hk]
    exact Prod.ext (show e.symm k • z'.1 = k • z'.1 by rw [← hA, e.apply_symm_apply])
      (show e.symm k • z'.2 = k • z'.2 by rw [← hX, e.apply_symm_apply])
  left_inv z := by
    induction z using Quotient.inductionOn
    rfl
  right_inv z := by
    induction z using Quotient.inductionOn
    rfl
  continuous_toFun := continuous_id.quotient_map' _
  continuous_invFun := continuous_id.quotient_map' _

omit [TopologicalSpace L₁] [TopologicalSpace L₂] in
@[simp]
theorem balancedProductTransport_mk {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    [MulAction L₁ A] [MulAction L₂ A] [MulAction L₁ X] [MulAction L₂ X] (e : L₁ ≃* L₂)
    (hA : ∀ (k : L₁) (a : A), e k • a = k • a) (hX : ∀ (k : L₁) (x : X), e k • x = k • x)
    (a : A) (x : X) :
    balancedProductTransport e hA hX (BalancedProduct.mk L₁ a x) = BalancedProduct.mk L₂ a x :=
  rfl

omit [TopologicalSpace L₁] [TopologicalSpace L₂] in
@[simp]
theorem balancedProductTransport_symm_mk {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    [MulAction L₁ A] [MulAction L₂ A] [MulAction L₁ X] [MulAction L₂ X] (e : L₁ ≃* L₂)
    (hA : ∀ (k : L₁) (a : A), e k • a = k • a) (hX : ∀ (k : L₁) (x : X), e k • x = k • x)
    (a : A) (x : X) :
    (balancedProductTransport e hA hX).symm (BalancedProduct.mk L₂ a x) =
      BalancedProduct.mk L₁ a x :=
  rfl

end Transport

end TopComb
