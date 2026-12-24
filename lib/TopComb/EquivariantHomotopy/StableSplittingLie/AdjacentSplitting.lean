module

public import TopComb.EquivariantHomotopy.FamilyHomology.UnionModels
public import TopComb.EquivariantHomotopy.StableSplittingLie.ConeInjective
public import TopComb.EquivariantHomotopy.StableSplittingLie.FamilySplitting

/-!
# The splitting map for adjacent families of closed subgroups

Let `𝔉₂ ⊆ 𝔉₁` be families of closed subgroups of the compact Lie group `G` such that `𝔉₁` consists
of `𝔉₂` and the conjugates of the maximal element `H` of `𝔉₁` (`TopComb.IsAdjacentClosedFamily`),
and let `(E₁, E₂)` be a pair of classifying spaces of `(𝔉₁, 𝔉₂)`. Let `C` be the mapping cone of
`Sᵇ ∧ (E₂⁺ ∧ X) → Sᵇ ∧ (E₁⁺ ∧ X)`. Then the composite

`ω₀ᵂ(T'; Sᵇ ∧ ((EW × E₁^H)⁺ ∧ X^H)) → ω₀ᴳ(T; Sᵇ ∧ (E₁⁺ ∧ X)) → ω₀ᴳ(T; C)`

is bijective (`TopComb.bijective_cone_familySplittingLie`): the space `C` is concentrated at `H`,
hence an element of `ω₀ᴳ(T; C)` is determined by its `H`-fixed points; and on the `H`-fixed points
the composite is given by the `W`-homotopy equivalence `EW × E₁^H → E₁^H`.

This is the inductive step in the proof of the splitting theorem of T. tom Dieck, *Transformation
Groups*, de Gruyter, 1987, II.(7.7), p. 153-155.
-/

@[expose] public section

noncomputable section

open Set Topology

open scoped ContDiff Manifold

namespace TopComb

universe u v

/-! ### Families of closed subgroups -/

section Families

variable {G : Type*} [Group G]

/-- The conjugate `g H g⁻¹` as the image and as the preimage of `H` under a conjugation. -/
theorem map_conj_eq_conjPreimage (g : G) (H : Subgroup G) :
    H.map (MulAut.conj g).toMonoidHom = conjPreimage g⁻¹ H := by
  ext x
  rw [Subgroup.mem_map, mem_conjPreimage]
  constructor
  · rintro ⟨h, hh, rfl⟩
    simpa [mul_assoc] using hh
  · intro h
    exact ⟨_, h, by simp [mul_assoc]⟩

variable [TopologicalSpace G]

/-- A closed subgroup which fixes a point of an `𝔉`-numerable space belongs to `𝔉`. -/
theorem IsOpenSubgroupFamily.mem_of_fixed {𝔉 : Set (Subgroup G)} (h : IsOpenSubgroupFamily 𝔉)
    {E : Type*} [TopologicalSpace E] [MulAction G E] (hE : IsFamilyNumerable 𝔉 E) {J : Subgroup G}
    (hJ : IsClosed (J : Set G)) {e : E} (he : ∀ k ∈ J, k • e = e) : J ∈ 𝔉 := by
  obtain ⟨L, hL, a, ha⟩ := hE.exists_stabilizer_le e
  refine h.of_le _ (h.conj L hL a⁻¹) J (fun k hk ↦ mem_conjPreimage.2 ?_) hJ
  rw [inv_inv]
  exact ha k (he k hk)

/-- `𝔉₁` consists of the family `𝔉₂` of closed subgroups and the conjugates of its maximal element
`H ∉ 𝔉₂` (T. tom Dieck, *Transformation Groups*, p. 151: adjacent families). -/
structure IsAdjacentClosedFamily (𝔉₁ 𝔉₂ : Set (Subgroup G)) (H : Subgroup G) : Prop where
  left : IsOpenSubgroupFamily 𝔉₁
  right : IsOpenSubgroupFamily 𝔉₂
  subset : 𝔉₂ ⊆ 𝔉₁
  mem : H ∈ 𝔉₁
  notMem : H ∉ 𝔉₂
  mem_or : ∀ L ∈ 𝔉₁, L ∈ 𝔉₂ ∨ ∃ g : G, L = conjPreimage g H

namespace IsAdjacentClosedFamily

variable [CompactSpace G] {𝔉₁ 𝔉₂ : Set (Subgroup G)} {H : Subgroup G}
  (h : IsAdjacentClosedFamily 𝔉₁ 𝔉₂ H)

omit [CompactSpace G] in
include h in
/-- The subgroup `H` is closed. -/
theorem isClosed : IsClosed (H : Set G) := h.left.isClosed H h.mem

include h in
/-- A subgroup of the family `𝔉₁` which contains `H` is equal to `H`. -/
theorem eq_of_le (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {L : Subgroup G} (hL : L ∈ 𝔉₁)
    (hle : H ≤ L) : L = H := by
  rcases h.mem_or L hL with hL' | ⟨g, rfl⟩
  · exact absurd (h.right.of_le L hL' H hle h.isClosed) h.notMem
  · exact conjPreimage_eq_of_le hG h.isClosed hle

end IsAdjacentClosedFamily

end Families

/-- For a maximal element `H` of a family `𝔉` of closed subgroups of a compact Lie group and a
classifying space `E` for `𝔉` the `W`-space `E^H` is a classifying space for the trivial family of
`W = NH/H`. -/
theorem isFamilyClassifying_fixedPoints_of_maximal {G : Type u} [Group G] [TopologicalSpace G]
    [CompactSpace G] [IsTopologicalGroup G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {𝔉 : Set (Subgroup G)}
    (h𝔉 : IsOpenSubgroupFamily 𝔉) {E : Type u} [TopologicalSpace E] [MulAction G E]
    [ContinuousSMul G E] (hE : IsFamilyClassifying 𝔉 E) {H : Subgroup G} (hH : H ∈ 𝔉)
    (hmax : ∀ L ∈ 𝔉, H ≤ L → L = H) :
    IsFamilyClassifying (G := NormalizerQuotient H) {⊥} (MulAction.fixedPoints H E) :=
  ⟨(nonempty_fixedPoints_equiv_milnorJoin hG h𝔉.isClosed hH
    (fun L hL g h ↦ hmax _ (h𝔉.conj L hL g) h) hE).some.trans freeFamilyEquiv⟩

/-! ### The mapping cone -/

section Cone

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G] {H : Subgroup G}
  {X : Type v} [TopologicalSpace X] [MulAction G X] {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀) (b : ℕ)

/-- For a pair `(E₁, E₂)` of classifying spaces of adjacent families the mapping cone of
`Sᵇ ∧ (E₂⁺ ∧ X) → Sᵇ ∧ (E₁⁺ ∧ X)` is concentrated at the maximal element `H`. -/
theorem IsAdjacentClosedFamily.isConcentratedAt_cone
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {𝔉₁ 𝔉₂ : Set (Subgroup G)}
    (h : IsAdjacentClosedFamily 𝔉₁ 𝔉₂ H) {D : GTopPair G} (hD : IsFamilyPair 𝔉₁ 𝔉₂ D) :
    IsConcentratedAt H (MappingCone.base SphereHalfSmash.fix
      (SphereHalfSmash.map hx₀ b D.subInclusion)) := by
  have := hG.isTopologicalGroup
  have h1 : ∀ K : Subgroup G, IsClosed (K : Set G) → K ∉ 𝔉₁ →
      ∀ z : MappingCone SphereHalfSmash.fix (SphereHalfSmash.map hx₀ b D.subInclusion),
        (∀ k ∈ K, k • z = z) → z = MappingCone.base _ _ := fun K hK h1 z hz ↦
    MappingCone.eq_base_of_fixed (J := (K : Set G))
      (fun z ↦ SphereHalfSmash.eq_base_of_fixed (J := K) fun e he ↦
        h1 (h.subset (h.right.mem_of_fixed hD.sub.isFamilyNumerable hK he)))
      (fun z ↦ SphereHalfSmash.eq_base_of_fixed (J := K) fun e he ↦
        h1 (h.left.mem_of_fixed hD.space.isFamilyNumerable hK he)) hz
  refine ⟨fun K hK hHK ↦ h1 K hK fun h2 ↦ hHK.ne (h.eq_of_le hG h2 hHK.le).symm, fun K hK hHK ↦ ?_⟩
  by_cases hK2 : K ∈ 𝔉₂
  · exact .inl (hD.hasPointedContraction_cone hx₀ b hK2)
  · refine .inr (h1 K hK fun h2 ↦ ?_)
    obtain ⟨g, rfl⟩ := (h.mem_or K h2).resolve_left hK2
    exact hHK g⁻¹ (by rw [map_conj_eq_conjPreimage, inv_inv])

end Cone

/-- The homomorphism from `ω₀ᴳ(T; Sᵇ ∧ (E'⁺ ∧ X))` to `ω₀ᴳ(T; C)`, where `C` is the mapping cone of
the map `Sᵇ ∧ (E⁺ ∧ X) → Sᵇ ∧ (E'⁺ ∧ X)` of a `G`-map `E → E'`. -/
def HalfSmashClasses.toCone {G : Type*} [Group G] [TopologicalSpace G] {T X : Type*}
    [TopologicalSpace T] [MulAction G T] {t₀ : T} (ht₀ : ∀ g : G, g • t₀ = t₀) [TopologicalSpace X]
    [MulAction G X] {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀) (b : ℕ) {E E' : Type*}
    [TopologicalSpace E] [MulAction G E] [TopologicalSpace E'] [MulAction G E']
    (φ : EquivariantMap G E E') : HalfSmashClasses ht₀ hx₀ b E' →+
      StableClassesOver (AdmissibleReps.continuous G) ht₀
        (MappingCone.smul_base SphereHalfSmash.fix (SphereHalfSmash.map hx₀ b φ)) :=
  StableClassesOver.mapHom (.id G t₀) (MappingCone.incl SphereHalfSmash.fix
    (SphereHalfSmash.map hx₀ b φ))

section Adjacent

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ F M} [I.Boundaryless]
  {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace M G]
  [LieGroup I ∞ G] [T2Space G] [CompactSpace G]
  {H : Subgroup G} (A : NormalizerTangent I H) {T T' : Type*} [TopologicalSpace T] [MulAction G T]
  [ContinuousSMul G T] {t₀ : T} {ht₀ : ∀ g : G, g • t₀ = t₀} [TopologicalSpace T']
  [MulAction (NormalizerQuotient H) T'] {t₀' : T'}
  {ht₀' : ∀ w : NormalizerQuotient H, w • t₀' = t₀'}
  {X : Type v} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X] {x₀ : X}
  (hx₀ : ∀ g : G, g • x₀ = x₀) (b : ℕ) {EW : Type u} [TopologicalSpace EW]
  [MulAction (NormalizerQuotient H) EW] [ContinuousSMul (NormalizerQuotient H) EW]

/-- **The splitting map for adjacent families.** The composite of the splitting map for `E₁` with
the map to the stable homotopy group of the mapping cone of
`Sᵇ ∧ (E₂⁺ ∧ X) → Sᵇ ∧ (E₁⁺ ∧ X)` is bijective. -/
theorem bijective_cone_familySplittingLie (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {𝔉₁ 𝔉₂ : Set (Subgroup G)} (h : IsAdjacentClosedFamily 𝔉₁ 𝔉₂ H)
    {D : GTopPair G} [T2Space D.carrier] (hD : IsFamilyPair 𝔉₁ 𝔉₂ D)
    (hEW : IsFamilyClassifying (G := NormalizerQuotient H) {⊥} EW) (hT : IsStableSphere ht₀)
    (s : SourceModel H t₀' t₀) :
    Function.Bijective fun z : HalfSmashClasses ht₀' (fixedBase_fix H hx₀) b
        (EW × MulAction.fixedPoints H D.carrier) ↦
      HalfSmashClasses.toCone ht₀ hx₀ b D.subInclusion
        (familySplittingLie A hx₀ b EW s D.carrier z) := by
  let f := SphereHalfSmash.map hx₀ b D.subInclusion
  have hc₀ : IsClosed ({x₀} : Set X) := isClosed_singleton
  -- the spaces of `H`-fixed points
  have h1 : IsFamilyClassifying (G := NormalizerQuotient H) {⊥}
      (MulAction.fixedPoints H D.carrier) :=
    isFamilyClassifying_fixedPoints_of_maximal hG h.left hD.space h.mem fun L hL ↦ h.eq_of_le hG hL
  have h2 := isFamilyClassifying_prod_fixedPoints hD.space h.mem hEW
  let π : EquivariantMap (NormalizerQuotient H) (EW × MulAction.fixedPoints H D.carrier)
      (MulAction.fixedPoints H D.carrier) := ⟨⟨Prod.snd, continuous_snd⟩, fun _ _ ↦ rfl⟩
  obtain ⟨ψ, hψ, hψ'⟩ := h2.exists_inverse h1 π
  have hπ := HalfSmashClasses.bijective_map (ht₀ := ht₀') (hx₀ := fixedBase_fix H hx₀) (b := b)
    hψ hψ'
  -- the model of the fixed points of the mapping cone
  let i₁ := (fixedPointsModel H hx₀).sphereHalfSmash b (fixedBase_fix H hx₀) hx₀
    (⟨Subtype.val, continuous_subtype_val⟩ : C(MulAction.fixedPoints H D.carrier, D.carrier))
    (isClosedEmbedding_fixedPoints H D.carrier) (fun _ _ ↦ rfl) fun e he ↦
      ⟨⟨e, fun k ↦ he ⟨k, Subgroup.le_normalizer k.2⟩ (weylProj_eq_one_iff.2 k.2)⟩, rfl⟩
  have hfix : ∀ z : SphereHalfSmash D.sub hx₀ b, (∀ k : Subgroup.normalizer (H : Set G),
      weylProj H k = 1 → k • z = z) → z = Smash.base := fun z hz ↦
    SphereHalfSmash.eq_base_of_fixed (J := H) (fun e he ↦ h.notMem
      (h.right.mem_of_fixed hD.sub.isFamilyNumerable h.isClosed he)) fun k hk ↦
        hz ⟨k, Subgroup.le_normalizer hk⟩ (weylProj_eq_one_iff.2 hk)
  let i := i₁.mappingCone SphereHalfSmash.fix f (SphereHalfSmash.isClosed_base D.sub hx₀ b hc₀)
    hfix
  have := SphereHalfSmash.continuousSMul_of_compactGroup D.carrier hx₀ b
  have := SphereHalfSmash.continuousSMul_of_compactGroup D.sub hx₀ b
  have := MappingCone.continuousSMul (SphereHalfSmash.fix (E := D.sub)) f
  have := A.compactSpace
  have := A.continuousSMul_source hx₀ b EW D.carrier
  -- the map to the fixed points is injective
  have hinj := StableClassesOver.fixedPoints_resHom_injective (hy₀ := MappingCone.smul_base _ f)
    hG h.isClosed hT (h.isConcentratedAt_cone hx₀ b hG hD) ht₀'
    (SphereHalfSmash.fix (E := MulAction.fixedPoints H D.carrier) (hx₀ := fixedBase_fix H hx₀)
      (b := b)) s.model i
  have hfp : ∀ z : HalfSmashClasses ht₀' (fixedBase_fix H hx₀) b
        (EW × MulAction.fixedPoints H D.carrier),
      StableClassesOver.fixedPoints (ℬ := AdmissibleReps.continuous (NormalizerQuotient H)) ht₀'
        (SphereHalfSmash.fix (E := MulAction.fixedPoints H D.carrier)
          (hx₀ := fixedBase_fix H hx₀) (b := b)) (weylProj_surjective H)
        (AdmissibleReps.hasFixedReps_continuous (isOpenQuotientMap_weylProj H)) s.model i
        (StableClassesOver.resHomSubgroup (Subgroup.normalizer (H : Set G))
          (HalfSmashClasses.toCone ht₀ hx₀ b D.subInclusion
            (familySplittingLie A hx₀ b EW s D.carrier z))) =
        HalfSmashClasses.map ht₀' (fixedBase_fix H hx₀) b π z := by
    intro z
    rw [show HalfSmashClasses.toCone ht₀ hx₀ b D.subInclusion
      (familySplittingLie A hx₀ b EW s D.carrier z) = _ from
        StableClassesOver.mapHom_splittingLie (hN := A.isClosed) (hy₀' := MappingCone.smul_base _ f)
          A.norm_smul A.equiv_smul s.proj (familyWeylMap H hx₀ b EW D.carrier) _ z]
    refine StableClassesOver.fixedPoints_splittingLie (hN := A.isClosed) A.norm_smul A.equiv_smul
      hG h.isClosed
      (SphereHalfSmash.isClosed_base _ (fixedBase_fix H hx₀) b isClosed_singleton)
      (SphereHalfSmash.free _ b fun w e he ↦ hEW.isFamilyNumerable.eq_one_of_smul_eq
        (congrArg Prod.fst he)) s.model s.proj_toMap i (fun q ↦ ?_) z
    induction q using SphereHalfSmash.induction with
    | hbase => rfl
    | hmk s e x => rfl
  refine ⟨fun z z' hz ↦ hπ.1 ?_, fun u ↦ ?_⟩
  · exact (hfp z).symm.trans ((congrArg (fun u ↦ StableClassesOver.fixedPoints ht₀' _
      (weylProj_surjective H) _ s.model i (StableClassesOver.resHomSubgroup _ u)) hz).trans
        (hfp z'))
  · obtain ⟨z, hz⟩ := hπ.2 (StableClassesOver.fixedPoints ht₀' _ (weylProj_surjective H)
      (AdmissibleReps.hasFixedReps_continuous (isOpenQuotientMap_weylProj H)) s.model i
      (StableClassesOver.resHomSubgroup (Subgroup.normalizer (H : Set G)) u))
    exact ⟨z, hinj ((hfp z).trans hz)⟩

end Adjacent

end TopComb
