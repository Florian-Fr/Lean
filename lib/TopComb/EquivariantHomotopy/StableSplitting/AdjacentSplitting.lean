module

public import TopComb.EquivariantHomotopy.StableSplitting.FamilySplitting

/-!
# The splitting map for adjacent families

Let `𝔉₂ ⊆ 𝔉₁` be families of subgroups of the finite group `G` such that `𝔉₁` consists of `𝔉₂` and
the conjugates of the maximal element `H` of `𝔉₁`, and let `(E₁, E₂)` be a pair of classifying
spaces of `(𝔉₁, 𝔉₂)`. Let `C` be the mapping cone of `Sᵇ ∧ (E₂⁺ ∧ X) → Sᵇ ∧ (E₁⁺ ∧ X)`. Then

`ω₀ᵂ(T'; Sᵇ ∧ ((EW × E₁^H)⁺ ∧ X^H)) → ω₀ᴳ(T; Sᵇ ∧ (E₁⁺ ∧ X)) → ω₀ᴳ(T; C)`

is bijective (`TopComb.bijective_cone_familySplitting`): the space `C` has a pointed `K`-contraction
for `K ∈ 𝔉₂` and only the base point of `C` is fixed by subgroups which are not in `𝔉₁`, hence an
element of `ω₀ᴳ(T; C)` is determined by its `H`-fixed points; and on the `H`-fixed points the
composite is given by the `W`-homotopy equivalence `EW × E₁^H → E₁^H`.

This is the inductive step in the proof of the splitting theorem of T. tom Dieck, *Transformation
Groups*, de Gruyter, 1987, Section II.7.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval OnePoint

namespace TopComb

universe u v

section Contraction

variable {G : Type u} [Group G] [TopologicalSpace G] {X : Type v} [TopologicalSpace X]
  [MulAction G X] {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀) (b : ℕ)

/-- The inclusion of the subspace of a pair of `G`-spaces. -/
def GTopPair.subInclusion (D : GTopPair G) : EquivariantMap G D.sub D.carrier :=
  ⟨⟨Subtype.val, continuous_subtype_val⟩, fun _ _ ↦ rfl⟩

omit [TopologicalSpace G] in
theorem SphereHalfSmash.family_smul {E E' : Type*} [TopologicalSpace E] [MulAction G E]
    [TopologicalSpace E'] [MulAction G E'] (a : C(I × E, E')) {t : I} {g : G}
    (h : ∀ e, a (t, g • e) = g • a (t, e)) (z : SphereHalfSmash E hx₀ b) :
    family hx₀ b a (t, g • z) = g • family hx₀ b a (t, z) := by
  induction z using induction with
  | hbase => rfl
  | hmk s e x =>
    rw [smul_mk, family_mk, family_mk, smul_mk, h]

/-- For a pair `(E₁, E₂)` of classifying spaces of families `(𝔉₁, 𝔉₂)` and `K ∈ 𝔉₂` the mapping cone
of `Sᵇ ∧ (E₂⁺ ∧ X) → Sᵇ ∧ (E₁⁺ ∧ X)` has a pointed `K`-contraction. -/
theorem IsFamilyPair.hasPointedContraction_cone [IsTopologicalGroup G]
    {𝔉₁ 𝔉₂ : Set (Subgroup G)} {D : GTopPair G}
    (hD : IsFamilyPair 𝔉₁ 𝔉₂ D) {K : Subgroup G} (hK : K ∈ 𝔉₂) :
    HasPointedContraction K (MappingCone.base SphereHalfSmash.fix
      (SphereHalfSmash.map hx₀ b D.subInclusion)) := by
  obtain ⟨e₀, he₀, k, hkK, hk0, hk1, hks⟩ := hD.exists_contraction hK
  let l : C(I × D.sub, D.sub) := ⟨fun p ↦ ⟨k (p.1, p.2.1), hks p.1 _ p.2.2⟩, by fun_prop⟩
  have he : ∀ g ∈ K, g • (⟨e₀, he₀⟩ : D.sub) = ⟨e₀, he₀⟩ := fun g hg ↦
    Subtype.ext (SubgroupContractible.smul_eq hkK hk1 hg)
  refine MappingCone.hasPointedContraction _ _ (SphereHalfSmash.family hx₀ b l)
    (SphereHalfSmash.family hx₀ b k)
    (SphereHalfSmash.funMap hx₀ hx₀ b (.const _ ⟨e₀, he₀⟩) (.id X)
      (ContinuousMap.id_apply x₀)) ?_ ?_ (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun t g hg z ↦ SphereHalfSmash.family_smul hx₀ b l
      (fun e ↦ Subtype.ext (hkK t g hg e.1)) z)
    (fun t g hg z ↦ SphereHalfSmash.family_smul hx₀ b k (hkK t g hg) z) ?_ rfl ?_ ?_ ?_
  · intro z
    induction z using SphereHalfSmash.induction with
    | hbase => rfl
    | hmk s e x => exact congrArg (fun e ↦ SphereHalfSmash.mk hx₀ s e x) (Subtype.ext (hk0 e.1))
  · intro z
    induction z using SphereHalfSmash.induction with
    | hbase => rfl
    | hmk s e x => exact congrArg (fun e ↦ SphereHalfSmash.mk hx₀ s e x) (hk0 e)
  · intro t z
    induction z using SphereHalfSmash.induction with
    | hbase => rfl
    | hmk s e x => rfl
  · intro g hg z
    induction z using SphereHalfSmash.induction with
    | hbase => rfl
    | hmk s e x =>
      rw [SphereHalfSmash.smul_mk]
      refine Eq.trans ?_ (SphereHalfSmash.smul_mk g _ _ _).symm
      exact congrArg (fun e ↦ SphereHalfSmash.mk hx₀ s e (g • x)) (he g hg).symm
  · intro z
    induction z using SphereHalfSmash.induction with
    | hbase => rfl
    | hmk s e x =>
      exact congrArg (fun e ↦ SphereHalfSmash.mk hx₀ s e x) (Subtype.ext (hk1 e.1).symm)
  · intro z
    induction z using SphereHalfSmash.induction with
    | hbase => rfl
    | hmk s e x => exact congrArg (fun e ↦ SphereHalfSmash.mk hx₀ s e x) (hk1 e).symm

end Contraction

/-- `𝔉₁` consists of the family `𝔉₂` and the conjugates of its maximal element `H ∉ 𝔉₂`. -/
structure IsAdjacentFamily {G : Type*} [Group G] (𝔉₁ 𝔉₂ : Set (Subgroup G)) (H : Subgroup G) :
    Prop where
  left : IsSubgroupFamily 𝔉₁
  right : IsSubgroupFamily 𝔉₂
  subset : 𝔉₂ ⊆ 𝔉₁
  mem : H ∈ 𝔉₁
  notMem : H ∉ 𝔉₂
  mem_or : ∀ L ∈ 𝔉₁, L ∈ 𝔉₂ ∨ ∃ g : G, L = H.map (MulAut.conj g).toMonoidHom

namespace IsAdjacentFamily

variable {G : Type*} [Group G] [Finite G] {𝔉₁ 𝔉₂ : Set (Subgroup G)} {H : Subgroup G}
  (h : IsAdjacentFamily 𝔉₁ 𝔉₂ H)

include h in
theorem mem_of_lt {L : Subgroup G} (hL : L < H) : L ∈ 𝔉₂ := by
  refine (h.mem_or L (h.left.of_le H h.mem L hL.le)).resolve_right ?_
  rintro ⟨g, rfl⟩
  refine hL.ne (Subgroup.eq_of_le_of_card_ge hL.le (le_of_eq ?_))
  exact (Subgroup.card_map_of_injective (MulAut.conj g).injective).symm

include h in
theorem eq_of_le {L : Subgroup G} (hL : L ∈ 𝔉₁) (hle : H ≤ L) : L = H := by
  rcases h.mem_or L hL with hL' | ⟨g, rfl⟩
  · exact absurd (h.right.of_le L hL' H hle) h.notMem
  · refine (Subgroup.eq_of_le_of_card_ge hle (le_of_eq ?_)).symm
    exact Subgroup.card_map_of_injective (MulAut.conj g).injective

end IsAdjacentFamily

section Adjacent

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {H : Subgroup G} {T T' : Type u} [TopologicalSpace T] [T2Space T] [MulAction G T]
  [ContinuousConstSMul G T] {t₀ : T} {ht₀ : ∀ g : G, g • t₀ = t₀} [TopologicalSpace T']
  [MulAction (NormalizerQuotient H) T'] {t₀' : T'}
  {ht₀' : ∀ w : NormalizerQuotient H, w • t₀' = t₀'}
  {X : Type v} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] [T2Space X] {x₀ : X}
  (hx₀ : ∀ g : G, g • x₀ = x₀) (b : ℕ) {EW : Type u} [TopologicalSpace EW]
  [MulAction (NormalizerQuotient H) EW] [ContinuousSMul (NormalizerQuotient H) EW]

/-- **The splitting map for adjacent families.** The composite of the splitting map for `E₁` with
the map to the stable homotopy group of the mapping cone of
`Sᵇ ∧ (E₂⁺ ∧ X) → Sᵇ ∧ (E₁⁺ ∧ X)` is bijective. -/
theorem bijective_cone_familySplitting {𝔉₁ 𝔉₂ : Set (Subgroup G)} (h : IsAdjacentFamily 𝔉₁ 𝔉₂ H)
    {D : GTopPair G} [T2Space D.carrier] (hD : IsFamilyPair 𝔉₁ 𝔉₂ D)
    (hEW : IsFamilyClassifying (G := NormalizerQuotient H) {⊥} EW) (hT : IsStablyComplex ht₀)
    (s : SourceModel H t₀' t₀) :
    Function.Bijective fun z : StableClasses ht₀' (SphereHalfSmash.fix
        (E := EW × MulAction.fixedPoints H D.carrier) (hx₀ := fixedBase_fix H hx₀) (b := b)) ↦
      (StableClasses.map (.id G t₀) (MappingCone.incl SphereHalfSmash.fix
        (SphereHalfSmash.map hx₀ b D.subInclusion)) (familySplitting hx₀ b EW s D.carrier z :
          StableClasses ht₀ _) : StableClasses ht₀ (MappingCone.smul_base _ _)) := by
  let f := SphereHalfSmash.map hx₀ b D.subInclusion
  let _ : ContinuousConstSMul G D.sub := inferInstance
  have hc₀ : IsClosed ({x₀} : Set X) := isClosed_singleton
  -- the spaces of `H`-fixed points
  have h1 : IsFamilyClassifying (G := NormalizerQuotient H) {⊥}
      (MulAction.fixedPoints H D.carrier) :=
    isFamilyClassifying_fixedPoints h.left hD.space h.mem fun L hL ↦ h.eq_of_le hL
  have h2 := isFamilyClassifying_prod_fixedPoints hD.space h.mem hEW
  let π : EquivariantMap (NormalizerQuotient H) (EW × MulAction.fixedPoints H D.carrier)
      (MulAction.fixedPoints H D.carrier) := ⟨⟨Prod.snd, continuous_snd⟩, fun _ _ ↦ rfl⟩
  obtain ⟨ψ, hψ, hψ'⟩ := h2.exists_inverse h1 π
  have hπ := SphereHalfSmash.bijective_map (ht₀ := ht₀') (fixedBase_fix H hx₀) b hψ hψ'
  -- the model of the fixed points of the mapping cone
  let i₁ := (fixedPointsModel H hx₀).sphereHalfSmash b (fixedBase_fix H hx₀) hx₀
    (⟨Subtype.val, continuous_subtype_val⟩ : C(MulAction.fixedPoints H D.carrier, D.carrier))
    (isClosedEmbedding_fixedPoints H D.carrier) (fun _ _ ↦ rfl) fun e he ↦
      ⟨⟨e, fun k ↦ he ⟨k, Subgroup.le_normalizer k.2⟩ (weylProj_eq_one_iff.2 k.2)⟩, rfl⟩
  have hfix : ∀ z : SphereHalfSmash D.sub hx₀ b, (∀ k : Subgroup.normalizer (H : Set G),
      weylProj H k = 1 → k • z = z) → z = Smash.base := fun z hz ↦
    SphereHalfSmash.eq_base_of_fixed (J := H) (fun e he ↦ h.notMem
      (h.right.mem_of_fixed hD.sub.isFamilyNumerable he)) fun k hk ↦
        hz ⟨k, Subgroup.le_normalizer hk⟩ (weylProj_eq_one_iff.2 hk)
  let i := i₁.mappingCone SphereHalfSmash.fix f (SphereHalfSmash.isClosed_base D.sub hx₀ b hc₀)
    hfix
  have := SphereHalfSmash.continuousSMul D.carrier hx₀ b
  have := SphereHalfSmash.continuousConstSMul (E := D.carrier) (hx₀ := hx₀) (b := b)
  have := SphereHalfSmash.continuousConstSMul (E := D.sub) (hx₀ := hx₀) (b := b)
  have := MappingCone.continuousConstSMul (SphereHalfSmash.fix (E := D.sub)) f
  have := continuousSMul_of_discreteTopology G (MappingCone SphereHalfSmash.fix f)
  have := continuousConstSMul_weyl H D.carrier
  have := continuousConstSMul_weyl H X
  have := SphereHalfSmash.continuousConstSMul (E := EW × MulAction.fixedPoints H D.carrier)
    (hx₀ := fixedBase_fix H hx₀) (b := b)
  -- the map to the fixed points is injective
  have hinj := StableClasses.fixedPoints_res_injective (hy₀ := MappingCone.smul_base _ f) hT ht₀'
    (SphereHalfSmash.fix (E := MulAction.fixedPoints H D.carrier) (hx₀ := fixedBase_fix H hx₀)
      (b := b)) s.model i h.right.of_conj h.right.of_le h.notMem (fun L hL ↦ h.mem_of_lt hL)
    (fun J hJ hJ' z hz ↦ by
      have h3 : J ∉ 𝔉₁ := fun h3 ↦ (h.mem_or J h3).elim hJ fun ⟨g, hg⟩ ↦ hJ' g hg
      exact MappingCone.eq_base_of_fixed (J := (J : Set G))
        (fun z ↦ SphereHalfSmash.eq_base_of_fixed (J := J) fun e he ↦
          hJ (h.right.mem_of_fixed hD.sub.isFamilyNumerable he))
        (fun z ↦ SphereHalfSmash.eq_base_of_fixed (J := J) fun e he ↦
          h3 (h.left.mem_of_fixed hD.space.isFamilyNumerable he)) hz)
    fun L hL ↦ hD.hasPointedContraction_cone hx₀ b hL
  have hfp : ∀ z : StableClasses ht₀' (SphereHalfSmash.fix
        (E := EW × MulAction.fixedPoints H D.carrier) (hx₀ := fixedBase_fix H hx₀) (b := b)),
      StableClasses.fixedPoints ht₀' (SphereHalfSmash.fix (E := MulAction.fixedPoints H D.carrier)
        (hx₀ := fixedBase_fix H hx₀) (b := b)) (weylProj_surjective H) s.model i
        (StableClasses.res (Subgroup.normalizer (H : Set G)) (StableClasses.map (.id G t₀)
          (MappingCone.incl SphereHalfSmash.fix f) (familySplitting hx₀ b EW s D.carrier z :
            StableClasses ht₀ _) : StableClasses ht₀ (MappingCone.smul_base _ _))) =
        StableClasses.map (.id _ t₀') (SphereHalfSmash.map (fixedBase_fix H hx₀) b π) z := by
    intro z
    rw [show (StableClasses.map (.id G t₀) (MappingCone.incl SphereHalfSmash.fix f)
      (familySplitting hx₀ b EW s D.carrier z : StableClasses ht₀ _) :
        StableClasses ht₀ (MappingCone.smul_base _ _)) = _ from
          StableClasses.map_splitting s.proj (familyWeylMap H hx₀ b EW D.carrier) _ z]
    refine StableClasses.fixedPoints_splitting
      (SphereHalfSmash.isClosed_base _ (fixedBase_fix H hx₀) b isClosed_singleton)
      (SphereHalfSmash.free _ b fun w e he ↦ hEW.isFamilyNumerable.eq_one_of_smul_eq
        (congrArg Prod.fst he)) s.model s.proj_toMap i (fun q ↦ ?_) z
    induction q using SphereHalfSmash.induction with
    | hbase => rfl
    | hmk s e x => rfl
  refine ⟨fun z z' hz ↦ hπ.1 ?_, fun u ↦ ?_⟩
  · exact (hfp z).symm.trans ((congrArg (fun u ↦ StableClasses.fixedPoints ht₀' _
      (weylProj_surjective H) s.model i (StableClasses.res _ u)) hz).trans (hfp z'))
  · obtain ⟨z, hz⟩ := hπ.2 (StableClasses.fixedPoints ht₀' _ (weylProj_surjective H) s.model i
      (StableClasses.res (Subgroup.normalizer (H : Set G)) u))
    exact ⟨z, hinj ((hfp z).trans hz)⟩

end Adjacent

end TopComb
