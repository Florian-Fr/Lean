module

public import TopComb.AdditiveInvariant.Over.DoubleCylinder
public import TopComb.EquivariantHomotopy.FamilyHomology.UnionModels

/-!
# A classifying space for the union of two families as a union of classifying spaces

For open families `𝔉₁`, `𝔉` of subgroups of a compact Lie group the join
`P = E(𝔉₁ ∩ 𝔉) * (E𝔉₁ ⊔ E𝔉)` is the union of the closed subspaces `A₁ = E(𝔉₁ ∩ 𝔉) * E𝔉₁` and
`A₂ = E(𝔉₁ ∩ 𝔉) * E𝔉`, which meet in `E(𝔉₁ ∩ 𝔉)`. So `P` has the form
`E𝔉₁ ∪_{E(𝔉₁ ∩ 𝔉)} E𝔉`, and it is a classifying space for `𝔉₁ ∪ 𝔉`
(`exists_union_classifying`); compare T. tom Dieck, *Transformation Groups* (de Gruyter, 1987),
(II.7.8), Exercise 1.
-/

@[expose] public section

noncomputable section

open Set Function unitInterval Topology MulAction

namespace TopComb

universe u

section JoinRange

open MilnorJoinPair

variable {G : Type u} [Group G] {X Y Y' : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Y'] [MulAction G X] [MulAction G Y] [MulAction G Y']

variable (X) in
/-- For a `G`-map `ι : Y' → Y` the subspace of the points of `X * Y` whose label in `Y`, if there is
one, belongs to the image of `ι`. -/
def joinRange (ι : EquivariantMap G Y' Y) : SubMulAction G (MilnorJoinPair X Y) where
  carrier := {z | ∀ h : 0 < z.weight true, z.snd h ∈ range ι}
  smul_mem' g z hz h := by
    obtain ⟨y, hy⟩ := hz h
    exact ⟨g • y, (ι.map_smul g y).trans (congrArg (g • ·) hy)⟩

theorem isClosed_joinRange {ι : EquivariantMap G Y' Y} (hι : IsClosed (range ι)) :
    IsClosed (joinRange X ι : Set (MilnorJoinPair X Y)) := by
  have hO : IsOpen {z : MilnorJoinPair X Y | 0 < z.weight true} :=
    isOpen_lt continuous_const (IndexedMilnorJoin.continuous_weight true)
  have h1 := hO.isOpenEmbedding_subtypeVal.isOpenMap _
    (hι.isOpen_compl.preimage (MilnorJoinPair.continuous_snd (X := X) (Y := Y)))
  refine isOpen_compl_iff.1 ?_
  convert h1 using 1
  refine Set.ext fun z => ⟨fun hz => ?_, ?_⟩
  · obtain ⟨h, hh⟩ := not_forall.1 hz
    exact ⟨⟨z, h⟩, hh, rfl⟩
  · rintro ⟨z, hz, rfl⟩ h
    exact hz (h z.2)

/-- For a `G`-embedding `ι : Y' → Y` the subspace `joinRange X ι` of `X * Y` is the join
`X * Y'`. -/
theorem nonempty_joinRangeEquiv {ι : EquivariantMap G Y' Y} (hι : IsEmbedding ι) :
    Nonempty (EquivariantHomotopyEquiv G (joinRange X ι) (MilnorJoinPair X Y')) := by
  have key (z : {z : joinRange X ι // 0 < z.1.weight true}) : ∃ y, ι y = z.1.1.snd z.2 :=
    z.1.2 z.2
  choose l hl using key
  have hlc : Continuous l := hι.continuous_iff.2 (Continuous.congr
    (MilnorJoinPair.continuous_snd.comp (f := fun z : {z : joinRange X ι // 0 < z.1.weight true} =>
      (⟨z.1.1, z.2⟩ : {z : MilnorJoinPair X Y // 0 < z.weight true})) (by fun_prop))
        fun z => (hl z).symm)
  have hw : Continuous fun z : joinRange X ι => z.1.weight true :=
    (IndexedMilnorJoin.continuous_weight true).comp continuous_subtype_val
  let f : EquivariantMap G (joinRange X ι) (MilnorJoinPair X Y') :=
    ⟨⟨fun z => pair (z.1.weight true) (z.1.nonneg true) (z.1.weight_le_one true) z.1.fst
      fun h => l ⟨z, h⟩, continuous_pair hw
        (MilnorJoinPair.continuous_fst.comp (f := fun z : {z : joinRange X ι //
          0 < 1 - z.1.weight true} => (⟨z.1.1, z.2⟩ : {z : MilnorJoinPair X Y //
            0 < 1 - z.weight true})) (by fun_prop)) hlc⟩,
      fun g z => ext' rfl (fun _ _ => rfl) fun h h' => hι.injective <|
        (hl ⟨g • z, h⟩).trans ((congrArg (g • ·) (hl ⟨z, h⟩)).symm.trans
          (ι.map_smul g (l ⟨z, h⟩)).symm)⟩
  let f' : EquivariantMap G (MilnorJoinPair X Y') (joinRange X ι) :=
    ⟨⟨fun z => ⟨pair (z.weight true) (z.nonneg true) (z.weight_le_one true) z.fst
      fun h => ι (z.snd h), fun h => ⟨_, rfl⟩⟩, (continuous_pair
        (IndexedMilnorJoin.continuous_weight true) MilnorJoinPair.continuous_fst
          (ι.continuous.comp MilnorJoinPair.continuous_snd)).subtype_mk _⟩,
      fun g z => Subtype.ext (ext' rfl (fun _ _ => rfl) fun h _ => ι.map_smul g (z.snd h))⟩
  have h1 : f'.comp f = EquivariantMap.id G _ := EquivariantMap.ext fun z =>
    Subtype.ext (ext' rfl (fun _ _ => rfl) fun h _ => hl ⟨z, h⟩)
  have h2 : f.comp f' = EquivariantMap.id G _ := EquivariantMap.ext fun z =>
    ext' rfl (fun _ _ => rfl) fun h _ => hι.injective (hl ⟨f' z, h⟩)
  exact ⟨⟨f, f', h1 ▸ .refl _, h2 ▸ .refl _⟩⟩

variable {Y'' : Type u} [TopologicalSpace Y''] [MulAction G Y'']

omit [TopologicalSpace X] in
theorem weight_eq_zero_of_mem_joinRange {ι : EquivariantMap G Y' Y} {κ : EquivariantMap G Y'' Y}
    (h : Disjoint (range ι) (range κ)) {z : MilnorJoinPair X Y} (h1 : z ∈ joinRange X ι)
    (h2 : z ∈ joinRange X κ) : z.weight true = 0 := by
  by_contra h0
  have h3 : 0 < z.weight true := (z.nonneg true).lt_of_ne (Ne.symm h0)
  exact disjoint_left.1 h (h1 h3) (h2 h3)

omit [TopologicalSpace X] in
theorem mem_joinRange_of_weight_eq_zero {ι : EquivariantMap G Y' Y} {z : MilnorJoinPair X Y}
    (h : z.weight true = 0) : z ∈ joinRange X ι :=
  fun h' => absurd h h'.ne'

/-- If the images of `ι` and `κ` are disjoint, the two subspaces of `X * Y` meet in `X`. -/
theorem nonempty_traceEquiv {ι : EquivariantMap G Y' Y} {κ : EquivariantMap G Y'' Y}
    (h : Disjoint (range ι) (range κ)) : Nonempty (EquivariantHomotopyEquiv G
      (traceSub (joinRange X ι) (joinRange X κ)) X) := by
  have h0 (z : traceSub (joinRange X ι) (joinRange X κ)) : z.1.1.weight true = 0 :=
    weight_eq_zero_of_mem_joinRange h z.2 z.1.2
  let f : EquivariantMap G (traceSub (joinRange X ι) (joinRange X κ)) (joinLeft G X Y) :=
    ⟨⟨fun z => ⟨z.1.1, h0 z⟩, by fun_prop⟩, fun _ _ => rfl⟩
  let f' : EquivariantMap G (joinLeft G X Y) (traceSub (joinRange X ι) (joinRange X κ)) :=
    ⟨⟨fun z => ⟨⟨z.1, mem_joinRange_of_weight_eq_zero z.2⟩, mem_joinRange_of_weight_eq_zero z.2⟩,
      by fun_prop⟩, fun _ _ => rfl⟩
  exact ⟨EquivariantHomotopyEquiv.trans ⟨f, f', .refl _, .refl _⟩ (joinLeftEquiv G X Y)⟩

variable [TopologicalSpace G]

/-- If the images of `ι` and `κ` are disjoint, the intersection `X` of the two subspaces of `X * Y`
is a closed `G`-cofibration in the second one. -/
theorem isGCofibration_traceSub {ι : EquivariantMap G Y' Y} {κ : EquivariantMap G Y'' Y}
    (h : Disjoint (range ι) (range κ)) : IsGCofibration G
      (traceSub (joinRange X ι) (joinRange X κ) : Set (joinRange X κ)) := by
  have hw : Continuous fun z : joinRange X κ => z.1.weight true :=
    (IndexedMilnorJoin.continuous_weight true).comp continuous_subtype_val
  refine isGCofibration_of_deformation (⟨fun z => 2 * z.1.weight true, continuous_const.mul hw⟩)
    ⟨fun p => ⟨joinDeformation (p.1, p.2.1), fun h' => p.2.2
      (pos_of_joinShrink_pos p.1.2.1 (weight_true_le_one p.2.1) h')⟩,
        (joinDeformation.continuous.comp (by fun_prop)).subtype_mk _⟩
    (fun _ _ => rfl) (fun z => mul_nonneg zero_le_two (z.1.nonneg true))
    (fun z => ?_) (fun t g z => Subtype.ext (ext' rfl (fun _ _ => rfl) fun _ _ => rfl))
    (fun z => Subtype.ext ?_) (fun t z hz => Subtype.ext ?_) fun z hz => ?_
  · have h1 : z ∈ traceSub (joinRange X ι) (joinRange X κ) ↔ z.1.weight true = 0 :=
      ⟨fun hz => weight_eq_zero_of_mem_joinRange h hz z.2, mem_joinRange_of_weight_eq_zero⟩
    refine h1.trans ?_
    change z.1.weight true = 0 ↔ 2 * z.1.weight true = 0
    simp
  · refine ext' ?_ (fun _ _ => rfl) fun _ _ => rfl
    change joinShrink ((0 : I) : ℝ) _ = _
    simp only [joinShrink, Icc.coe_zero, zero_mul, sub_zero]
    exact max_eq_right (z.1.nonneg true)
  · have hz : z.1.weight true = 0 := weight_eq_zero_of_mem_joinRange h hz z.2
    refine ext' ?_ (fun _ _ => rfl) fun _ _ => rfl
    change joinShrink (t : ℝ) _ = _
    rw [hz, joinShrink]
    exact max_eq_left (by have := t.2.1; linarith)
  · have hz : 2 * z.1.weight true < 1 := hz
    refine mem_joinRange_of_weight_eq_zero ?_
    change joinShrink ((1 : I) : ℝ) _ = 0
    exact max_eq_left (by rw [Icc.coe_one]; linarith)

end JoinRange

/-- **A classifying space for `𝔉₁ ∪ 𝔉` of the form `E𝔉₁ ∪_{E(𝔉₁ ∩ 𝔉)} E𝔉`.** For families `𝔉₁` and
`𝔉` of closed subgroups of the compact Lie group `G`, closed under conjugation and passage to closed
subgroups, there is a classifying space `P` for `𝔉₁ ∪ 𝔉` which is the union of closed `G`-subspaces
`A₁` and `A₂`, classifying spaces for `𝔉₁` and `𝔉`, whose intersection is a classifying space for
`𝔉₁ ∩ 𝔉` and a closed `G`-cofibration in `A₁` and in `A₂`. -/
theorem exists_union_classifying {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {𝔉₁ 𝔉 : Set (Subgroup G)}
    (h𝔉₁ : IsOpenSubgroupFamily 𝔉₁) (h𝔉 : IsOpenSubgroupFamily 𝔉) :
    ∃ (P : Type u) (_ : TopologicalSpace P) (_ : MulAction G P) (_ : ContinuousSMul G P)
      (A₁ A₂ : SubMulAction G P), IsClosed (A₁ : Set P) ∧ IsClosed (A₂ : Set P) ∧
        (∀ x, x ∈ A₁ ∨ x ∈ A₂) ∧ IsFamilyClassifying 𝔉₁ A₁ ∧ IsFamilyClassifying 𝔉 A₂ ∧
          IsFamilyClassifying (𝔉₁ ∩ 𝔉) (traceSub A₁ A₂) ∧
            IsGCofibration G (traceSub A₁ A₂ : Set A₂) ∧
              IsGCofibration G (traceSub A₂ A₁ : Set A₁) ∧ IsFamilyClassifying (𝔉₁ ∪ 𝔉) P := by
  let X := FamilyClassifyingSpace (𝔉₁ ∩ 𝔉)
  let Y₁ := FamilyClassifyingSpace 𝔉₁
  let Y₂ := FamilyClassifyingSpace 𝔉
  have : ContinuousSMul G (Y₁ ⊕ Y₂) := continuousSMul_sum
  let ι : EquivariantMap G Y₁ (Y₁ ⊕ Y₂) := ⟨⟨Sum.inl, continuous_inl⟩, fun _ _ => rfl⟩
  let κ : EquivariantMap G Y₂ (Y₁ ⊕ Y₂) := ⟨⟨Sum.inr, continuous_inr⟩, fun _ _ => rfl⟩
  have hd : Disjoint (range ι) (range κ) := isCompl_range_inl_range_inr.disjoint
  have hX := isFamilyNumerable_familyClassifyingSpace (𝔉₁ ∩ 𝔉)
  have hcov (x : MilnorJoinPair X (Y₁ ⊕ Y₂)) : x ∈ joinRange X ι ∨ x ∈ joinRange X κ := by
    by_cases h : 0 < x.weight true
    · rcases hx : x.snd h with y | y
      · exact .inl fun _ => ⟨y, hx.symm⟩
      · exact .inr fun _ => ⟨y, hx.symm⟩
    · exact .inl fun h' => absurd h' h
  have h₁ : IsFamilyClassifying 𝔉₁ (joinRange X ι) :=
    ⟨(nonempty_joinRangeEquiv (X := X) (ι := ι) IsEmbedding.inl).some.trans
      (joinClassifyingEquiv (hX.mono inter_subset_left))⟩
  have h₂ : IsFamilyClassifying 𝔉 (joinRange X κ) :=
    ⟨(nonempty_joinRangeEquiv (X := X) (ι := κ) IsEmbedding.inr).some.trans
      (joinClassifyingEquiv (hX.mono inter_subset_right))⟩
  have h₀ : IsFamilyClassifying (𝔉₁ ∩ 𝔉) (traceSub (joinRange X ι) (joinRange X κ)) :=
    nonempty_traceEquiv hd
  have hc₁ : IsClosed (joinRange X ι : Set (MilnorJoinPair X (Y₁ ⊕ Y₂))) :=
    isClosed_joinRange isClosed_range_inl
  have hc₂ : IsClosed (joinRange X κ : Set (MilnorJoinPair X (Y₁ ⊕ Y₂))) :=
    isClosed_joinRange isClosed_range_inr
  exact ⟨MilnorJoinPair X (Y₁ ⊕ Y₂), inferInstance, inferInstance, inferInstance, joinRange X ι,
    joinRange X κ, hc₁, hc₂, hcov, h₁, h₂, h₀, isGCofibration_traceSub hd,
    isGCofibration_traceSub hd.symm, isFamilyClassifying_union hG h𝔉₁ h𝔉 hc₁ hc₂ hcov h₁ h₂ h₀
      (isGCofibration_traceSub hd) (isGCofibration_traceSub hd.symm)⟩

end TopComb
