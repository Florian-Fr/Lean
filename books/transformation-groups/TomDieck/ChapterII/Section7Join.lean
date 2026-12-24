module

public import TopComb.EquivariantHomotopy.FamilyHomology.CollapseFixedPoints
public import TopComb.EquivariantHomotopy.FamilyHomology.NormalizerComponent
public import TopComb.EquivariantHomotopy.FamilyHomology.UnionPushout
public import TomDieck.ChapterII.Section7
public import TomDieck.ChapterII.Section7Models

/-!
# Chapter II, Section 7: existence of models and fixed points of classifying spaces

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Section II.7: the existence of a model of
the form `E𝔉₁ ∪_{E(𝔉₁ ∩ 𝔉)} E𝔉` for `E(𝔉 ∪ 𝔉₁)` (Exercise (7.8), 1, p. 155), and the identifications
`E𝔉₁^H = EW` and `(E𝔉₁/E𝔉₂)^H = EW⁺` for `H`-adjacent families (p. 151, after (7.2)). Here
`EW = W * W * ⋯` is Milnor's space for `W = NH/H`.
-/

@[expose] public section

open Set TopComb

namespace TomDieck

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- **Exercise II.(7.8), 1** (p. 155), existence. For open families `𝔉` and `𝔉₁` of subgroups of the
compact Lie group `G` there is a model `P` for `E(𝔉 ∪ 𝔉₁)` of the form `E𝔉₁ ∪_{E(𝔉₁ ∩ 𝔉)} E𝔉`: `P`
is the union of closed `G`-subspaces `A₁ = E𝔉₁` and `A₂ = E𝔉`, whose intersection is an
`E(𝔉₁ ∩ 𝔉)` and a closed `G`-cofibration in both. -/
theorem exercise_II_7_8_1_exists (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {F F₁ : Set (Subgroup G)} (hF : IsIsotropyFamily F) (hF₁ : IsIsotropyFamily F₁)
    (hFo : IsOpenFamily F) (hF₁o : IsOpenFamily F₁) :
    ∃ (P : Type u) (_ : TopologicalSpace P) (_ : MulAction G P) (_ : ContinuousSMul G P)
      (A₁ A₂ : SubMulAction G P), IsClosed (A₁ : Set P) ∧ IsClosed (A₂ : Set P) ∧
        (∀ x, x ∈ A₁ ∨ x ∈ A₂) ∧ IsFamilyClassifying F₁ A₁ ∧ IsFamilyClassifying F A₂ ∧
          IsFamilyClassifying (F₁ ∩ F) (traceSub A₁ A₂) ∧
            IsGCofibration G (traceSub A₁ A₂ : Set A₂) ∧
              IsGCofibration G (traceSub A₂ A₁ : Set A₁) ∧ IsFamilyClassifying (F ∪ F₁) P := by
  rw [union_comm]
  exact exists_union_classifying hG (hF₁.isOpenSubgroupFamily hF₁o) (hF.isOpenSubgroupFamily hFo)

/-- For open `H`-adjacent families `𝔉₁ ⊇ 𝔉₂` of subgroups of a compact Lie group no conjugate of a
member of `𝔉₁` contains `H` properly. -/
theorem IsAdjacentPair.conj_eq_of_le (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {F₁ F₂ : Set (Subgroup G)} {H : Subgroup G} (h : IsAdjacentPair F₁ F₂ H)
    (hF₁ : IsIsotropyFamily F₁) (hF₂ : IsOpenFamily F₂) :
    ∀ L ∈ F₁, ∀ g : G, H ≤ conjPreimage g L → conjPreimage g L = H := fun L hL g hle => by
  have h1 : conjPreimage g L ∈ F₁ := hF₁.2 L hL _ g fun _ => mem_conjPreimage
  have h2 : conjPreimage g L ∉ F₂ := fun h2 => h.not_conj_le hF₂ _ h2 1 fun m hm =>
    hle (by simpa using mem_conjPreimage.1 hm)
  have h3 : conjPreimage g L ∈ F₁ \ F₂ := ⟨h1, h2⟩
  rw [h.2.2] at h3
  obtain ⟨k, hk⟩ := h3
  rw [hk] at hle ⊢
  exact conjPreimage_eq_of_le hG h.1 hle

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The group `H` belongs to `𝔉₁` if `𝔉₁ ⊇ 𝔉₂` are `H`-adjacent. -/
theorem IsAdjacentPair.mem {F₁ F₂ : Set (Subgroup G)} {H : Subgroup G}
    (h : IsAdjacentPair F₁ F₂ H) : H ∈ F₁ := by
  have h1 : H ∈ F₁ \ F₂ := by
    rw [h.2.2]
    exact ⟨1, Subgroup.ext fun m => by simp⟩
  exact h1.1

/-- **`E𝔉₁^H = EW`** (p. 151, after (7.2)). Let `𝔉₁ ⊇ 𝔉₂` be open `H`-adjacent families for the
compact Lie group `G`, and `W = NH/H`. For every classifying space `E` for `𝔉₁` the `W`-space `E^H`
is `W`-homotopy equivalent to `EW`. -/
theorem fixedPoints_equiv_universalSpace (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {F₁ F₂ : Set (Subgroup G)} {H : Subgroup G} (h : IsAdjacentPair F₁ F₂ H)
    (hF₁ : IsIsotropyFamily F₁) (hF₂ : IsOpenFamily F₂) {E : Type u} [TopologicalSpace E]
    [MulAction G E] [ContinuousSMul G E] (hE : IsFamilyClassifying F₁ E) :
    Nonempty (EquivariantHomotopyEquiv (NormalizerQuotient H) (MulAction.fixedPoints H E)
      (MilnorJoin (NormalizerQuotient H))) :=
  nonempty_fixedPoints_equiv_milnorJoin hG hF₁.1 h.mem (h.conj_eq_of_le hG hF₁ hF₂) hE

/-- **`(E𝔉₁/E𝔉₂)^H = EW⁺`** (p. 151, after (7.2)). Let `𝔉₁ ⊇ 𝔉₂` be open `H`-adjacent families for
the compact Lie group `G`, `W = NH/H`, and let `(E𝔉₁, E𝔉₂)` be a pair of classifying spaces with
`E𝔉₁` Hausdorff and `E𝔉₂` closed. Then `(E𝔉₁/E𝔉₂)^H` is pointed `W`-homotopy equivalent to `EW⁺`,
the disjoint union of `EW` and a base point. -/
theorem quotient_fixedPoints_equiv_universalSpace
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {F₁ F₂ : Set (Subgroup G)} {H : Subgroup G}
    (h : IsAdjacentPair F₁ F₂ H) (hF₁ : IsIsotropyFamily F₁) (hF₂ : IsOpenFamily F₂)
    {E : GTopPair G} [T2Space E.carrier] (hE : IsFamilyPair F₁ F₂ E)
    (hEc : IsClosed (E.sub : Set E.carrier)) :
    PointedEquivalent (NormalizerQuotient H)
      (⟨Collapse.pt E.sub, pt_mem_fixedPoints⟩ : MulAction.fixedPoints H (Collapse E.sub))
        (.inr .unit : MilnorJoin (NormalizerQuotient H) ⊕ PUnit.{v + 1}) :=
  pointedEquivalent_collapse_fixedPoints hEc (isClosed_fixedPoints_of_subgroup H)
    (h.sub_notMem_fixedPoints hF₂ hE)
    (fixedPoints_equiv_universalSpace hG h hF₁ hF₂ hE.space).some

/-- **Exercise II.(7.8), 5** (p. 155), second statement: for a closed subgroup `H` of the compact
Lie group `G` with normalizer `N` the component of `(G/N)^H` which contains `eN` is a point. -/
theorem exercise_II_7_8_5_component (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    connectedComponent (⟨((1 : G) : G ⧸ Subgroup.normalizer (H : Set G)),
      normalizer_coset_mem_fixedPoints⟩ :
        MulAction.fixedPoints H (G ⧸ Subgroup.normalizer (H : Set G))) =
      {⟨((1 : G) : G ⧸ Subgroup.normalizer (H : Set G)), normalizer_coset_mem_fixedPoints⟩} :=
  connectedComponent_normalizer_coset hG hH

end TomDieck
