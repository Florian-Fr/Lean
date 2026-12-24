module

public import TopComb.EquivariantHomotopy.FamilyHomology.AdjacentModel
public import TomDieck.ChapterII.Section7Join

/-!
# Chapter II, Section 7: the model `(G ×_N EW) * E𝔉₂` for `E𝔉₁`

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Section II.7: the model (7.2), p. 151, for
the classifying space `E𝔉₁` of the larger one of two `H`-adjacent open families, which is
Exercise (7.8), 3, p. 155. Here `N = NH`, `W = NH/H`, the space `EW = W * W * ⋯` is Milnor's space,
and the joins carry Milnor's topology.
-/

@[expose] public section

open Set TopComb

namespace TomDieck

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- **Exercise II.(7.8), 3** (p. 155). Let `𝔉₁ ⊇ 𝔉₂` be `H`-adjacent open families of subgroups of
the compact Lie group `G`. Then `(G ×_{NH} E(WH)) * E𝔉₂` is a model for `E𝔉₁`, for every classifying
space `E𝔉₂`. -/
theorem exercise_II_7_8_3 (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {F₁ F₂ : Set (Subgroup G)} {H : Subgroup G} (h : IsAdjacentPair F₁ F₂ H)
    (hF₁ : IsIsotropyFamily F₁) (hF₁o : IsOpenFamily F₁) {B : Type u} [TopologicalSpace B]
    [MulAction G B] [ContinuousSMul G B] (hB : IsFamilyClassifying F₂ B) :
    IsFamilyClassifying F₁ (MilnorJoinPair (TwistedProduct (Subgroup.normalizer (H : Set G))
      (MilnorJoin (NormalizerQuotient H))) B) := by
  refine isFamilyClassifying_join_twistedProduct hG h.1 (fun K hK g hKg => ?_) (fun K hK => ?_)
    h.2.1 hB
  · exact hF₁o _ (hF₁.2 H h.mem _ g fun _ => mem_conjPreimage) K hKg hK
  · by_cases hK₂ : K ∈ F₂
    · exact .inl hK₂
    · have h1 : K ∈ F₁ \ F₂ := ⟨hK, hK₂⟩
      rw [h.2.2] at h1
      exact .inr h1

/-- **Display II.(7.2)** (p. 151): `E𝔉₁ = (G ×_N EW) * E𝔉₂`. Let `𝔉₁ ⊇ 𝔉₂` be `H`-adjacent open
families of subgroups of the compact Lie group `G`, `N = NH` and `W = NH/H`. For classifying spaces
`E𝔉₁` and `E𝔉₂` there is a `G`-homotopy equivalence from `E𝔉₁` to `(G ×_N EW) * E𝔉₂`. -/
theorem display_II_7_2 (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {F₁ F₂ : Set (Subgroup G)} {H : Subgroup G} (h : IsAdjacentPair F₁ F₂ H)
    (hF₁ : IsIsotropyFamily F₁) (hF₁o : IsOpenFamily F₁) {E B : Type u} [TopologicalSpace E]
    [MulAction G E] (hE : IsFamilyClassifying F₁ E) [TopologicalSpace B] [MulAction G B]
    [ContinuousSMul G B] (hB : IsFamilyClassifying F₂ B) :
    Nonempty (EquivariantHomotopyEquiv G E
      (MilnorJoinPair (TwistedProduct (Subgroup.normalizer (H : Set G))
        (MilnorJoin (NormalizerQuotient H))) B)) :=
  ⟨hE.some.trans (exercise_II_7_8_3 hG h hF₁ hF₁o hB).some.symm⟩

end TomDieck
