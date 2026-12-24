module

public import TopComb.EquivariantHomotopy.FamilyHomology.SequenceModels
public import TomDieck.ChapterI.Section6

/-!
# Chapter II, Section 7: models for the classifying spaces of families

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Exercises II.(7.8), 1 and 2 (p. 155):
classifying spaces for the union of two open families and for the union of an increasing sequence
of families.
-/

@[expose] public section

open Set TopComb

namespace TomDieck

universe u

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- An open isotropy family is a family of closed subgroups which is closed under conjugation and
under passage to closed subgroups. -/
theorem IsIsotropyFamily.isOpenSubgroupFamily {F : Set (Subgroup G)} (h : IsIsotropyFamily F)
    (hF : IsOpenFamily F) : IsOpenSubgroupFamily F where
  isClosed := h.1
  conj L hL g := h.2 L hL _ g fun _ => mem_conjPreimage
  of_le := hF

variable [IsTopologicalGroup G] {P : Type u} [TopologicalSpace P] [MulAction G P]
  [ContinuousSMul G P]

/-- **Exercise II.(7.8), 1** (p. 155). Let `𝔉` and `𝔉₁` be open families of subgroups of the compact
Lie group `G`. Let the `G`-space `P` be the union `E𝔉₁ ∪_{E(𝔉₁ ∩ 𝔉)} E𝔉` of closed `G`-subspaces
`A₁ = E𝔉₁` and `A₂ = E𝔉` which meet in a classifying space `E(𝔉₁ ∩ 𝔉)`, such that the inclusions of
`E(𝔉₁ ∩ 𝔉)` in `E𝔉₁` and in `E𝔉` are closed `G`-cofibrations. Then `P` is a model for
`E(𝔉 ∪ 𝔉₁)`. -/
theorem exercise_II_7_8_1 [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {F F₁ : Set (Subgroup G)} (hF : IsIsotropyFamily F) (hF₁ : IsIsotropyFamily F₁)
    (hFo : IsOpenFamily F) (hF₁o : IsOpenFamily F₁) {A₁ A₂ : SubMulAction G P}
    (hA₁ : IsClosed (A₁ : Set P)) (hA₂ : IsClosed (A₂ : Set P)) (hcov : ∀ x, x ∈ A₁ ∨ x ∈ A₂)
    (h₁ : IsFamilyClassifying F₁ A₁) (h₂ : IsFamilyClassifying F A₂)
    (h₀ : IsFamilyClassifying (F₁ ∩ F) (traceSub A₁ A₂))
    (hc₂ : IsGCofibration G (traceSub A₁ A₂ : Set A₂))
    (hc₁ : IsGCofibration G (traceSub A₂ A₁ : Set A₁)) : IsFamilyClassifying (F ∪ F₁) P := by
  rw [union_comm]
  exact isFamilyClassifying_union hG (hF₁.isOpenSubgroupFamily hF₁o)
    (hF.isOpenSubgroupFamily hFo) hA₁ hA₂ hcov h₁ h₂ h₀ hc₂ hc₁

/-- **Exercise II.(7.8), 2** (p. 155). Let `𝔉₀ ⊆ 𝔉₁ ⊆ ⋯` be a sequence of families with union
`𝔉` and `E𝔉₀ ⊆ E𝔉₁ ⊆ ⋯` a corresponding sequence of closed `G`-cofibrations. The union of the
`E𝔉_n`, with the colimit topology, is a model for `E𝔉`. Here `P` is the union, `A n = E𝔉_n`, and
`hcol` says that `P` has the colimit topology. The families need not be open. -/
theorem exercise_II_7_8_2 {F : ℕ → Set (Subgroup G)} (hF : Monotone F) {A : ℕ → SubMulAction G P}
    (hmono : ∀ n, A n ≤ A (n + 1)) (hcov : ∀ x, ∃ n, x ∈ A n)
    (hcol : ∀ C : Set P, (∀ n, IsClosed ((↑) ⁻¹' C : Set (A n))) → IsClosed C)
    (hc : ∀ n, IsGCofibration G (traceSub (A n) (A (n + 1)) : Set (A (n + 1))))
    (hA : ∀ n, IsFamilyClassifying (F n) (A n)) : IsFamilyClassifying (⋃ n, F n) P :=
  isFamilyClassifying_iUnion hF hmono hcov hcol hc hA

end TomDieck
