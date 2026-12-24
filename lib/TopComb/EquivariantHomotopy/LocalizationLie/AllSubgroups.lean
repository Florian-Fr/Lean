module

public import TopComb.EquivariantHomotopy.FamilyHomology.JoinModels

/-!
# Classifying spaces for families which contain the whole group

Let `G` be a topological group. For a set `𝔉` of subgroups with `G ∈ 𝔉` every `G`-space is
`𝔉`-numerable, since it has a `G`-map to the point `G/G`. Hence all such sets have the same
classifying spaces (`TopComb.isFamilyClassifying_iff_univ`), and they can be used in the same way in
pairs of classifying spaces (`TopComb.isFamilyPair_iff_univ`). In particular the set of all
subgroups and the set of all closed subgroups have the same classifying spaces; compare the family
`𝔉_∞` in T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, III.(3.11), p. 194.
-/

@[expose] public section

open Set

universe u

namespace TopComb

variable {G : Type u} [Group G] [TopologicalSpace G] {𝔉 : Set (Subgroup G)}

/-- If the set `𝔉` contains the group `G`, then every `G`-space is `𝔉`-numerable. -/
theorem isFamilyNumerable_of_top_mem (h : ⊤ ∈ 𝔉) (X : Type u) [TopologicalSpace X]
    [MulAction G X] : IsFamilyNumerable 𝔉 X :=
  (isFamilyNumerable_quotient (G := G) h).of_equivariant (φ := fun _ ↦ ((1 : G) : G ⧸ ⊤))
    continuous_const fun _ _ ↦ QuotientGroup.eq.2 (Subgroup.mem_top _)

/-- **All sets of subgroups which contain `G` have the same classifying spaces.** -/
theorem isFamilyClassifying_iff_univ (h : ⊤ ∈ 𝔉) {E : Type u} [TopologicalSpace E]
    [MulAction G E] : IsFamilyClassifying 𝔉 E ↔ IsFamilyClassifying (univ : Set (Subgroup G)) E :=
      by
  have key {𝔉₁ 𝔉₂ : Set (Subgroup G)} (h₁ : ⊤ ∈ 𝔉₁) (h₂ : ⊤ ∈ 𝔉₂)
      (hE : IsFamilyClassifying 𝔉₁ E) : IsFamilyClassifying 𝔉₂ E := by
    have hB := isFamilyClassifying_familyClassifyingSpace 𝔉₂
    obtain ⟨f⟩ := hB.nonempty_map (isFamilyNumerable_of_top_mem h₂ E)
    obtain ⟨g⟩ := hE.nonempty_map (isFamilyNumerable_of_top_mem h₁ (FamilyClassifyingSpace 𝔉₂))
    exact ⟨⟨f, g, hE.equivariantHomotopic _ _, hB.equivariantHomotopic _ _⟩⟩
  exact ⟨key h (mem_univ _), key (mem_univ _) h⟩

/-- **All sets of subgroups which contain `G` have the same pairs of classifying spaces.** -/
theorem isFamilyPair_iff_univ (h : ⊤ ∈ 𝔉) {𝔉' : Set (Subgroup G)} {E : GTopPair G} :
    IsFamilyPair 𝔉 𝔉' E ↔ IsFamilyPair (univ : Set (Subgroup G)) 𝔉' E :=
  ⟨fun hE ↦ ⟨(isFamilyClassifying_iff_univ h).1 hE.space, hE.sub, hE.halo⟩,
    fun hE ↦ ⟨(isFamilyClassifying_iff_univ h).2 hE.space, hE.sub, hE.halo⟩⟩

end TopComb
