module

public import TopComb.PolytopeSections.SlicingArrangements
public import TopComb.PolytopeSections.SectionTypes
public import TopComb.Polytopes.NormalFans

/-!
# The normal fans of parallel sections

Let `P` be a polytope and `l` a linear functional. If the parallel hyperplanes `{x | l x = c}` and
`{x | l x = c'}` give the vertices of `P` the same signs, then the two sections of `P` are normally
equivalent: they have the same normal fan. The normal cones are taken in the dual of the whole
space.

* `TopComb.PolytopeSections.normalCone_sectionOrderIso`: corresponding faces of the two sections
  have the same normal cone.
* `TopComb.PolytopeSections.normalFan_section_eq`: the normal fans agree.
* `TopComb.PolytopeSections.normalFan_section_eq_of_mem_connectedComponentIn`: the statement for one
  open chamber of the parallel arrangement of a direction.

The proof compares the sections by means of a face `G` of `P`. Let `x` be a point of the first
hyperplane in the relative interior of `G`, let `x'` be a point of `G` and `y` a point of `P`, both
in the second hyperplane. Then `x + δ (y - x')` lies in the first section for small `δ > 0`. So a
functional that is largest on the first section at `x` satisfies `m y ≤ m x'`.

## References

* M.-C. Brandenburg, J. A. De Loera, C. Meroni, *The Best Ways to Slice a Polytope*,
  arXiv:2304.14239, Lemma 2.8.
-/

@[expose] public section

open Set Convex TopComb.Polytopes TopComb.AffineArrangement
open scoped RealInnerProductSpace

namespace TopComb.PolytopeSections

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P G : Set E} {l : E →ₗ[ℝ] ℝ}
  {c c' : ℝ}

/-- If the hyperplane `{x | l x = c}` meets the relative interior of the subset `G` of the convex
set `P`, then the functionals that are largest on the section `{x ∈ P | l x = c}` at the points of
`G` are largest on the parallel section `{x ∈ P | l x = c'}` at the points of `G`. -/
theorem normalCone_section_le (hP : Convex ℝ P) (hG : G ⊆ P)
    (h : (intrinsicInterior ℝ G ∩ {x | l x = c}).Nonempty) :
    normalCone {x ∈ P | l x = c} (G ∩ {x | l x = c}) ≤
      normalCone {x ∈ P | l x = c'} (G ∩ {x | l x = c'}) := by
  obtain ⟨x, hx, hxc : l x = c⟩ := h
  rintro m hm x' ⟨hx', hxc' : l x' = c'⟩ y ⟨hy, hyc : l y = c'⟩
  obtain ⟨ε, hε, hε0⟩ := ((eventually_add_smul_sub_mem hx hx').and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hε0 : 0 < ε := hε0
  have h1 : 0 < 1 + ε := by linarith
  have h2 : (1 + ε)⁻¹ • (x + ε • (x - x')) + (ε * (1 + ε)⁻¹) • y ∈ P :=
    hP (hG hε) hy (by positivity) (by positivity) (by field_simp)
  have h3 : l ((1 + ε)⁻¹ • (x + ε • (x - x')) + (ε * (1 + ε)⁻¹) • y) = c := by
    simp only [map_add, map_smul, map_sub, hxc, hxc', hyc, smul_eq_mul]
    field_simp
    ring
  have h4 := hm x ⟨intrinsicInterior_subset hx, hxc⟩ _ ⟨h2, h3⟩
  have h5 : m ((1 + ε)⁻¹ • (x + ε • (x - x')) + (ε * (1 + ε)⁻¹) • y) =
      m x + ε * (1 + ε)⁻¹ * (m y - m x') := by
    simp only [map_add, map_smul, map_sub, smul_eq_mul]
    field_simp
    ring
  rw [h5] at h4
  have h6 : 0 < ε * (1 + ε)⁻¹ := by positivity
  by_contra! h7
  have := mul_pos h6 (sub_pos.2 h7)
  linarith

variable [FiniteDimensional ℝ E]

/-- Let the parallel hyperplanes `{x | l x = c}` and `{x | l x = c'}` give the vertices of `P` the
same signs, and let `G` be a face of `P` that meets the first one in its relative interior. The
faces of the two sections in `G` have the same normal cone. -/
theorem normalCone_section_eq (hP : IsPolytope P) (h : SameVertexSigns P l c l c')
    (hG : IsFace P G) (hGH : (intrinsicInterior ℝ G ∩ {x | l x = c}).Nonempty) :
    normalCone {x ∈ P | l x = c} (G ∩ {x | l x = c}) =
      normalCone {x ∈ P | l x = c'} (G ∩ {x | l x = c'}) :=
  le_antisymm (normalCone_section_le hP.convex hG.subset hGH)
    (normalCone_section_le hP.convex hG.subset
      ((h.nonempty_intrinsicInterior_inter_iff hP hG).1 hGH))

/-- **Corresponding faces of parallel sections have the same normal cone** (compare Lemma 2.8 of
arXiv:2304.14239): if the hyperplanes `{x | l x = c}` and `{x | l x = c'}` give the vertices of `P`
the same signs, then the isomorphism of the face lattices of the two sections preserves the normal
cones. So a functional is largest on the first section at all points of a face if and only if it is
largest on the second section at all points of the corresponding face. -/
theorem normalCone_sectionOrderIso (hP : IsPolytope P) (h : SameVertexSigns P l c l c')
    (F : FaceLattice {x ∈ P | l x = c}) :
    normalCone {x ∈ P | l x = c'} (h.sectionOrderIso hP F).1 =
      normalCone {x ∈ P | l x = c} F.1 := by
  rcases F.1.eq_empty_or_nonempty with h0 | hne
  · have h1 : F = ⊥ := by
      by_contra h2
      exact (FaceLattice.ne_bot_iff.1 h2).ne_empty h0
    have h2 : (h.sectionOrderIso hP F).1 = ∅ := by
      by_contra h2
      have h3 : h.sectionOrderIso hP F ≠ ⊥ :=
        FaceLattice.ne_bot_iff.2 (nonempty_iff_ne_empty.2 h2)
      exact h3 (by rw [h1, map_bot])
    rw [h0, h2]
    ext m
    simp [mem_normalCone]
  · obtain ⟨A, hA⟩ := HyperplaneSections.exists_affineSubspace_coe_eq l c
    have hs : {x ∈ P | l x = c} = P ∩ A := by rw [hA]; rfl
    have h1 : IsFace (P ∩ A) F.1 := by
      rw [← hs]
      exact F.2
    obtain ⟨G, hG, hGH, hF⟩ := (isFace_inter_affineSubspace_iff hP hne).1 h1
    rw [hA] at hGH hF
    rw [h.coe_sectionOrderIso hP hG hGH hF, hF]
    exact (normalCone_section_eq hP h hG hGH).symm

/-- **Parallel sections with the same signs are normally equivalent** (compare Lemma 2.8 of
arXiv:2304.14239): if the hyperplanes `{x | l x = c}` and `{x | l x = c'}` give the vertices of `P`
the same signs, then the sections of `P` have the same normal fan. -/
theorem normalFan_section_eq (hP : IsPolytope P) (h : SameVertexSigns P l c l c') :
    normalFan (isPolytope_sep_eq hP l c) = normalFan (isPolytope_sep_eq hP l c') := by
  have key {c c' : ℝ} (h : SameVertexSigns P l c l c') :
      (normalFan (isPolytope_sep_eq hP l c)).cones ⊆
        (normalFan (isPolytope_sep_eq hP l c')).cones := by
    rintro _ ⟨F, hF, hne, rfl⟩
    have h1 : (⟨F, hF⟩ : FaceLattice {x ∈ P | l x = c}) ≠ ⊥ := FaceLattice.ne_bot_iff.2 hne
    refine ⟨(h.sectionOrderIso hP ⟨F, hF⟩).1, (h.sectionOrderIso hP ⟨F, hF⟩).2, ?_,
      normalCone_sectionOrderIso hP h ⟨F, hF⟩⟩
    rw [← FaceLattice.ne_bot_iff]
    exact fun h2 => h1 ((map_eq_bot_iff (h.sectionOrderIso hP)).1 h2)
  exact PolyhedralFan.ext (Subset.antisymm (key h) (key h.symm))

end Normed

/-- **Translations of a hyperplane in one chamber** (Lemma 2.8 of arXiv:2304.14239): let the
hyperplane `{x | ⟪u, x⟫ = β}` contain no vertex of `P`. For all `β'` in the connected component of
`β` in the complement of the parallel arrangement of `u`, the section of `P` by
`{x | ⟪u, x⟫ = β'}` has the same normal fan as the section by `{x | ⟪u, x⟫ = β}`. -/
theorem normalFan_section_eq_of_mem_connectedComponentIn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E} {u : E} {β β' : ℝ}
    (hP : IsPolytope P) (hβ : β ∈ complement (parallelArrangement P u))
    (hβ' : β' ∈ connectedComponentIn (complement (parallelArrangement P u)) β) :
    normalFan (isPolytope_sep_eq hP (innerₗ E u) β') =
      normalFan (isPolytope_sep_eq hP (innerₗ E u) β) := by
  rw [connectedComponentIn_complement hβ] at hβ'
  exact normalFan_section_eq hP (Or.inl (Eq.symm hβ'))

end TopComb.PolytopeSections
