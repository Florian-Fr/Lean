module

public import TopComb.HyperplaneSections.CubeTable
public import TopComb.HyperplaneSections.StackedGaps

/-!
# Polytopes with nonsimplicial facets and stacked pyramids

If pyramids are stacked onto all facets of a polytope, then the pyramids over the proper faces of
the facets are faces of the new polytope. Hence the new polytope has a section with one vertex more
than such a face. For nonsimplicial polytopes the number `d + 1` can thus lose the property to be a
gap: the 4-dimensional cube has the gap 5, and the cube with all facets stacked has a section with 5
vertices, the pyramid over a square.

* `TopComb.HyperplaneSections.ncard_extremePoints_mem_sectionVertexNumbers`: the number of vertices
  of a proper face is the number of vertices of a section.
* `TopComb.HyperplaneSections.IsAllFacetsStacking.ncard_add_one_mem`: the pyramids over the proper
  faces of the facets.
* `TopComb.HyperplaneSections.notMem_sectionGaps_stacked_cube_four`: **the 4-dimensional cube**.

## References

* J. A. De Loera, G. Lopez-Campos, A. J. Torres, *On the number of vertices in hyperplane
  cross-sections of convex polytopes*, arXiv:2412.12419v3, Section 3.1.
-/

@[expose] public section

open Set Convex TopComb.Polytopes TopComb.Polytope

namespace TopComb.HyperplaneSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P Q F G R : Set E}

/-- The number of vertices of a nonempty proper face is the number of vertices of a section. -/
theorem ncard_extremePoints_mem_sectionVertexNumbers (hG : IsFace P G) (hne : G.Nonempty)
    (hGP : G ≠ P) : (G.extremePoints ℝ).ncard ∈ sectionVertexNumbers P := by
  obtain ⟨l, c, -, rfl⟩ := isFace_iff_exists_functional.1 hG
  refine ⟨l.toLinearMap, c, fun h0 => hGP ?_, hne, rfl⟩
  have h1 (x : E) : l x = 0 := LinearMap.congr_fun h0 x
  obtain ⟨x, -, hx⟩ := hne
  rw [h1] at hx
  simp [h1, ← hx]

variable [FiniteDimensional ℝ E]

/-- **Pyramids over faces of facets**: let `R` be a proper face of a facet of `P`. Then the polytope
with all facets of `P` stacked has a section with one vertex more than `R`. -/
theorem IsAllFacetsStacking.ncard_add_one_mem (hP : IsPolytope P) (h : IsAllFacetsStacking P Q)
    (hF : IsFacet P F) (hR : IsFace F R) (hRF : R ≠ F) :
    (R.extremePoints ℝ).ncard + 1 ∈ sectionVertexNumbers Q := by
  obtain ⟨y, h⟩ := h
  obtain ⟨h1, h2⟩ := (h.isFace_iff hP).2 (Or.inr ⟨F, hF, R, hR, hRF, rfl⟩)
  have hyR : y F ∉ affineSpan ℝ R := fun h3 =>
    h.apex_notMem_affineSpan hP (F := F) hF (affineSpan_mono ℝ hR.subset h3)
  have hRp := (hP.of_isFace hF.1).of_isFace hR
  have hpyr : IsPolytope (pyramid R (y F)) := (h.isPolytope hP).of_isFace h1
  have h3 : (pyramid R (y F)).extremePoints ℝ = insert (y F) (R.extremePoints ℝ) := by
    ext v
    rw [← isFace_singleton_iff hpyr, isFace_pyramid_iff hyR hRp.convex, mem_insert_iff,
      ← isFace_singleton_iff hRp]
    constructor
    · rintro ⟨K, hK, h4 | h4⟩
      · exact Or.inr (h4 ▸ hK)
      · exact Or.inl (h4.symm.subset (mem_pyramid_apex K (y F))).symm
    · rintro (rfl | hv)
      · exact ⟨∅, isFace_empty _, Or.inr (by simp [pyramid_def])⟩
      · exact ⟨{v}, hv, Or.inl rfl⟩
  have h4 := ncard_extremePoints_mem_sectionVertexNumbers h1 ⟨_, mem_pyramid_apex R (y F)⟩ h2
  rwa [h3, ncard_insert_of_notMem (fun h5 => hyR (subset_affineSpan ℝ R (extremePoints_subset h5)))
    hRp.extremePoints_finite] at h4

/-- **The 4-dimensional cube with all facets stacked** (arXiv:2412.12419, Lemma 3.3, for a polytope
that is not simplicial). The number 5 is a gap of the 4-dimensional cube, but it is not a gap of the
cube with all facets stacked. -/
theorem notMem_sectionGaps_stacked_cube_four :
    5 ∈ sectionGaps (Icc (0 : Fin 4 → ℝ) 1) ∧
      ∀ Q, IsAllFacetsStacking (Icc (0 : Fin 4 → ℝ) 1) Q → 5 ∉ sectionGaps Q := by
  constructor
  · have h1 : maxSectionVertices (Icc (0 : Fin 4 → ℝ) 1) = 12 := by
      refine maxSectionVertices_eq ⟨?_, fun m hm => ?_⟩
      · rw [sectionVertexNumbers_cube_four]
        simp
      · rw [sectionVertexNumbers_cube_four] at hm
        exact hm.1.2
    exact ⟨by norm_num, by omega, by rw [sectionVertexNumbers_cube_four]; simp⟩
  · intro Q hQ h5
    have hP := isPolytope_Icc_zero_one 4
    let C : Set (Fin 4 → ℝ) := Icc 0 1
    -- the square with vanishing first two coordinates
    let R : Set (Fin 4 → ℝ) := {x ∈ C | x 0 + x 1 = 0}
    have hsum (x : Fin 4 → ℝ) (hx : x ∈ C) : 0 ≤ x 0 ∧ 0 ≤ x 1 := ⟨hx.1 0, hx.1 1⟩
    have hR : IsFace C R := by
      refine isFace_iff_exists_functional.2
        ⟨-(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0 +
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1), 0, fun x hx => ?_, ?_⟩
      · have := hsum x hx
        simp
        linarith
      · ext x
        simp only [R, mem_ofPred_eq, neg_apply, add_apply, ContinuousLinearMap.proj_apply,
          neg_eq_zero]
    have h0C : (0 : Fin 4 → ℝ) ∈ C := ⟨le_rfl, zero_le_one⟩
    have hRne : R.Nonempty := ⟨0, h0C, by simp⟩
    have h1C (i : Fin 4) : Pi.single i (1 : ℝ) ∈ C := by
      constructor <;> intro j <;> by_cases h : j = i <;> simp [h]
    have hRC : R ≠ C := fun h => by
      have := (h.symm.subset (h1C 0)).2
      simp at this
    obtain ⟨F, hF, hRF⟩ := exists_isFacet_superset hP hR hRne hRC
    have hRne' : R ≠ F := by
      rintro rfl
      have h2 : IsFace C {x ∈ C | x 0 = 0} := by
        refine isFace_iff_exists_functional.2
          ⟨-ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0, 0, fun x hx => ?_, ?_⟩
        · simpa using (hsum x hx).1
        · ext x
          simp
      have h3 := hF.eq_of_subset hP h2 (fun h => ?_) fun x hx => ⟨hx.1, ?_⟩
      · have h4 := (h3.symm.subset ⟨h1C 1, by simp⟩ : Pi.single 1 1 ∈ R).2
        simp at h4
      · have := (h.symm.subset (h1C 0)).2
        simp at this
      · have h4 := hsum x hx.1
        have h5 := hx.2
        linarith
    have hRF' : IsFace F R := isFace_of_subset hR hF.1 hRF
    have h1 := hQ.ncard_add_one_mem hP hF hRF' hRne'
    have h2 : (R.extremePoints ℝ).ncard = 4 := by
      have h3 : R.extremePoints ℝ = boolPoint '' {v | v 0 = false ∧ v 1 = false} := by
        rw [hR.extremePoints_eq, extremePoints_Icc_zero_one]
        ext x
        constructor
        · rintro ⟨⟨v, rfl⟩, -, h3⟩
          refine ⟨v, ?_, rfl⟩
          simp only [boolPoint] at h3
          cases h0 : v 0 <;> cases h1 : v 1 <;> simp [h0, h1] at h3 ⊢
        · rintro ⟨v, hv, rfl⟩
          refine ⟨⟨v, rfl⟩, ?_, by simp [boolPoint, hv.1, hv.2]⟩
          exact (extremePoints_Icc_zero_one.symm.subset ⟨v, rfl⟩).1
      rw [h3, ncard_image_of_injective _ boolPoint_injective, ncard_eq_toFinset_card']
      decide
    rw [h2] at h1
    exact h5.2.2 h1

end TopComb.HyperplaneSections
