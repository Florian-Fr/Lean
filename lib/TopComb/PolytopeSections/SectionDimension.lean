module

public import TopComb.PolytopeSections.SectionTypes

/-!
# The dimension of a hyperplane section and the edges that cross the hyperplane

Let `P` be a polytope of dimension `d` and `S` its section by the hyperplane `{x | l x = c}`.

* `TopComb.PolytopeSections.affineDim_section_add_one`: if `P` has vertices strictly on both sides
  of the hyperplane, then `S` has dimension `d - 1`.
* `TopComb.PolytopeSections.section_trichotomy`: in general `S = P`, or there are vertices strictly
  on both sides and `S` has dimension `d - 1`, or `S` is a proper face of `P`. A nonempty proper
  face has dimension `d - 1` if and only if it is a facet.
* `TopComb.PolytopeSections.ncard_crossing_add_le`: **at most `f₁(P) - (d - 1)` edges of `P` cross
  the hyperplane** if `P` has vertices strictly on both sides. The hyperplane may contain vertices;
  their number can be added to the number of edges. The proof uses that the vertices of `P` on each
  side induce a connected graph.

## References

* M.-C. Brandenburg, J. A. De Loera, C. Meroni, *The Best Ways to Slice a Polytope*,
  arXiv:2304.14239, Propositions 3.5 and 3.11.
-/

@[expose] public section

open Set Convex TopComb.Polytopes TopComb.HyperplaneSections

namespace TopComb.PolytopeSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P G : Set E} {l : E →ₗ[ℝ] ℝ} {c : ℝ}

/-! ### The dimension of a section -/

omit [FiniteDimensional ℝ E] in
/-- If a hyperplane meets the relative interior of `P`, the direction of the affine hull of the
section consists of the vectors in the direction of `P` on which the functional vanishes. -/
theorem vectorSpan_section (h : (intrinsicInterior ℝ P ∩ {x | l x = c}).Nonempty) :
    vectorSpan ℝ {x ∈ P | l x = c} = vectorSpan ℝ P ⊓ LinearMap.ker l := by
  refine le_antisymm (le_inf (vectorSpan_mono ℝ (sep_subset _ _)) ?_) ?_
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    simp [hx.2, hy.2]
  · rintro w ⟨hw, hw0⟩
    have hw0 : l w = 0 := hw0
    obtain ⟨A, hA⟩ := exists_affineSubspace_coe_eq l c
    obtain ⟨x, hx, hxc⟩ := id h
    have hxc : l x = c := hxc
    have hxP := intrinsicInterior_subset hx
    have hs : {x ∈ P | l x = c} = P ∩ A := by rw [hA]; rfl
    rw [← hA] at h
    have h1 : w +ᵥ x ∈ affineSpan ℝ {x ∈ P | l x = c} := by
      rw [hs, affineSpan_inter_affineSubspace h]
      refine ⟨AffineSubspace.vadd_mem_of_mem_direction (by rwa [direction_affineSpan])
        (subset_affineSpan ℝ P hxP), ?_⟩
      rw [hA]
      simp [hw0, hxc]
    have h2 := AffineSubspace.vsub_mem_direction h1
      (subset_affineSpan ℝ {x ∈ P | l x = c} ⟨hxP, hxc⟩)
    rwa [vadd_vsub, direction_affineSpan] at h2

/-- If a hyperplane meets the relative interior of `P` and does not contain `P`, then the dimension
of the section is one less than the dimension of `P`. -/
theorem affineDim_section_add_one_of_nonempty
    (h : (intrinsicInterior ℝ P ∩ {x | l x = c}).Nonempty) (hne : ∃ x ∈ P, l x ≠ c) :
    affineDim {x ∈ P | l x = c} + 1 = affineDim P := by
  rw [affineDim_def, affineDim_def, vectorSpan_section h]
  have h1 : l.domRestrict (vectorSpan ℝ P) ≠ 0 := by
    obtain ⟨x, hx, hxc⟩ := h
    have hxc : l x = c := hxc
    obtain ⟨y, hy, hyc⟩ := hne
    intro h0
    have h2 := LinearMap.congr_fun h0
      ⟨y -ᵥ x, vsub_mem_vectorSpan ℝ hy (intrinsicInterior_subset hx)⟩
    have h3 : l (y - x) = 0 := h2
    rw [map_sub, hxc, sub_eq_zero] at h3
    exact hyc h3
  have h2 := Module.Dual.finrank_ker_add_one_of_ne_zero h1
  rw [← h2, ← Submodule.finrank_map_subtype_eq (vectorSpan ℝ P), LinearMap.domRestrict,
    LinearMap.ker_comp, Submodule.map_comap_subtype]

/-- **The dimension of a section**: if the polytope `P` has vertices strictly on both sides of a
hyperplane, then the dimension of the section is one less than the dimension of `P`. The hyperplane
may contain vertices of `P`. -/
theorem affineDim_section_add_one (hP : IsPolytope P)
    (h1 : ∃ v : P.extremePoints ℝ, vertexSigns P l c v = 1)
    (h2 : ∃ v : P.extremePoints ℝ, vertexSigns P l c v = -1) :
    affineDim {x ∈ P | l x = c} + 1 = affineDim P := by
  obtain ⟨v, hv⟩ := h1
  obtain ⟨w, hw⟩ := h2
  refine affineDim_section_add_one_of_nonempty ?_
    ⟨v, v.2.1, (vertexSigns_eq_one_iff.1 hv).ne'⟩
  exact (nonempty_intrinsicInterior_inter_iff hP (isFace_self P) ⟨v, v.2.1⟩).2
    (Or.inr ⟨⟨v, v.2.1, hv⟩, w, w.2.1, hw⟩)

/-- If no vertex of `P` lies strictly above a hyperplane, the section is a face of `P`. -/
theorem isFace_section_of_forall_le (hP : IsPolytope P)
    (h : ∀ v ∈ P.extremePoints ℝ, l v ≤ c) : IsFace P {x ∈ P | l x = c} := by
  have h1 : P ⊆ {x | l x ≤ c} := subset_of_forall_vertex_mem hP (isFace_self P)
    (convex_halfSpace_le l.isLinear c) fun v _ => h v v.2
  rintro ⟨x, hx, hxc⟩
  refine ⟨l.toContinuousLinearMap, ?_⟩
  ext y
  refine and_congr_right fun hy => ⟨fun hyc z hz => ?_, fun hyx => ?_⟩
  · exact (h1 hz).trans_eq hyc.symm
  · exact le_antisymm (h1 hy) (hxc.symm.trans_le (hyx x hx))

/-- **The sections of a polytope.** The section of `P` by a hyperplane is `P`, or there are vertices
of `P` strictly on both sides of the hyperplane and the dimension of the section is one less than
the dimension of `P`, or the section is a proper face of `P`. A nonempty proper face has a smaller
dimension than `P` (`Convex.affineDim_lt_of_isFace_ne`); the dimension is one less if and only if
the face is a facet. -/
theorem section_trichotomy (hP : IsPolytope P) (l : E →ₗ[ℝ] ℝ) (c : ℝ) :
    {x ∈ P | l x = c} = P ∨
      ((∃ v, vertexSigns P l c v = 1) ∧ (∃ v, vertexSigns P l c v = -1) ∧
        affineDim {x ∈ P | l x = c} + 1 = affineDim P) ∨
      IsFace P {x ∈ P | l x = c} ∧ {x ∈ P | l x = c} ≠ P := by
  by_cases h0 : {x ∈ P | l x = c} = P
  · exact Or.inl h0
  refine Or.inr ?_
  by_cases h1 : ∃ v, vertexSigns P l c v = 1
  · by_cases h2 : ∃ v, vertexSigns P l c v = -1
    · exact Or.inl ⟨h1, h2, affineDim_section_add_one hP h1 h2⟩
    · refine Or.inr ⟨?_, h0⟩
      push Not at h2
      have h3 := isFace_section_of_forall_le (l := -l) (c := -c) hP fun v hv => by
        have := h2 ⟨v, hv⟩
        rw [ne_eq, vertexSigns_eq_neg_one_iff, not_lt] at this
        simpa using this
      simpa using h3
  · refine Or.inr ⟨isFace_section_of_forall_le hP fun v hv => ?_, h0⟩
    by_contra h
    exact h1 ⟨⟨v, hv⟩, vertexSigns_eq_one_iff.2 (not_le.1 h)⟩

/-- A nonempty section of `P` by a hyperplane that does not contain `P` has a smaller dimension than
`P`. -/
theorem affineDim_section_lt (hP : IsPolytope P) (hne : {x ∈ P | l x = c}.Nonempty)
    (h : ∃ x ∈ P, l x ≠ c) : affineDim {x ∈ P | l x = c} < affineDim P := by
  obtain ⟨x, hx, hxc⟩ := h
  rcases section_trichotomy hP l c with h1 | ⟨-, -, h1⟩ | ⟨h1, h2⟩
  · rw [← h1] at hx
    exact absurd hx.2 hxc
  · omega
  · exact affineDim_lt_of_isFace_ne hP.convex h1 hne h2

/-! ### The edges that cross a hyperplane -/

/-- **The number of edges that cross a hyperplane** (compare Propositions 3.5 and 3.11 of
arXiv:2304.14239): let `P` have dimension `d` and vertices strictly on both sides of the
hyperplane. The number of edges with ends strictly on different sides, plus the number of vertices
in the hyperplane, plus `d - 1` is at most the number of edges of `P`. An edge is given by its end
above and its end below the hyperplane. -/
theorem ncard_crossing_add_le (hP : IsPolytope P)
    (h1 : ∃ v : P.extremePoints ℝ, vertexSigns P l c v = 1)
    (h2 : ∃ v : P.extremePoints ℝ, vertexSigns P l c v = -1) :
    {p : P.extremePoints ℝ × P.extremePoints ℝ | (graph P).Adj p.1 p.2 ∧
        vertexSigns P l c p.1 = 1 ∧ vertexSigns P l c p.2 = -1}.ncard +
      {v | vertexSigns P l c v = 0}.ncard + (affineDim P - 1) ≤ (graph P).edgeSet.ncard := by
  have h0 := affineDim_section_add_one hP h1 h2
  have hfin : Finite (P.extremePoints ℝ) := hP.extremePoints_finite
  obtain ⟨v, hv⟩ := h1
  obtain ⟨w, hw⟩ := h2
  rw [vertexSigns_eq_one_iff] at hv
  rw [vertexSigns_eq_neg_one_iff] at hw
  have hv' : ∃ x ∈ P, (-l) x < -c := ⟨v, v.2.1, by simpa using hv⟩
  have hw' : ∃ x ∈ P, -c < (-l) x := ⟨w, w.2.1, by simpa using hw⟩
  have h3 := cutNumber_add_card_le (G := graph P) (f := fun v => (-l) v) (c := -c)
    (connected_induce_lt hP hv') (connected_induce_gt hP hw')
    fun v hv => ⟨exists_adj_lt_level hP hv' hv, exists_adj_gt hP hw' hv⟩
  have h4 := TopComb.Polytope.affineDim_lt_ncard_extremePoints hP ⟨v, v.2.1⟩
  rw [Nat.card_coe_set_eq, cutNumber] at h3
  simp only [LinearMap.neg_apply, neg_lt_neg_iff, neg_inj] at h3
  simp only [vertexSigns_eq_zero_iff, vertexSigns_eq_one_iff, vertexSigns_eq_neg_one_iff]
  omega

end TopComb.PolytopeSections
