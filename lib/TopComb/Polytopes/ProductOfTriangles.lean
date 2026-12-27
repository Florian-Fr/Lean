module

public import TopComb.Polytopes.Bipyramids

/-!
# The product of two triangles

* `TopComb.Polytopes.isFace_segment_of_isCombinatoriallyPolar`: two vertices of a polytope are
  adjacent if the corresponding facets of a combinatorially polar polytope meet in a face of
  codimension two.
* `TopComb.Polytopes.affineDim_inter_facets_triangle_prod`: **any two facets of the product of two
  triangles meet in a face of dimension two**.
* `TopComb.Polytopes.isFace_segment_polar_triangle_prod`, `not_isSimplex_polar_triangle_prod`: **a
  polytope that is polar to the product of two triangles has six vertices, any two of them are
  adjacent, and it is not a simplex**.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Example 0.5.
-/

@[expose] public section

open Set Convex TopComb.Polytope

namespace TopComb.Polytopes

variable {E E' V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {P : Set E} {Q : Set E'} {R : Set V}

/-- A face of dimension one that contains two vertices is the segment between them. -/
theorem eq_segment_of_affineDim_eq_one (hP : IsPolytope P) {F : Set E} (hF : IsFace P F)
    (hd : affineDim F = 1) {u v : E} (hu : u ∈ P.extremePoints ℝ) (hv : v ∈ P.extremePoints ℝ)
    (huv : u ≠ v) (huF : u ∈ F) (hvF : v ∈ F) : F = segment ℝ u v := by
  obtain ⟨x, y, -, rfl⟩ := exists_eq_segment_of_affineDim_eq_one (hP.of_isFace hF) hd
  have h1 := (mem_extremePoints_face hF).2 ⟨hu, huF⟩
  have h2 := (mem_extremePoints_face hF).2 ⟨hv, hvF⟩
  rw [extremePoints_segment_eq] at h1 h2
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact absurd rfl huv
  · rfl
  · exact segment_symm ℝ _ _
  · exact absurd rfl huv

/-- **Vertices and facets of polar polytopes**: if any two facets of `P` meet in a face of dimension
`dim P - 2`, then any two vertices of a polytope that is combinatorially polar to `P` are
adjacent. -/
theorem isFace_segment_of_isCombinatoriallyPolar (hP : IsPolytope P) (hR : IsPolytope R)
    (hPR : IsCombinatoriallyPolar P R)
    (h : ∀ H H', IsFacet P H → IsFacet P H' → H ≠ H' →
      (H ∩ H').Nonempty ∧ affineDim (H ∩ H') + 2 = affineDim P)
    (hd : 1 ≤ affineDim P) {u v : V} (hu : u ∈ R.extremePoints ℝ) (hv : v ∈ R.extremePoints ℝ)
    (huv : u ≠ v) : IsFace R (segment ℝ u v) := by
  obtain ⟨e⟩ := hPR
  have key : ∀ w (hw : w ∈ R.extremePoints ℝ), ∃ H : FaceLattice P, IsFacet P H.1 ∧
      (OrderDual.ofDual (e H)).1 = {w} := fun w hw => by
    refine ⟨e.symm (OrderDual.toDual ⟨{w}, isFace_vertex hR ⟨w, hw⟩⟩), ?_, by simp⟩
    rw [← isCoatom_iff_isFacet hP hd, e.symm.isCoatom_iff, isCoatom_dual_iff_isAtom]
    exact (isAtom_iff hR).2 ⟨w, hw, rfl⟩
  obtain ⟨H, hH, hHu⟩ := key u hu
  obtain ⟨H', hH', hHv⟩ := key v hv
  have hne : H.1 ≠ H'.1 := fun h' => huv (by
    rw [Subtype.ext h', hHv] at hHu
    exact (singleton_injective hHu).symm)
  obtain ⟨h1, h2⟩ := h _ _ hH hH' hne
  let K : FaceLattice P := ⟨H.1 ∩ H'.1, H.2.inter H'.2⟩
  have hr := faceRank_add_faceRank_of_orderIso_dual hP hR e K
  have hRne : R.Nonempty := ⟨u, hu.1⟩
  have huK : u ∈ (OrderDual.ofDual (e K)).1 := by
    have h3 : (OrderDual.ofDual (e H)).1 ⊆ (OrderDual.ofDual (e K)).1 :=
      e.le_iff_le.2 (show K ≤ H from inter_subset_left)
    exact h3 (hHu ▸ mem_singleton u)
  have hvK : v ∈ (OrderDual.ofDual (e K)).1 := by
    have h3 : (OrderDual.ofDual (e H')).1 ⊆ (OrderDual.ofDual (e K)).1 :=
      e.le_iff_le.2 (show K ≤ H' from inter_subset_right)
    exact h3 (hHv ▸ mem_singleton v)
  have hKd : affineDim (OrderDual.ofDual (e K)).1 = 1 := by
    have h4 : faceRank K.1 = affineDim (H.1 ∩ H'.1) + 1 := faceRank_of_nonempty h1
    have h5 := IsCombinatoriallyPolar.affineDim_eq hP hR ⟨e⟩
    rw [h4, faceRank_of_nonempty ⟨u, huK⟩] at hr
    rw [faceRank_of_nonempty hRne] at hr
    omega
  rw [← eq_segment_of_affineDim_eq_one hR (OrderDual.ofDual (e K)).2 hKd hu hv huv huK hvK]
  exact (OrderDual.ofDual (e K)).2

/-! ### Triangles -/

omit [FiniteDimensional ℝ E] in
/-- A triangle has three vertices. -/
theorem ncard_extremePoints_triangle (hP : IsSimplex P) (hd : affineDim P = 2) :
    (P.extremePoints ℝ).ncard = 3 := by
  have hne : P.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    rw [affineDim_empty] at hd
    omega
  rw [(isSimplex_iff_ncard_extremePoints hP.isPolytope).1 hP, faceRank_of_nonempty hne, hd]

/-- Two different edges of a triangle meet in a vertex. -/
theorem inter_facets_triangle (hP : IsSimplex P) (hd : affineDim P = 2) {H H' : Set E}
    (hH : IsFacet P H) (hH' : IsFacet P H') (hne : H ≠ H') :
    (H ∩ H').Nonempty ∧ affineDim (H ∩ H') = 0 := by
  have hfin := hP.isPolytope.extremePoints_finite
  have key : ∀ {K : Set E}, IsFacet P K → (P.extremePoints ℝ ∩ K).ncard = 2 := fun {K} hK => by
    have h1 : P.extremePoints ℝ ∩ K = K.extremePoints ℝ := by
      ext x
      exact (mem_extremePoints_face hK.1).symm
    have h2 := hK.2.2.2
    rw [h1, (isSimplex_iff_ncard_extremePoints (hP.isPolytope.of_isFace hK.1)).1
      (hP.of_isFace hK.1), faceRank_of_nonempty hK.2.1]
    omega
  have h1 : (H ∩ H').Nonempty := by
    by_contra h2
    rw [not_nonempty_iff_eq_empty] at h2
    have h3 : Disjoint (P.extremePoints ℝ ∩ H) (P.extremePoints ℝ ∩ H') :=
      (disjoint_iff_inter_eq_empty.2 h2).mono inter_subset_right inter_subset_right
    have h4 := ncard_union_eq h3 (hfin.subset inter_subset_left) (hfin.subset inter_subset_left)
    have h5 := ncard_le_ncard (union_subset (inter_subset_left (s := P.extremePoints ℝ) (t := H))
      (inter_subset_left (t := H'))) hfin
    rw [h4, key hH, key hH', ncard_extremePoints_triangle hP hd] at h5
    omega
  refine ⟨h1, ?_⟩
  have h2 : H ∩ H' ≠ H := fun h' => hne (hH.eq_of_subset hP.isPolytope hH'.1 hH'.2.2.1
    (inter_eq_left.1 h'))
  have h3 : IsFace H (H ∩ H') :=
    isFace_of_subset (hH.1.inter hH'.1) hH.1 inter_subset_left
  have h4 := affineDim_lt_of_isFace_ne (hH.1.convex hP.isPolytope.convex) h3 h1 h2
  have h5 := hH.2.2.2
  omega

variable (hP : IsSimplex P) (hd : affineDim P = 2) (hQ : IsSimplex Q) (hd' : affineDim Q = 2)

include hP hd hQ hd'

/-- **Any two facets of the product of two triangles meet in a face of dimension two** (G. M.
Ziegler, *Lectures on Polytopes*, Example 0.5). -/
theorem affineDim_inter_facets_triangle_prod {K K' : Set (E × E')} (hK : IsFacet (P ×ˢ Q) K)
    (hK' : IsFacet (P ×ˢ Q) K') (hne : K ≠ K') :
    (K ∩ K').Nonempty ∧ affineDim (K ∩ K') = 2 := by
  have hPne : P.Nonempty := by
    obtain ⟨x, hx⟩ := hK.2.1
    exact ⟨x.1, (hK.1.subset hx).1⟩
  have hQne : Q.Nonempty := by
    obtain ⟨x, hx⟩ := hK.2.1
    exact ⟨x.2, (hK.1.subset hx).2⟩
  have hmix : ∀ {H : Set E} {H' : Set E'}, IsFacet P H → IsFacet Q H' →
      (H ×ˢ Q ∩ P ×ˢ H').Nonempty ∧ affineDim (H ×ˢ Q ∩ P ×ˢ H') = 2 := fun {H H'} hH hH' => by
    rw [prod_inter_prod, inter_eq_left.2 hH.1.subset, inter_eq_right.2 hH'.1.subset]
    refine ⟨hH.2.1.prod hH'.2.1, ?_⟩
    have h1 := hH.2.2.2
    have h2 := hH'.2.2.2
    rw [affineDim_prod hH.2.1 hH'.2.1]
    omega
  rcases (isFacet_prod_iff hP.isPolytope hQ.isPolytope hPne hQne).1 hK with
    ⟨H, hH, rfl⟩ | ⟨H, hH, rfl⟩ <;>
  rcases (isFacet_prod_iff hP.isPolytope hQ.isPolytope hPne hQne).1 hK' with
    ⟨H', hH', rfl⟩ | ⟨H', hH', rfl⟩
  · have h1 := inter_facets_triangle hP hd hH hH' fun h => hne (by rw [h])
    rw [prod_inter_prod, inter_self]
    exact ⟨h1.1.prod hQne, by rw [affineDim_prod h1.1 hQne, h1.2, hd']⟩
  · exact hmix hH hH'
  · rw [inter_comm]
    exact hmix hH' hH
  · have h1 := inter_facets_triangle hQ hd' hH hH' fun h => hne (by rw [h])
    rw [prod_inter_prod, inter_self]
    exact ⟨hPne.prod h1.1, by rw [affineDim_prod hPne h1.1, h1.2, hd]⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
private theorem nonempty_of_affineDim :
    P.Nonempty ∧ Q.Nonempty := by
  constructor <;> rw [nonempty_iff_ne_empty] <;> rintro rfl
  · rw [affineDim_empty] at hd
    omega
  · rw [affineDim_empty] at hd'
    omega

/-- The product of two triangles has dimension four, nine vertices and six facets. -/
theorem affineDim_triangle_prod : affineDim (P ×ˢ Q) = 4 ∧
    ((P ×ˢ Q).extremePoints ℝ).ncard = 9 ∧ {K | IsFacet (P ×ˢ Q) K}.ncard = 6 := by
  obtain ⟨hPne, hQne⟩ := nonempty_of_affineDim hP hd hQ hd'
  refine ⟨by rw [affineDim_prod hPne hQne, hd, hd'], ?_, ?_⟩
  · rw [ncard_extremePoints_prod, ncard_extremePoints_triangle hP hd,
      ncard_extremePoints_triangle hQ hd']
  · rw [ncard_facets_prod hP.isPolytope hQ.isPolytope hPne hQne,
      (isSimplex_iff_ncard_facets hP.isPolytope (by omega)).1 hP,
      (isSimplex_iff_ncard_facets hQ.isPolytope (by omega)).1 hQ, hd, hd']

/-- **Any two vertices of the polar of the product of two triangles are adjacent** (G. M. Ziegler,
*Lectures on Polytopes*, Example 0.5). -/
theorem isFace_segment_polar_triangle_prod (hR : IsPolytope R)
    (hPR : IsCombinatoriallyPolar (P ×ˢ Q) R) {u v : V} (hu : u ∈ R.extremePoints ℝ)
    (hv : v ∈ R.extremePoints ℝ) (huv : u ≠ v) : IsFace R (segment ℝ u v) := by
  have hPQ : IsPolytope (P ×ˢ Q) := isPolytope_prod hP.isPolytope hQ.isPolytope
  have h4 := (affineDim_triangle_prod hP hd hQ hd').1
  refine isFace_segment_of_isCombinatoriallyPolar hPQ hR hPR (fun H H' hH hH' hne => ?_)
    (by omega) hu hv huv
  have h1 := affineDim_inter_facets_triangle_prod hP hd hQ hd' hH hH' hne
  exact ⟨h1.1, by rw [h1.2, h4]⟩

/-- The polar of the product of two triangles has dimension four and six vertices. -/
theorem ncard_extremePoints_polar_triangle_prod (hR : IsPolytope R)
    (hPR : IsCombinatoriallyPolar (P ×ˢ Q) R) :
    affineDim R = 4 ∧ (R.extremePoints ℝ).ncard = 6 := by
  have hPQ : IsPolytope (P ×ˢ Q) := isPolytope_prod hP.isPolytope hQ.isPolytope
  obtain ⟨h4, -, h6⟩ := affineDim_triangle_prod hP hd hQ hd'
  refine ⟨by rw [← hPR.affineDim_eq hPQ hR, h4], ?_⟩
  rw [← ncard_corank_one_eq hPQ hR hPR, setOf_corank_one_eq (by omega), h6]

/-- **The polar of the product of two triangles is not a simplex.** -/
theorem not_isSimplex_polar_triangle_prod (hR : IsPolytope R)
    (hPR : IsCombinatoriallyPolar (P ×ˢ Q) R) : ¬IsSimplex R := by
  obtain ⟨h4, h6⟩ := ncard_extremePoints_polar_triangle_prod hP hd hQ hd' hR hPR
  intro h
  rw [isSimplex_iff_ncard_extremePoints hR, h6] at h
  have hne : R.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    rw [affineDim_empty] at h4
    omega
  rw [faceRank_of_nonempty hne] at h
  omega

end TopComb.Polytopes
