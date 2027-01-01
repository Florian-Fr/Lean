module

public import TopComb.PolytopeTverberg.Affine.ApexTriangulations
public import TopComb.Polytope.Pebbles

/-!
# The bad-vertex triangulation of a join

Let `𝓕` be a face family, for example the faces of a polytope `P` or the faces of a simplicial
complex, and consider the joins `G = F₁ * ⋯ * F_r` of members of `𝓕`. The edge between two copies of
a vertex of `𝓕` in different slots is called bad, and its midpoint is a *bad vertex*
(`badVertices`). A join `G` belongs to the deleted join if and only if it contains no bad vertex
(`inter_badVertices_nonempty_iff`).

The triangulation cones every join `G` from its earliest bad vertex, if there is one, and otherwise
from its earliest vertex.

* `TopComb.PolytopeTverberg.IsBadVertexTriangulation`: a triangulation `T` of the join together with
  a set `B` of bad points, such that the simplices without bad vertices are those of the deleted
  join and such that every simplex of full dimension in a join `G` has at least `m(G) + 1` good
  vertices.
* `TopComb.PolytopeTverberg.exists_isBadVertexTriangulation`: **existence** (Lemma 6.1 of
  arXiv:2609.12483, in the polytopal case and in the simplicial-ball case).
* `TopComb.PolytopeTverberg.IsBadVertexTriangulation.space_goodComplex`: the subcomplex of the faces
  without bad vertices triangulates the deleted join.

## References

* S. Avvakumov, R. Karasev, *The affine Tverberg theorem revisited*, arXiv:2609.12483, Section 6.
-/

@[expose] public section

open Set Convex Module TopComb.Polytopes

namespace TopComb.PolytopeTverberg

section Definitions

variable (ι : Type*) [DecidableEq ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The bad vertices**: the midpoints of the edges between two copies of a vertex `x` of a member
of `𝓕` in different slots. -/
def badVertices (𝓕 : Set (Set E)) : Set (JoinSpace ι E) :=
  {z | ∃ i j, i ≠ j ∧ ∃ F ∈ 𝓕, ∃ x ∈ F.extremePoints ℝ,
    z = midpoint ℝ (joinIncl i x) (joinIncl j x)}

variable {ι}

open Polytope.Triangulation in
/-- **A bad-vertex triangulation** of the join `𝓕^{*r}`: a finite geometric simplicial complex `T`
and a set `B` of points, such that

* every join `G` of members of `𝓕` is triangulated by the faces of `T` in `G`, and every face of `T`
  lies in such a join;
* a face of `T` has no vertices in `B` if and only if it lies in a face of the deleted join;
* every face of `T` with `dim G + 1` vertices in a nonempty join `G` has at least `m(G) + 1`
  vertices outside of `B`;
* the faces of `T` with `dim G + 1` vertices in a nonempty join `G` have a common vertex, which lies
  in `B` if `G` is not a face of the deleted join. -/
structure IsBadVertexTriangulation [Fintype ι] (𝓕 : Set (Set E))
    (T : Geometry.SimplicialComplex ℝ (JoinSpace ι E)) (B : Set (JoinSpace ι E)) : Prop where
  finite : T.faces.Finite
  space_restrict : ∀ G ∈ joinFaces ι 𝓕, (restrict T G).space = G
  exists_subset : ∀ s ∈ T.faces, ∃ G ∈ joinFaces ι 𝓕, (s : Set (JoinSpace ι E)) ⊆ G
  disjoint_iff : ∀ s ∈ T.faces, Disjoint (s : Set (JoinSpace ι E)) B ↔
    ∃ G ∈ deletedJoinFaces ι 𝓕, (s : Set (JoinSpace ι E)) ⊆ G
  projDim_add_one_le : ∀ G ∈ joinFaces ι 𝓕, G.Nonempty → ∀ s ∈ T.faces,
    (s : Set (JoinSpace ι E)) ⊆ G → s.card = affineDim G + 1 →
      projDim G + 1 ≤ ((s : Set (JoinSpace ι E)) \ B).ncard
  exists_common : ∀ G ∈ joinFaces ι 𝓕, G.Nonempty → ∃ v ∈ G, (v ∈ B ↔ G ∉ deletedJoinFaces ι 𝓕) ∧
    ∀ s ∈ T.faces, (s : Set (JoinSpace ι E)) ⊆ G → s.card = affineDim G + 1 → v ∈ s

end Definitions

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {𝓕 : Set (Set E)}

/-- The midpoint of the segment between two copies of `x` in different slots lies in a join if and
only if `x` lies in both sets. -/
theorem midpoint_mem_joinHull_iff {F : ι → Set E} (hF : ∀ i, Convex ℝ (F i)) {i j : ι} (hij : i ≠ j)
    {x : E} : midpoint ℝ (joinIncl i x) (joinIncl j x) ∈ joinHull F ↔ x ∈ F i ∧ x ∈ F j := by
  constructor
  · intro h
    have h1 : ∀ k, (k = i ∨ k = j) →
        midpoint ℝ (joinIncl i x : JoinSpace ι E) (joinIncl j x) k =
          ((2 : ℝ)⁻¹, (2 : ℝ)⁻¹ • x) := by
      rintro k (rfl | rfl)
      · simp [midpoint_eq_smul_add, joinIncl_apply_of_ne hij]
      · simp [midpoint_eq_smul_add, joinIncl_apply_of_ne hij.symm]
    have h2 : ∀ k, (k = i ∨ k = j) → x ∈ F k := fun k hk => by
      have h3 := (((mem_joinHull_iff hF).1 h).2 k).2.2
      rw [h1 k hk] at h3
      simpa using h3 (by norm_num)
    exact ⟨h2 i (.inl rfl), h2 j (.inr rfl)⟩
  · rintro ⟨hi, hj⟩
    exact (convex_joinHull F).midpoint_mem (joinIncl_mem_joinHull hi) (joinIncl_mem_joinHull hj)

/-- **A join contains a bad vertex if and only if it is not a face of the deleted join.** -/
theorem inter_badVertices_nonempty_iff (h𝓕 : IsFaceFamily 𝓕)
    {G : Set (JoinSpace ι E)} (hG : G ∈ joinFaces ι 𝓕) :
    (badVertices ι 𝓕 ∩ G).Nonempty ↔ G ∉ deletedJoinFaces ι 𝓕 := by
  obtain ⟨F, hF, rfl⟩ := hG
  rw [joinHull_mem_deletedJoinFaces_iff h𝓕 hF]
  push Not
  constructor
  · rintro ⟨_, ⟨i, j, hij, -, -, x, -, rfl⟩, hz⟩
    obtain ⟨h1, h2⟩ := (midpoint_mem_joinHull_iff (fun i => h𝓕.convex (hF i)) hij).1 hz
    exact ⟨i, j, hij, not_disjoint_iff.2 ⟨x, h1, h2⟩⟩
  · rintro ⟨i, j, hij, hd⟩
    have h1 : F i ∩ F j ∈ 𝓕 := h𝓕.mem_of_isFace _ (hF i) _ (h𝓕.isFace_inter _ (hF i) _ (hF j))
    obtain ⟨x, hx, -⟩ :=
      exists_vertex_max (h𝓕.isPolytope _ h1) (not_disjoint_iff_nonempty_inter.1 hd) 0
    exact ⟨_, ⟨i, j, hij, _, h1, x, hx, rfl⟩,
      (midpoint_mem_joinHull_iff (fun i => h𝓕.convex (hF i)) hij).2 (extremePoints_subset hx)⟩

/-! ### Simplices of full dimension -/

section FullDimension

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {𝓖 : Set (Set V)} {a : Set V → V}

/-- A simplex of the triangulation of `F` has at most `dim F + 1` vertices. -/
theorem IsApexSimplex.card_le (h𝓖 : IsFaceFamily 𝓖) (ha : IsApexChoice 𝓖 a) {F : Set V}
    {s : Finset V} (h : IsApexSimplex 𝓖 a F s) : s.card ≤ faceRank F := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.coe_eq_empty.1 (subset_empty_iff.1 (h.subset ha))]
    simp
  · rw [faceRank_of_nonempty hne]
    exact Polytope.card_le_affineDim_add_one (h.affineIndependent h𝓖 ha) (h.subset ha)

/-- A simplex with `dim F + 1` vertices in `F` spans the affine hull of `F`. -/
theorem IsApexSimplex.affineSpan_eq (h𝓖 : IsFaceFamily 𝓖) (ha : IsApexChoice 𝓖 a) {F : Set V}
    {s : Finset V} (h : IsApexSimplex 𝓖 a F s) (hs : s.card = faceRank F) :
    affineSpan ℝ (s : Set V) = affineSpan ℝ F := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · rw [faceRank_empty, Finset.card_eq_zero] at hs
    rw [hs, Finset.coe_empty]
  · have h1 := (h.affineIndependent h𝓖 ha).affineSpan_eq_of_le_of_card_eq_finrank_add_one
      (sp := affineSpan ℝ F) (by
        rw [Subtype.range_coe_subtype, Finset.setOfPred_mem]
        exact affineSpan_mono ℝ (h.subset ha))
      (by rw [Fintype.card_coe, hs, faceRank_of_nonempty hne,
        affineDim_eq_finrank_direction_affineSpan])
    rwa [Subtype.range_coe_subtype, Finset.setOfPred_mem] at h1

/-- The rank `dim F + 1` is strictly monotone on a face family. -/
theorem IsFaceFamily.faceRank_lt (h𝓖 : IsFaceFamily 𝓖) {F G : Set V} (hF : F ∈ 𝓖) (hG : G ∈ 𝓖)
    (hGF : G ⊆ F) (hne : G ≠ F) : faceRank G < faceRank F := by
  have h1 := h𝓖.isFace_inter F hF G hG
  rw [inter_eq_self_of_subset_right hGF] at h1
  exact Polytopes.faceRank_lt (h𝓖.isPolytope F hF) (F := ⟨G, h1⟩) (G := ⟨F, isFace_self F⟩)
    (lt_of_le_of_ne hGF fun h => hne (congrArg Subtype.val h))

omit [FiniteDimensional ℝ V] in
theorem IsFaceFamily.faceRank_le [FiniteDimensional ℝ V] (h𝓖 : IsFaceFamily 𝓖) {F G : Set V}
    (hF : F ∈ 𝓖) (hG : G ∈ 𝓖) (hGF : G ⊆ F) : faceRank G ≤ faceRank F := by
  by_cases h : G = F
  · rw [h]
  · exact (h𝓖.faceRank_lt hF hG hGF h).le

/-- **Simplices of full dimension are cones over simplices of full dimension in a facet**: the apex
of `F` is a vertex, and the other vertices form a simplex of full dimension in a member `G` of the
family with `dim G + 1 = dim F` that does not contain the apex. -/
theorem IsApexSimplex.exists_facet (h𝓖 : IsFaceFamily 𝓖) (ha : IsApexChoice 𝓖 a) {F : Set V}
    {s : Finset V} (h : IsApexSimplex 𝓖 a F s) (hs : s.card = faceRank F) (hne : s.Nonempty) :
    ∃ G ∈ 𝓖, G ⊆ F ∧ faceRank G + 1 = faceRank F ∧ a F ∉ G ∧ ∃ t, IsApexSimplex 𝓖 a G t ∧
      t.card = faceRank G ∧ a F ∉ t ∧ (s : Set V) = insert (a F) (t : Set V) := by
  classical
  induction h with
  | empty => simp at hne
  | @cone F G t hF hFne hGF haG ht _ =>
    have h1 : a F ∉ t := fun h => haG (ht.subset ha h)
    rw [Finset.card_insert_of_notMem h1] at hs
    have h2 := ht.card_le h𝓖 ha
    have h3 := h𝓖.faceRank_lt hF ht.mem hGF fun h => haG (h ▸ ha.mem F hF hFne)
    exact ⟨G, ht.mem, hGF, by omega, haG, t, ht, by omega, h1, by simp⟩
  | @mono F G s hF hGF hG ih =>
    have h1 := hG.card_le h𝓖 ha
    have h2 : G = F := by
      by_contra hne
      have := h𝓖.faceRank_lt hF hG.mem hGF hne
      omega
    subst h2
    exact ih hs hne

end FullDimension

/-! ### The number of good vertices -/

/-- The images of the vertices of a simplex of full dimension under the projection `joinProj` lie in
the affine hull of the images of the good vertices. -/
private theorem joinProj_mem_affineSpan [FiniteDimensional ℝ E] (h𝓕 : IsFaceFamily 𝓕)
    {a : Set (JoinSpace ι E) → JoinSpace ι E} (ha : IsApexChoice (joinFaces ι 𝓕) a)
    {G : Set (JoinSpace ι E)} {s : Finset (JoinSpace ι E)}
    (hs : IsApexSimplex (joinFaces ι 𝓕) a G s) (hc : s.card = faceRank G) :
    ∀ z ∈ s, joinProj ι E z ∈
      affineSpan ℝ (joinProj ι E '' ((s : Set (JoinSpace ι E)) \ badVertices ι 𝓕)) := by
  induction hn : s.card generalizing G s with
  | zero =>
    rw [Finset.card_eq_zero] at hn
    simp [hn]
  | succ n ih =>
    obtain ⟨H, hH, hHG, hr, haH, t, ht, htc, hat, hst⟩ :=
      hs.exists_facet h𝓕.joinFaces ha hc (Finset.card_pos.1 (by omega))
    have h1 := ih ht htc (by omega)
    have h2 : affineSpan ℝ (joinProj ι E '' ((t : Set (JoinSpace ι E)) \ badVertices ι 𝓕)) ≤
        affineSpan ℝ (joinProj ι E '' ((s : Set (JoinSpace ι E)) \ badVertices ι 𝓕)) :=
      affineSpan_mono ℝ (image_mono (sdiff_subset_sdiff_left (hst ▸ subset_insert _ _)))
    intro z hz
    rw [← Finset.mem_coe, hst] at hz
    rcases hz with rfl | hz
    swap
    · exact h2 (h1 z hz)
    by_cases hb : a G ∈ badVertices ι 𝓕
    swap
    · exact subset_affineSpan ℝ _ (mem_image_of_mem _ ⟨hst ▸ mem_insert _ _, hb⟩)
    refine h2 ?_
    -- one of the two copies of the vertex lies in the facet
    have hGmem := hs.mem
    obtain ⟨F, hF, rfl⟩ := hGmem
    obtain ⟨F', hF', rfl⟩ := hH
    have hne : (joinHull F).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.1 h, faceRank_empty] at hr
      omega
    have haG := ha.mem _ hs.mem hne
    obtain ⟨i, j, hij, -, -, x, -, hx⟩ := hb
    rw [hx] at haG ⊢
    obtain ⟨hxi, hxj⟩ := (midpoint_mem_joinHull_iff (fun i => h𝓕.convex (hF i)) hij).1 haG
    have hsub := (joinHull_subset_joinHull_iff fun i => h𝓕.convex (hF i)).1 hHG
    have hx' : x ∈ F' i ∨ x ∈ F' j := by
      by_contra! hcon
      rw [faceRank_joinHull, faceRank_joinHull] at hr
      have h3 : ∀ k, faceRank (F' k) ≤ faceRank (F k) := fun k =>
        h𝓕.faceRank_le (hF k) (hF' k) (hsub k)
      have h4 : ∀ k, x ∈ F k → x ∉ F' k → faceRank (F' k) + 1 ≤ faceRank (F k) := fun k h h' =>
        h𝓕.faceRank_lt (hF k) (hF' k) (hsub k) fun he => h' (he ▸ h)
      have h5 : ∑ k, (faceRank (F' k) + if k = i ∨ k = j then 1 else 0) ≤ ∑ k, faceRank (F k) :=
        Finset.sum_le_sum fun k _ => by
          split_ifs with hk
          · rcases hk with rfl | rfl
            exacts [h4 _ hxi hcon.1, h4 _ hxj hcon.2]
          · exact h3 k
      have h6 : ∑ k, (if k = i ∨ k = j then 1 else 0) = 2 := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        convert Finset.card_pair hij using 2
        ext k
        simp
      rw [Finset.sum_add_distrib, h6] at h5
      omega
    obtain ⟨k, hk⟩ : ∃ k, joinIncl k x ∈ joinHull F' := by
      rcases hx' with h | h
      exacts [⟨i, joinIncl_mem_joinHull h⟩, ⟨j, joinIncl_mem_joinHull h⟩]
    have h3 : joinProj ι E (midpoint ℝ (joinIncl i x) (joinIncl j x)) = x := by
      rw [← LinearMap.coe_toAffineMap, AffineMap.map_midpoint, LinearMap.coe_toAffineMap,
        joinProj_joinIncl, joinProj_joinIncl, midpoint_self]
    have h4 : (joinIncl k x : JoinSpace ι E) ∈ affineSpan ℝ (t : Set (JoinSpace ι E)) := by
      rw [ht.affineSpan_eq h𝓕.joinFaces ha htc]
      exact subset_affineSpan ℝ _ hk
    have h5 : affineSpan ℝ (joinProj ι E '' (t : Set (JoinSpace ι E))) ≤
        affineSpan ℝ (joinProj ι E '' ((t : Set (JoinSpace ι E)) \ badVertices ι 𝓕)) :=
      affineSpan_le.2 (by rintro _ ⟨y, hy, rfl⟩; exact h1 y hy)
    refine h5 ?_
    have h6 := AffineSubspace.map_span (joinProj ι E).toAffineMap (t : Set (JoinSpace ι E))
    rw [LinearMap.coe_toAffineMap] at h6
    rw [h3, ← h6]
    exact ⟨_, h4, joinProj_joinIncl k x⟩

/-- **The number of good vertices** of a simplex of full dimension in a join `G` is at least
`m(G) + 1`. -/
private theorem projDim_add_one_le_ncard [FiniteDimensional ℝ E] (h𝓕 : IsFaceFamily 𝓕)
    {a : Set (JoinSpace ι E) → JoinSpace ι E} (ha : IsApexChoice (joinFaces ι 𝓕) a)
    {G : Set (JoinSpace ι E)} (hG : G.Nonempty) {s : Finset (JoinSpace ι E)}
    (hs : IsApexSimplex (joinFaces ι 𝓕) a G s) (hc : s.card = faceRank G) :
    projDim G + 1 ≤ ((s : Set (JoinSpace ι E)) \ badVertices ι 𝓕).ncard := by
  classical
  let g : Finset (JoinSpace ι E) := s.filter (· ∉ badVertices ι 𝓕)
  have hg : (g : Set (JoinSpace ι E)) = (s : Set (JoinSpace ι E)) \ badVertices ι 𝓕 := by
    ext z
    simp [g]
  have h1 := joinProj_mem_affineSpan h𝓕 ha hs hc
  have h2 : affineSpan ℝ (joinProj ι E '' G) ≤ affineSpan ℝ (joinProj ι E '' (g : Set _)) := by
    have h3 := AffineSubspace.map_span (joinProj ι E).toAffineMap (s : Set (JoinSpace ι E))
    have h4 := AffineSubspace.map_span (joinProj ι E).toAffineMap G
    rw [LinearMap.coe_toAffineMap] at h3 h4
    rw [← h4, ← hs.affineSpan_eq h𝓕.joinFaces ha hc, h3, hg]
    exact affineSpan_le.2 (by rintro _ ⟨y, hy, rfl⟩; exact h1 y hy)
  have h3 : g.Nonempty := by
    obtain ⟨z, hz⟩ := hG
    by_contra h
    have h4 := h2 (subset_affineSpan ℝ _ (mem_image_of_mem _ hz))
    rw [Finset.not_nonempty_iff_eq_empty.1 h, Finset.coe_empty, image_empty,
      AffineSubspace.span_empty] at h4
    exact AffineSubspace.notMem_bot ℝ E _ h4
  have h4 := finrank_vectorSpan_image_finset_le ℝ (joinProj ι E) g
    (Nat.sub_add_cancel h3.card_pos).symm
  rw [Finset.coe_image] at h4
  have h5 := Submodule.finrank_mono (AffineSubspace.direction_le h2)
  rw [direction_affineSpan, direction_affineSpan] at h5
  rw [← hg, ncard_coe_finset, projDim, affineDim_def]
  have := h3.card_pos
  omega

/-! ### Existence -/

/-- **The bad-vertex triangulation** (Lemma 6.1 of arXiv:2609.12483). Let `𝓕` be a face family and
consider the joins of members of `𝓕`; for the faces of a polytope `P` these are the faces of `Q =
P^{*r}`, for a simplicial complex `∂P` they are the faces of `(∂P)^{*r}`. There is a bad-vertex
triangulation, in which the bad vertices are the midpoints of the edges between two copies of the
same vertex. -/
theorem exists_isBadVertexTriangulation [FiniteDimensional ℝ E] (h𝓕 : IsFaceFamily 𝓕) :
    ∃ T : Geometry.SimplicialComplex ℝ (JoinSpace ι E),
      IsBadVertexTriangulation 𝓕 T (badVertices ι 𝓕) := by
  have h𝓖 := h𝓕.joinFaces (ι := ι)
  obtain ⟨a, ha, haB, haA⟩ := exists_isApexChoice (joinFaces ι 𝓕)
    {z | ∃ G ∈ joinFaces ι 𝓕, z ∈ G.extremePoints ℝ} (badVertices ι 𝓕) fun G hG hne => by
      obtain ⟨z, hz, -⟩ := exists_vertex_max (h𝓖.isPolytope G hG) hne 0
      exact .inr ⟨z, ⟨G, hG, hz⟩, extremePoints_subset hz⟩
  -- a vertex of a join is not a bad vertex
  have hdis : ∀ G ∈ joinFaces ι 𝓕, ∀ z ∈ G.extremePoints ℝ, z ∉ badVertices ι 𝓕 := by
    rintro _ ⟨F, hF, rfl⟩ _ hz ⟨i, j, hij, -, -, x, -, rfl⟩
    obtain ⟨h1, h2⟩ := (midpoint_mem_joinHull_iff (fun i => h𝓕.convex (hF i)) hij).1 hz.1
    have h3 : (joinIncl i x : JoinSpace ι E) ≠ joinIncl j x := fun h => by
      simpa [joinIncl_apply_of_ne hij] using congrFun h i
    have h4 := hz.2 (joinIncl_mem_joinHull h1) (joinIncl_mem_joinHull h2)
      (midpoint_mem_openSegment (𝕜 := ℝ) (joinIncl i x) (joinIncl j x))
    exact h3 ((left_eq_midpoint_iff ℝ).1 h4)
  have hbad : ∀ G ∈ joinFaces ι 𝓕, G.Nonempty →
      (a G ∈ badVertices ι 𝓕 ↔ G ∉ deletedJoinFaces ι 𝓕) := fun G hG hne => by
    rw [← inter_badVertices_nonempty_iff h𝓕 hG]
    refine ⟨fun h => ⟨_, h, ha.mem G hG hne⟩, haB G hG⟩
  refine ⟨apexComplex h𝓖 ha, finite_faces_apexComplex h𝓖 ha,
    fun G hG => space_restrict_apexComplex h𝓖 ha hG,
    fun s hs => exists_mem_subset_of_mem_apexComplex hs, fun s hs => ⟨fun h => ?_, ?_⟩,
    fun G hG hne s hs hsG hc => ?_, fun G hG hne => ⟨a G, ha.mem G hG hne, hbad G hG hne,
      fun s hs hsG hc => ?_⟩⟩
  · obtain ⟨hsne, G, hG⟩ := hs
    obtain ⟨H, hH, -, hsH, haH⟩ := hG.exists_apex_mem ha hsne
    refine ⟨H, by_contra fun hcon => ?_, hsH⟩
    exact disjoint_left.1 h haH ((hbad H hH ⟨_, hsH haH⟩).2 hcon)
  · rintro ⟨G, hG, hsG⟩
    refine disjoint_left.2 fun z hz hzB => ?_
    exact (inter_badVertices_nonempty_iff h𝓕 (deletedJoinFaces_subset 𝓕 hG)).1 ⟨z, hzB, hsG hz⟩ hG
  · obtain ⟨-, h⟩ := (mem_faces_apexComplex_and_subset_iff hG).1 ⟨hs, hsG⟩
    exact projDim_add_one_le_ncard h𝓕 ha hne h (hc.trans (faceRank_of_nonempty hne).symm)
  · obtain ⟨hsne, h⟩ := (mem_faces_apexComplex_and_subset_iff hG).1 ⟨hs, hsG⟩
    obtain ⟨-, -, -, -, -, t, -, -, -, h2⟩ := h.exists_facet h𝓖 ha
      (hc.trans (faceRank_of_nonempty hne).symm) hsne
    exact Finset.mem_coe.1 (h2 ▸ mem_insert _ _)

end TopComb.PolytopeTverberg
