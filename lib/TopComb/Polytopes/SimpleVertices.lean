module

public import TopComb.Polytopes.SimplexFaces

/-!
# Simple vertices of polytopes

A vertex `v` of a polytope of dimension `d` is simple if it has `d` neighbors. This file gives
equivalent forms and describes the faces at a simple vertex.

* `TopComb.Polytopes.IsSimpleVertex P v`: the definition by the number of neighbors.
* `isSimpleVertex_tfae`: **a vertex `v` is simple if and only if it lies on `d` edges, if and only
  if it lies in `d` facets, if and only if the interval `[v, P]` of the face lattice is boolean, if
  and only if its vertex figures are simplices**.
* `IsSimpleVertex.existsUnique_face`, `IsSimpleVertex.isFace_span`: **every set `T` of `k`
  neighbors of a simple vertex `v` spans a face of dimension `k`**: the set `P ∩ aff ({v} ∪ T)` is
  a face, and its neighbors of `v` are the elements of `T`.
* `IsSimpleVertex.faceOrderIso`: the faces that contain a simple vertex correspond to the sets of
  its neighbors.
* `IsSimpleVertex.ncard_faces`: a simple vertex lies in `d.choose k` faces of dimension `k`.
* `affineDim_le_ncard_facets_vertex`: every vertex lies in at least `d` facets.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Proposition 2.16.
-/

@[expose] public section

open Set Convex OrderDual

namespace TopComb.Polytopes

/-- A vertex `v` of a polytope of dimension `d` is **simple** if it has exactly `d` neighbors. -/
def IsSimpleVertex {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (P : Set E)
    (v : E) : Prop :=
  v ∈ P.extremePoints ℝ ∧ (neighbors P v).ncard = affineDim P

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {P F G Q T : Set E} {R : Set E'} {v w : E}

omit [FiniteDimensional ℝ E] in
/-- A polytope is simple if and only if all its vertices are simple. -/
theorem isSimple_iff_isSimpleVertex :
    IsSimple P ↔ ∀ v ∈ P.extremePoints ℝ, IsSimpleVertex P v :=
  forall₂_congr fun _ hv => ⟨fun h => ⟨hv, h⟩, fun h => h.2⟩

omit [FiniteDimensional ℝ E] in
theorem IsSimple.isSimpleVertex (h : IsSimple P) (hv : v ∈ P.extremePoints ℝ) :
    IsSimpleVertex P v := ⟨hv, h v hv⟩

/-! ### Equivalent forms -/

/-- A vertex is simple if and only if a vertex figure at this vertex is a simplex. -/
theorem IsVertexFigure.isSimplex_iff (hP : IsPolytope P) (h : IsVertexFigure P v Q) :
    IsSimplex Q ↔ IsSimpleVertex P v := by
  rw [isSimplex_iff_ncard_extremePoints (h.isPolytope hP), h.ncard_extremePoints hP,
    h.faceRank_eq hP]
  exact ⟨fun h' => ⟨h.1, h'⟩, fun h' => h'.2⟩

/-- A vertex is simple if and only if the interval above it in the face lattice is boolean. -/
theorem isSimpleVertex_iff_isBooleanPoset (hP : IsPolytope P) (hv : v ∈ P.extremePoints ℝ) :
    IsSimpleVertex P v ↔ IsBooleanPoset (Set.Ici (vertexFace hP hv)) := by
  obtain ⟨Q, hQ⟩ := exists_isVertexFigure hP hv
  rw [← hQ.isSimplex_iff hP, isSimplex_iff_isBooleanPoset (hQ.isPolytope hP),
    ← isBooleanPoset_congr (hQ.orderIso hP)]

/-- **Every vertex of a polytope of dimension `d` lies in at least `d` facets.** -/
theorem affineDim_le_ncard_facets_vertex (hP : IsPolytope P) (hv : v ∈ P.extremePoints ℝ) :
    affineDim P ≤ {H | IsFacet P H ∧ v ∈ H}.ncard := by
  obtain ⟨Q, hQ⟩ := exists_isVertexFigure hP hv
  rw [← hQ.ncard_facets hP, ← hQ.faceRank_eq hP]
  exact faceRank_le_ncard_corank_one (hQ.isPolytope hP)

/-- A vertex is simple if and only if it lies in `d` facets, for `d = dim P`. -/
theorem isSimpleVertex_iff_ncard_facets (hP : IsPolytope P) (hv : v ∈ P.extremePoints ℝ) :
    IsSimpleVertex P v ↔ {H | IsFacet P H ∧ v ∈ H}.ncard = affineDim P := by
  obtain ⟨Q, hQ⟩ := exists_isVertexFigure hP hv
  rw [← hQ.isSimplex_iff hP, ← hQ.ncard_facets hP, ← hQ.faceRank_eq hP,
    isSimplex_iff_ncard_corank_one (hQ.isPolytope hP)]

/-- **Equivalent forms of "simple vertex"** (compare G. M. Ziegler, *Lectures on Polytopes*,
Proposition 2.16): for a vertex `v` of a polytope `P` of dimension `d` the following are equivalent.
The vertex has `d` neighbors; it lies on `d` edges; it lies in `d` facets; the interval above `v` in
the face lattice is boolean; every vertex figure at `v` is a simplex; some vertex figure at `v` is a
simplex. -/
theorem isSimpleVertex_tfae (hP : IsPolytope P) (hv : v ∈ P.extremePoints ℝ) :
    [IsSimpleVertex P v, {F | IsEdge P F ∧ v ∈ F}.ncard = affineDim P,
      {H | IsFacet P H ∧ v ∈ H}.ncard = affineDim P,
      IsBooleanPoset (Set.Ici (vertexFace hP hv)), ∀ Q, IsVertexFigure P v Q → IsSimplex Q,
      ∃ Q, IsVertexFigure P v Q ∧ IsSimplex Q].TFAE := by
  tfae_have 1 ↔ 2 := by
    rw [ncard_edges_eq hP hv]
    exact ⟨fun h => h.2, fun h => ⟨hv, h⟩⟩
  tfae_have 1 ↔ 3 := isSimpleVertex_iff_ncard_facets hP hv
  tfae_have 1 ↔ 4 := isSimpleVertex_iff_isBooleanPoset hP hv
  tfae_have 1 → 5 := fun h Q hQ => (hQ.isSimplex_iff hP).2 h
  tfae_have 5 → 6 := fun h => by
    obtain ⟨Q, hQ⟩ := exists_isVertexFigure hP hv
    exact ⟨Q, hQ, h Q hQ⟩
  tfae_have 6 → 1 := fun ⟨Q, hQ, h⟩ => (hQ.isSimplex_iff hP).1 h
  tfae_finish

/-! ### The faces at a simple vertex -/

namespace IsSimpleVertex

/-- **The faces that contain a simple vertex `v` correspond to the sets of neighbors of `v`.** -/
noncomputable def faceOrderIso (hP : IsPolytope P) (h : IsSimpleVertex P v) :
    Set.Ici (vertexFace hP h.1) ≃o Set (neighbors P v) := by
  let f : Set.Ici (vertexFace hP h.1) ↪o Set (neighbors P v) := OrderEmbedding.ofMapLEIff
    (fun G => Subtype.val ⁻¹' G.1.1) fun F G => ⟨fun hFG => face_subset_of_neighbors hP F.1.2 G.1.2
      h.1 (singleton_subset_iff.1 F.2) (singleton_subset_iff.1 G.2) fun w hw =>
        hFG (a := ⟨w, hw.1⟩) hw.2, fun hFG => preimage_mono hFG⟩
  refine RelIso.ofSurjective f ?_
  have : Finite (neighbors P v) := finite_neighbors hP v
  have : Finite (FaceLattice P) := hP.finite_faces
  obtain ⟨k, ⟨e⟩⟩ := (isSimpleVertex_iff_isBooleanPoset hP h.1).1 h
  have h1 : (neighbors P v).ncard = k := by
    have h2 := faceRank_of_orderIso_Ici_set hP e ⊤
    rw [e.map_top, top_eq_univ, ncard_univ, Nat.card_fin, coe_vertexFace, faceRank_singleton] at h2
    change faceRank P = _ at h2
    rw [faceRank_of_nonempty ⟨v, h.1.1⟩, ← h.2] at h2
    omega
  refine ((Nat.bijective_iff_injective_and_card f).2 ⟨f.injective, ?_⟩).2
  rw [Nat.card_congr e.toEquiv]
  exact Nat.card_congr (Finite.card_eq.1 (by
    rw [Nat.card_fin, Nat.card_coe_set_eq, h1])).some.toOrderIsoSet.toEquiv

@[simp] theorem faceOrderIso_apply (hP : IsPolytope P) (h : IsSimpleVertex P v)
    (G : Set.Ici (vertexFace hP h.1)) : h.faceOrderIso hP G = Subtype.val ⁻¹' G.1.1 := rfl

/-- The number of the neighbors of a simple vertex in a face that contains it is the dimension of
the face. -/
theorem ncard_neighbors_inter (hP : IsPolytope P) (h : IsSimpleVertex P v) (hF : IsFace P F)
    (hv : v ∈ F) : (neighbors P v ∩ F).ncard = affineDim F := by
  have : Finite (neighbors P v) := finite_neighbors hP v
  have h1 := faceRank_of_orderIso_Ici_set hP (h.faceOrderIso hP)
    ⟨⟨F, hF⟩, singleton_subset_iff.2 hv⟩
  rw [faceOrderIso_apply, coe_vertexFace, faceRank_singleton, faceRank_of_nonempty ⟨v, hv⟩,
    ← ncard_image_of_injective _ Subtype.val_injective, Subtype.image_preimage_coe] at h1
  simp only at h1
  omega

/-- A simple vertex of `P` is a simple vertex of every face that contains it. -/
theorem of_isFace (hP : IsPolytope P) (h : IsSimpleVertex P v) (hF : IsFace P F) (hv : v ∈ F) :
    IsSimpleVertex F v :=
  ⟨(mem_extremePoints_face hF).2 ⟨h.1, hv⟩, by
    rw [neighbors_face hP hF hv, h.ncard_neighbors_inter hP hF hv]⟩

/-- **Every `k` neighbors of a simple vertex span a face of dimension `k`**: for every set `T` of
neighbors of `v` there is exactly one face that contains `v` and `T`, but no other neighbor of
`v`. -/
theorem existsUnique_face (hP : IsPolytope P) (h : IsSimpleVertex P v) (hT : T ⊆ neighbors P v) :
    ∃! F, IsFace P F ∧ v ∈ F ∧ neighbors P v ∩ F = T := by
  obtain ⟨F, hF⟩ := (h.faceOrderIso hP).surjective (Subtype.val ⁻¹' T)
  have h1 : neighbors P v ∩ F.1.1 = T := by
    rw [faceOrderIso_apply] at hF
    rw [← Subtype.image_preimage_coe, hF, Subtype.image_preimage_coe]
    exact inter_eq_right.2 hT
  have hvF : v ∈ F.1.1 := singleton_subset_iff.1 F.2
  refine ⟨F.1.1, ⟨F.1.2, hvF, h1⟩, fun G ⟨hG, hvG, hGT⟩ => ?_⟩
  exact (face_subset_of_neighbors hP hG F.1.2 h.1 hvG hvF
    ((hGT.trans h1.symm).subset.trans inter_subset_right)).antisymm
      (face_subset_of_neighbors hP F.1.2 hG h.1 hvF hvG
        ((h1.trans hGT.symm).subset.trans inter_subset_right))

/-- **The face spanned by some neighbors of a simple vertex `v`**: for a set `T` of neighbors of
`v` the set `P ∩ aff ({v} ∪ T)` is a face of dimension `|T|`, and the neighbors of `v` in this face
are the elements of `T`. -/
theorem isFace_span (hP : IsPolytope P) (h : IsSimpleVertex P v) (hT : T ⊆ neighbors P v) :
    IsFace P (P ∩ affineSpan ℝ (insert v T)) ∧
      affineDim (P ∩ affineSpan ℝ (insert v T)) = T.ncard ∧
        neighbors P v ∩ (P ∩ affineSpan ℝ (insert v T)) = T := by
  obtain ⟨F, ⟨hF, hvF, hFT⟩, -⟩ := h.existsUnique_face hP hT
  have hTF : T ⊆ F := hFT ▸ inter_subset_right
  have h1 : affineSpan ℝ (insert v T) = affineSpan ℝ F := by
    refine le_antisymm (affineSpan_mono ℝ (insert_subset hvF hTF)) ?_
    have hv1 := mem_affineSpan ℝ (mem_insert v T)
    refine affineSpan_le.2 fun x hx => ?_
    have h2 : x -ᵥ v ∈ vectorSpan ℝ F := vsub_mem_vectorSpan ℝ hx hvF
    rw [← span_neighbors (hP.of_isFace hF) ((mem_extremePoints_face hF).2 ⟨h.1, hvF⟩),
      neighbors_face hP hF hvF, hFT] at h2
    have h3 : x -ᵥ v ∈ (affineSpan ℝ (insert v T)).direction := by
      rw [direction_affineSpan]
      refine Submodule.span_le.2 ?_ h2
      rintro _ ⟨w, hw, rfl⟩
      exact vsub_mem_vectorSpan ℝ (mem_insert_of_mem v hw) (mem_insert v T)
    have h4 := AffineSubspace.vadd_mem_of_mem_direction h3 hv1
    rwa [vsub_vadd] at h4
  rw [h1, inter_affineSpan_eq hF]
  exact ⟨hF, by rw [← h.ncard_neighbors_inter hP hF hvF, hFT], hFT⟩

/-- A simple vertex of a polytope of dimension `d` lies in `d.choose k` faces of dimension `k`. -/
theorem ncard_faces (hP : IsPolytope P) (h : IsSimpleVertex P v) (k : ℕ) :
    {F | IsKFace P k F ∧ v ∈ F}.ncard = (affineDim P).choose k := by
  have : Finite (neighbors P v) := finite_neighbors hP v
  rw [← h.2, ← Nat.card_coe_set_eq (neighbors P v),
    ← ncard_faces_of_orderIso_Ici hP (h.faceOrderIso hP) k]
  congr 1
  ext G
  simp only [mem_ofPred_eq, coe_vertexFace, singleton_subset_iff, faceRank_singleton]
  constructor
  · rintro ⟨⟨hG, hne, hd⟩, hv⟩
    exact ⟨hG, hv, by rw [faceRank_of_nonempty hne]; omega⟩
  · rintro ⟨hG, hv, hr⟩
    rw [faceRank_of_nonempty ⟨v, hv⟩] at hr
    exact ⟨⟨hG, ⟨v, hv⟩, by omega⟩, hv⟩

end IsSimpleVertex

/-! ### Invariance -/

/-- **Simple vertices and combinatorial equivalence.** Let `e` be an isomorphism between the face
lattices of `P` and `R` that maps the vertex `v` of `P` to the vertex `w` of `R`. Then `v` is simple
if and only if `w` is. -/
theorem isSimpleVertex_iff_of_orderIso (hP : IsPolytope P) (hR : IsPolytope R) {w : E'}
    (hv : v ∈ P.extremePoints ℝ) (hw : w ∈ R.extremePoints ℝ) (e : FaceLattice P ≃o FaceLattice R)
    (hvw : e (vertexFace hP hv) = vertexFace hR hw) :
    IsSimpleVertex P v ↔ IsSimpleVertex R w := by
  rw [isSimpleVertex_iff_isBooleanPoset hP hv, isSimpleVertex_iff_isBooleanPoset hR hw, ← hvw]
  exact isBooleanPoset_congr (orderIsoIci e _)

/-- **Simple vertices and polarity.** Let `e` be an anti-isomorphism between the face lattices of
`P` and `R`. A vertex `v` of `P` is simple if and only if the corresponding facet of `R` is a
simplex. -/
theorem isSimpleVertex_iff_isSimplex_dual (hP : IsPolytope P) (hR : IsPolytope R)
    (hv : v ∈ P.extremePoints ℝ) (e : FaceLattice P ≃o (FaceLattice R)ᵒᵈ) :
    IsSimpleVertex P v ↔ IsSimplex (ofDual (e (vertexFace hP hv))).1 := by
  obtain ⟨Q, hQ⟩ := exists_isVertexFigure hP hv
  rw [← hQ.isSimplex_iff hP]
  exact ((isCombinatoriallyPolar_of_isFaceFigure hP hR e (F := vertexFace hP hv)
    (hQ.isFaceFigure hP)).isSimplex_iff (hR.of_isFace (Subtype.prop _)) (hQ.isPolytope hP)).symm

end TopComb.Polytopes
