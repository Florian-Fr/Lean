module

public import TopComb.Polytopes.PlaneDiagrams

/-!
# Diagrams of dimension two are combinatorially equivalent to Schlegel diagrams

Let `Γ` be a 2-diagram, and let `P` be a polytope of dimension three whose graph is isomorphic to
the graph of `Γ`; it exists by Steinitz' theorem. The facets of `P` are the chordless cycles that do
not separate the graph, so that the regions of `Γ` (the cells of dimension two and the boundary)
correspond to facets of `P`. Since the facet graph is connected, all facets are obtained.

* `TopComb.GeometricPolyhedralComplex.IsDiagram.image_mem_facetVertexSets_iff`: an isomorphism of
  the graphs maps the regions of `Γ` to the facets of `P`.
* `TopComb.GeometricPolyhedralComplex.IsDiagram.exists_latticeIso_of_graph_iso`: it extends to an
  isomorphism of the face lattices.
* `TopComb.GeometricPolyhedralComplex.IsDiagram.isCombinatoriallySchlegel`: **every 2-diagram is
  combinatorially equivalent to a Schlegel diagram** of a polytope of dimension three.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Theorem 5.8.
-/

@[expose] public section

open Set Convex TopComb.Polytopes

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}

omit [FiniteDimensional ℝ E] in
/-- The vertices of an edge. -/
theorem preimage_segment_of_isFace {u v : P.extremePoints ℝ} (h : IsFace P (segment ℝ (u : E) v)) :
    (Subtype.val ⁻¹' segment ℝ (u : E) v : Set (P.extremePoints ℝ)) = {u, v} := by
  ext w
  have h1 : (w : E) ∈ segment ℝ (u : E) v ↔ (w : E) ∈ (segment ℝ (u : E) v).extremePoints ℝ :=
    ⟨fun h2 => (mem_extremePoints_face h).2 ⟨w.2, h2⟩, fun h2 => h2.1⟩
  rw [mem_preimage, h1, extremePoints_segment_eq]
  simp only [mem_insert_iff, mem_singleton_iff, Subtype.ext_iff]

/-- **The faces of a polytope of dimension three** have the following vertex sets: the empty set,
the sets with one vertex, the pairs of adjacent vertices, the vertex sets of the facets, and the set
of all vertices. -/
theorem mem_faceVertexSets_iff_of_affineDim_eq_three (hP : IsPolytope P) (hd : affineDim P = 3)
    {S : Set (P.extremePoints ℝ)} : S ∈ faceVertexSets P ↔ S = ∅ ∨ (∃ v, S = {v}) ∨
      (∃ u v, (graph P).Adj u v ∧ S = {u, v}) ∨ S ∈ facetVertexSets P ∨ S = univ := by
  constructor
  · rintro ⟨F, hF, rfl⟩
    rcases F.eq_empty_or_nonempty with rfl | hne
    · exact Or.inl rfl
    right
    by_cases hFP : F = P
    · subst hFP
      exact Or.inr (Or.inr (Or.inr (eq_univ_of_forall fun v => v.2.1)))
    have h1 := affineDim_lt_of_isFace_ne hP.convex hF hne hFP
    rw [hd] at h1
    have hFp := hP.of_isFace hF
    obtain h2 | h2 | h2 : affineDim F = 0 ∨ affineDim F = 1 ∨ affineDim F = 2 := by omega
    · obtain ⟨x, rfl⟩ := exists_eq_singleton_of_affineDim_eq_zero hne h2
      refine Or.inl ⟨⟨x, (isFace_singleton_iff hP).1 hF⟩, ?_⟩
      ext w
      exact (Subtype.ext_iff (a1 := w) (a2 := ⟨x, (isFace_singleton_iff hP).1 hF⟩)).symm
    · obtain ⟨x, y, hxy, rfl⟩ := exists_eq_segment_of_affineDim_eq_one hFp h2
      have hx : x ∈ P.extremePoints ℝ := ((mem_extremePoints_face hF).1
        (by rw [extremePoints_segment_eq]; exact Or.inl rfl)).1
      have hy : y ∈ P.extremePoints ℝ := ((mem_extremePoints_face hF).1
        (by rw [extremePoints_segment_eq]; exact Or.inr rfl)).1
      exact Or.inr (Or.inl ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨fun h => hxy (congrArg Subtype.val h), hF⟩,
        preimage_segment_of_isFace (u := ⟨x, hx⟩) (v := ⟨y, hy⟩) hF⟩)
    · exact Or.inr (Or.inr (Or.inl
        ⟨F, isFacet_iff_affineDim_add_one.2 ⟨⟨hF, hne⟩, by omega⟩, rfl⟩))
  · rintro (rfl | ⟨v, rfl⟩ | ⟨u, v, huv, rfl⟩ | ⟨F, hF, rfl⟩ | rfl)
    · exact ⟨∅, isFace_empty P, rfl⟩
    · refine ⟨{(v : E)}, isFace_vertex hP v, ?_⟩
      ext w
      exact Subtype.ext_iff
    · exact ⟨_, huv.2, (preimage_segment_of_isFace huv.2).symm⟩
    · exact ⟨F, hF.1, rfl⟩
    · exact ⟨P, isFace_self P, (eq_univ_of_forall fun v => v.2.1).symm⟩

end TopComb.Polytopes

namespace TopComb.GeometricPolyhedralComplex

open DiagramLattice

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {Γ : GeometricPolyhedralComplex E} {P : Set E'}

/-- The set of the vertices below an element of the face lattice of a complex. -/
def DiagramLattice.vertexSet : DiagramLattice Γ → Set Γ.vertices
  | ofFace G => Subtype.val ⁻¹' G.1
  | base => Subtype.val ⁻¹' (intrinsicInterior ℝ (⋃₀ Γ.cells))ᶜ
  | top => univ

variable [FiniteDimensional ℝ E]

namespace IsDiagram

variable (h : Γ.IsDiagram 2)
include h

omit h in
theorem _root_.TopComb.GeometricPolyhedralComplex.subset_of_vertices {C D : Set E}
    (hC : C ∈ Γ.cells) (hD : Convex ℝ D)
    (h : (Subtype.val ⁻¹' C : Set Γ.vertices) ⊆ Subtype.val ⁻¹' D) : C ⊆ D := by
  rw [← convexHull_vertices_inter hC]
  exact convexHull_min (fun v hv => h (show (⟨v, hv.1⟩ : Γ.vertices) ∈ _ from hv.2)) hD

/-- A cell all of whose vertices lie in the boundary lies in the boundary. -/
theorem subset_boundary_of_vertices {C : Set E} (hC : C ∈ Γ.cells)
    (h1 : (Subtype.val ⁻¹' C : Set Γ.vertices) ⊆
      Subtype.val ⁻¹' (intrinsicInterior ℝ (⋃₀ Γ.cells))ᶜ) :
    C ⊆ ⋃₀ Γ.cells \ intrinsicInterior ℝ (⋃₀ Γ.cells) :=
  (subset_of_vertices hC ((h.isFace_inter C hC).convex h.isPolytope.convex) fun v hv =>
    ⟨hv, vertices_subset_sUnion v.2, h1 hv⟩).trans inter_subset_right

/-- **The elements of the face lattice of a 2-diagram are determined by their vertices.** -/
theorem vertexSet_subset_iff {x y : DiagramLattice Γ} : x.vertexSet ⊆ y.vertexSet ↔ x ≤ y := by
  have hbase (H : Γ.FacePoset) :
      ¬ (Subtype.val ⁻¹' (intrinsicInterior ℝ (⋃₀ Γ.cells))ᶜ : Set Γ.vertices) ⊆
        Subtype.val ⁻¹' H.1 := by
    rcases H.2 with h0 | hH
    · obtain ⟨C, hC⟩ := h.nonempty
      rw [h0]
      exact fun h1 => h.not_boundary_subset hC (h1.trans (preimage_mono (empty_subset C)))
    · exact h.not_boundary_subset hH
  cases x with
  | ofFace G =>
    rcases G.2 with h0 | hG
    · have h1 : G = ⊥ := Subtype.ext h0
      rw [h1]
      refine iff_of_true ?_ bot_le
      exact fun v hv => (hv : (v : E) ∈ (∅ : Set E)).elim
    · cases y with
      | ofFace H =>
        exact ⟨subset_of_vertices hG (Convex.IsPolytope.convex H.isPolytope),
          fun h1 => preimage_mono h1⟩
      | base => exact ⟨h.subset_boundary_of_vertices hG, fun h1 v hv => (h1 hv).2⟩
      | top => exact iff_of_true (subset_univ _) trivial
  | base =>
    cases y with
    | ofFace H => exact iff_of_false (hbase H) not_base_le_face
    | base => exact iff_of_true subset_rfl le_rfl
    | top => exact iff_of_true (subset_univ _) trivial
  | top =>
    cases y with
    | ofFace H => exact iff_of_false (fun h1 => hbase H ((subset_univ _).trans h1)) not_top_le_face
    | base =>
      refine iff_of_false (fun h1 => ?_) not_top_le_base
      -- not all cells lie in the boundary
      obtain ⟨C, hC⟩ := h.nonempty
      obtain ⟨D, hD, -, hdD⟩ :=
        exists_superset_affineDim_eq h.finite h.isPolytope.convex h.affineDim_eq hC
      have h2 := h.subset_boundary_of_vertices hD ((subset_univ _).trans h1)
      have h3 := h.isFace_inter D hD
      rw [inter_eq_left.2 h2] at h3
      have h4 := affineDim_lt_of_isFace_ne h.isPolytope.convex h3 (Γ.nonempty hD)
        (ne_of_subset_diff_intrinsicInterior h.isPolytope.convex
          (sUnion_cells_nonempty h.nonempty) h2)
      rw [hdD, h.affineDim_eq] at h4
      exact lt_irrefl _ h4
    | top => exact iff_of_true subset_rfl le_rfl

/-- **The vertex sets of the elements of the face lattice of a 2-diagram.** -/
theorem exists_vertexSet_eq_iff {S : Set Γ.vertices} : (∃ x : DiagramLattice Γ, x.vertexSet = S) ↔
    S = ∅ ∨ (∃ v, S = {v}) ∨ (∃ u v, Γ.graph.Adj u v ∧ S = {u, v}) ∨ S ∈ Γ.regionVertexSets ∨
      S = univ := by
  have hpair {u v : Γ.vertices} (huv : Γ.graph.Adj u v) :
      (Subtype.val ⁻¹' segment ℝ (u : E) v : Set Γ.vertices) = {u, v} := by
    ext w
    refine ⟨fun hw => ?_, ?_⟩
    · have h1 := mem_extremePoints_of_mem huv.2 w hw
      rw [extremePoints_segment_eq] at h1
      exact h1.imp (fun h => Subtype.ext h) fun h => Subtype.ext h
    · rintro (rfl | rfl)
      exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  constructor
  · rintro ⟨x, rfl⟩
    cases x with
    | ofFace G =>
      rcases G.2 with h0 | hG
      · refine Or.inl ?_
        change (Subtype.val ⁻¹' G.1 : Set Γ.vertices) = ∅
        rw [h0, preimage_empty]
      right
      have h1 := h.affineDim_eq ▸ affineDim_mono (subset_sUnion_of_mem hG)
      obtain h2 | h2 | h2 : affineDim G.1 = 0 ∨ affineDim G.1 = 1 ∨ affineDim G.1 = 2 := by omega
      · obtain ⟨x, hx⟩ := exists_eq_singleton_of_affineDim_eq_zero (Γ.nonempty hG) h2
        have hxΓ : x ∈ Γ.vertices := mem_vertices_iff.2 (hx ▸ hG)
        refine Or.inl ⟨⟨x, hxΓ⟩, ?_⟩
        change (Subtype.val ⁻¹' G.1 : Set Γ.vertices) = _
        rw [hx]
        ext w
        exact (Subtype.ext_iff (a1 := w) (a2 := ⟨x, hxΓ⟩)).symm
      · obtain ⟨x, y, hxy, hG'⟩ := exists_eq_segment_of_affineDim_eq_one (Γ.isPolytope hG) h2
        have hxG : x ∈ G.1.extremePoints ℝ := by
          rw [hG', extremePoints_segment_eq]
          exact Or.inl rfl
        have hyG : y ∈ G.1.extremePoints ℝ := by
          rw [hG', extremePoints_segment_eq]
          exact Or.inr rfl
        have hadj : Γ.graph.Adj ⟨x, mem_vertices_of_mem_extremePoints hG hxG⟩
            ⟨y, mem_vertices_of_mem_extremePoints hG hyG⟩ :=
          ⟨fun h => hxy (congrArg Subtype.val h), hG' ▸ hG⟩
        refine Or.inr (Or.inl ⟨_, _, hadj, ?_⟩)
        rw [← hpair hadj]
        exact congrArg (fun S : Set E => (Subtype.val ⁻¹' S : Set Γ.vertices)) hG'
      · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨G.1, hG, h2, rfl⟩)))
    | base => exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr rfl))))
    | top => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · rintro (rfl | ⟨v, rfl⟩ | ⟨u, v, huv, rfl⟩ | (⟨C, hC, -, rfl⟩ | rfl) | rfl)
    · exact ⟨ofFace ⊥, rfl⟩
    · refine ⟨ofFace (.ofCell ⟨{(v : E)}, mem_vertices_iff.1 v.2⟩), ?_⟩
      ext w
      exact Subtype.ext_iff.symm
    · exact ⟨ofFace (.ofCell ⟨_, huv.2⟩), hpair huv⟩
    · exact ⟨ofFace (.ofCell ⟨C, hC⟩), rfl⟩
    · exact ⟨base, rfl⟩
    · exact ⟨top, rfl⟩

variable [FiniteDimensional ℝ E']

/-- **The regions of a 2-diagram are the facets**: an isomorphism of the graph of a 2-diagram with
the graph of a polytope `P` of dimension three maps the vertex sets of the regions to the vertex
sets of the facets of `P`. -/
theorem image_mem_facetVertexSets_iff (hP : IsPolytope P) (hd : affineDim P = 3)
    (σ : Γ.graph ≃g Polytopes.graph P) {S : Set Γ.vertices} :
    σ '' S ∈ facetVertexSets P ↔ S ∈ Γ.regionVertexSets := by
  have key {S : Set Γ.vertices} (hS : S ∈ Γ.regionVertexSets) : σ '' S ∈ facetVertexSets P :=
    (mem_facetVertexSets_iff_isNonseparatingInducedCycle hP hd).2
      ((isNonseparatingInducedCycle_image_iff σ).2 (h.isNonseparatingInducedCycle hS))
  refine ⟨?_, key⟩
  rintro ⟨F, hF, hFS⟩
  -- follow a path in the facet graph from the facet that corresponds to the boundary
  obtain ⟨F₀, hF₀, hF₀S⟩ := key (Or.inr rfl)
  have hstep {F H : {F : Set E' // IsFacet P F}} (hFH : (facetGraph P).Adj F H) :
      ∃ S ∈ Γ.regionVertexSets, σ '' S = Subtype.val ⁻¹' H.1 := by
    have h1 := ((facetGraph_adj_iff_affineDim_eq_one hd).1 hFH).2
    have hK := F.2.1.inter H.2.1
    obtain ⟨x, y, hxy, hKxy⟩ := exists_eq_segment_of_affineDim_eq_one (hP.of_isFace hK) h1
    have hx : x ∈ P.extremePoints ℝ := ((mem_extremePoints_face hK).1
      (by rw [hKxy, extremePoints_segment_eq]; exact Or.inl rfl)).1
    have hy : y ∈ P.extremePoints ℝ := ((mem_extremePoints_face hK).1
      (by rw [hKxy, extremePoints_segment_eq]; exact Or.inr rfl)).1
    have hadj : (Polytopes.graph P).Adj ⟨x, hx⟩ ⟨y, hy⟩ :=
      ⟨fun h => hxy (congrArg Subtype.val h), hKxy ▸ hK⟩
    obtain ⟨S, hS, T, hT, hST, h2, h3, h4, h5⟩ := h.exists_two_regions
      (σ.symm.map_adj_iff.2 hadj)
    obtain ⟨A, hA, hAS⟩ := key hS
    obtain ⟨B, hB, hBT⟩ := key hT
    have hmem {S : Set Γ.vertices} {A : Set E'} (hAS : σ '' S = Subtype.val ⁻¹' A)
        {z : P.extremePoints ℝ} (hz : σ.symm z ∈ S) : (z : E') ∈ A := by
      have h6 : z ∈ σ '' S := ⟨_, hz, σ.apply_symm_apply z⟩
      rw [hAS] at h6
      exact h6
    have hKA {A : Set E'} (hA : IsFacet P A) (hxA : x ∈ A) (hyA : y ∈ A) : F.1 ∩ H.1 ⊆ A := by
      rw [hKxy]
      exact (hA.1.convex hP.convex).segment_subset hxA hyA
    have hAB : A ≠ B := fun h6 => hST (σ.injective.image_injective (by rw [hAS, hBT, h6]))
    have hrank : faceRank (F.1 ∩ H.1) + 2 = faceRank P := hFH.2
    rcases facet_eq_or_eq_of_ridge hP hK hrank hA hB H.2 hAB (hKA hA (hmem hAS h2) (hmem hAS h3))
      (hKA hB (hmem hBT h4) (hmem hBT h5)) inter_subset_right with h6 | h6
    · exact ⟨S, hS, by rw [hAS, h6]⟩
    · exact ⟨T, hT, by rw [hBT, h6]⟩
  obtain ⟨p⟩ := ((isVertexConnected_facetGraph hP hd).connected (by decide)).preconnected
    ⟨F₀, hF₀⟩ ⟨F, hF⟩
  obtain ⟨T, hT, hTF⟩ : ∃ S ∈ Γ.regionVertexSets, σ '' S = Subtype.val ⁻¹' F := by
    have key' {F H : {F : Set E' // IsFacet P F}} (p : (facetGraph P).Walk F H) :
        (∃ S ∈ Γ.regionVertexSets, σ '' S = Subtype.val ⁻¹' F.1) →
          ∃ S ∈ Γ.regionVertexSets, σ '' S = Subtype.val ⁻¹' H.1 := by
      induction p with
      | nil => exact id
      | cons h' _ ih => exact fun _ => ih (hstep h')
    exact key' p ⟨_, Or.inr rfl, hF₀S⟩
  rwa [σ.injective.image_injective (hFS.trans hTF.symm)]

/-- **An isomorphism of the graph of a 2-diagram with the graph of a polytope of dimension three
extends to the face lattices.** -/
theorem exists_latticeIso_of_graph_iso (hP : IsPolytope P) (hd : affineDim P = 3)
    (σ : Γ.graph ≃g Polytopes.graph P) : ∃ φ : DiagramLattice Γ ≃o FaceLattice P,
      ∀ (x : DiagramLattice Γ) (v : Γ.vertices), (σ v : E') ∈ (φ x).1 ↔ v ∈ x.vertexSet := by
  have key {S : Set Γ.vertices} :
      σ '' S ∈ faceVertexSets P ↔ ∃ x : DiagramLattice Γ, x.vertexSet = S := by
    rw [mem_faceVertexSets_iff_of_affineDim_eq_three hP hd, h.exists_vertexSet_eq_iff,
      h.image_mem_facetVertexSets_iff hP hd σ, image_eq_empty]
    refine or_congr_right (or_congr ?_ (or_congr ?_ (or_congr_right ?_)))
    · constructor
      · rintro ⟨v, hv⟩
        refine ⟨σ.symm v, σ.injective.image_injective ?_⟩
        rw [hv, image_singleton, σ.apply_symm_apply]
      · rintro ⟨v, rfl⟩
        exact ⟨σ v, image_singleton⟩
    · constructor
      · rintro ⟨u, v, huv, hS⟩
        refine ⟨σ.symm u, σ.symm v, σ.symm.map_adj_iff.2 huv, σ.injective.image_injective ?_⟩
        rw [hS, image_pair, σ.apply_symm_apply, σ.apply_symm_apply]
      · rintro ⟨u, v, huv, rfl⟩
        exact ⟨σ u, σ v, σ.map_adj_iff.2 huv, image_pair _ _ _⟩
    · rw [← image_univ_of_surjective σ.surjective, σ.injective.image_injective.eq_iff]
  have h1 (x : DiagramLattice Γ) : ∃ F : FaceLattice P, σ '' x.vertexSet = Subtype.val ⁻¹' F.1 := by
    obtain ⟨F, hF, h1⟩ := key.2 ⟨x, rfl⟩
    exact ⟨⟨F, hF⟩, h1⟩
  choose φ hφ using h1
  have hle (x y : DiagramLattice Γ) : φ x ≤ φ y ↔ x ≤ y := by
    rw [← h.vertexSet_subset_iff, ← image_subset_image_iff σ.injective, hφ, hφ]
    refine ⟨fun h1 => preimage_mono h1, fun h1 => ?_⟩
    exact (face_subset_iff hP (φ x).2 (φ y).2).2 fun v hv hvF =>
      h1 (show (⟨v, hv⟩ : P.extremePoints ℝ) ∈ _ from hvF)
  refine ⟨RelIso.ofSurjective (OrderEmbedding.ofMapLEIff φ hle) fun F => ?_, fun x v => ?_⟩
  · obtain ⟨x, hx⟩ := (key (S := σ ⁻¹' (Subtype.val ⁻¹' F.1))).1
      ⟨F.1, F.2, image_preimage_eq _ σ.surjective⟩
    refine ⟨x, Subtype.ext (eq_of_preimage_eq hP (φ x).2 F.2 ?_)⟩
    exact (hφ x).symm.trans (by rw [hx, image_preimage_eq _ σ.surjective])
  · have h1 := Set.ext_iff.1 (hφ x) (σ v)
    rw [σ.injective.mem_set_image] at h1
    exact h1.symm

/-- **The polytope of a 2-diagram**: the face lattice of every 2-diagram is isomorphic to the face
lattice of a polytope of dimension three with integral vertices. -/
theorem exists_latticeIso : ∃ P : Set (EuclideanSpace ℝ (Fin 3)), IsPolytope P ∧ affineDim P = 3 ∧
    (∀ v ∈ P.extremePoints ℝ, ∀ i, ∃ m : ℤ, v i = m) ∧
      Nonempty (DiagramLattice Γ ≃o FaceLattice P) := by
  have := h.finite_vertices
  obtain ⟨P, hP, hd, -, ⟨σ⟩⟩ := exists_graph_iso_of_isPlanarGraph
    (isPlanarGraph_graph h.isPolytope.convex h.affineDim_eq.le) h.isVertexConnected_graph
  obtain ⟨φ, -⟩ := h.exists_latticeIso_of_graph_iso hP hd σ
  obtain ⟨Q, hQ, hQi, ⟨e⟩⟩ := exists_integral_of_affineDim_eq_three hP hd
  exact ⟨Q, hQ, (affineDim_eq_of_orderIso hP hQ e).symm.trans hd, hQi, ⟨φ.trans e⟩⟩

/-- **Every 2-diagram is combinatorially equivalent to a Schlegel diagram** (G. M. Ziegler,
*Lectures on Polytopes*, Theorem 5.8). -/
theorem isCombinatoriallySchlegel : Γ.IsCombinatoriallySchlegel := by
  obtain ⟨P, hP, hd, -, ⟨φ⟩⟩ := h.exists_latticeIso
  refine isCombinatoriallySchlegel_of_latticeIso hP (by omega) ?_ φ
  have h1 : affineDim (⋃₀ Γ.cells) ≤ Module.finrank ℝ E := Submodule.finrank_le _
  rw [h.affineDim_eq] at h1
  omega

end IsDiagram

end TopComb.GeometricPolyhedralComplex
