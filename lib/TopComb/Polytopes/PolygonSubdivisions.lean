module

public import TopComb.Planar.Euler
public import TopComb.Planar.FiveColorPlane
public import TopComb.Polytopes.ConvexDrawings
public import TopComb.Polytopes.ThreePolytopeShellings
public import Mathlib.Analysis.Normed.Module.Connected

/-!
# Subdivisions of polygons are extendably shellable

Let `Γ` be a finite polyhedral complex whose underlying set is a polygon, that is, a polytope of
dimension two. The edges of the polygon can be subdivided.

* `TopComb.GeometricPolyhedralComplex.regions_drawing_eq`: the regions of the drawing of the graph
  of `Γ` in the plane are the interiors of the polygons of `Γ` and the complement of the underlying
  polygon.
* `TopComb.GeometricPolyhedralComplex.ncard_vertices_add_ncard_polygons`: **Euler's formula**
  `v + f = e + 1`.
* `TopComb.GeometricPolyhedralComplex.isExtendablyShellable_of_affineDim_eq_two`: **every polytopal
  subdivision of a polytope of dimension two is extendably shellable**.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Example 8.4(1).
-/

@[expose] public section

open Set Convex TopComb.Polytopes TopComb.CellShelling Bornology

namespace TopComb.GeometricPolyhedralComplex

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Γ : GeometricPolyhedralComplex E}

/-! ### Points outside of finitely many segments -/

omit [FiniteDimensional ℝ E] in
/-- **Segments that avoid a finite set.** In a space of dimension at least two, a nonempty open set
contains a point `x` such that the segment from `x` to a given point `y` avoids a given finite set
that does not contain `y`. -/
theorem exists_disjoint_segment (hE : 1 < Module.rank ℝ E) {U S : Set E} (hU : IsOpen U)
    (hne : U.Nonempty) (hS : S.Finite) {y : E} (hy : y ∉ S) :
    ∃ x ∈ U, Disjoint (segment ℝ x y) S := by
  have : Nontrivial E := by
    rw [← rank_pos_iff_nontrivial (R := ℝ)]
    exact zero_lt_one.trans hE
  obtain ⟨x, hx, hxy⟩ : ∃ x ∈ U, x ≠ y := by
    by_contra! h
    have h1 : U = {y} := eq_singleton_iff_nonempty_unique_mem.2 ⟨hne, h⟩
    exact not_isOpen_singleton y (h1 ▸ hU)
  obtain ⟨u, hu⟩ := exists_linearIndependent_pair_of_one_lt_rank hE (sub_ne_zero.2 hxy)
  rw [LinearIndependent.pair_iff] at hu
  -- each point of `S` lies in at most one of the segments
  have hsub : ∀ s ∈ S, {t : ℝ | s ∈ segment ℝ (x + t • u) y}.Subsingleton := by
    intro s hs t ht t' ht'
    obtain ⟨a, b, -, -, hab, h1⟩ := ht
    obtain ⟨a', b', -, -, hab', h2⟩ := ht'
    have h3 : a • (x - y) + (a * t) • u = s - y := by
      obtain rfl : b = 1 - a := by linarith
      rw [← h1]
      module
    have h4 : a' • (x - y) + (a' * t') • u = s - y := by
      obtain rfl : b' = 1 - a' := by linarith
      rw [← h2]
      module
    obtain ⟨h5, h6⟩ := hu (a - a') (a * t - a' * t') (by
      rw [sub_smul, sub_smul, sub_add_sub_comm, h3, h4, sub_self])
    have h7 : a ≠ 0 := by
      rintro rfl
      rw [zero_smul, zero_mul, zero_smul, add_zero] at h3
      exact hy (sub_eq_zero.1 h3.symm ▸ hs)
    rw [← sub_eq_zero.1 h5, ← mul_sub] at h6
    exact sub_eq_zero.1 ((mul_eq_zero.1 h6).resolve_left h7)
  have hfin : (⋃ s ∈ S, {t : ℝ | s ∈ segment ℝ (x + t • u) y}).Finite :=
    hS.biUnion fun s hs => (hsub s hs).finite
  have hopen : IsOpen {t : ℝ | x + t • u ∈ U} := hU.preimage (by fun_prop)
  have hinf : {t : ℝ | x + t • u ∈ U}.Infinite :=
    infinite_of_mem_nhds 0 (hopen.mem_nhds (by simpa using hx))
  obtain ⟨t, ht, ht'⟩ := (hinf.sdiff hfin).nonempty
  refine ⟨x + t • u, ht, disjoint_left.2 fun s hs hsS => ht' ?_⟩
  exact mem_biUnion hsS hs

/-! ### Euler's formula for the subdivision of a polygon -/

section Plane

variable (hfin : Γ.cells.Finite) (hconv : Convex ℝ (⋃₀ Γ.cells))
  (hdim : affineDim (⋃₀ Γ.cells) = 2) (hE : Module.finrank ℝ E = 2)
include hfin hconv hdim hE

/-- **The regions of the drawing of a subdivided polygon** in a plane are the interiors of the cells
of dimension two and the complement of the polygon. -/
theorem regions_drawing_eq :
    isStraightDrawing_graph.drawing.regions (univ : Set Γ.graph.edgeSet) =
      {R | ∃ C ∈ Γ.cells, affineDim C = 2 ∧ R = interior C} ∪ {(⋃₀ Γ.cells)ᶜ} := by
  have hQ := isPolytope_sUnion hfin hconv
  have hne : Γ.cells.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    simp [h] at hdim
  have := (finite_vertices hfin).to_subtype
  have hsupp {x : E} : x ∈ (isStraightDrawing_graph (Γ := Γ)).drawing.support univ ↔
      ∃ D ∈ Γ.cells, affineDim D ≤ 1 ∧ x ∈ D := by
    rw [IsStraightDrawing.mem_support_drawing]
    constructor
    · rintro (⟨v, rfl⟩ | ⟨a, b, hab, hx⟩)
      · exact ⟨_, mem_vertices_iff.1 v.2, by rw [affineDim_singleton]; omega, rfl⟩
      · exact ⟨_, hab.2, by rw [affineDim_segment fun h => hab.1 (Subtype.ext h)], hx⟩
    · rintro ⟨D, hD, hd, hx⟩
      obtain ⟨v, hv, -⟩ := exists_vertex_max (Γ.isPolytope hD) (Γ.nonempty hD) 0
      by_cases hD' : ∃ w ∈ D.extremePoints ℝ, w ≠ v
      · obtain ⟨w, hw, hwv⟩ := hD'
        right
        refine ⟨⟨v, mem_vertices_of_mem_extremePoints hD hv⟩,
          ⟨w, mem_vertices_of_mem_extremePoints hD hw⟩, ?_, ?_⟩
        · exact (adj_of_affineDim_le_one hD hd hv.1 hw.1
            fun h => hwv (congrArg Subtype.val h).symm).1
        · rw [(Γ.isPolytope hD).convexHull_extremePoints] at hx
          rw [← convexHull_pair]
          refine convexHull_mono (fun z hz => ?_) hx
          have h1 := (adj_of_affineDim_le_one hD hd
            (a := ⟨v, mem_vertices_of_mem_extremePoints hD hv⟩)
            (b := ⟨w, mem_vertices_of_mem_extremePoints hD hw⟩) hv.1 hw.1
            fun h => hwv (congrArg Subtype.val h).symm).2
              ⟨z, mem_vertices_of_mem_extremePoints hD hz⟩ hz.1
          exact h1.imp (congrArg Subtype.val) (congrArg Subtype.val)
      · push Not at hD'
        rw [(Γ.isPolytope hD).convexHull_extremePoints,
          eq_singleton_iff_unique_mem.2 ⟨hv, hD'⟩, convexHull_singleton] at hx
        exact Or.inl ⟨⟨v, mem_vertices_of_mem_extremePoints hD hv⟩, hx⟩
  have hint {C : Set E} (hC : C ∈ Γ.cells) (hd : affineDim C = 2) :
      intrinsicInterior ℝ C = interior C :=
    intrinsicInterior_eq_interior ((affineSpan_eq_top_iff (Γ.nonempty hC)).2 (hd.trans hE.symm))
  -- a point of a two-dimensional cell lies in its interior or in the drawing
  have hsplit {C : Set E} (hC : C ∈ Γ.cells) (hd : affineDim C = 2) {x : E} (hx : x ∈ C) :
      x ∈ (isStraightDrawing_graph (Γ := Γ)).drawing.support univ ↔ x ∉ interior C := by
    rw [hsupp, ← hint hC hd]
    constructor
    · rintro ⟨D, hD, hdD, hxD⟩ hxC
      have h1 := affineDim_mono (subset_of_mem_intrinsicInterior hC hD hxC hxD)
      omega
    · intro hxC
      have hF := isFace_minimalFace (Γ.isPolytope hC) hx
      have hxF := mem_intrinsicInterior_minimalFace (Γ.isPolytope hC) hx
      refine ⟨_, Γ.mem_of_isFace hC hF ⟨x, intrinsicInterior_subset hxF⟩, ?_,
        intrinsicInterior_subset hxF⟩
      have h1 := affineDim_lt_of_isFace_ne (convex_of_mem hC) hF
        ⟨x, intrinsicInterior_subset hxF⟩ (fun h' => hxC (h' ▸ hxF))
      omega
  have hQint : intrinsicInterior ℝ (⋃₀ Γ.cells) = interior (⋃₀ Γ.cells) :=
    intrinsicInterior_eq_interior ((affineSpan_eq_top_iff (sUnion_cells_nonempty hne)).2
      (hdim.trans hE.symm))
  have hcov {x : E} (hx : x ∈ ⋃₀ Γ.cells) : ∃ C ∈ Γ.cells, affineDim C = 2 ∧ x ∈ C := by
    obtain ⟨D, hD, hxD⟩ := hx
    obtain ⟨C, hC, hDC, hd⟩ :=
      exists_superset_affineDim_eq hfin hconv hdim hD
    exact ⟨C, hC, hd, hDC hxD⟩
  have hcell {C : Set E} (hC : C ∈ Γ.cells) (hd : affineDim C = 2) :
      interior C ∈ (isStraightDrawing_graph (Γ := Γ)).drawing.regions univ := by
    refine (GraphDrawing.mem_regions_iff (toFinite _)).2 ⟨?_, ?_,
      (convex_of_mem hC).interior.isPreconnected, isOpen_interior, fun x hx => ?_⟩
    · rw [← hint hC hd]
      exact (Γ.nonempty hC).intrinsicInterior (convex_of_mem hC)
    · exact disjoint_left.2 fun x hx hx' => (hsplit hC hd (interior_subset hx)).1 hx' hx
    · have hxC := closure_minimal interior_subset (Γ.isPolytope hC).isCompact.isClosed hx.1
      exact (hsplit hC hd hxC).2 fun h' => hx.2 (by rwa [interior_interior])
  have hrank : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank, hE]
    norm_num
  have houter : (⋃₀ Γ.cells)ᶜ ∈ (isStraightDrawing_graph (Γ := Γ)).drawing.regions univ := by
    have hclosed := hQ.isCompact.isClosed
    have h1 : TauCeti.filledHull (⋃₀ Γ.cells) = ⋃₀ Γ.cells := by
      refine Subset.antisymm ?_ TauCeti.subset_filledHull
      refine (TauCeti.filledHull_subset_closedConvexHull (sUnion_cells_nonempty hne)).trans
        ?_
      exact closedConvexHull_min subset_rfl hconv hclosed
    have h2 := TauCeti.isConnected_compl_filledHull hrank hQ.isCompact.isBounded
    rw [h1] at h2
    refine (GraphDrawing.mem_regions_iff (toFinite _)).2 ⟨h2.nonempty, ?_, h2.isPreconnected,
      hclosed.isOpen_compl, fun x hx => ?_⟩
    · refine disjoint_left.2 fun x hx hx' => ?_
      obtain ⟨D, hD, -, hxD⟩ := hsupp.1 hx'
      exact hx ⟨D, hD, hxD⟩
    · rw [frontier_compl] at hx
      obtain ⟨C, hC, hd, hxC⟩ := hcov (hclosed.frontier_subset hx)
      exact (hsplit hC hd hxC).2 fun h' =>
        hx.2 (interior_mono (subset_sUnion_of_mem hC) h')
  refine Subset.antisymm (fun R hR => ?_) ?_
  · obtain ⟨x, hx⟩ := nonempty_of_mem_components hR
    by_cases hxQ : x ∈ ⋃₀ Γ.cells
    · obtain ⟨C, hC, hd, hxC⟩ := hcov hxQ
      refine Or.inl ⟨C, hC, hd, eq_of_mem_components hR (hcell hC hd) ⟨x, hx, ?_⟩⟩
      by_contra h'
      exact subset_of_mem_components hR hx ((hsplit hC hd hxC).2 h')
    · exact Or.inr (eq_of_mem_components hR houter ⟨x, hx, hxQ⟩)
  · rintro R (⟨C, hC, hd, rfl⟩ | rfl)
    exacts [hcell hC hd, houter]

omit hE in
/-- The graph of a subdivided polygon is connected. -/
theorem connected_graph : Γ.graph.Connected := by
  have hne : (⋃₀ Γ.cells).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    simp [h] at hdim
  have hvert : ∀ C ∈ Γ.cells, ∃ w : Γ.vertices, (w : E) ∈ C := fun C hC => by
    obtain ⟨v, hv, -⟩ := exists_vertex_max (Γ.isPolytope hC) (Γ.nonempty hC) 0
    exact ⟨⟨v, mem_vertices_of_mem_extremePoints hC hv⟩, hv.1⟩
  have hreach (u v : Γ.vertices) : Γ.graph.Reachable u v := by
    have h := reachable_of_isPreconnected (A := univ) hfin hconv.isPreconnected subset_rfl
      (fun C hC _ => (hvert C hC).imp fun w hw => ⟨mem_univ _, hw⟩)
      (fun C hC _ u v hu hv => reachable_of_mem_cell hC (isFace_empty C)
        (fun _ _ _ => mem_univ _) hu (notMem_empty _) hv (notMem_empty _))
      (u := ⟨u, mem_univ u⟩) (v := ⟨v, mem_univ v⟩)
      (vertices_subset_sUnion u.2) (vertices_subset_sUnion v.2)
    exact h.map (⟨Subtype.val, fun h => h⟩ : Γ.graph.induce univ →g Γ.graph)
  obtain ⟨x, C, hC, -⟩ := hne
  have : Nonempty Γ.vertices := ⟨(hvert C hC).choose⟩
  exact ⟨hreach⟩

end Plane

/-- **Euler's formula for a subdivided polygon** in the plane: the number of the vertices plus the
number of the polygons is the number of the edges plus one. -/
theorem ncard_vertices_add_ncard_polygons
    {Γ : GeometricPolyhedralComplex (EuclideanSpace ℝ (Fin 2))} (hfin : Γ.cells.Finite)
    (hconv : Convex ℝ (⋃₀ Γ.cells)) (hdim : affineDim (⋃₀ Γ.cells) = 2) :
    Γ.vertices.ncard + {C | C ∈ Γ.cells ∧ affineDim C = 2}.ncard =
      {C | C ∈ Γ.cells ∧ affineDim C = 1}.ncard + 1 := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have := (finite_vertices hfin).to_subtype
  have h := (isStraightDrawing_graph (Γ := Γ)).drawing.ncard_regions_of_connected
    euclideanPlaneHomeomorph (by
      rw [edgeGraph_val_univ]
      exact connected_graph hfin hconv hdim)
  rw [regions_drawing_eq hfin hconv hdim hE, Nat.card_coe_set_eq] at h
  -- the regions
  have h1 : {R | ∃ C ∈ Γ.cells, affineDim C = 2 ∧ R = interior C} =
      interior '' {C | C ∈ Γ.cells ∧ affineDim C = 2} := by
    ext R
    exact ⟨fun ⟨C, h1, h2, h3⟩ => ⟨C, ⟨h1, h2⟩, h3.symm⟩, fun ⟨C, ⟨h1, h2⟩, h3⟩ =>
      ⟨C, h1, h2, h3.symm⟩⟩
  have hint {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : C ∈ Γ.cells) (hd : affineDim C = 2) :
      intrinsicInterior ℝ C = interior C :=
    intrinsicInterior_eq_interior ((affineSpan_eq_top_iff (Γ.nonempty hC)).2 (hd.trans hE.symm))
  have h2 : InjOn interior {C | C ∈ Γ.cells ∧ affineDim C = 2} := by
    rintro C ⟨hC, hdC⟩ D ⟨hD, hdD⟩ hCD
    obtain ⟨x, hx⟩ := (Γ.nonempty hC).intrinsicInterior (convex_of_mem hC)
    refine eq_of_mem_intrinsicInterior hC hD hx ?_
    rw [hint hD hdD, ← hCD, ← hint hC hdC]
    exact hx
  have h3 : (⋃₀ Γ.cells)ᶜ ∉ {R | ∃ C ∈ Γ.cells, affineDim C = 2 ∧ R = interior C} := by
    rintro ⟨C, hC, hdC, h4⟩
    obtain ⟨x, hx⟩ := (Γ.nonempty hC).intrinsicInterior (convex_of_mem hC)
    rw [hint hC hdC, ← h4] at hx
    exact hx ⟨C, hC, interior_subset (h4 ▸ hx)⟩
  rw [union_singleton, ncard_insert_of_notMem h3 (h1 ▸ (hfin.subset (sep_subset _ _)).image _), h1,
    h2.ncard_image] at h
  -- the edges
  have h4 : Nat.card Γ.graph.edgeSet = {C | C ∈ Γ.cells ∧ affineDim C = 1}.ncard := by
    let f : Sym2 Γ.vertices → Set (EuclideanSpace ℝ (Fin 2)) :=
      Sym2.lift ⟨fun a b => segment ℝ (a : EuclideanSpace ℝ (Fin 2)) b,
        fun a b => segment_symm ℝ _ _⟩
    have hf (a b : Γ.vertices) : f s(a, b) = segment ℝ (a : EuclideanSpace ℝ (Fin 2)) b := rfl
    have h5 : InjOn f Γ.graph.edgeSet := by
      intro e he e' he' hee
      induction e using Sym2.ind with
      | _ a b =>
        induction e' using Sym2.ind with
        | _ c d =>
          have h6 := congrArg (extremePoints ℝ) hee
          rw [hf, hf, extremePoints_segment_eq, extremePoints_segment_eq,
            pair_eq_pair_iff] at h6
          rw [Sym2.eq_iff]
          exact h6.imp (fun h => ⟨Subtype.ext h.1, Subtype.ext h.2⟩)
            fun h => ⟨Subtype.ext h.1, Subtype.ext h.2⟩
    rw [Nat.card_coe_set_eq, ← h5.ncard_image]
    congr 1
    ext C
    constructor
    · rintro ⟨e, he, rfl⟩
      induction e using Sym2.ind with
      | _ a b => exact ⟨he.2, affineDim_segment fun h => he.1 (Subtype.ext h)⟩
    · rintro ⟨hC, hdC⟩
      obtain ⟨x, y, hxy, rfl⟩ := exists_eq_segment_of_affineDim_eq_one (Γ.isPolytope hC) hdC
      have hx : x ∈ Γ.vertices := mem_vertices_of_mem_extremePoints hC (by
        rw [extremePoints_segment_eq]
        exact .inl rfl)
      have hy : y ∈ Γ.vertices := mem_vertices_of_mem_extremePoints hC (by
        rw [extremePoints_segment_eq]
        exact .inr rfl)
      exact ⟨s(⟨x, hx⟩, ⟨y, hy⟩), ⟨fun h => hxy (congrArg Subtype.val h), hC⟩, rfl⟩
  have h5 := h.2
  rw [h4] at h5
  omega

/-! ### The polygons of a subdivision form a disk -/

/-- **An edge on the rim**: some edge in the boundary of a subdivided polygon lies in only one
polygon of the subdivision. -/
theorem exists_edge_on_rim (hfin : Γ.cells.Finite) (hconv : Convex ℝ (⋃₀ Γ.cells))
    (hdim : affineDim (⋃₀ Γ.cells) = 2) : ∃ R ∈ Γ.cells, affineDim R = 1 ∧
      ∃ C ∈ Γ.cells, R ⊆ C ∧ affineDim C = 2 ∧
        ∀ D ∈ Γ.cells, R ⊆ D → affineDim D = 2 → D = C := by
  have hQ := isPolytope_sUnion hfin hconv
  obtain ⟨K, hK, -⟩ := exists_isFacet_notMem_of_affineDim_pos hQ (by omega) 0
  have hdK : affineDim K = 1 := by
    have := hK.2.2.2
    omega
  -- a cell of dimension one in the facet `K`
  obtain ⟨R, hR, hRK, hdR⟩ : ∃ R ∈ Γ.cells, R ⊆ K ∧ affineDim R = 1 := by
    by_contra! hcon
    have h1 : K ⊆ Γ.vertices := by
      intro x hx
      obtain ⟨C, hC, hxC⟩ := hK.1.subset hx
      have h2 : C ∩ K ∈ Γ.cells := Γ.mem_of_isFace hC
        (by
          rw [inter_comm]
          exact hK.1.inter_of_subset (subset_sUnion_of_mem hC)) ⟨x, hxC, hx⟩
      have h3 := affineDim_mono (inter_subset_right : C ∩ K ⊆ K)
      have h4 := hcon _ h2 inter_subset_right
      obtain ⟨y, hy⟩ := exists_eq_singleton_of_affineDim_eq_zero (Γ.nonempty h2) (by omega)
      obtain rfl : x = y := mem_singleton_iff.1 (hy ▸ ⟨hxC, hx⟩)
      exact mem_vertices_iff.2 (hy ▸ h2)
    obtain ⟨x, y, hxy, rfl⟩ := exists_eq_segment_of_affineDim_eq_one (hQ.of_isFace hK.1) hdK
    refine (Set.Infinite.mono h1 ?_) (finite_vertices hfin)
    rw [segment_eq_image_lineMap]
    exact (Icc_infinite zero_lt_one).image (AffineMap.lineMap_injective ℝ hxy).injOn
  obtain ⟨C, hC, hRC, hdC⟩ := exists_superset_affineDim_eq hfin hconv hdim hR
  refine ⟨R, hR, hdR, C, hC, hRC, hdC, fun D hD hRD hdD => ?_⟩
  obtain ⟨x, hx⟩ := (Γ.nonempty hR).intrinsicInterior (convex_of_mem hR)
  have hxR := intrinsicInterior_subset hx
  have hfC := isFacet_of_affineDim hR hC hRC (by omega) hdC
  have hfD := isFacet_of_affineDim hR hD hRD (by omega) hdD
  obtain ⟨g, hg, hKg⟩ := exists_affineMap_of_isFace hK.1
  have hg0 : ∀ z ∈ affineSpan ℝ R, g z = 0 := fun z hz =>
    eq_zero_of_mem_affineSpan ⟨g, g.continuous_of_finiteDimensional⟩ (S := R)
      (fun w hw => (hKg.subset (hRK hw)).2) hz
  -- the function is negative at the points outside of `R` of a cell of dimension two
  have hneg {A : Set E} (hA : A ∈ Γ.cells) (hRA : R ⊆ A) (hdA : affineDim A = 2) :
      ∃ p ∈ A, p ∉ R ∧ g p < 0 := by
    have h1 : ¬ A ⊆ K := fun h => by
      have := affineDim_mono h
      omega
    obtain ⟨p, hp, hpK⟩ := not_subset.1 h1
    have hpQ : p ∈ ⋃₀ Γ.cells := ⟨A, hA, hp⟩
    exact ⟨p, hp, fun h => hpK (hRK h),
      (hg p hpQ).lt_of_ne fun h => hpK (hKg.symm.subset ⟨hpQ, h⟩)⟩
  obtain ⟨p, hp, hpR, hgp⟩ := hneg hC hRC hdC
  obtain ⟨q, hq, hqR, hgq⟩ := hneg hD hRD hdD
  have hqC : q ∈ affineSpan ℝ C := by
    rw [affineSpan_eq_of_affineDim (subset_sUnion_of_mem hC) (Γ.nonempty hC) (by omega)]
    exact subset_affineSpan ℝ _ ⟨D, hD, hq⟩
  obtain ⟨s, r, hr, hs⟩ := exists_eq_smul_add hfC hxR hp hpR hqC
  have h1 : g q = s * g p := by
    have h2 : q = s • (p - x) +ᵥ r := hs
    rw [h2, g.map_vadd, map_smul, hg0 r hr, ← vsub_eq_sub, g.linear_apply_vsub, hg0 x
      (subset_affineSpan ℝ R hxR)]
    simp
  rw [h1] at hgq
  exact (eq_of_same_side hC hD hfC hfD hx (pos_of_mul_neg_left hgq hgp.le) hp hpR hr
    (hs ▸ hq)).symm

/-- The maximal elements of the face poset of a subdivided polygon are the polygons. -/
theorem maximal_facePoset_iff (hfin : Γ.cells.Finite) (hconv : Convex ℝ (⋃₀ Γ.cells))
    (hdim : affineDim (⋃₀ Γ.cells) = 2) (F : Γ.FacePoset) :
    Maximal (· ∈ univ) F ↔ F.1 ∈ Γ.cells ∧ affineDim F.1 = 2 := by
  have hle {C : Set E} (hC : C ∈ Γ.cells) : affineDim C ≤ 2 :=
    hdim ▸ affineDim_mono (subset_sUnion_of_mem hC)
  constructor
  · intro hF
    have hne : F.1 ∈ Γ.cells := by
      refine FacePoset.ne_bot_iff.1 ?_
      rintro rfl
      have h1 : (⋃₀ Γ.cells).Nonempty := by
        rw [nonempty_iff_ne_empty]
        intro h
        simp [h] at hdim
      obtain ⟨x, C, hC, -⟩ := h1
      have h2 := hF.2 (mem_univ (FacePoset.ofCell ⟨C, hC⟩)) bot_le
      exact (Γ.nonempty hC).ne_empty (subset_empty_iff.1 h2)
    obtain ⟨C, hC, hFC, hdC⟩ := exists_superset_affineDim_eq hfin hconv hdim hne
    have h2 : F.1 = C := hFC.antisymm (hF.2 (mem_univ (FacePoset.ofCell ⟨C, hC⟩)) hFC)
    exact ⟨hne, h2 ▸ hdC⟩
  · rintro ⟨hF, hdF⟩
    refine ⟨mem_univ _, fun G _ hFG => ?_⟩
    have hG : G.1 ∈ Γ.cells := FacePoset.nonempty_iff.1 ((Γ.nonempty hF).mono hFG)
    by_contra h
    have h1 := affineDim_lt_of_isFace_ne (convex_of_mem hG) (isFace_of_subset hF hG hFG)
      (Γ.nonempty hF) fun h' => h h'.ge
    have h2 := hle hG
    omega

/-- **The polygons of a subdivided polygon are linked by common edges.** -/
theorem isLinked_polygons (hfin : Γ.cells.Finite) (hconv : Convex ℝ (⋃₀ Γ.cells))
    (hdim : affineDim (⋃₀ Γ.cells) = 2) (hE : Module.finrank ℝ E = 2) :
    IsLinked ShareEdge {F : Γ.FacePoset | Maximal (· ∈ univ) F} := by
  have hmax := maximal_facePoset_iff hfin hconv hdim
  have hrank : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank, hE]
    norm_num
  have hint {C : Set E} (hC : C ∈ Γ.cells) (hd : affineDim C = 2) :
      intrinsicInterior ℝ C = interior C :=
    intrinsicInterior_eq_interior ((affineSpan_eq_top_iff (Γ.nonempty hC)).2 (hd.trans hE.symm))
  rintro S hS ⟨F, hF⟩ ⟨G, hG, hGS⟩
  by_contra! hcon
  obtain ⟨hFc, hdF⟩ := (hmax F).1 (hS hF)
  obtain ⟨hGc, hdG⟩ := (hmax G).1 hG
  obtain ⟨y, hy⟩ := (Γ.nonempty hGc).intrinsicInterior (convex_of_mem hGc)
  have hyv : y ∉ Γ.vertices := fun h => by
    have h1 := affineDim_mono (subset_of_mem_intrinsicInterior hGc (mem_vertices_iff.1 h) hy rfl)
    rw [affineDim_singleton] at h1
    omega
  obtain ⟨x, hx, hxy⟩ := exists_disjoint_segment hrank isOpen_interior
    (hint hFc hdF ▸ (Γ.nonempty hFc).intrinsicInterior (convex_of_mem hFc))
    (finite_vertices hfin) hyv
  have hxF := interior_subset hx
  have hyG := intrinsicInterior_subset hy
  have h := iff_of_isPreconnected hfin (convex_segment x y).isPreconnected
    (hconv.segment_subset ⟨F, hFc, hxF⟩ ⟨G, hGc, hyG⟩) (p := fun C => ∃ A ∈ S, C ⊆ A.1)
    (fun C hC D hD z hz hzC hzD => by
      rintro ⟨A, hA, hCA⟩
      obtain ⟨R, hR, hzR⟩ := exists_mem_intrinsicInterior (Γ := Γ) ⟨C, hC, hzC⟩
      obtain ⟨hAc, hdA⟩ := (hmax A).1 (hS hA)
      have hRA := subset_of_mem_intrinsicInterior hR hAc hzR (hCA hzC)
      obtain ⟨B, hB, hDB, hdB⟩ := exists_superset_affineDim_eq hfin hconv hdim hD
      have hRB := (subset_of_mem_intrinsicInterior hR hD hzR hzD).trans hDB
      have hBmax := (hmax (FacePoset.ofCell ⟨B, hB⟩)).2 ⟨hB, hdB⟩
      by_cases hBS : FacePoset.ofCell ⟨B, hB⟩ ∈ S
      · exact ⟨_, hBS, hDB⟩
      -- the cell `R` is an edge or a polygon
      have h1 := affineDim_mono hRA
      have h2 : affineDim R ≠ 0 := by
        intro h2
        obtain ⟨w, rfl⟩ := exists_eq_singleton_of_affineDim_eq_zero (Γ.nonempty hR) h2
        obtain rfl := mem_singleton_iff.1 (intrinsicInterior_subset hzR)
        exact disjoint_left.1 hxy hz (mem_vertices_iff.2 hR)
      rcases (show affineDim R = 1 ∨ affineDim R = 2 by omega) with h3 | h3
      · refine (hcon A hA (FacePoset.ofCell ⟨B, hB⟩) ⟨hBmax, hBS⟩
          ⟨FacePoset.ofCell ⟨R, hR⟩, ?_, hRA, hRB⟩).elim
        change faceRank R = 2
        rw [faceRank_of_nonempty (Γ.nonempty hR), h3]
      · have hRmax := (hmax (FacePoset.ofCell ⟨R, hR⟩)).2 ⟨hR, h3⟩
        have h4 : FacePoset.ofCell ⟨R, hR⟩ = A := le_antisymm hRA (hRmax.2 (mem_univ _) hRA)
        have h5 : FacePoset.ofCell ⟨R, hR⟩ = FacePoset.ofCell ⟨B, hB⟩ :=
          le_antisymm hRB (hRmax.2 (mem_univ _) hRB)
        exact (hBS (h5 ▸ h4 ▸ hA)).elim)
    hFc ⟨x, left_mem_segment ℝ _ _, hxF⟩ hGc ⟨y, right_mem_segment ℝ _ _, hyG⟩
  obtain ⟨A, hA, hGA⟩ := h.1 ⟨F, hF, subset_rfl⟩
  have h1 : G = A := le_antisymm hGA (hG.2 (mem_univ A) hGA)
  exact hGS (h1 ▸ hA)

/-- **The subdivisions of a polygon in the plane are polygonal disks.** -/
theorem isPolygonalDisk_facePoset
    {Γ : GeometricPolyhedralComplex (EuclideanSpace ℝ (Fin 2))} (hfin : Γ.cells.Finite)
    (hconv : Convex ℝ (⋃₀ Γ.cells)) (hdim : affineDim (⋃₀ Γ.cells) = 2) :
    IsPolygonalDisk (univ : Set Γ.FacePoset) := by
  have := FacePoset.finite hfin
  have hmax := maximal_facePoset_iff hfin hconv hdim
  have hcell {F : Γ.FacePoset} {n : ℕ} (hF : faceRank F.1 = n + 1) :
      F.1 ∈ Γ.cells ∧ affineDim F.1 = n := by
    have h1 : F.1 ∈ Γ.cells := FacePoset.ne_bot_iff.1 (by
      rintro rfl
      rw [FacePoset.coe_bot, faceRank_empty] at hF
      omega)
    rw [faceRank_of_nonempty (Γ.nonempty h1)] at hF
    exact ⟨h1, by omega⟩
  refine ⟨fun _ _ _ _ => mem_univ _, fun F hF => ?_, fun e F G H he hF hG hH hFG h1 h2 h3 => ?_,
    isLinked_polygons hfin hconv hdim finrank_euclideanSpace_fin, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := (hmax F).1 hF
    exact isPolygon_of_affineDim_eq_two (by rw [faceRank_of_nonempty (Γ.nonempty h1), h2])
  · obtain ⟨he1, he2⟩ := hcell (n := 1) he
    obtain ⟨hF1, hF2⟩ := (hmax F).1 hF
    obtain ⟨hG1, hG2⟩ := (hmax G).1 hG
    obtain ⟨hH1, hH2⟩ := (hmax H).1 hH
    exact (eq_or_eq_of_ridge hdim he1 (by omega) hF1 h1 hF2 hG1 h2 hG2
      (fun h => hFG (Subtype.ext h)) hH1 h3 hH2).imp Subtype.ext Subtype.ext
  · obtain ⟨R, hR, hdR, C, hC, hRC, hdC, huniq⟩ := exists_edge_on_rim hfin hconv hdim
    refine ⟨FacePoset.ofCell ⟨R, hR⟩, FacePoset.ofCell ⟨C, hC⟩, ?_, (hmax _).2 ⟨hC, hdC⟩, hRC,
      fun G hG hRG => ?_⟩
    · change faceRank R = 2
      rw [faceRank_of_nonempty (Γ.nonempty hR), hdR]
    · obtain ⟨h1, h2⟩ := (hmax G).1 hG
      exact Subtype.ext (huniq G.1 h1 hRG h2)
  · have h := ncard_vertices_add_ncard_polygons hfin hconv hdim
    have hcount (n : ℕ) : (rankPart (univ : Set Γ.FacePoset) (n + 1)).ncard =
        {C | C ∈ Γ.cells ∧ affineDim C = n}.ncard := by
      rw [← ncard_image_of_injective _ Subtype.val_injective]
      congr 1
      ext C
      constructor
      · rintro ⟨F, hF, rfl⟩
        exact hcell hF.2
      · rintro ⟨h1, h2⟩
        refine ⟨FacePoset.ofCell ⟨C, h1⟩, ⟨mem_univ _, ?_⟩, rfl⟩
        change faceRank C = n + 1
        rw [faceRank_of_nonempty (Γ.nonempty h1), h2]
    have h1 : Γ.vertices.ncard = {C | C ∈ Γ.cells ∧ affineDim C = 0}.ncard := by
      rw [← ncard_image_of_injective _ (singleton_injective (α := EuclideanSpace ℝ (Fin 2)))]
      congr 1
      ext C
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨mem_vertices_iff.1 hv, affineDim_singleton v⟩
      · rintro ⟨h1, h2⟩
        obtain ⟨v, rfl⟩ := exists_eq_singleton_of_affineDim_eq_zero (Γ.nonempty h1) h2
        exact ⟨v, mem_vertices_iff.2 h1, rfl⟩
    have h2 : {F : Γ.FacePoset | Maximal (· ∈ univ) F}.ncard =
        {C | C ∈ Γ.cells ∧ affineDim C = 2}.ncard := by
      rw [← ncard_image_of_injective _ Subtype.val_injective]
      congr 1
      ext C
      constructor
      · rintro ⟨F, hF, rfl⟩
        exact (hmax F).1 hF
      · exact fun h => ⟨FacePoset.ofCell ⟨C, h.1⟩, (hmax _).2 h, rfl⟩
    rw [hcount 0, hcount 1, h2, ← h1]
    exact h

/-- **Every polytopal subdivision of a polytope of dimension two is extendably shellable**
(G. M. Ziegler, *Lectures on Polytopes*, Example 8.4(1)). The subdivision is a finite polyhedral
complex `Γ` with the polytope `⋃₀ Γ.cells` as its underlying set. The edges of the polytope can be
subdivided. -/
theorem isExtendablyShellable_of_affineDim_eq_two {Γ : GeometricPolyhedralComplex V}
    (hfin : Γ.cells.Finite) (hconv : Convex ℝ (⋃₀ Γ.cells))
    (hdim : affineDim (⋃₀ Γ.cells) = 2) :
    IsExtendablyShellable (univ : Set Γ.FacePoset) := by
  obtain ⟨A, hA⟩ := exists_affineMap_injOn (E := EuclideanSpace ℝ (Fin 2)) (S := ⋃₀ Γ.cells)
    (by rw [hdim, finrank_euclideanSpace_fin])
  have hpres := Γ.preservesFaces_affineMap hA
  have hQ : ⋃₀ (Γ.map A hpres).cells = A '' ⋃₀ Γ.cells := sUnion_cells_map hpres
  have := FacePoset.finite (finite_cells_map hpres hfin)
  have h := (isPolygonalDisk_facePoset (finite_cells_map hpres hfin)
    (hQ ▸ hconv.affine_image A) (by
      rw [hQ, affineDim_image_of_injOn (injOn_affineSpan_of_convex hconv hA), hdim])
      ).isExtendablyShellable
  let e : Γ.FacePoset ≃o (Γ.map A hpres).FacePoset := FacePoset.congr (mapOrderIso hpres)
  exact (isExtendablyShellable_congr_of_image e.toOrderEmbedding (fun _ _ _ _ => mem_univ _)
    (by rw [image_univ]; exact e.surjective.range_eq) fun _ _ _ _ => mem_univ _).1 h

end TopComb.GeometricPolyhedralComplex
