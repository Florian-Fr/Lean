module

public import TopComb.Polytopes.DiagramRealizations
public import TopComb.Polytopes.FacetCycles
public import TopComb.Polytopes.PlanarGraphs
public import TopComb.Planar.StraightLineDrawings

/-!
# The graph of a polyhedral complex

* `TopComb.GeometricPolyhedralComplex.graph Γ`: the vertices of `Γ`, with the cells of dimension one
  as edges.
* `TopComb.GeometricPolyhedralComplex.cellGraphIso`: the graph of a cell is an induced subgraph;
  `TopComb.GeometricPolyhedralComplex.IsDiagram.baseGraphIso`: the same for the underlying polytope
  of a diagram of dimension at least two.
* `TopComb.GeometricPolyhedralComplex.iff_of_isPreconnected`: a property of the cells that agrees
  for any two cells with a common point in a connected set agrees for all cells that meet the set.
  Hence the parts of the graph in these cells are joined by paths
  (`TopComb.GeometricPolyhedralComplex.reachable_of_isPreconnected`).
* `TopComb.GeometricPolyhedralComplex.IsDiagram.preconnected_induce_compl_cell`,
  `TopComb.GeometricPolyhedralComplex.IsDiagram.preconnected_induce_interior`: **neither the
  vertices of a cell nor the vertices in the boundary separate the graph of a diagram**.
* `TopComb.GeometricPolyhedralComplex.isStraightDrawing_graph`,
  `TopComb.GeometricPolyhedralComplex.isPlanarGraph_graph`: the vertices and edges of a complex are
  a drawing with straight edges; hence the graph is planar if the underlying set is a convex set of
  dimension at most two.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Section 5.3.
-/

@[expose] public section

open Set Convex TopComb.Polytopes

namespace TopComb.GeometricPolyhedralComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Γ : GeometricPolyhedralComplex E}
  {C D F X : Set E} {d : ℕ}

/-- **The graph of a polyhedral complex**: two vertices are adjacent if the segment between them is
a cell. -/
def graph (Γ : GeometricPolyhedralComplex E) : SimpleGraph Γ.vertices where
  Adj u v := u ≠ v ∧ segment ℝ (u : E) v ∈ Γ.cells
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [segment_symm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem graph_adj {u v : Γ.vertices} :
    Γ.graph.Adj u v ↔ u ≠ v ∧ segment ℝ (u : E) v ∈ Γ.cells := Iff.rfl

/-- Two vertices of a cell `C` are adjacent if and only if the segment between them is an edge
of `C`. -/
theorem graph_adj_iff_of_mem (hC : C ∈ Γ.cells) {u v : Γ.vertices} (hu : (u : E) ∈ C)
    (hv : (v : E) ∈ C) : Γ.graph.Adj u v ↔ u ≠ v ∧ IsFace C (segment ℝ (u : E) v) := by
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h =>
    Γ.mem_of_isFace hC h ⟨_, left_mem_segment ℝ _ _⟩⟩
  exact isFace_of_subset h hC ((convex_of_mem hC).segment_subset hu hv)

variable [FiniteDimensional ℝ E]

theorem mem_vertices_of_mem_extremePoints (hC : C ∈ Γ.cells) {v : E} (hv : v ∈ C.extremePoints ℝ) :
    v ∈ Γ.vertices :=
  (vertices_inter hC ▸ hv : v ∈ Γ.vertices ∩ C).1

theorem mem_extremePoints_of_mem (hC : C ∈ Γ.cells) (v : Γ.vertices) (hv : (v : E) ∈ C) :
    (v : E) ∈ C.extremePoints ℝ :=
  vertices_inter hC ▸ ⟨v.2, hv⟩

/-- **The graph of a cell is an induced subgraph** of the graph of the complex. -/
def cellGraphIso (hC : C ∈ Γ.cells) :
    Polytopes.graph C ≃g Γ.graph.induce (Subtype.val ⁻¹' C) where
  toFun v := ⟨⟨v, mem_vertices_of_mem_extremePoints hC v.2⟩, v.2.1⟩
  invFun v := ⟨v.1, mem_extremePoints_of_mem hC v.1 v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {u v} := by
    refine (graph_adj_iff_of_mem hC u.2.1 v.2.1).trans (and_congr_left fun _ => not_congr ?_)
    rw [Subtype.ext_iff, Subtype.ext_iff]
    exact Iff.rfl

/-- Two vertices of a cell that lie outside of a face of the cell are joined by a path in the cell
outside of the face. -/
theorem reachable_of_mem_cell (hC : C ∈ Γ.cells) (hF : IsFace C F) {A : Set Γ.vertices}
    (hA : ∀ w : Γ.vertices, (w : E) ∈ C → (w : E) ∉ F → w ∈ A) {u v : Γ.vertices}
    (hu : (u : E) ∈ C) (huF : (u : E) ∉ F) (hv : (v : E) ∈ C) (hvF : (v : E) ∉ F) :
    (Γ.graph.induce A).Reachable ⟨u, hA u hu huF⟩ ⟨v, hA v hv hvF⟩ := by
  have h := preconnected_induce_compl_of_isFace (Γ.isPolytope hC) hF
    ⟨⟨u, mem_extremePoints_of_mem hC u hu⟩, huF⟩ ⟨⟨v, mem_extremePoints_of_mem hC v hv⟩, hvF⟩
  exact h.map (⟨fun w => ⟨(cellGraphIso hC w.1).1, hA _ w.1.2.1 w.2⟩,
    fun h => (cellGraphIso hC).map_adj_iff.2 h⟩ :
    (Polytopes.graph C).induce (Subtype.val ⁻¹' F)ᶜ →g Γ.graph.induce A)

/-! ### Cells that meet a connected set -/

omit [FiniteDimensional ℝ E] in
/-- **A property of the cells that is locally constant along a connected set** is constant: if the
property agrees for any two cells with a common point in the connected set `X`, then it agrees for
any two cells that meet `X`. -/
theorem iff_of_isPreconnected (hfin : Γ.cells.Finite) (hX : IsPreconnected X)
    (hXΓ : X ⊆ ⋃₀ Γ.cells) {p : Set E → Prop}
    (hp : ∀ C ∈ Γ.cells, ∀ D ∈ Γ.cells, ∀ x ∈ X, x ∈ C → x ∈ D → (p C → p D))
    (hC : C ∈ Γ.cells) (hCX : (X ∩ C).Nonempty) (hD : D ∈ Γ.cells) (hDX : (X ∩ D).Nonempty) :
    p C ↔ p D := by
  have hclosed (q : Set E → Prop) : IsClosed (⋃₀ {C | C ∈ Γ.cells ∧ q C}) :=
    (hfin.subset (sep_subset _ _)).isClosed_sUnion fun _ h =>
      (Γ.isPolytope h.1).isCompact.isClosed
  have key {C D : Set E} (hC : C ∈ Γ.cells) (hCX : (X ∩ C).Nonempty) (hD : D ∈ Γ.cells)
      (hDX : (X ∩ D).Nonempty) (hpC : p C) : p D := by
    by_contra hpD
    obtain ⟨x, hx, ⟨C', hC', hxC'⟩, ⟨D', hD', hxD'⟩⟩ := isPreconnected_closed_iff.1 hX _ _
      (hclosed p) (hclosed fun C => ¬ p C) (fun x hx => by
        obtain ⟨K, hK, hxK⟩ := hXΓ hx
        by_cases h : p K
        · exact Or.inl ⟨K, ⟨hK, h⟩, hxK⟩
        · exact Or.inr ⟨K, ⟨hK, h⟩, hxK⟩)
      (hCX.mono (inter_subset_inter_right _ (subset_sUnion_of_mem ⟨hC, hpC⟩)))
      (hDX.mono (inter_subset_inter_right _ (subset_sUnion_of_mem (t := D) ⟨hD, hpD⟩)))
    exact hD'.2 (hp C' hC'.1 D' hD'.1 x hx hxC' hxD' hC'.2)
  exact ⟨key hC hCX hD hDX, key hD hDX hC hCX⟩

/-- **Paths along a connected set.** Let `X` be a connected set and `A` a set of vertices such that
for every cell that meets `X` the vertices of the cell in `A` are joined by paths in `A`, and there
is at least one of them. Then all vertices of `A` in `X` are joined by paths in `A`. -/
theorem reachable_of_isPreconnected (hfin : Γ.cells.Finite) (hX : IsPreconnected X)
    (hXΓ : X ⊆ ⋃₀ Γ.cells) {A : Set Γ.vertices}
    (hne : ∀ C ∈ Γ.cells, (X ∩ C).Nonempty → ∃ w ∈ A, (w : E) ∈ C)
    (hA : ∀ C ∈ Γ.cells, (X ∩ C).Nonempty → ∀ u v : A, (u.1 : E) ∈ C → (v.1 : E) ∈ C →
      (Γ.graph.induce A).Reachable u v) {u v : A} (hu : (u.1 : E) ∈ X) (hv : (v.1 : E) ∈ X) :
    (Γ.graph.induce A).Reachable u v := by
  have h := iff_of_isPreconnected hfin hX hXΓ
    (p := fun C => ∀ w : A, (w.1 : E) ∈ C → (Γ.graph.induce A).Reachable u w)
    (fun C hC D hD x hx hxC hxD hpC w hw => by
      have h1 : C ∩ D ∈ Γ.cells := Γ.mem_of_isFace hC (Γ.isFace_inter hC hD) ⟨x, hxC, hxD⟩
      obtain ⟨z, hzA, hz⟩ := hne _ h1 ⟨x, hx, hxC, hxD⟩
      exact (hpC ⟨z, hzA⟩ hz.1).trans (hA D hD ⟨x, hx, hxD⟩ _ _ hz.2 hw))
    (mem_vertices_iff.1 u.1.2) ⟨_, hu, rfl⟩ (mem_vertices_iff.1 v.1.2) ⟨_, hv, rfl⟩
  refine h.1 (fun w hw => ?_) v rfl
  have : u = w := Subtype.ext (Subtype.ext (mem_singleton_iff.1 hw).symm)
  exact this ▸ .refl _

/-! ### Diagrams -/

namespace IsDiagram

/-- In a diagram of dimension at least two, two vertices of the underlying polytope are adjacent if
and only if the segment between them is an edge of the underlying polytope. -/
theorem graph_adj_iff (h : Γ.IsDiagram d) (hd : 2 ≤ d) {u v : Γ.vertices}
    (hu : (u : E) ∉ intrinsicInterior ℝ (⋃₀ Γ.cells))
    (hv : (v : E) ∉ intrinsicInterior ℝ (⋃₀ Γ.cells)) :
    Γ.graph.Adj u v ↔ u ≠ v ∧ IsFace (⋃₀ Γ.cells) (segment ℝ (u : E) v) := by
  refine and_congr_right fun huv => ⟨fun h1 => ?_, fun h1 => ?_⟩
  · have h2 := h.isFace_inter _ h1
    rwa [inter_eq_left.2] at h2
    exact ((h2.convex h.isPolytope.convex).segment_subset
      ⟨left_mem_segment ℝ _ _, vertices_subset_sUnion u.2, hu⟩
      ⟨right_mem_segment ℝ _ _, vertices_subset_sUnion v.2, hv⟩).trans inter_subset_right
  · refine (h.mem_cells_and_subset_iff.2 ⟨h1, ⟨_, left_mem_segment ℝ _ _⟩, fun h2 => ?_⟩).1
    have h3 := h.affineDim_eq
    rw [← h2, affineDim_segment fun h => huv (Subtype.ext h)] at h3
    omega

/-- **The graph of the underlying polytope is an induced subgraph** of the graph of a diagram of
dimension at least two. -/
def baseGraphIso (h : Γ.IsDiagram d) (hd : 2 ≤ d) : Polytopes.graph (⋃₀ Γ.cells) ≃g
    Γ.graph.induce (Subtype.val ⁻¹' (intrinsicInterior ℝ (⋃₀ Γ.cells))ᶜ) where
  toFun v := ⟨⟨v, ((h.mem_extremePoints_iff (by omega)).1 v.2).1⟩,
    ((h.mem_extremePoints_iff (by omega)).1 v.2).2⟩
  invFun v := ⟨v.1, (h.mem_extremePoints_iff (by omega)).2 ⟨v.1.2, v.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {u v} := by
    refine (h.graph_adj_iff hd ((h.mem_extremePoints_iff (by omega)).1 u.2).2
      ((h.mem_extremePoints_iff (by omega)).1 v.2).2).trans (and_congr_left fun _ => not_congr ?_)
    rw [Subtype.ext_iff, Subtype.ext_iff]
    exact Iff.rfl

omit [FiniteDimensional ℝ E] in
/-- The boundary part of a cell of a diagram is a face of the cell. -/
theorem isFace_cell_inter (h : Γ.IsDiagram d) (hC : C ∈ Γ.cells) :
    IsFace C (C ∩ (⋃₀ Γ.cells \ intrinsicInterior ℝ (⋃₀ Γ.cells))) := by
  have h1 := (h.isFace_inter C hC).inter_of_subset (subset_sUnion_of_mem hC)
  rwa [inter_eq_left.2 inter_subset_left] at h1

/-- **A cell does not separate the graph of a diagram**: the graph of a diagram of dimension at
least two without the vertices of a cell is connected, or empty. -/
theorem preconnected_induce_compl_cell (h : Γ.IsDiagram d) (hd : 2 ≤ d) (hC : C ∈ Γ.cells) :
    (Γ.graph.induce (Subtype.val ⁻¹' C : Set Γ.vertices)ᶜ).Preconnected := by
  -- a vertex outside of the cell is joined to a vertex of the underlying polytope
  have key (u : ((Subtype.val ⁻¹' C)ᶜ : Set Γ.vertices)) :
      ∃ q : ((Subtype.val ⁻¹' C)ᶜ : Set Γ.vertices),
        (q.1 : E) ∉ intrinsicInterior ℝ (⋃₀ Γ.cells) ∧ (Γ.graph.induce _).Reachable u q := by
    obtain ⟨l, s, hl, hlu⟩ := geometric_hahn_banach_closed_point (convex_of_mem hC)
      (Γ.isPolytope hC).isCompact.isClosed u.2
    obtain ⟨q, hq, hqmax⟩ := exists_vertex_max h.isPolytope (sUnion_cells_nonempty h.nonempty) l
    have hq' := (h.mem_extremePoints_iff (by omega)).1 hq
    have hqC : q ∉ C := fun h' =>
      (hl q h').not_gt (hlu.trans_le (hqmax _ (vertices_subset_sUnion u.1.2)))
    refine ⟨⟨⟨q, hq'.1⟩, hqC⟩, hq'.2, ?_⟩
    refine reachable_of_isPreconnected h.finite (X := {x ∈ ⋃₀ Γ.cells | s < l x})
      (h.isPolytope.convex.inter (convex_halfSpace_gt l.isLinear s)).isPreconnected
      (fun _ hx => hx.1) (fun D hD ⟨x, hx, hxD⟩ => ?_) (fun D hD _ v w hv hw => ?_)
      ⟨vertices_subset_sUnion u.1.2, hlu⟩
      ⟨hq.1, hlu.trans_le (hqmax _ (vertices_subset_sUnion u.1.2))⟩
    · obtain ⟨w, hw, hwmax⟩ := exists_vertex_max (Γ.isPolytope hD) (Γ.nonempty hD) l
      exact ⟨⟨w, mem_vertices_of_mem_extremePoints hD hw⟩,
        fun h' => (hl w h').not_gt (hx.2.trans_le (hwmax x hxD)), hw.1⟩
    · exact reachable_of_mem_cell hD (Γ.isFace_inter hD hC) (fun z _ hz hzC => hz ⟨‹_›, hzC⟩) hv
        (fun h' => v.2 h'.2) hw (fun h' => w.2 h'.2)
  intro u v
  obtain ⟨p, hp, hup⟩ := key u
  obtain ⟨q, hq, hvq⟩ := key v
  refine (hup.trans ?_).trans hvq.symm
  have h1 := preconnected_induce_compl_of_isFace h.isPolytope (h.isFace_inter C hC)
    ⟨⟨p.1, (h.mem_extremePoints_iff (by omega)).2 ⟨p.1.2, hp⟩⟩, fun h' => p.2 h'.1⟩
    ⟨⟨q.1, (h.mem_extremePoints_iff (by omega)).2 ⟨q.1.2, hq⟩⟩, fun h' => q.2 h'.1⟩
  exact h1.map (⟨fun w => ⟨(h.baseGraphIso hd w.1).1, fun hw => w.2 ⟨hw, w.1.2.1,
      ((h.mem_extremePoints_iff (by omega)).1 w.1.2).2⟩⟩,
    fun h' => (h.baseGraphIso hd).map_adj_iff.2 h'⟩ :
    (Polytopes.graph (⋃₀ Γ.cells)).induce
      (Subtype.val ⁻¹' (C ∩ (⋃₀ Γ.cells \ intrinsicInterior ℝ (⋃₀ Γ.cells))))ᶜ →g
      Γ.graph.induce (Subtype.val ⁻¹' C : Set Γ.vertices)ᶜ)

/-- **The boundary does not separate the graph of a diagram**: the vertices in the relative interior
of the underlying polytope span a connected graph, or there is none. -/
theorem preconnected_induce_interior (h : Γ.IsDiagram d) :
    (Γ.graph.induce
      (Subtype.val ⁻¹' (intrinsicInterior ℝ (⋃₀ Γ.cells)) : Set Γ.vertices)).Preconnected := by
  intro u v
  have hconv : Convex ℝ (intrinsicInterior ℝ (⋃₀ Γ.cells)) :=
    convex_iff_openSegment_subset.2 fun x hx y hy =>
      h.isPolytope.convex.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hx
        (subset_intrinsicClosure (intrinsicInterior_subset hy))
  refine reachable_of_isPreconnected h.finite hconv.isPreconnected intrinsicInterior_subset
    (fun D hD ⟨x, hx, hxD⟩ => ?_) (fun D hD _ v w hv hw => ?_) u.2 v.2
  · by_contra! hcon
    have h1 := h.isFace_cell_inter hD
    have h2 : D ⊆ D ∩ (⋃₀ Γ.cells \ intrinsicInterior ℝ (⋃₀ Γ.cells)) := by
      conv_lhs => rw [(Γ.isPolytope hD).convexHull_extremePoints]
      refine convexHull_min (fun w hw => ⟨hw.1, ⟨D, hD, hw.1⟩, fun hw' => ?_⟩)
        (h1.convex (convex_of_mem hD))
      exact hcon ⟨w, mem_vertices_of_mem_extremePoints hD hw⟩ hw' hw.1
    exact (h2 hxD).2.2 hx
  · exact reachable_of_mem_cell hD (h.isFace_cell_inter hD)
      (fun z hz hz' => by_contra fun h' => hz' ⟨hz, ⟨D, hD, hz⟩, h'⟩) hv
      (fun h' => h'.2.2 v.2) hw (fun h' => h'.2.2 w.2)

end IsDiagram

/-! ### Planarity -/

/-- **The vertices and edges of a complex are a straight drawing** of its graph. -/
theorem isStraightDrawing_graph :
    IsStraightDrawing Γ.graph (Subtype.val : Γ.vertices → E) := by
  refine .of_openSegment Subtype.val_injective (fun a b v hab hv => ?_)
    fun a b c d hab hcd hne => ?_
  · have h1 := mem_extremePoints_of_mem hab.2 v (openSegment_subset_segment ℝ _ _ hv)
    have h2 := h1.2 (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _) hv
    have h3 := h1.2 (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
      (by rw [openSegment_symm]; exact hv)
    exact hab.1 (Subtype.ext (h2.trans h3.symm))
  · refine disjoint_left.2 fun x hx hy => ?_
    have h2 := eq_of_mem_intrinsicInterior hab.2 hcd.2 (mem_intrinsicInterior_segment hx)
      (mem_intrinsicInterior_segment hy)
    have h3 : ({(a : E), (b : E)} : Set E) = {(c : E), (d : E)} := by
      rw [← extremePoints_segment_eq, h2, extremePoints_segment_eq]
    refine hne (Sym2.ext fun z => ?_)
    simpa only [Sym2.mem_iff, mem_insert_iff, mem_singleton_iff, Subtype.ext_iff] using
      Set.ext_iff.1 h3 z

/-- **The graph of a complex whose underlying set is convex of dimension at most two is planar.** -/
theorem isPlanarGraph_graph (hconv : Convex ℝ (⋃₀ Γ.cells)) (h : affineDim (⋃₀ Γ.cells) ≤ 2) :
    IsPlanarGraph Γ.graph := by
  obtain ⟨A, hA⟩ := exists_affineMap_injOn (E := EuclideanSpace ℝ (Fin 2)) (S := ⋃₀ Γ.cells)
    (by rwa [finrank_euclideanSpace_fin])
  exact (isStraightDrawing_graph.map A hconv (fun v => vertices_subset_sUnion v.2)
    hA).isPlanarGraph finrank_euclideanSpace_fin

end TopComb.GeometricPolyhedralComplex
