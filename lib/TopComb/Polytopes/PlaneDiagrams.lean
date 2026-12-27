module

public import TopComb.Polytopes.ComplexGraphs
public import TopComb.Polytopes.GraphsDetermineTypes

/-!
# Diagrams of dimension two

A 2-diagram is a subdivision `Γ` of a convex polygon by convex polygons that meet the boundary of
the polygon in faces.

* `TopComb.GeometricPolyhedralComplex.regionVertexSets Γ`: the vertex sets of the cells of dimension
  two and the set of the vertices in the boundary.
* `TopComb.GeometricPolyhedralComplex.IsDiagram.isNonseparatingInducedCycle`: these sets are
  chordless cycles that do not separate the graph.
* `TopComb.GeometricPolyhedralComplex.IsDiagram.isVertexConnected_graph`: **the graph of a
  2-diagram is 3-connected**.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Section 5.3.
-/

@[expose] public section

open Set Convex TopComb.Polytopes

namespace TopComb.GeometricPolyhedralComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Γ : GeometricPolyhedralComplex E}
  {C D R : Set E} {S T : Set Γ.vertices}

/-- **The vertex sets of the regions** of a complex of dimension two: the vertex sets of the
two-dimensional cells, and the set of the vertices in the relative boundary of the underlying
set. -/
def regionVertexSets (Γ : GeometricPolyhedralComplex E) : Set (Set Γ.vertices) :=
  {S | (∃ C ∈ Γ.cells, affineDim C = 2 ∧ S = Subtype.val ⁻¹' C) ∨
    S = Subtype.val ⁻¹' (intrinsicInterior ℝ (⋃₀ Γ.cells))ᶜ}

variable [FiniteDimensional ℝ E]

/-- Two different vertices of a cell of dimension at most one are adjacent, and they are the only
vertices of the cell. -/
theorem adj_of_affineDim_le_one (hR : R ∈ Γ.cells) (hd : affineDim R ≤ 1) {a b : Γ.vertices}
    (ha : (a : E) ∈ R) (hb : (b : E) ∈ R) (hab : a ≠ b) :
    Γ.graph.Adj a b ∧ ∀ x : Γ.vertices, (x : E) ∈ R → x = a ∨ x = b := by
  have hab' : (a : E) ≠ b := fun h => hab (Subtype.ext h)
  have h1 : 1 ≤ affineDim R := by
    rw [← affineDim_segment hab']
    exact affineDim_mono ((convex_of_mem hR).segment_subset ha hb)
  obtain ⟨x, y, hxy, rfl⟩ := exists_eq_segment_of_affineDim_eq_one (Γ.isPolytope hR) (by omega)
  have hmem {v : Γ.vertices} (hv : (v : E) ∈ segment ℝ x y) : (v : E) = x ∨ (v : E) = y := by
    have := mem_extremePoints_of_mem hR v hv
    rwa [extremePoints_segment_eq] at this
  have hseg : segment ℝ (a : E) b = segment ℝ x y := by
    rcases hmem ha with h1 | h1 <;> rcases hmem hb with h2 | h2
    · exact (hab' (h1.trans h2.symm)).elim
    · rw [h1, h2]
    · rw [h1, h2, segment_symm]
    · exact (hab' (h1.trans h2.symm)).elim
  refine ⟨⟨hab, hseg ▸ hR⟩, fun v hv => ?_⟩
  rw [← hseg] at hR hv
  have h3 := mem_extremePoints_of_mem hR v hv
  rw [extremePoints_segment_eq] at h3
  exact h3.imp (fun h => Subtype.ext h) fun h => Subtype.ext h

namespace IsDiagram

variable (h : Γ.IsDiagram 2)
include h

omit [FiniteDimensional ℝ E] in
theorem finite_vertices : Finite Γ.vertices :=
  (GeometricPolyhedralComplex.finite_vertices h.finite).to_subtype

/-- **The regions of a 2-diagram are chordless cycles that do not separate the graph.** -/
theorem isNonseparatingInducedCycle (hS : S ∈ Γ.regionVertexSets) :
    IsNonseparatingInducedCycle Γ.graph S := by
  rcases hS with ⟨C, hC, hdC, rfl⟩ | rfl
  · obtain ⟨h1, ⟨e⟩⟩ := nonempty_graph_iso_cycleGraph (Γ.isPolytope hC) hdC
    exact ⟨⟨_, h1, ⟨e.trans (cellGraphIso hC)⟩⟩, h.preconnected_induce_compl_cell le_rfl hC⟩
  · obtain ⟨h1, ⟨e⟩⟩ := nonempty_graph_iso_cycleGraph h.isPolytope h.affineDim_eq
    refine ⟨⟨_, h1, ⟨e.trans (h.baseGraphIso le_rfl)⟩⟩, ?_⟩
    rw [preimage_compl, compl_compl]
    exact h.preconnected_induce_interior

/-- The vertices in the boundary are not all vertices of one cell. -/
theorem not_boundary_subset (hC : C ∈ Γ.cells) :
    ¬ (Subtype.val ⁻¹' (intrinsicInterior ℝ (⋃₀ Γ.cells))ᶜ : Set Γ.vertices) ⊆
      Subtype.val ⁻¹' C := by
  intro h1
  have h2 : ⋃₀ Γ.cells ⊆ C := by
    conv_lhs => rw [h.isPolytope.convexHull_extremePoints]
    refine convexHull_min (fun v hv => ?_) (convex_of_mem hC)
    have hv' := (h.mem_extremePoints_iff (by omega)).1 hv
    exact h1 (show (⟨v, hv'.1⟩ : Γ.vertices) ∈ _ from hv'.2)
  exact h.sUnion_notMem (by omega) ((h2.antisymm (subset_sUnion_of_mem hC)).symm ▸ hC)

omit h in
/-- Two cells of the same dimension meet in a cell of smaller dimension. -/
theorem affineDim_inter_lt (hC : C ∈ Γ.cells) (hD : D ∈ Γ.cells) (hd : affineDim C = affineDim D)
    (hne : C ≠ D) (hCD : (C ∩ D).Nonempty) : affineDim (C ∩ D) < affineDim C := by
  refine affineDim_lt_of_isFace_ne (convex_of_mem hC) (Γ.isFace_inter hC hD) hCD fun h1 => ?_
  have h2 : C ⊆ D := inter_eq_left.1 h1
  exact (affineDim_lt_of_isFace_ne (convex_of_mem hD) (isFace_of_subset hC hD h2) (Γ.nonempty hC)
    hne).ne hd

/-- **Two regions of a 2-diagram have at most two common vertices**, and two common vertices are
adjacent. -/
theorem adj_of_mem_inter (hS : S ∈ Γ.regionVertexSets) (hT : T ∈ Γ.regionVertexSets) (hST : S ≠ T)
    {a b : Γ.vertices} (ha : a ∈ S ∩ T) (hb : b ∈ S ∩ T) (hab : a ≠ b) :
    Γ.graph.Adj a b ∧ ∀ x ∈ S ∩ T, x = a ∨ x = b := by
  have key {C : Set E} (hC : C ∈ Γ.cells) {a b : Γ.vertices} (ha : (a : E) ∈ C)
      (ha' : (a : E) ∉ intrinsicInterior ℝ (⋃₀ Γ.cells)) (hb : (b : E) ∈ C)
      (hb' : (b : E) ∉ intrinsicInterior ℝ (⋃₀ Γ.cells)) (hab : a ≠ b) :
      Γ.graph.Adj a b ∧ ∀ x : Γ.vertices, (x : E) ∈ C →
        (x : E) ∉ intrinsicInterior ℝ (⋃₀ Γ.cells) → x = a ∨ x = b := by
    have h1 : (C ∩ (⋃₀ Γ.cells \ intrinsicInterior ℝ (⋃₀ Γ.cells))).Nonempty :=
      ⟨a, ha, ⟨C, hC, ha⟩, ha'⟩
    have h2 := affineDim_lt_of_isFace_ne h.isPolytope.convex (h.isFace_inter C hC) h1
      (ne_of_subset_diff_intrinsicInterior h.isPolytope.convex (sUnion_cells_nonempty h.nonempty)
        inter_subset_right)
    rw [h.affineDim_eq] at h2
    obtain ⟨h3, h4⟩ := adj_of_affineDim_le_one (Γ.mem_of_isFace hC (h.isFace_cell_inter hC) h1)
      (by omega) (a := a) (b := b) ⟨ha, ⟨C, hC, ha⟩, ha'⟩ ⟨hb, ⟨C, hC, hb⟩, hb'⟩ hab
    exact ⟨h3, fun x hx hx' => h4 x ⟨hx, ⟨C, hC, hx⟩, hx'⟩⟩
  rcases hS with ⟨C, hC, hdC, rfl⟩ | rfl <;> rcases hT with ⟨D, hD, hdD, rfl⟩ | rfl
  · have h1 := affineDim_inter_lt hC hD (hdC.trans hdD.symm) (fun h' => hST (h' ▸ rfl)) ⟨a, ha⟩
    obtain ⟨h3, h4⟩ := adj_of_affineDim_le_one
      (Γ.mem_of_isFace hC (Γ.isFace_inter hC hD) ⟨a, ha⟩) (by omega) ha hb hab
    exact ⟨h3, h4⟩
  · obtain ⟨h3, h4⟩ := key hC ha.1 ha.2 hb.1 hb.2 hab
    exact ⟨h3, fun x hx => h4 x hx.1 hx.2⟩
  · obtain ⟨h3, h4⟩ := key hD ha.2 ha.1 hb.2 hb.1 hab
    exact ⟨h3, fun x hx => h4 x hx.2 hx.1⟩
  · exact (hST rfl).elim

/-- **Every edge of a 2-diagram lies in two regions.** -/
theorem exists_two_regions {a b : Γ.vertices} (hab : Γ.graph.Adj a b) :
    ∃ S ∈ Γ.regionVertexSets, ∃ T ∈ Γ.regionVertexSets,
      S ≠ T ∧ a ∈ S ∧ b ∈ S ∧ a ∈ T ∧ b ∈ T := by
  have hdR : affineDim (segment ℝ (a : E) b) + 1 = 2 := by
    rw [affineDim_segment fun h => hab.1 (Subtype.ext h)]
  by_cases hint : segment ℝ (a : E) b ⊆ ⋃₀ Γ.cells \ intrinsicInterior ℝ (⋃₀ Γ.cells)
  · obtain ⟨C, hC, hRC, hdC⟩ :=
      exists_superset_affineDim_eq h.finite h.isPolytope.convex h.affineDim_eq hab.2
    refine ⟨_, Or.inl ⟨C, hC, hdC, rfl⟩, _, Or.inr rfl,
      fun h1 => h.not_boundary_subset hC h1.symm.subset, hRC (left_mem_segment ℝ _ _),
      hRC (right_mem_segment ℝ _ _), (hint (left_mem_segment ℝ _ _)).2,
      (hint (right_mem_segment ℝ _ _)).2⟩
  · obtain ⟨C, hC, D, hD, hne, hRC, hRD, hdC, hdD⟩ :=
      exists_ne_of_ridge h.finite h.isPolytope h.affineDim_eq hab.2 hdR hint
    refine ⟨_, Or.inl ⟨C, hC, hdC, rfl⟩, _, Or.inl ⟨D, hD, hdD, rfl⟩, fun h1 => hne ?_,
      hRC (left_mem_segment ℝ _ _), hRC (right_mem_segment ℝ _ _),
      hRD (left_mem_segment ℝ _ _), hRD (right_mem_segment ℝ _ _)⟩
    rw [← convexHull_vertices_inter hC, ← convexHull_vertices_inter hD]
    congr 1
    ext v
    exact and_congr_right fun hv => Set.ext_iff.1 h1 ⟨v, hv⟩

/-- **The graph of a 2-diagram is 3-connected** (G. M. Ziegler, *Lectures on Polytopes*, proof of
Theorem 5.8). -/
theorem isVertexConnected_graph : Γ.graph.IsVertexConnected 3 := by
  have := h.finite_vertices
  have hbase : (Subtype.val ⁻¹' (intrinsicInterior ℝ (⋃₀ Γ.cells))ᶜ : Set Γ.vertices) ∈
    Γ.regionVertexSets := Or.inr rfl
  have h1 := fun S hS => h.isNonseparatingInducedCycle (S := S) hS
  have h2 := fun S hS T hT hST a ha b hb hab =>
    (h.adj_of_mem_inter (S := S) (T := T) hS hT hST (a := a) (b := b) ha hb hab).2
  have h3 := fun a b hab => h.exists_two_regions (a := a) (b := b) hab
  refine isVertexConnected_of_forall ?_ fun S X Y hS hX hY hXY hXS hYS hc hadj => ?_
  · -- a region has at least three vertices, and there is a vertex outside of it
    obtain ⟨⟨n, hn, ⟨e⟩⟩, -⟩ := h1 _ hbase
    obtain ⟨w, hw, -⟩ := exists_adj_notMem_of_cycles h1 h2 h3 hbase (e ⟨0, by omega⟩).2
    have h4 := ncard_insert_of_notMem hw
    have h5 := ncard_le_ncard (subset_univ
      (insert w (Subtype.val ⁻¹' (intrinsicInterior ℝ (⋃₀ Γ.cells))ᶜ : Set Γ.vertices)))
    rw [ncard_univ, h4, ← Nat.card_coe_set_eq, ← Nat.card_congr e.toEquiv, Nat.card_fin] at h5
    rw [ENat.card_eq_coe_natCard]
    exact_mod_cast (show 3 + 1 ≤ Nat.card Γ.vertices by omega)
  have hS2 : S.encard ≤ 2 := by
    rw [← (toFinite S).cast_ncard_eq] at hS ⊢
    exact_mod_cast Nat.le_of_lt_succ (by exact_mod_cast hS)
  -- no region meets both sides; one side lies in the interior of the underlying polytope
  have hK := fun K hK => forall_disjoint_or_disjoint_of_cycles h1 h2 h3 hS2 hXY hXS hYS hc hadj
    (K := K) hK
  have key (X Y : Set Γ.vertices) (hY : Y.Nonempty) (hYS : Disjoint Y S)
      (hc : ∀ v, v ∈ X ∨ v ∈ Y ∨ v ∈ S) (hK : ∀ K ∈ Γ.regionVertexSets, Disjoint K X ∨ Disjoint K Y)
      (hXY : Disjoint X Y) (hB : Disjoint (Subtype.val ⁻¹' (intrinsicInterior ℝ (⋃₀ Γ.cells))ᶜ) Y) :
      False := by
    obtain ⟨y, hy⟩ := hY
    have hyQ := vertices_subset_sUnion y.2
    have hyS : y ∉ S := disjoint_left.1 hYS hy
    -- a functional that is constant on `S` and not smaller at `y`
    obtain ⟨g, c, hgS, hgy, x₀, hx₀, hgx₀⟩ : ∃ (g : E →ₗ[ℝ] ℝ) (c : ℝ), (∀ s ∈ S, g s = c) ∧
        c ≤ g y ∧ ∃ x ∈ ⋃₀ Γ.cells, c < g x := by
      obtain ⟨T, hTne, hT, hST⟩ : ∃ T : Set Γ.vertices, T.Nonempty ∧ T.ncard ≤ 2 ∧ S ⊆ T := by
        rcases S.eq_empty_or_nonempty with rfl | hne
        · exact ⟨{y}, singleton_nonempty y, by rw [ncard_singleton]; omega, empty_subset _⟩
        · refine ⟨S, hne, ?_, subset_rfl⟩
          rw [← (toFinite S).cast_ncard_eq] at hS2
          exact_mod_cast hS2
      obtain ⟨t, ht⟩ := hTne
      obtain ⟨f, hf, x, hx, z, hz, hxz⟩ := exists_functional (P := ⋃₀ Γ.cells)
        ((toFinite T).image (Subtype.val : Γ.vertices → E)) ⟨t, t, ht, rfl⟩
        ((ncard_image_le (toFinite T)).trans (hT.trans h.affineDim_eq.ge))
      have hfS : ∀ s ∈ S, f s = f t := fun s hs => hf _ ⟨s, hST hs, rfl⟩ _ ⟨t, ht, rfl⟩
      have hneg : ∀ w, (-f) w = -f w := fun _ => rfl
      rcases lt_trichotomy (f y) (f t) with h4 | h4 | h4
      · exact ⟨-f, -f t, fun s hs => by rw [hneg, hfS s hs], by rw [hneg]; linarith, y, hyQ,
          by rw [hneg]; linarith⟩
      · by_cases h5 : f t < f z
        · exact ⟨f, f t, hfS, h4.ge, z, hz, h5⟩
        · exact ⟨-f, -f t, fun s hs => by rw [hneg, hfS s hs], by rw [hneg, h4], x, hx,
            by rw [hneg]; linarith⟩
      · exact ⟨f, f t, hfS, h4.le, y, hyQ, h4⟩
    -- the connected set along which the regions are followed
    set Z : Set E := {x | x = y ∨ x ∈ ⋃₀ Γ.cells ∧ c < g x} with hZ
    have hZpre : IsPreconnected Z := by
      refine isPreconnected_of_forall (y : E) fun z hz => ⟨segment ℝ (y : E) z, fun w hw => ?_,
        left_mem_segment ℝ _ _, right_mem_segment ℝ _ _, (convex_segment _ _).isPreconnected⟩
      rcases hz with rfl | hz
      · rw [segment_same] at hw
        exact Or.inl hw
      · obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hw
        rcases hq.eq_or_lt with rfl | hq
        · refine Or.inl ?_
          rw [show p = 1 by linarith, one_smul, zero_smul, add_zero]
        · refine Or.inr ⟨h.isPolytope.convex hyQ hz.1 hp hq.le hpq, ?_⟩
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          calc c = p * c + q * c := by rw [← add_mul, hpq, one_mul]
            _ < p * g y + q * g z := add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hgy hp)
              (mul_lt_mul_of_pos_left hz.2 hq)
    have hZQ : Z ⊆ ⋃₀ Γ.cells := by
      rintro x (rfl | hx)
      exacts [hyQ, hx.1]
    have hzS : ∀ z : Γ.vertices, c < g z → z ∉ S := fun z hz hzS => hz.ne' (hgS z hzS)
    -- a cell that meets `Z` has a vertex outside of `S`
    have hex : ∀ C ∈ Γ.cells, ∀ x ∈ Z, x ∈ C → ∃ z : Γ.vertices, (z : E) ∈ C ∧ z ∉ S := by
      rintro C hC x (rfl | hx) hxC
      · exact ⟨y, hxC, hyS⟩
      · obtain ⟨z, hz, hmax⟩ :=
          exists_vertex_max (Γ.isPolytope hC) (Γ.nonempty hC) g.toContinuousLinearMap
        exact ⟨⟨z, mem_vertices_of_mem_extremePoints hC hz⟩, hz.1,
          hzS _ (hx.2.trans_le (hmax x hxC))⟩
    obtain ⟨q, hq, hqmax⟩ :=
      exists_vertex_max h.isPolytope (sUnion_cells_nonempty h.nonempty) g.toContinuousLinearMap
    obtain ⟨hqΓ, hqi⟩ := (h.mem_extremePoints_iff (by omega)).1 hq
    have hqc : c < g q := hgx₀.trans_le (hqmax x₀ hx₀)
    have h4 := iff_of_isPreconnected h.finite hZpre hZQ
      (p := fun C => ∃ w ∈ X, (w : E) ∈ C) (fun C hC D hD x hx hxC hxD ⟨w, hwX, hwC⟩ => by
        obtain ⟨z, hz, hzS⟩ := hex _ (Γ.mem_of_isFace hC (Γ.isFace_inter hC hD) ⟨x, hxC, hxD⟩) x hx
          ⟨hxC, hxD⟩
        obtain ⟨K, hK', hCK, hdK⟩ :=
          exists_superset_affineDim_eq h.finite h.isPolytope.convex h.affineDim_eq hC
        have h5 := (hK _ (Or.inl ⟨K, hK', hdK, rfl⟩)).resolve_left fun h' =>
          disjoint_left.1 h' (show w ∈ _ from hCK hwC) hwX
        exact ⟨z, ((hc z).resolve_right fun h' => h'.elim
          (disjoint_left.1 h5 (show z ∈ _ from hCK hz.1)) hzS), hz.2⟩)
      (mem_vertices_iff.1 hqΓ) ⟨q, Or.inr ⟨hq.1, hqc⟩, rfl⟩ (mem_vertices_iff.1 y.2)
      ⟨y, Or.inl rfl, rfl⟩
    obtain ⟨w, hwX, hwy⟩ := h4.1 ⟨⟨q, hqΓ⟩, (hc ⟨q, hqΓ⟩).resolve_right fun h' => h'.elim
      (disjoint_left.1 hB hqi) (hzS _ hqc), rfl⟩
    have : w = y := Subtype.ext hwy
    exact disjoint_left.1 hXY hwX (this ▸ hy)
  rcases hK _ hbase with h4 | h4
  · exact key Y X hX hXS (fun v => (hc v).elim (fun h => Or.inr (Or.inl h)) fun h =>
      h.elim Or.inl fun h => Or.inr (Or.inr h)) (fun K hK' => (hK K hK').symm) hXY.symm h4
  · exact key X Y hY hYS hc hK hXY h4

end IsDiagram

end TopComb.GeometricPolyhedralComplex
