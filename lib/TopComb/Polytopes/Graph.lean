module

public import PaperLib.Analysis.PolyhedralBanach.FacePoly
public import PaperLib.AlgebraicTopology.SimplicialComplex.PolytopeFaceGeometry
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
public import TauCeti.Geometry.Convex.Cone.Face.Generation
public import TauCeti.Geometry.Convex.Cone.Face.Finite

/-!
# The graph of a polytope

The graph of a polytope `P` has the vertices of `P` as vertices; two of them are adjacent if the
segment between them is a face of `P`.

* `TopComb.Polytopes.graph P`: the graph, on the type `P.extremePoints ℝ`.
* `TopComb.Polytopes.sub_mem_hull_neighbors`: a polytope lies in the cone that is spanned by the
  edges at a vertex.
* `TopComb.Polytopes.exists_adj_lt`: **a vertex that does not maximize a linear functional on `P` has
  a neighbor with a larger value**.
* `TopComb.Polytopes.isVertexConnected_graph`: **Balinski's theorem**: the graph of a polytope of
  dimension `d` is `d`-connected.
* `TopComb.Polytopes.affineDim_le_card_neighbors`: every vertex has at least `d` neighbors.

## References

* M. L. Balinski, *On the graph structure of convex polyhedra in n-space*, Pacific J. Math. 11 (1961),
  431–434.
* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995.
-/

@[expose] public section

open Set Convex

namespace TopComb.Polytopes

section Defs

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The neighbors of a vertex `v` of `P`: the vertices `w ≠ v` such that the segment `[v, w]` is a
face of `P`. -/
def neighbors (P : Set E) (v : E) : Set E :=
  {w | w ∈ P.extremePoints ℝ ∧ w ≠ v ∧ IsFace P (segment ℝ v w)}

/-- **The graph of a polytope**: its vertices are the vertices of `P`, its edges the edges of `P`. -/
def graph (P : Set E) : SimpleGraph (P.extremePoints ℝ) where
  Adj u v := u ≠ v ∧ IsFace P (segment ℝ (u : E) v)
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [segment_symm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem graph_adj {P : Set E} {u v : P.extremePoints ℝ} :
    (graph P).Adj u v ↔ u ≠ v ∧ IsFace P (segment ℝ (u : E) v) := Iff.rfl

theorem graph_adj_iff_mem_neighbors {P : Set E} {u v : P.extremePoints ℝ} :
    (graph P).Adj u v ↔ (v : E) ∈ neighbors P u :=
  ⟨fun h => ⟨v.2, fun h' => h.1 (Subtype.ext h'.symm), h.2⟩,
    fun h => ⟨fun h' => h.2.1 (by rw [h']), h.2.2⟩⟩

end Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {P F G : Set E} {v w x : E}

/-! ### Vertices -/

/-- The vertices are the faces with one point. -/
theorem isFace_singleton_iff (hP : IsPolytope P) : IsFace P {v} ↔ v ∈ P.extremePoints ℝ := by
  rw [hP.isFace_iff_isExtreme (convex_singleton v), isExtreme_singleton]

/-- A functional that is maximal on `P` in the vertex `v` only. -/
theorem exists_strict_max (hP : IsPolytope P) (hv : v ∈ P.extremePoints ℝ) :
    ∃ l : StrongDual ℝ E, ∀ x ∈ P, x ≠ v → l x < l v := by
  obtain ⟨l, hl⟩ := (isFace_singleton_iff hP).2 hv ⟨v, rfl⟩
  have hv' : v ∈ {x ∈ P | ∀ y ∈ P, l y ≤ l x} := hl ▸ mem_singleton v
  refine ⟨l, fun x hx hne => (hv'.2 x hx).lt_of_ne fun h => hne ?_⟩
  have : x ∈ {x ∈ P | ∀ y ∈ P, l y ≤ l x} := ⟨hx, fun y hy => h ▸ hv'.2 y hy⟩
  rw [← hl] at this
  exact this

omit [FiniteDimensional ℝ E] in
/-- The maximum of a functional on `P` is attained in a vertex. -/
theorem exists_vertex_max (hP : IsPolytope P) (hne : P.Nonempty) (f : StrongDual ℝ E) :
    ∃ v ∈ P.extremePoints ℝ, ∀ x ∈ P, f x ≤ f v := by
  obtain ⟨y, hy, hmax⟩ := hP.isCompact.exists_isMaxOn hne f.continuous.continuousOn
  have hF : IsFace P {x ∈ P | ∀ z ∈ P, f z ≤ f x} := fun _ => ⟨f, rfl⟩
  have hFP := hP.of_isFace hF
  have hFne : {x ∈ P | ∀ z ∈ P, f z ≤ f x}.Nonempty := ⟨y, hy, hmax⟩
  obtain ⟨v, hv⟩ : ({x ∈ P | ∀ z ∈ P, f z ≤ f x}.extremePoints ℝ).Nonempty := by
    rw [hFP.convexHull_extremePoints] at hFne
    exact convexHull_nonempty_iff.1 hFne
  rw [hF.extremePoints_eq] at hv
  exact ⟨v, hv.1, hv.2.2⟩

/-! ### The cone at a vertex -/

/-- The cone that is spanned by the vectors from `v` to the vertices of `P`. -/
private def vertexCone (P : Set E) (v : E) : PointedCone ℝ E :=
  PointedCone.hull ℝ ((fun w => w - v) '' P.extremePoints ℝ)

omit [FiniteDimensional ℝ E] in
private theorem sub_mem_vertexCone (hP : IsPolytope P) (hx : x ∈ P) : x - v ∈ vertexCone P v := by
  have h : Convex ℝ {y | y - v ∈ vertexCone P v} := by
    intro a ha b hb s t hs ht hst
    have : s • a + t • b - v = s • (a - v) + t • (b - v) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hst, one_smul]
    rw [mem_ofPred_eq, this]
    exact add_mem (PointedCone.smul_mem _ hs ha) (PointedCone.smul_mem _ ht hb)
  rw [hP.convexHull_extremePoints] at hx
  refine convexHull_min (fun w hw => ?_) h hx
  exact Submodule.subset_span (mem_image_of_mem (fun w => w - v) hw)

/-- **The cone at a vertex**: a polytope lies in the cone that is spanned by the edges at a vertex. -/
theorem sub_mem_hull_neighbors (hP : IsPolytope P) (hv : v ∈ P.extremePoints ℝ) (hx : x ∈ P) :
    x - v ∈ PointedCone.hull ℝ ((fun w => w - v) '' neighbors P v) := by
  obtain ⟨l, hl⟩ := exists_strict_max hP hv
  have hneg : ∀ y ∈ vertexCone P v, y = 0 ∨ l y < 0 := by
    intro y hy
    refine Submodule.span_induction ?_ (Or.inl rfl) ?_ ?_ hy
    · rintro _ ⟨w, hw, rfl⟩
      rcases eq_or_ne w v with rfl | hwv
      · exact Or.inl (sub_self w)
      · exact Or.inr (by simpa using hl w hw.1 hwv)
    · rintro a b - - (rfl | ha) (rfl | hb)
      · exact Or.inl (add_zero 0)
      · exact Or.inr (by simpa using hb)
      · exact Or.inr (by simpa using ha)
      · exact Or.inr (by rw [map_add]; exact add_neg ha hb)
    · rintro ⟨c, hc⟩ a - (rfl | ha)
      · exact Or.inl (smul_zero _)
      · rcases hc.eq_or_lt with rfl | hc
        · exact Or.inl (zero_smul _ a)
        · refine Or.inr ?_
          have : l ((⟨c, hc.le⟩ : {c : ℝ // 0 ≤ c}) • a) = c * l a := by
            change l (c • a) = _
            rw [map_smul, smul_eq_mul]
          rw [this]
          exact mul_neg_of_pos_of_neg hc ha
  have hsal : (vertexCone P v : ConvexCone ℝ E).Salient := by
    intro y hy hy0 hy'
    have h1 := (hneg y hy).resolve_left hy0
    have h2 := (hneg (-y) hy').resolve_left (neg_ne_zero.2 hy0)
    rw [map_neg] at h2
    linarith
  have hfg : (vertexCone P v).FG :=
    Submodule.fg_span (hP.extremePoints_finite.image _)
  obtain ⟨s, hs, hface⟩ := PointedCone.FG.exists_finset_hull_eq_isFaceOf hfg hsal
  have key : ∀ r ∈ s, r ∈ PointedCone.hull ℝ ((fun w => w - v) '' neighbors P v) := by
    intro r hr
    obtain ⟨hr0, hrF⟩ := hface r hr
    have hrC : r ∈ vertexCone P v := hrF.le (Submodule.mem_span_singleton_self r)
    have hlr := (hneg r hrC).resolve_left hr0
    have hray : ∀ y, y ∈ Submodule.span {c : ℝ // 0 ≤ c} {r} ↔ ∃ c : ℝ, 0 ≤ c ∧ c • r = y := by
      intro y
      rw [Submodule.mem_span_singleton]
      exact ⟨fun ⟨c, h⟩ => ⟨c.1, c.2, h⟩, fun ⟨c, hc, h⟩ => ⟨⟨c, hc⟩, h⟩⟩
    -- the part of `P` on the ray is a face
    have hvP : v ∈ P := hv.1
    set F : Set E := {x ∈ P | x - v ∈ Submodule.span {c : ℝ // 0 ≤ c} {r}} with hFdef
    have hF : IsFace P F := by
      rw [hP.isFace_iff_convex_and_isExtreme]
      constructor
      · intro a ha b hb p q hp hq hpq
        refine ⟨hP.convex ha.1 hb.1 hp hq hpq, ?_⟩
        have : p • a + q • b - v = p • (a - v) + q • (b - v) := by
          rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hpq, one_smul]
        rw [this]
        exact add_mem (PointedCone.smul_mem _ hp ha.2) (PointedCone.smul_mem _ hq hb.2)
      · refine ⟨fun a ha => ha.1, fun a ha b hb z hz hzab => ⟨ha, ?_⟩⟩
        obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hzab
        have : p • a + q • b - v = p • (a - v) + q • (b - v) := by
          rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hpq, one_smul]
        exact hrF.mem_of_smul_add_smul_mem_left (sub_mem_vertexCone hP ha)
          (sub_mem_vertexCone hP hb) hp hq (this ▸ hz.2)
    -- it contains a vertex different from `v`
    obtain ⟨u, huF, huv⟩ : ∃ u ∈ F, u ≠ v := by
      by_contra! hcon
      have h1 := hrF.eq_hull_inter_of_eq_hull (s := (fun w => w - v) '' P.extremePoints ℝ) rfl
      have h2 : PointedCone.hull ℝ ((fun w => w - v) '' P.extremePoints ℝ ∩
          (Submodule.span {c : ℝ // 0 ≤ c} {r} : Set E)) ≤ ⊥ := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨⟨w, hw, rfl⟩, hw'⟩
        exact sub_eq_zero.2 (hcon w ⟨hw.1, hw'⟩)
      exact hr0 (h2 (h1 ▸ Submodule.mem_span_singleton_self r))
    -- the end point of the edge
    obtain ⟨w, hw, hmax⟩ := exists_vertex_max (hP.of_isFace hF) ⟨u, huF⟩ (-l)
    rw [hF.extremePoints_eq] at hw
    obtain ⟨T, hT, hTr⟩ := (hray _).1 hw.2.2
    have hval : ∀ x ∈ F, ∃ t, 0 ≤ t ∧ t ≤ T ∧ t • r = x - v := by
      intro x hx
      obtain ⟨t, ht, htr⟩ := (hray _).1 hx.2
      refine ⟨t, ht, ?_, htr⟩
      have h1 := hmax x hx
      have h2 : l x - l v = t * l r := by rw [← map_sub, ← htr, map_smul, smul_eq_mul]
      have h3 : l w - l v = T * l r := by rw [← map_sub, ← hTr, map_smul, smul_eq_mul]
      simp only [neg_apply] at h1
      nlinarith
    have hT0 : 0 < T := by
      obtain ⟨t, ht, htT, htr⟩ := hval u huF
      refine lt_of_lt_of_le (ht.lt_of_ne ?_) htT
      rintro rfl
      rw [zero_smul] at htr
      exact huv (sub_eq_zero.1 htr.symm)
    have hwv : w ≠ v := by
      rintro rfl
      rw [sub_self] at hTr
      exact (smul_ne_zero hT0.ne' hr0) hTr
    have hseg : segment ℝ v w = F := by
      refine Subset.antisymm ?_ fun x hx => ?_
      · have hvF : v ∈ F := ⟨hvP, by rw [sub_self]; exact zero_mem _⟩
        exact ((hP.of_isFace hF).convex).segment_subset hvF hw.2
      · obtain ⟨t, ht, htT, htr⟩ := hval x hx
        rw [segment_eq_image']
        refine ⟨t / T, ⟨by positivity, (div_le_one hT0).2 htT⟩, ?_⟩
        change v + (t / T) • (w - v) = x
        rw [← hTr, smul_smul, div_mul_cancel₀ _ hT0.ne', htr, add_sub_cancel]
    have hwN : w ∈ neighbors P v := ⟨hw.1, hwv, hseg ▸ hF⟩
    have : r = T⁻¹ • (w - v) := by rw [← hTr, smul_smul, inv_mul_cancel₀ hT0.ne', one_smul]
    rw [this]
    exact PointedCone.smul_mem _ (inv_nonneg.2 hT0.le)
      (Submodule.subset_span (mem_image_of_mem (fun w => w - v) hwN))
  have : vertexCone P v ≤ PointedCone.hull ℝ ((fun w => w - v) '' neighbors P v) := by
    rw [← hs]
    exact Submodule.span_le.2 key
  exact this (sub_mem_vertexCone hP hx)

/-- The span of the edges at a vertex is the linear space of the affine span of `P`. -/
theorem span_neighbors (hP : IsPolytope P) (hv : v ∈ P.extremePoints ℝ) :
    Submodule.span ℝ ((fun w => w - v) '' neighbors P v) = vectorSpan ℝ P := by
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨w, hw, rfl⟩
    exact vsub_mem_vectorSpan ℝ hw.1.1 hv.1
  · rw [vectorSpan_eq_span_vsub_set_right ℝ hv.1]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    have h := sub_mem_hull_neighbors hP hv hx
    have hle : PointedCone.hull ℝ ((fun w => w - v) '' neighbors P v) ≤
        (Submodule.span ℝ ((fun w => w - v) '' neighbors P v)).restrictScalars _ :=
      Submodule.span_le.2 Submodule.subset_span
    exact hle h

omit [FiniteDimensional ℝ E] in
theorem finite_neighbors (hP : IsPolytope P) (v : E) : (neighbors P v).Finite :=
  hP.extremePoints_finite.subset fun _ h => h.1

/-- **Every vertex of a polytope of dimension `d` has at least `d` neighbors.** -/
theorem affineDim_le_card_neighbors (hP : IsPolytope P) (hv : v ∈ P.extremePoints ℝ) :
    affineDim P ≤ (neighbors P v).ncard := by
  have hfin := (finite_neighbors hP v).image fun w => w - v
  rw [affineDim, ← span_neighbors hP hv]
  have := hfin.fintype
  refine (finrank_span_le_card _).trans ?_
  rw [← ncard_eq_toFinset_card']
  exact ncard_image_le (finite_neighbors hP v)

/-- **The simplex algorithm makes progress**: a vertex that does not maximize a linear functional on
`P` has a neighbor with a larger value. -/
theorem exists_adj_lt (hP : IsPolytope P) (hv : v ∈ P.extremePoints ℝ) (f : E →ₗ[ℝ] ℝ)
    (hx : x ∈ P) (hlt : f v < f x) : ∃ w ∈ neighbors P v, f v < f w := by
  by_contra! hcon
  have h : ∀ y ∈ PointedCone.hull ℝ ((fun w => w - v) '' neighbors P v), f y ≤ 0 := by
    intro y hy
    refine Submodule.span_induction ?_ (by simp) ?_ ?_ hy
    · rintro _ ⟨w, hw, rfl⟩
      simpa using hcon w hw
    · intro a b _ _ ha hb
      rw [map_add]
      exact add_nonpos ha hb
    · rintro ⟨c, hc⟩ a - ha
      change f (c • a) ≤ 0
      rw [map_smul, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos hc ha
  have := h _ (sub_mem_hull_neighbors hP hv hx)
  rw [map_sub] at this
  linarith

/-! ### Faces and paths -/

omit [FiniteDimensional ℝ E] in
/-- The vertices of a face are the vertices of `P` in the face. -/
theorem mem_extremePoints_face (hF : IsFace P F) :
    v ∈ F.extremePoints ℝ ↔ v ∈ P.extremePoints ℝ ∧ v ∈ F := by
  rw [hF.extremePoints_eq]; rfl

/-- **The graph of a face is an induced subgraph**: the neighbors of `v` in a face `F` are the
neighbors in `P` that lie in `F`. -/
theorem neighbors_face (hP : IsPolytope P) (hF : IsFace P F) (hv : v ∈ F) :
    neighbors F v = neighbors P v ∩ F := by
  ext w
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [mem_extremePoints_face hF] at h1
    exact ⟨⟨h1.1, h2, hF.trans hP h3⟩, h1.2⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    exact ⟨(mem_extremePoints_face hF).2 ⟨h1, h4⟩, h2,
      PaperLib.isExposed_of_subset_of_isExposed h3 ((hP.of_isFace hF).convex.segment_subset hv h4)
        hF.subset⟩

/-- From every vertex of a face there is an increasing path in the face to a vertex with the maximal
value. -/
theorem exists_reachable_max (hP : IsPolytope P) (hF : IsFace P F) (f : E →ₗ[ℝ] ℝ)
    {A : Set (P.extremePoints ℝ)} (v : P.extremePoints ℝ) (hvF : (v : E) ∈ F) (hv : v ∈ A)
    (hA : ∀ w : P.extremePoints ℝ, (w : E) ∈ F → f v < f w → w ∈ A) :
    ∃ (m : P.extremePoints ℝ) (hm : m ∈ A), (m : E) ∈ F ∧ (∀ x ∈ F, f x ≤ f m) ∧ f v ≤ f m ∧
      ((graph P).induce A).Reachable ⟨v, hv⟩ ⟨m, hm⟩ := by
  have : Finite (P.extremePoints ℝ) := hP.extremePoints_finite
  have hwf : WellFounded fun a b : P.extremePoints ℝ => f b < f a := by
    have : IsTrans (P.extremePoints ℝ) fun a b => f b < f a := ⟨fun _ _ _ h h' => h'.trans h⟩
    have : Std.Irrefl fun a b : P.extremePoints ℝ => f b < f a := ⟨fun _ => lt_irrefl _⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  induction v using hwf.induction with
  | _ v ih =>
    by_cases hmax : ∀ x ∈ F, f x ≤ f v
    · exact ⟨v, hv, hvF, hmax, le_rfl, .refl _⟩
    · push Not at hmax
      obtain ⟨x, hx, hlt⟩ := hmax
      obtain ⟨w, hw, hvw⟩ := exists_adj_lt (hP.of_isFace hF)
        ((mem_extremePoints_face hF).2 ⟨v.2, hvF⟩) f hx hlt
      rw [neighbors_face hP hF hvF] at hw
      have hwA := hA ⟨w, hw.1.1⟩ hw.2 hvw
      obtain ⟨m, hm, hmF, hmm, hle, hr⟩ := ih ⟨w, hw.1.1⟩ hvw hw.2 hwA
        fun u hu huw => hA u hu (hvw.trans huw)
      refine ⟨m, hm, hmF, hmm, hvw.le.trans hle, .trans (SimpleGraph.Adj.reachable ?_) hr⟩
      exact graph_adj_iff_mem_neighbors.2 hw.1

/-- Any two vertices of a face are joined by a path in the graph of the face. -/
theorem reachable_of_isFace (hP : IsPolytope P) (hF : IsFace P F) {A : Set (P.extremePoints ℝ)}
    (hA : ∀ w : P.extremePoints ℝ, (w : E) ∈ F → w ∈ A) {u v : P.extremePoints ℝ}
    (hu : (u : E) ∈ F) (hv : (v : E) ∈ F) :
    ((graph P).induce A).Reachable ⟨u, hA u hu⟩ ⟨v, hA v hv⟩ := by
  obtain ⟨l, hl⟩ := exists_strict_max (hP.of_isFace hF) ((mem_extremePoints_face hF).2 ⟨v.2, hv⟩)
  obtain ⟨m, hm, hmF, hmax, -, hr⟩ := exists_reachable_max hP hF l.toLinearMap u hu (hA u hu)
    fun w hw _ => hA w hw
  have : m = v := by
    by_contra hne
    exact absurd (hmax v hv) (not_le.2 (hl m hmF fun h => hne (Subtype.ext h)))
  subst this
  exact hr

/-- The graph of a polytope is connected. -/
theorem connected_graph (hP : IsPolytope P) (hne : P.Nonempty) : (graph P).Connected := by
  obtain ⟨v, hv, -⟩ := exists_vertex_max hP hne 0
  have : Nonempty (P.extremePoints ℝ) := ⟨⟨v, hv⟩⟩
  refine ⟨fun u w => ?_⟩
  have h := reachable_of_isFace hP (isFace_self P) (A := univ) (fun _ _ => mem_univ _) u.2.1 w.2.1
  exact h.map (SimpleGraph.Embedding.induce univ).toHom

/-! ### Balinski's theorem -/

omit [FiniteDimensional ℝ E] in
private theorem finrank_vectorSpan_lt {T : Set E} (hT : T.Finite) (hne : T.Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ T) + 1 ≤ T.ncard := by
  have := hT.fintype
  have hpos : 0 < T.ncard := (ncard_pos hT).2 hne
  have h := finrank_vectorSpan_range_le ℝ ((↑) : T → E) (n := T.ncard - 1)
    (by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; omega)
  rw [Subtype.range_coe] at h
  omega

/-- A linear functional that is constant on a set of at most `dim P` points and not constant on
`P`. -/
theorem exists_functional {T : Set E} (hT : T.Finite) (hne : T.Nonempty)
    (hc : T.ncard ≤ affineDim P) :
    ∃ f : E →ₗ[ℝ] ℝ, (∀ x ∈ T, ∀ y ∈ T, f x = f y) ∧ ∃ x ∈ P, ∃ y ∈ P, f x < f y := by
  have hlt := finrank_vectorSpan_lt hT hne
  obtain ⟨z, hz, hzT⟩ : ∃ z ∈ vectorSpan ℝ P, z ∉ vectorSpan ℝ T := by
    by_contra! hcon
    have := Submodule.finrank_mono (show vectorSpan ℝ P ≤ vectorSpan ℝ T from hcon)
    rw [affineDim] at hc
    omega
  obtain ⟨f, hfz, hf⟩ := Submodule.exists_le_ker_of_notMem hzT
  refine ⟨f, fun x hx y hy => ?_, ?_⟩
  · have := hf (vsub_mem_vectorSpan ℝ hx hy)
    rw [LinearMap.mem_ker, vsub_eq_sub, map_sub, sub_eq_zero] at this
    exact this
  · by_contra! hcon
    refine hfz ?_
    have : vectorSpan ℝ P ≤ LinearMap.ker f := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨x, hx, y, hy, rfl⟩
      change f (x - y) = 0
      rw [map_sub, sub_eq_zero]
      exact le_antisymm (hcon y hy x hx) (hcon x hx y hy)
    exact this hz

private theorem reachable_of_functional (hP : IsPolytope P) {S : Set (P.extremePoints ℝ)}
    {a : P.extremePoints ℝ} (ha : a ∉ S) (f : E →ₗ[ℝ] ℝ) (hf : ∀ s ∈ S, f s = f a)
    (hmax : ∃ x ∈ P, f a < f x) (b : P.extremePoints ℝ) (hb : b ∉ S) (hab : f a ≤ f b) :
    ((graph P).induce Sᶜ).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  have hFP : IsFace P {x ∈ P | ∀ y ∈ P, f y ≤ f x} := fun _ => ⟨f.toContinuousLinearMap, rfl⟩
  obtain ⟨x, hx, hax⟩ := hmax
  have hS : ∀ w : P.extremePoints ℝ, f a < f w → w ∈ Sᶜ := fun w hw hwS => hw.ne' (hf w hwS)
  obtain ⟨m, hm, hmP, hmm, -, hr⟩ := exists_reachable_max hP (isFace_self P) f a a.2.1 ha
    fun w _ hw => hS w hw
  obtain ⟨m', hm', hmP', hmm', -, hr'⟩ := exists_reachable_max hP (isFace_self P) f b b.2.1 hb
    fun w _ hw => hS w (hab.trans_lt hw)
  exact (hr.trans (reachable_of_isFace hP hFP (A := Sᶜ)
    (fun w hw => hS w (hax.trans_le (hw.2 x hx))) ⟨hmP, hmm⟩ ⟨hmP', hmm'⟩)).trans hr'.symm

/-- **Balinski's theorem** (M. L. Balinski, *On the graph structure of convex polyhedra in n-space*,
1961): the graph of a polytope of dimension `d` is `d`-connected, that is, it has more than `d`
vertices, and it remains connected if fewer than `d` vertices are removed. -/
theorem isVertexConnected_graph (hP : IsPolytope P) (hne : P.Nonempty) :
    (graph P).IsVertexConnected (affineDim P) := by
  have hfin := hP.extremePoints_finite
  have hfin' : Finite (P.extremePoints ℝ) := hfin
  rw [SimpleGraph.isVertexConnected_iff]
  constructor
  · obtain ⟨v, hv, -⟩ := exists_vertex_max hP hne 0
    have h := finrank_vectorSpan_lt hfin ⟨v, hv⟩
    have h2 : vectorSpan ℝ (P.extremePoints ℝ) = vectorSpan ℝ P := by
      conv_rhs => rw [hP.convexHull_extremePoints]
      rw [← direction_affineSpan, ← direction_affineSpan, affineSpan_convexHull]
    rw [h2] at h
    rw [ENat.card_eq_coe_natCard, Nat.card_coe_set_eq]
    exact_mod_cast h
  · rintro S hS ⟨a, ha⟩ ⟨b, hb⟩
    have hSfin : S.Finite := S.toFinite
    have hT : (((↑) : P.extremePoints ℝ → E) '' insert a S).Finite := (hSfin.insert a).image _
    have hc : (((↑) : P.extremePoints ℝ → E) '' insert a S).ncard ≤ affineDim P := by
      rw [ncard_image_of_injective _ Subtype.val_injective]
      refine (ncard_insert_le a S).trans ?_
      rw [← hSfin.cast_ncard_eq] at hS
      exact_mod_cast hS
    obtain ⟨f, hf, x, hx, y, hy, hxy⟩ := exists_functional hT ⟨a, a, mem_insert a S, rfl⟩ hc
    have hfS : ∀ s ∈ S, f s = f a := fun s hs =>
      hf s ⟨s, mem_insert_of_mem a hs, rfl⟩ a ⟨a, mem_insert a S, rfl⟩
    have hneg : ∀ z, (-f) z = -f z := fun _ => rfl
    rcases le_total (f a) (f b) with hab | hab
    · by_cases hmax : ∃ x ∈ P, f a < f x
      · exact reachable_of_functional hP ha f hfS hmax b hb hab
      · push Not at hmax
        refine reachable_of_functional hP ha (-f) (fun s hs => by rw [hneg, hneg, hfS s hs])
          ⟨x, hx, ?_⟩ b hb ?_
        · rw [hneg, hneg]
          linarith [hmax y hy]
        · rw [hneg, hneg]
          linarith [hmax b b.2.1]
    · by_cases hmin : ∃ x ∈ P, f x < f a
      · obtain ⟨z, hz, hza⟩ := hmin
        exact reachable_of_functional hP ha (-f) (fun s hs => by rw [hneg, hneg, hfS s hs])
          ⟨z, hz, by rw [hneg, hneg]; linarith⟩ b hb (by rw [hneg, hneg]; linarith)
      · push Not at hmin
        exact reachable_of_functional hP ha f hfS ⟨y, hy, by linarith [hmin x hx]⟩ b hb
          (hmin b b.2.1)

end TopComb.Polytopes
