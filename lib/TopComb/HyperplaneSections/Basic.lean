module

public import TopComb.Polytopes.AffineSections
public import TopComb.Polytopes.AffineIsomorphism
public import TopComb.Polytopes.PlanarGraphs

/-!
# The vertices of a hyperplane section of a polytope

A vertex of the section of a polytope `P` by the hyperplane `{x | l x = c}` is a vertex of `P` in
the hyperplane or the point in which the hyperplane meets the relative interior of an edge of `P`.

* `TopComb.HyperplaneSections.cutNumber`: for a graph with a real function `f` on its vertices and a
  number `c`, the number of vertices with `f v = c` plus the number of edges with ends on different
  sides of `c`.
* `TopComb.HyperplaneSections.mem_extremePoints_section_iff`: **the vertices of a section**.
* `TopComb.HyperplaneSections.ncard_extremePoints_section`: **the number of vertices of a section**
  is the cut number of the graph of `P`.
* `TopComb.HyperplaneSections.sectionVertexNumbers`: the set of the numbers of vertices of the
  nonempty sections of `P` by hyperplanes.
* `TopComb.HyperplaneSections.maxSectionVertices`: the maximum of these numbers.

## References

* J. A. De Loera, G. Lopez-Campos, A. J. Torres, *On the number of vertices in hyperplane
  cross-sections of convex polytopes*, arXiv:2412.12419v3, Section 1.
-/

@[expose] public section

open Set Convex TopComb.Polytopes

namespace TopComb.HyperplaneSections

/-! ### Cut numbers of graphs -/

section Graph

variable {V W : Type*}

/-- The number of vertices with `f v = c` plus the number of edges with ends on different sides of
`c`. An edge is given by its end on the lower side and its end on the upper side. -/
noncomputable def cutNumber (G : SimpleGraph V) (f : V → ℝ) (c : ℝ) : ℕ :=
  {v | f v = c}.ncard + {p : V × V | G.Adj p.1 p.2 ∧ f p.1 < c ∧ c < f p.2}.ncard

/-- The cut number is invariant under isomorphisms of graphs. -/
theorem cutNumber_comp_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (f : W → ℝ)
    (c : ℝ) : cutNumber G (f ∘ e) c = cutNumber H f c := by
  unfold cutNumber
  congr 1
  · refine ncard_congr (fun v _ => e v) (fun v hv => hv) (fun _ _ _ _ h => e.injective h)
      fun w hw => ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    simpa using hw
  · refine ncard_congr (fun p _ => (e p.1, e p.2)) (fun p hp => ⟨e.map_adj_iff.2 hp.1, hp.2⟩)
      (fun p q _ _ h => ?_) fun q hq => ⟨(e.symm q.1, e.symm q.2), ?_, by simp⟩
    · simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
      exact Prod.ext h.1 h.2
    · simpa [e.symm.map_adj_iff] using hq

/-- The cut number does not change if the function and the number change their signs. -/
theorem cutNumber_neg (G : SimpleGraph V) (f : V → ℝ) (c : ℝ) :
    cutNumber G (fun v => -f v) (-c) = cutNumber G f c := by
  unfold cutNumber
  congr 1
  · simp only [neg_inj]
  · refine ncard_congr (fun p _ => (p.2, p.1)) (fun p hp => ?_)
      (fun p q _ _ h => ?_) fun q hq => ⟨(q.2, q.1), ?_, rfl⟩
    · simp only [mem_ofPred_eq, neg_lt_neg_iff] at hp ⊢
      exact ⟨hp.1.symm, hp.2.2, hp.2.1⟩
    · simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · simp only [mem_ofPred_eq, neg_lt_neg_iff] at hq ⊢
      exact ⟨hq.1.symm, hq.2.2, hq.2.1⟩

/-- The cut number depends only on the position of the values relative to the given number. -/
theorem cutNumber_congr {G : SimpleGraph V} {f g : V → ℝ} {c d : ℝ}
    (h : ∀ v, (f v < c ↔ g v < d) ∧ (c < f v ↔ d < g v)) : cutNumber G f c = cutNumber G g d := by
  have h1 (v : V) : f v = c ↔ g v = d := by
    rw [le_antisymm_iff, le_antisymm_iff, ← not_lt, ← not_lt, ← not_lt, ← not_lt, (h v).1, (h v).2]
  simp only [cutNumber, h1, (h _).1, (h _).2]

end Graph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {l : E →ₗ[ℝ] ℝ} {c : ℝ}

/-! ### The vertices of a section -/

/-- The point of the line through `u` and `v` in the hyperplane `{x | l x = c}`. -/
noncomputable def crossingPoint (l : E →ₗ[ℝ] ℝ) (c : ℝ) (u v : E) : E :=
  AffineMap.lineMap u v ((c - l u) / (l v - l u))

variable {u v : E}

theorem apply_crossingPoint (h : l u ≠ l v) : l (crossingPoint l c u v) = c := by
  have h1 : l v - l u ≠ 0 := sub_ne_zero.2 h.symm
  rw [crossingPoint, AffineMap.lineMap_apply_module', map_add, map_smul, map_sub, smul_eq_mul]
  field_simp
  ring

theorem crossingPoint_mem_openSegment (h1 : l u < c) (h2 : c < l v) :
    crossingPoint l c u v ∈ openSegment ℝ u v := by
  rw [openSegment_eq_image_lineMap]
  have h : 0 < l v - l u := by linarith
  exact ⟨_, ⟨div_pos (by linarith) h, (div_lt_one h).2 (by linarith)⟩, rfl⟩

theorem eq_crossingPoint {x : E} (h1 : l u < c) (h2 : c < l v) (hx : x ∈ segment ℝ u v)
    (hxc : l x = c) : x = crossingPoint l c u v := by
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, -, rfl⟩ := hx
  have h : l v - l u ≠ 0 := by linarith
  rw [AffineMap.lineMap_apply_module', map_add, map_smul, map_sub, smul_eq_mul] at hxc
  rw [crossingPoint, (eq_div_iff h).2 (by linarith : t * (l v - l u) = c - l u)]

/-- The hyperplane `{x | l x = c}` as an affine subspace. -/
theorem exists_affineSubspace_coe_eq (l : E →ₗ[ℝ] ℝ) (c : ℝ) :
    ∃ A : AffineSubspace ℝ E, (A : Set E) = {x | l x = c} :=
  ⟨(AffineSubspace.mk' c ⊥).comap l.toAffineMap, by ext x; simp [sub_eq_zero]⟩

/-- An edge of `P` that crosses the hyperplane gives a vertex of the section. -/
theorem crossingPoint_mem_extremePoints (h : IsFace P (segment ℝ u v)) (h1 : l u < c)
    (h2 : c < l v) : crossingPoint l c u v ∈ {x ∈ P | l x = c}.extremePoints ℝ := by
  have hx := crossingPoint_mem_openSegment h1 h2
  have hc := apply_crossingPoint (l := l) (c := c) (h1.trans h2).ne
  refine ⟨⟨h.subset (openSegment_subset_segment ℝ u v hx), hc⟩, fun y hy z hz hyz => ?_⟩
  exact eq_crossingPoint h1 h2 (h.isExtreme.2 hy.1 hz.1 (openSegment_subset_segment ℝ u v hx) hyz)
    hy.2

variable [FiniteDimensional ℝ E]

/-- **The vertices of a section** (arXiv:2412.12419, Section 1): a point is a vertex of the section
of `P` by the hyperplane `{x | l x = c}` if and only if it is a vertex of `P` in the hyperplane or
the point in which the hyperplane meets the relative interior of an edge of `P`. -/
theorem mem_extremePoints_section_iff (hP : IsPolytope P) {x : E} :
    x ∈ {x ∈ P | l x = c}.extremePoints ℝ ↔ (x ∈ P.extremePoints ℝ ∧ l x = c) ∨
      ∃ u ∈ P.extremePoints ℝ, ∃ v ∈ P.extremePoints ℝ, IsFace P (segment ℝ u v) ∧ l u < c ∧
        c < l v ∧ x = crossingPoint l c u v := by
  constructor
  · intro hx
    obtain ⟨A, hA⟩ := exists_affineSubspace_coe_eq l c
    have hs : {x ∈ P | l x = c} = P ∩ A := by rw [hA]; rfl
    have hxs := hx.1
    rw [hs, ← isFace_singleton_iff (isPolytope_inter_affineSubspace hP A)] at hx
    obtain ⟨G, hG, hGA, hxG⟩ := exists_isFace_inter_affineSubspace hP hx (singleton_nonempty x)
    have hxG' : x ∈ G := (hxG ▸ mem_singleton x : x ∈ G ∩ A).1
    -- the functional is injective on the direction of `G`
    have hdir : affineDim G ≤ 1 := by
      have h1 := affineSpan_inter_affineSubspace hGA
      rw [← hxG] at h1
      have h2 : Function.Injective (l.domRestrict (vectorSpan ℝ G)) := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        rintro ⟨w, hw⟩ h0
        have h0 : l w = 0 := h0
        have h3 : w +ᵥ x ∈ affineSpan ℝ G ⊓ A := by
          refine ⟨AffineSubspace.vadd_mem_of_mem_direction (by rwa [direction_affineSpan])
            (subset_affineSpan ℝ G hxG'), ?_⟩
          rw [hA]
          simp [h0, hxs.2]
        rw [← h1, AffineSubspace.mem_affineSpan_singleton] at h3
        exact Subtype.ext (by simpa using h3)
      have h3 := LinearMap.finrank_le_finrank_of_injective h2
      rwa [Module.finrank_self] at h3
    have hGP := hP.of_isFace hG
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hdir with h | h
    · left
      have h1 := (affineDim_eq_zero_iff_subsingleton.1 h).eq_singleton_of_mem hxG'
      exact ⟨(isFace_singleton_iff hP).1 (h1 ▸ hG), hxs.2⟩
    · obtain ⟨u, v, huv, rfl⟩ := exists_eq_segment_of_affineDim_eq_one hGP h
      have hu : u ∈ P.extremePoints ℝ := ((mem_extremePoints_face hG).1
        (by rw [extremePoints_segment_eq]; simp)).1
      have hv : v ∈ P.extremePoints ℝ := ((mem_extremePoints_face hG).1
        (by rw [extremePoints_segment_eq]; simp)).1
      have hmem {y : E} (hy : y ∈ segment ℝ u v) (hyc : l y = c) : y = x := by
        have : y ∈ segment ℝ u v ∩ A := ⟨hy, by rw [hA]; exact hyc⟩
        rwa [← hxG] at this
      have hl := left_mem_segment ℝ u v
      have hr := right_mem_segment ℝ u v
      rcases lt_trichotomy (l u) c with h1 | h1 | h1
      · rcases lt_trichotomy (l v) c with h2 | h2 | h2
        · have := (convex_halfSpace_lt l.isLinear c).segment_subset h1 h2 hxG'
          exact absurd hxs.2 (ne_of_lt this)
        · exact Or.inl ⟨hmem hr h2 ▸ hv, hxs.2⟩
        · exact Or.inr ⟨u, hu, v, hv, hG, h1, h2, eq_crossingPoint h1 h2 hxG' hxs.2⟩
      · exact Or.inl ⟨hmem hl h1 ▸ hu, hxs.2⟩
      · rcases lt_trichotomy (l v) c with h2 | h2 | h2
        · refine Or.inr ⟨v, hv, u, hu, ?_, h2, h1, ?_⟩
          · rwa [segment_symm]
          · exact eq_crossingPoint h2 h1 (by rwa [segment_symm]) hxs.2
        · exact Or.inl ⟨hmem hr h2 ▸ hv, hxs.2⟩
        · have := (convex_halfSpace_gt l.isLinear c).segment_subset h1 h2 hxG'
          exact absurd hxs.2 (ne_of_gt this)
  · rintro (⟨h1, h2⟩ | ⟨u, -, v, -, h, h1, h2, rfl⟩)
    · exact inter_extremePoints_subset_extremePoints_of_subset (sep_subset _ _) ⟨⟨h1.1, h2⟩, h1⟩
    · exact crossingPoint_mem_extremePoints h h1 h2

/-- **The number of vertices of a section** of a polytope by the hyperplane `{x | l x = c}` is the
number of vertices of `P` in the hyperplane plus the number of edges of `P` with ends on different
sides of the hyperplane. -/
theorem ncard_extremePoints_section (hP : IsPolytope P) (l : E →ₗ[ℝ] ℝ) (c : ℝ) :
    ({x ∈ P | l x = c}.extremePoints ℝ).ncard = cutNumber (graph P) (fun v => l v) c := by
  have hfin : Finite (P.extremePoints ℝ) := hP.extremePoints_finite
  let A : Set (P.extremePoints ℝ) := {v | l v = c}
  let C : Set (P.extremePoints ℝ × P.extremePoints ℝ) :=
    {p | (graph P).Adj p.1 p.2 ∧ l p.1 < c ∧ c < l p.2}
  let g (p : P.extremePoints ℝ × P.extremePoints ℝ) : E := crossingPoint l c p.1 p.2
  have h1 : {x ∈ P | l x = c}.extremePoints ℝ = (↑) '' A ∪ g '' C := by
    ext x
    rw [mem_extremePoints_section_iff hP]
    refine or_congr ⟨fun h => ⟨⟨x, h.1⟩, h.2, rfl⟩, ?_⟩ ⟨?_, ?_⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
    · rintro ⟨u, hu, v, hv, h, h1, h2, rfl⟩
      refine ⟨(⟨u, hu⟩, ⟨v, hv⟩), ⟨⟨fun h' => ?_, h⟩, h1, h2⟩, rfl⟩
      rw [Subtype.mk.injEq] at h'
      exact absurd (h1.trans h2) (by rw [h']; exact lt_irrefl _)
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.1, p.1.2, p.2, p.2.2, hp.1.2, hp.2.1, hp.2.2, rfl⟩
  have h2 : Disjoint ((↑) '' A) (g '' C) := by
    rw [disjoint_left]
    rintro _ ⟨v, hv, rfl⟩ ⟨p, hp, h⟩
    have h3 := crossingPoint_mem_openSegment hp.2.1 hp.2.2
    have h4 : crossingPoint l c (p.1 : E) p.2 = v := h
    rw [h4] at h3
    have h5 := v.2.2 p.1.2.1 p.2.2.1 h3
    exact hp.2.1.ne (by rw [h5]; exact hv)
  have h3 : InjOn g C := by
    intro p hp q hq h
    by_contra hne
    have h4 := disjoint_openSegment_of_isFace hp.1.2 hq.1.2 fun h' => hne ?_
    · refine disjoint_left.1 h4 (crossingPoint_mem_openSegment hp.2.1 hp.2.2) ?_
      have h5 : crossingPoint l c (p.1 : E) p.2 = crossingPoint l c (q.1 : E) q.2 := h
      rw [h5]
      exact crossingPoint_mem_openSegment hq.2.1 hq.2.2
    · rcases Sym2.eq_iff.1 h' with h5 | h5
      · exact Prod.ext (Subtype.ext h5.1) (Subtype.ext h5.2)
      · have h6 := hp.2.1
        have h7 := hq.2.2
        rw [h5.1] at h6
        exact absurd h6 h7.not_gt
  rw [h1, ncard_union_eq h2 (toFinite _) (toFinite _), ncard_image_of_injective _
    Subtype.val_injective, h3.ncard_image]
  rfl

/-! ### The numbers of vertices of the sections -/

/-- **The vertex numbers of the sections** of `P`: the set of the numbers of vertices of the
nonempty sections of `P` by hyperplanes `{x | l x = c}` with `l ≠ 0`. This is the set of values of
the vertex slice sequence `VSS(P)` in arXiv:2412.12419. -/
def sectionVertexNumbers (P : Set E) : Set ℕ :=
  {m | ∃ (l : E →ₗ[ℝ] ℝ) (c : ℝ), l ≠ 0 ∧ {x ∈ P | l x = c}.Nonempty ∧
    ({x ∈ P | l x = c}.extremePoints ℝ).ncard = m}

/-- The maximal number of vertices of a section of `P` by a hyperplane, denoted by `ν(P)` in
arXiv:2412.12419. -/
noncomputable def maxSectionVertices (P : Set E) : ℕ := sSup (sectionVertexNumbers P)

theorem mem_sectionVertexNumbers_iff (hP : IsPolytope P) {m : ℕ} : m ∈ sectionVertexNumbers P ↔
    ∃ (l : E →ₗ[ℝ] ℝ) (c : ℝ), l ≠ 0 ∧ {x ∈ P | l x = c}.Nonempty ∧
      cutNumber (graph P) (fun v => l v) c = m := by
  simp only [sectionVertexNumbers, mem_ofPred_eq, ncard_extremePoints_section hP]

/-- The section is not empty if and only if its number of vertices is positive. -/
theorem nonempty_section_iff (hP : IsPolytope P) (l : E →ₗ[ℝ] ℝ) (c : ℝ) :
    {x ∈ P | l x = c}.Nonempty ↔ 0 < cutNumber (graph P) (fun v => l v) c := by
  rw [← ncard_extremePoints_section hP]
  have h := isPolytope_sep_eq hP l c
  rw [ncard_pos h.extremePoints_finite]
  refine ⟨fun hne => ?_, fun hne => hne.mono extremePoints_subset⟩
  obtain ⟨v, hv, -⟩ := exists_vertex_max h hne 0
  exact ⟨v, hv⟩

/-- A positive number is the number of vertices of a section if and only if it is the cut number of
the graph for some linear functional. -/
theorem mem_sectionVertexNumbers_iff' (hP : IsPolytope P) {m : ℕ} : m ∈ sectionVertexNumbers P ↔
    0 < m ∧ ∃ (l : E →ₗ[ℝ] ℝ) (c : ℝ), l ≠ 0 ∧ cutNumber (graph P) (fun v => l v) c = m := by
  rw [mem_sectionVertexNumbers_iff hP]
  constructor
  · rintro ⟨l, c, hl, h, rfl⟩
    exact ⟨(nonempty_section_iff hP l c).1 h, l, c, hl, rfl⟩
  · rintro ⟨h, l, c, hl, rfl⟩
    exact ⟨l, c, hl, (nonempty_section_iff hP l c).2 h, rfl⟩

omit [FiniteDimensional ℝ E] in
/-- If the vertex numbers of the sections have a greatest element, then this is the maximal number
of vertices of a section. -/
theorem maxSectionVertices_eq {m : ℕ} (h : IsGreatest (sectionVertexNumbers P) m) :
    maxSectionVertices P = m := h.csSup_eq

/-- The **gaps** of `P`: the numbers between `1` and `ν(P)` that are not the number of vertices of a
section of `P` by a hyperplane. -/
def sectionGaps (P : Set E) : Set ℕ :=
  {m | 1 ≤ m ∧ m ≤ maxSectionVertices P ∧ m ∉ sectionVertexNumbers P}

end TopComb.HyperplaneSections
